import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 113263388508236) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 7674647250169005228040) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 936852088397889596) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 8265069196502723313736) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1044931879969292300) (lf 130305886871749) (lf 130305886871749)) (lf 68727060930605)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 950367283447365652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898653896) (lf 8781496933888400261134) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16174948529)) (node (node (lf 10671579275) (lf 7379562412976084877352) (lf 10671579275) (lf 10671579275)) (node (lf 16980091067) (lf 950373883738456132) (lf 16980091067) (lf 16980091067)) (node (lf 614427) (lf 846773498109460518) (lf 614427) (lf 614427)) (lf 16846315707))) (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 1835104) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135164195684672269221896) (lf 8781505937789120135176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1071971072335528016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 7449600039) (lf 123159127523406) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929432590) (lf 8707718963693170966540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057627309)) (node (node (lf 117108257235077) (lf 7379454321087469649950) (lf 117108257235077) (lf 117108257235077)) (node (lf 94300641436780481776779288) (lf 122607359049770) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1098997070630109332) (lf 6936741465019331723284) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13724918087124272316500)) (node (node (lf 10551960982613777399822) (lf 112161729380396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 6272523563778688778248) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369941) (lf 8781713119864653971494) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703804))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380184383498) (lf 136351656640566) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107132035209) (lf 8559928838321111941132) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 7674728341350577111096) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213631667) (lf 950363984107126792) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 7674584203072756809742) (lf 62127843434573) (lf 62127843434573)) (lf 1080995317913796814)) (node (node (lf 12282159239) (lf 7084369466302363254814) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 116011631509572) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728663) (lf 8560054952304818077732) (lf 1728663) (lf 1728663)) (lf 2023543)) (node (node (lf 1843393) (lf 102266795671606) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 7674485120582419595272) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 7674692304856976687146) (lf 843877) (lf 843877)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 8855337980866691924032) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772246155) (lf 8560036924712169029644) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 8781695117560772362300) (lf 7449976939) (lf 7449976939))) (node (node (lf 113260302033034) (lf 7084306412609045069848) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802102669491) (lf 950373879980359692) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583965257) (lf 8707628892800135020558) (lf 7583965257) (lf 7583965257)) (lf 16175194349)) (node (node (lf 12416393365) (lf 123155906297886) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 950373882933149752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 8781496945983028166692) (lf 8120901657) (lf 8120901657)) (lf 16712130793)) (node (node (lf 10847144912192706764806) (lf 138550948364346) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11953940565910847266820) (lf 8781397851398063046664) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047258149) (lf 9003074050948594499626) (lf 7047258149) (lf 7047258149)) (lf 3178765)))) (node (node (node (node (lf 155659) (lf 3473695) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 136353133035596) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 8560117987306438590472) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1098981674983522364) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 6936777489418304241676) (lf 114912724033677) (lf 114912724033677)) (lf 110016382146554406048989228)) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 122607359000612) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 8781505941087655018510) (lf 1728659) (lf 1728659)) (lf 16577896691)) (node (node (lf 1269909) (lf 8855355982071061905448) (lf 1269909) (lf 1269909)) (node (lf 1135012671898730668) (lf 1044951125986181200) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2056415) (lf 1071953479478394918) (lf 2056415) (lf 2056415)) (lf 68727732084797))) (node (node (node (lf 4630618117) (lf 3227955) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614661) (lf 8560226073697495678984) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1071986465498316908) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607913) (lf 131955623329876) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405666967695) (lf 8560226075896518934540) (lf 131405666967695) (lf 131405666967695)) (lf 139104127393965)) (node (node (lf 2080579607) (lf 94568603549726) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297257) (lf 950363986388828202) (lf 136901614297257) (lf 136901614297257)) (node (lf 729111) (lf 6936804515414115024916) (lf 729111) (lf 729111)) (lf 136905641320661)) (node (node (lf 12819095707) (lf 138550008840236) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327646) (lf 7010393326728413020168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 855780697632653354) (lf 778271) (lf 778271)) (lf 16980517089))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 102266125508746) (lf 105565599039546) (lf 102266125508746) (lf 102266125508746)) (node (lf 8560226109437932765320) (lf 6272631652368769122316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 9002947957855609290808) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497675) (lf 3187075) (lf 2080497675) (lf 2080497675)) (node (lf 133053390700723) (lf 1044951121154342920) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465225) (lf 792724803412082702) (lf 5436465225) (lf 5436465225)) (lf 131957436235982)) (node (node (lf 10330428896601853558792) (lf 105563719991326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528627387) (lf 127558315540584) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023623) (lf 855780697230000164) (lf 2023623) (lf 2023623)) (lf 16712130743)) (node (node (lf 1315106069726691365) (lf 113261912113206) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 12953559217) (lf 7674512142180183867400) (lf 12953559217) (lf 12953559217)) (node (lf 1594336947366314084) (lf 7674701312056231444522) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3227907))) (node (node (node (lf 4899020807) (lf 3539277) (lf 4899020807) (lf 4899020807)) (node (lf 97318390292645) (lf 113262583201856) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 6936741460621285212172) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 8560226103384309628990) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435940877) (lf 94568200896536) (lf 5435940877) (lf 5435940877)) (node (lf 101717107859607) (lf 1098994316951322636) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178595533) (lf 855780695753605134) (lf 132505178595533) (lf 132505178595533)) (lf 16175194321)) (node (node (lf 14563877001) (lf 94569274638376) (lf 14563877001) (lf 14563877001)) (node (lf 1548349) (lf 950367286131720252) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 8781505953182282924068) (lf 14564368537) (lf 14564368537)) (lf 16712114361)) (node (node (lf 127005875298439) (lf 113262583201856) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 7674611221371986198536) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 855781797546934322) (lf 7852564549) (lf 7852564549)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 136353267253326) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035941177416278150) (lf 7674692286165279014920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577798375) (lf 1071961176730878014) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 8265069198701746569292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 8560117989505461846028) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507057873069)) (node (node (lf 46730922074117) (lf 8265096191712208519192) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279136281) (lf 1004417077119418404) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762089264516544363790356) (lf 8707800029585975410702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 1220749) (lf 113260972589096) (lf 1220749) (lf 1220749)) (node (lf 35738356244511) (lf 1098994321514725456) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 7674692302657953431590) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532))) (node (node (node (lf 9463472261) (lf 3178809) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 9297996782744185028662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 8781695088973470040072) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 8707709977384637136946) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5167489029) (lf 3178869) (lf 5167489029) (lf 5167489029)) (node (lf 131954281685164) (lf 138555109113976) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092566125297862) (lf 8781695091172493295628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007368015970476)) (node (node (lf 10268893331) (lf 109961766567966) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780456) (lf 1044951123436044330) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 103367511432038938879508502) (lf 8707800032884510294036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641205973)) (node (node (lf 105014032031887) (lf 7600959372857044434988) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356260921) (lf 8781280757807751200776) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 1062946280492073002) (lf 1843297) (lf 1843297)) (lf 16712081601))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 128655344099466) (lf 8855355991966666555450) (lf 128655344099466) (lf 128655344099466)) (node (lf 1663051) (lf 7674584201973245181964) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 7674728343549600366652) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 950350790235832332) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 7674593210272011567118) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946257)) (node (node (lf 10330573028832560971784) (lf 8855355976573503766558) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 130856850423918) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 1062946280089419812) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 95119098552453) (lf 138550679928886) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953526449) (lf 7010501413119470108680) (lf 12953526449) (lf 12953526449)) (node (lf 1925351) (lf 9002893906963499352106) (lf 1925351) (lf 1925351)) (lf 3293443))) (node (node (node (lf 40134926082057) (lf 3490127) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 8707628891700623392780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8707800059272789360708) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080049508360) (lf 109961363914776) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135802505322675) (lf 950360685974847502) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579145) (lf 1062946278613024782) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856721)) (node (node (lf 2080595987) (lf 105564391079976) (lf 2080595987) (lf 2080595987)) (node (lf 68723839311917) (lf 1062965523153518652) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711885001) (lf 8781587017975575740452) (lf 16711885001) (lf 16711885001)) (lf 16711884985)) (node (node (lf 1035927981128999046) (lf 138551351017536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377247941) (lf 828759097586679816) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 882806693846089784) (lf 16443580645) (lf 16443580645)) (lf 3522833)))) (node (node (node (node (lf 80273610948740) (lf 3162407) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 136353669906516) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 7231979435594699227144) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 1071964475265761348) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 4228210703) (lf 8855446073854818779212) (lf 4228210703) (lf 4228210703)) (node (lf 1695823) (lf 8707709956493916209164) (lf 1695823) (lf 1695823)) (lf 132507057823949)) (node (node (lf 10268876947) (lf 8855446045267516456984) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 950367284655325222) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704738771093) (lf 8781713106670514438158) (lf 134704738771093) (lf 134704738771093)) (lf 68727329415253)) (node (node (lf 103364428988556) (lf 136350717116456) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228341815) (lf 1071986467847127148) (lf 4228341815) (lf 4228341815)) (node (lf 1126021966727823514) (lf 9002893904764476096550) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 16980549869))) (node (node (node (lf 10000375941) (lf 3178813) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 113261912113206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 792711609138135052) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 7674692312553558081592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472331) (lf 3309941) (lf 13758472331) (lf 13758472331)) (node (lf 1378164162030911539) (lf 950352988990685192) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 8781650092016033906830) (lf 6125057700878335901710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211023)) (node (node (lf 10671546515) (lf 123155906297886) (lf 10671546515) (lf 10671546515)) (node (lf 1116998273120665752) (lf 116010423550002) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2023641) (lf 7674593222366639472676) (lf 2023641) (lf 2023641)) (lf 1135043461982863572)) (node (node (lf 1843359) (lf 112161729380396) (lf 1843359) (lf 1843359)) (node (lf 175926223011896) (lf 792711608869699592) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 8560090984400371990570) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 138555109933248))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 123157785346106) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 6789149493632830849036) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 8707800054874742849596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124955783) (lf 7600770210677578252312) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855638) (lf 950357387305697292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223437) (lf 792727002435371022) (lf 6510223437) (lf 6510223437)) (lf 1657386792662171728)) (node (node (lf 10268893321) (lf 9298086841542593069086) (lf 10268893321) (lf 10268893321)) (node (lf 138001528610987) (lf 1062965522482430002) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 7231970443788607258660) (lf 8120967257) (lf 8120967257)) (lf 13872496543862660726840)) (node (node (lf 1026915284316102788) (lf 112162668904506) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 46734412161093) (lf 792724803009429512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 9002947950159027896362) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390243469) (lf 8265060189303468556360) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 846773496364630028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 9003074071839315427408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1071972719321268238) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229322191048) (lf 8560117990604973473806) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507057660081)) (node (node (lf 1269907) (lf 131952670539816) (lf 1269907) (lf 1269907)) (node (lf 1423205656265465900) (lf 950373883335802942) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 761931) (lf 792727004045983782) (lf 761931) (lf 761931)) (lf 8389615675)) (node (node (lf 22542605918217) (lf 131954818023496) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649892996) (lf 936845488643768328) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676933) (lf 1071957878195994680) (lf 15906676933) (lf 15906676933)) (lf 3277077))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 116561923440716) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736546106405347334) (lf 8781451894593591590920) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9003074085041038983332) (lf 1044938479454978108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 756688309476966532) (lf 3490145) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915460010125) (lf 8855365006862502707272) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1062946278478807052) (lf 112713566560397) (lf 112713566560397)) (lf 62129722466349)) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1062965520469164052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 7674701296663068655630) (lf 696403) (lf 696403)) (lf 8892402629997261095088)) (node (node (lf 12550660251) (lf 7822320299542938452008) (lf 12550660251) (lf 12550660251)) (node (lf 12953559213) (lf 1044951125180874820) (lf 12953559213) (lf 12953559213)) (node (lf 1007643) (lf 936845490657034278) (lf 1007643) (lf 1007643)) (lf 16846250171))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 136355548954736) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527523827993837576) (lf 9002866866674037407752) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 1062977067220303976) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 7449403407) (lf 136353267253326) (lf 7449403407) (lf 7449403407)) (node (lf 131405666967755) (lf 8781505939988143390732) (lf 131405666967755) (lf 131405666967755)) (lf 139104127590605)) (node (node (lf 14295408773) (lf 7600815249972386922526) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719529) (lf 950357389318963242) (lf 106115288719529) (lf 106115288719529)) (node (lf 9002984002601856041108) (lf 846773496901500948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936101522781798484)) (node (node (lf 10551960982613777367054) (lf 116559775957036) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911309471) (lf 792710509358055432) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 9003074048749571244070) (lf 8389369933) (lf 8389369933)) (lf 16980582641))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431499) (lf 7379562422871689527354) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 8707502790911056789516) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 8560226100085774745656) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 133602945163411) (lf 950367282642059272) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465229) (lf 8560027918612425900046) (lf 5436465229) (lf 5436465229)) (lf 131957436268774)) (node (node (lf 6715326495144419672198) (lf 100066161770526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550600218) (lf 116012436815952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 8707628904894762926116) (lf 1827015) (lf 1827015)) (lf 8121147447)) (node (node (lf 123158188507288) (lf 105565330604086) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575601) (lf 8559928836122088685576) (lf 12953575601) (lf 12953575601)) (node (lf 876647) (lf 8560136020396645777450) (lf 876647) (lf 876647)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 9150485886046581620800) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576194228362) (lf 8781397853597086302220) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7315742763) (lf 8781713131959281877052) (lf 7315742763) (lf 7315742763))) (node (node (lf 113260302033030) (lf 7822176175558769311768) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015777091751) (lf 1044951121422778380) (lf 105015777091751) (lf 105015777091751)) (node (lf 7584096337) (lf 8781415869095107444750) (lf 7584096337) (lf 7584096337)) (lf 132507192107185)) (node (node (lf 14563877013) (lf 9298239963929923944478) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 1062965522885083192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 7674701308757696561188) (lf 15101272277) (lf 15101272277)) (lf 16712130745)) (node (node (lf 100616656707719) (lf 1523770) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565911115702276) (lf 792727002032717832) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852630117) (lf 9003083058147849257002) (lf 7852630117) (lf 7852630117)) (lf 3244301)))) (node (node (node (node (lf 1161938600137375748) (lf 3490079) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318121824421) (lf 138552156323916) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 8781478916191355863048) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 936853187909517374) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812294652502150) (lf 3309923) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707655931444491223180) (lf 8855446071655795523656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7674647252368028483596) (lf 130306155323533) (lf 130306155323533)) (lf 110016824868412175078228012)) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 950362886474530852) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 9002866869972572291086) (lf 1744981) (lf 1744981)) (lf 16846332147)) (node (node (lf 1269901) (lf 9150503887250951602216) (lf 1269901) (lf 1269901)) (node (lf 1564735) (lf 1062963868517163088) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 6936777503711955402790) (lf 1826971) (lf 1826971)) (lf 68727329366077))) (node (node (node (lf 2483200005) (lf 3277107) (lf 2483200005) (lf 2483200005)) (node (lf 128105521225897) (lf 2031736) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147973) (lf 8707800026287440527368) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 1099008063262589036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 105564995944616) (lf 136353669906516) (lf 105564995944616) (lf 105564995944616)) (node (lf 113813078204559) (lf 8707800028486463782924) (lf 113813078204559) (lf 113813078204559)) (lf 9298240007368016167116)) (node (node (lf 3691192343) (lf 100066161770526) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 950367284923760682) (lf 136901614297241) (lf 136901614297241)) (node (lf 974919) (lf 7231970434992514236436) (lf 974919) (lf 974919)) (lf 139104664576213)) (node (node (lf 10671546511) (lf 1409068) (lf 10671546511) (lf 10671546511)) (node (lf 105565935583390) (lf 7674476113383164837896) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843423) (lf 882802295396925482) (lf 1843423) (lf 1843423)) (lf 16980517057))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 128655344107691) (lf 7527172404258653405242) (lf 128655344107691) (lf 128655344107691)) (node (lf 8560262138234951729288) (lf 792723703766220812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 9003074058645175894072) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 122891) (lf 3219847) (lf 122891) (lf 122891)) (node (lf 133053122240658) (lf 1062965519663857672) (lf 133053122240658) (lf 133053122240658)) (node (lf 62128917192783) (lf 6789149494732342476814) (lf 62128917192783) (lf 62128917192783)) (lf 131407344877774)) (node (node (lf 10330573011789929414664) (lf 8265042151815214858270) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648939) (lf 129756533489772) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 882802294994272292) (lf 1630359) (lf 1630359)) (lf 16577880247)) (node (node (lf 10773348923201055662084) (lf 116560447045686) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559217) (lf 792723703497785352) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 8707718980185845383210) (lf 1892581) (lf 1892581)) (lf 3252619))) (node (node (node (lf 2751668233) (lf 3359055) (lf 2751668233) (lf 2751668233)) (node (lf 103915728511147) (lf 116561118134336) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 7010528436916257636364) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8707800055974254477374) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435940873) (lf 100065759117336) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 950352989393338382) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573321) (lf 882802293517877262) (lf 123709085573321) (lf 123709085573321)) (lf 16175194289)) (node (node (lf 14564139161) (lf 6862963506918730334248) (lf 14564139161) (lf 14564139161)) (node (lf 35738222026797) (lf 950373883201585212) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 7674728330355460833316) (lf 15101272265) (lf 15101272265)) (lf 136905641238713)) (node (node (lf 100066833784966) (lf 116561118134336) (lf 100066833784966) (lf 100066833784966)) (node (lf 125908377215173) (lf 8560054936911655288840) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1062947380406353970) (lf 7852564517) (lf 7852564517)) (lf 3408145)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 101716705222823) (lf 138552290541646) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 8560136001704948105224) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 936856486444400708) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3260777) (lf 2885787659) (lf 2885787659)) (node (lf 4228210727) (lf 8855365009061525962828) (lf 4228210727) (lf 4228210727)) (node (lf 1062963875027697804) (lf 7010609501709550452748) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 139104127639757)) (node (node (lf 1243006692703223812) (lf 9150539907251877609496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953443865) (lf 1062965521542905892) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 8781587005880947834894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 1548437) (lf 8265096200508301541416) (lf 1548437) (lf 1548437)) (node (lf 4362592311) (lf 1062977069569114216) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 8707709970787567370278) (lf 2056395) (lf 2056395)) (lf 16980599029))) (node (node (node (lf 10000343173) (lf 3211577) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119311039013061) (lf 8781713103371979554824) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820840) (lf 7674701316454277955634) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5167751181) (lf 3195253) (lf 5167751181) (lf 5167751181)) (node (lf 131954281685160) (lf 950336496316022792) (lf 131954281685160) (lf 131954281685160)) (node (lf 8191291231262545068174) (lf 8781713105571002810380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298226494919463764140)) (node (node (lf 10671562903) (lf 112160789856286) (lf 10671562903) (lf 10671562903)) (node (lf 1116998273120780440) (lf 1062965521945559082) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777875) (lf 8781587009179482718228) (lf 1777875) (lf 1777875)) (lf 139104664461525)) (node (node (lf 8191210140077751713934) (lf 7822320301741961707564) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 6051171642093026263048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1071953479746830378) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16175079617))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 9298077849736501100602) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 8560027917512914272268) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 8560172059089269456956) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 647183) (lf 6198817661073102192664) (lf 647183) (lf 647183)) (node (lf 34638441930803) (lf 950352989259120652) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843418185) (lf 8560036925811680657422) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913489)) (node (node (lf 10268893333) (lf 9298077834343338311710) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 134154580000884) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 1071953479344177188) (lf 6510288981) (lf 6510288981)) (lf 66528306077753)) (node (node (lf 125905692598437) (lf 1490998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581241) (lf 7674584199774221926408) (lf 1581241) (lf 1581241)) (node (lf 1990887) (lf 8560226092389193351210) (lf 1990887) (lf 1990887)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739125925) (lf 138551351017536) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 8781415867995595816972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 8781587035567761784900) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950201356) (lf 112160387203096) (lf 149538950201356) (lf 149538950201356)) (node (lf 100617327796375) (lf 1004403881503293454) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353741) (lf 1071953477867782158) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856689)) (node (node (lf 2080595979) (lf 109962437656616) (lf 2080595979) (lf 2080595979)) (node (lf 1423172670715281452) (lf 1062972120223285308) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564270233) (lf 9002947946860493013028) (lf 14564270233) (lf 14564270233)) (lf 9187586568371679461560)) (node (node (lf 126456052375686) (lf 1572928) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111747289221) (lf 846773496096194568) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 936849889374634040) (lf 15638241477) (lf 15638241477)) (lf 3178773)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 7674701293364533772296) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1098986073030033476) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 7449600043) (lf 9150539936938691559502) (lf 7449600043) (lf 7449600043)) (node (lf 61028331806735) (lf 8781496932788888633356) (lf 61028331806735) (lf 61028331806735)) (lf 132507057823917)) (node (node (lf 14295408787) (lf 136349643374616) (lf 14295408787) (lf 14295408787)) (node (lf 11511056563710617518104) (lf 1062965521677123622) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 134704470204565) (lf 6936714443421567451156) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867093)) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 1099008065611399276) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 8560226090190170095654) (lf 6510321749) (lf 6510321749)) (lf 16980549821))) (node (node (node (lf 11074117765) (lf 3244349) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 6936615359831718608908) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404841) (lf 8707709980683172020280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (node (lf 1378164161762451474) (lf 116010289004552) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1712209) (lf 792723703900438542) (lf 1712209) (lf 1712209)) (lf 7449927759)) (node (node (lf 12282159251) (lf 136350046027806) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 116010826203192) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 792727003911766052) (lf 1777815) (lf 1777815)) (lf 1117027414004498644)) (node (node (lf 12953313433) (lf 8265069181109560524844) (lf 12953313433) (lf 12953313433)) (node (lf 106115691421873) (lf 6789041405042750504968) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 6936804527508742930474) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 138554573062336))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 9298276008120105762874) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980235) (lf 6936723446222775697420) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 8781587031169715273788) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 86871016292486) (lf 7822131139562495524888) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091763) (lf 950360685840629772) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583965261) (lf 6936741461720796839950) (lf 7583965261) (lf 7583965261)) (lf 1657386792662138960)) (node (node (lf 12416393367) (lf 113260301500446) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 1098994319501459506) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 7674692301558441803812) (lf 6510288921) (lf 6510288921)) (lf 13872496542763149099064)) (node (node (lf 125355601207428) (lf 113262180548666) (lf 125355601207428) (lf 125355601207428)) (node (lf 46734143692805) (lf 6936723444023752441864) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 8707908131370195288106) (lf 7315726437) (lf 7315726437)) (lf 3178761))) (node (node (node (lf 92919001325701) (lf 3375457) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 8855355999663247949896) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 855780695619387404) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 9003083094431732973676) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 950352989795991572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080978823360118984) (lf 8781478919489890746382) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16175145169)) (node (node (lf 1269899) (lf 136350717116456) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 1004417078864248894) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 6936741474914936373286) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 57727112241189) (lf 136352864600136) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276696404100) (lf 1044931879700856840) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676901) (lf 1098979475960266808) (lf 15906676901) (lf 15906676901)) (lf 3293461))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 123158993305676) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893181639) (lf 6936804508817045258248) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 1062952877964492860) (lf 1892455) (lf 1892455))) (node (node (lf 900803497552822404) (lf 3514795) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 9150512912042392404040) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1071953477733564428) (lf 130305886871693) (lf 130305886871693)) (lf 68726792233005)) (node (node (lf 10403111059) (lf 7379562404179991855128) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 950352990869733412) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 8560145012202737745934) (lf 1745107) (lf 1745107)) (lf 1990771)) (node (node (lf 12550627475) (lf 109962437656616) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 1062965523690389572) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 1044931881714122790) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1135045111048913082))) (node (node (node (lf 1409392645) (lf 3326251) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 138554572243056) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 7674728314962298044424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 1071984266475061352) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766697) (lf 138552290541646) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300559) (lf 9002866868873060663308) (lf 114912858300559) (lf 114912858300559)) (lf 139104127590573)) (node (node (lf 954846693886673028) (lf 7084324430306089467934) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184567) (lf 950360687853895722) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098995421161226388) (lf 936845489449074708) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13724936103172250566740)) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 6789032397843495747592) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 828759099868381226) (lf 794719) (lf 794719)) (lf 16980582625))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 7527136375461634375738) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 8781289767206029213708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 8707800052675719594040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891447050372) (lf 3473785) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213598867) (lf 950373879711924232) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412361) (lf 8707601871202370748430) (lf 53331750412361) (lf 53331750412361)) (lf 1080995317913796814)) (node (node (lf 1253401) (lf 7084387480700872769566) (lf 1253401) (lf 1253401)) (node (lf 105016045559987) (lf 122609506582608) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023647) (lf 828759099465728036) (lf 2023647) (lf 2023647)) (lf 16712130803)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 8707502788712033533960) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 8707709972986590625834) (lf 942183) (lf 942183)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 109964048269376) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9002758782482003574796) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 7674728344649111994430) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 8855211858086892765208) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 1062965519932293132) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858317001) (lf 828759097989333006) (lf 114912858317001) (lf 114912858317001)) (lf 16175194345)) (node (node (lf 101715094446217) (lf 136350046027806) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 950363987596787772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 8560145024297365651492) (lf 14564368585) (lf 14564368585)) (lf 16712114409)) (node (node (lf 127005875314855) (lf 109964048269376) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 6936741458422261956616) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 828760199782662194) (lf 7315693637) (lf 7315693637)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 1671244) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 7010609499510527197192) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 1044939578966605886) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812294652502148) (lf 3342691) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709976289488486540) (lf 9150593976835685220424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 6936804511016068513804) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091627)) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 1004407181514620964) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 7674728318260832927758) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515)) (node (node (lf 10403094669) (lf 8265069178910537269288) (lf 10403094669) (lf 10403094669)) (node (lf 35738356244535) (lf 1062965524495695952) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 6936804525309719674918) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548))) (node (node (node (lf 4630683653) (lf 3326259) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 2064508) (lf 128104984289417) (lf 128104984289417)) (node (lf 110514274869385) (lf 8781587002582412951560) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 7674674294856513683506) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167489035) (lf 3506545) (lf 5167489035) (lf 5167489035)) (node (lf 1080969475564863656) (lf 136354475212896) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405532717199) (lf 8781587004781436207116) (lf 131405532717199) (lf 131405532717199)) (lf 9298240007368016167084)) (node (node (lf 2080563207) (lf 102265185058846) (lf 2080563207) (lf 2080563207)) (node (lf 136901614182553) (lf 950373881993625642) (lf 136901614182553) (lf 136901614182553)) (node (lf 581655) (lf 8707709960891962720276) (lf 581655) (lf 581655)) (lf 139104933028069)) (node (node (lf 12819095703) (lf 7084387488397454164012) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550622) (lf 8559919828922833928200) (lf 105565935550622) (lf 105565935550622)) (node (lf 1827023) (lf 936845490925469738) (lf 1827023) (lf 1827023)) (lf 16980385985))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 128654404575370) (lf 9298059835337991585850) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560262142083443769480) (lf 6936714439023520940044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 7674701321951836094524) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2080497671) (lf 3391869) (lf 2080497671) (lf 2080497671)) (node (lf 133053390676114) (lf 1071972718918615048) (lf 133053390676114) (lf 133053390676114)) (node (lf 6510223439) (lf 6936723447322287325198) (lf 6510223439) (lf 6510223439)) (lf 1974385)) (node (node (lf 10330573028832560988180) (lf 9298059819944828796958) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001394393267) (lf 129757338796140) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023575) (lf 936845490522816548) (lf 2023575) (lf 2023575)) (lf 16577781943)) (node (node (lf 1315106069458231300) (lf 123157516910646) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1581245) (lf 6789140484234552836104) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 7674728333653995716650) (lf 1925349) (lf 1925349)) (lf 3260675))) (node (node (node (lf 4899151881) (lf 3440975) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292621) (lf 123158187999296) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 7674611223571009454092) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8781587032269226901566) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435924489) (lf 102264782405656) (lf 5435924489) (lf 5435924489)) (node (lf 105015642841255) (lf 116010289053710) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595529) (lf 936845489046421518) (lf 132505178595529) (lf 132505178595529)) (lf 132507191877809)) (node (node (lf 7969822186296669536392) (lf 94569274638376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 68723839311931) (lf 1004417078730031164) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711950553) (lf 8560226089090658467876) (lf 16711950553) (lf 16711950553)) (lf 16712016089)) (node (node (lf 126456052383911) (lf 123158187999296) (lf 126456052383911) (lf 126456052383911)) (node (lf 117111478853765) (lf 8781415865796572561416) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 846777896827060280) (lf 6778560549) (lf 6778560549)) (lf 3440913)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1687630) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 8707709954294892953608) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1044942877501489220) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 2886000655) (lf 9150539935839179931724) (lf 2886000655) (lf 2886000655)) (node (lf 1062962225558880396) (lf 7674692288364302270476) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104127639725)) (node (node (lf 1243039678052057092) (lf 9298113859841822457880) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 950352991003951142) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771141) (lf 8707908115977032499214) (lf 134704738771141) (lf 134704738771141)) (lf 9224480056519836713138)) (node (node (lf 1548429) (lf 9150539916047970631720) (lf 1548429) (lf 1548429)) (node (lf 35738356211743) (lf 1062977070374420584) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 7674701309857208188966) (lf 1663131) (lf 1663131)) (lf 16980599021))) (node (node (node (lf 11074084997) (lf 3277113) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 9298059833138968330294) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 6124958620587021942796) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 8707800049377184710706) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797121270128132100) (lf 3228021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1080969475564863656) (lf 1004379691844468744) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125297806) (lf 9003083041655174840332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298240007367613317292)) (node (node (lf 10268893319) (lf 113260301500446) (lf 10268893319) (lf 10268893319)) (node (lf 1116994424628641944) (lf 1071972721200316458) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1827033) (lf 792724804888477732) (lf 1827033) (lf 1827033)) (lf 9298276040563618513108)) (node (node (lf 1302681) (lf 8265042159511796252716) (lf 1302681) (lf 1302681)) (node (lf 175926223028284) (lf 6124958618387998687240) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1098975077511102506) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 138555110064352))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 9298113878533520130106) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181279307) (lf 8707601870102859120652) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063144) (lf 8707746011679214305340) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301854223) (lf 86871619387416) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 116010289037324) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 8707610878401625505806) (lf 5436448841) (lf 5436448841)) (lf 62129722695761)) (node (node (lf 84122774184073) (lf 7822347315643144585246) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001528610995) (lf 950362887414054962) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 1098975077108449316) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 94569275629700) (lf 105565599039546) (lf 94569275629700) (lf 94569275629700)) (node (lf 1581233) (lf 8560027915313891016712) (lf 1581233) (lf 1581233)) (node (lf 1990891) (lf 8707800044979138199594) (lf 1990891) (lf 1990891)) (lf 3326211))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 7600977402648716738632) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 9002776796880513089548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 9003083072441500418116) (lf 16846250155) (lf 16846250155))) (node (node (lf 149538950201352) (lf 113259898847256) (lf 149538950201352) (lf 149538950201352)) (node (lf 135801968418983) (lf 1044951121556996110) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353737) (lf 7674647253467540111374) (lf 132506252353737) (lf 132506252353737)) (lf 16175177937)) (node (node (lf 3959676955) (lf 112161460944936) (lf 3959676955) (lf 3959676955)) (node (lf 11658900736126696767532) (lf 1071972722408276028) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16711884953) (lf 8707908128071660404772) (lf 16711884953) (lf 16711884953)) (lf 2056315)) (node (node (lf 1384489) (lf 112163608428616) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 855780695350951944) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241445) (lf 1044936280431722552) (lf 15638241445) (lf 15638241445)) (lf 3195157)))) (node (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 1736788) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874249) (lf 8560145008904202862600) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1044949474571255888) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 7449436175) (lf 116562057658446) (lf 7449436175) (lf 7449436175)) (node (lf 100948774286038799349235726) (lf 7674701295563557027852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091597)) (node (node (lf 10268876933) (lf 138548666662936) (lf 10268876933) (lf 10268876933)) (node (lf 11511308769138242404392) (lf 1098994318696153126) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098997070630109380) (lf 6936723450620822208532) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 68727329300565)) (node (node (lf 10551960965571011592206) (lf 102266124582956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341791) (lf 6051162634893771505672) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 8707908129171172032550) (lf 6510321741) (lf 6510321741)) (lf 16980484285))) (node (node (node (lf 13221601413) (lf 3277117) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 7010402336126691033100) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 8781496956978144444472) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 1378164162030886930) (lf 122607358771208) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 44535523156041) (lf 6936714440123032567822) (lf 44535523156041) (lf 44535523156041)) (lf 132507192090831)) (node (node (lf 10671546503) (lf 138549069316126) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 116011094638652) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 6936741473815424745508) (lf 1728711) (lf 1728711)) (lf 1135041812513980628)) (node (node (lf 1581209) (lf 113261241024556) (lf 1581209) (lf 1581209)) (node (lf 12953575613) (lf 6936615357632695353352) (lf 12953575613) (lf 12953575613)) (node (lf 1843417) (lf 7674674290458467172394) (lf 1843417) (lf 1843417)) (lf 136355549806784))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 136351925076026) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772278987) (lf 7010510422517748121612) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052578913616040) (lf 9002947960054632546364) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927828394254614662) (lf 9297870665461944008728) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957927) (lf 950362884863918092) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192777) (lf 7674611224670521081870) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792527921232)) (node (node (lf 101715094462601) (lf 116558836432926) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 950362887816708152) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 8560136017098110894116) (lf 8120901705) (lf 8120901705)) (lf 16712130805)) (node (node (lf 125355869642884) (lf 116560715481146) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734412128261) (lf 7010510420318724866056) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 8781695107665167712298) (lf 7852597349) (lf 7852597349)) (lf 3211529))) (node (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 9150503904843137646664) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 882802293383659532) (lf 130306155323595) (lf 130306155323595)) (lf 68726792478765)) (node (node (lf 3422773267) (lf 138548666662936) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 116010289102868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898670284) (lf 7674692289463813898254) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175145137)) (node (node (lf 1532059) (lf 138549740404776) (lf 1532059) (lf 1532059)) (node (lf 12685107373) (lf 1062965523287736382) (lf 12685107373) (lf 12685107373)) (node (lf 761883) (lf 7674611237864660615206) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964839556) (lf 1062946278210371592) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 855787295105073212) (lf 16443547845) (lf 16443547845)) (lf 3408153))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 131955086458956) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 7674674271766769500168) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 1071960077219250236) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812293645844612) (lf 3539297) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 6936768500368374268044) (lf 113263120072776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1098975075497836556) (lf 130306155323589) (lf 130306155323589)) (lf 110016824881924623630630956)) (node (node (lf 12013723795) (lf 7600923333064909127704) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 116010289233956) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 8707718964792682594318) (lf 1990867) (lf 1990867)) (lf 7852679219)) (node (node (lf 12550627467) (lf 8265060171711282511912) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 1098994320709419076) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 1062946280223637542) (lf 1827019) (lf 1827019)) (lf 2072701))) (node (node (node (lf 2483134469) (lf 3162419) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1966192) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 8781532959386884407304) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227497) (lf 1099005864239333480) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833321) (lf 9150593983432754987092) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858267791) (lf 7674728317161321299980) (lf 114912858267791) (lf 114912858267791)) (lf 130307497500845)) (node (node (lf 1237015) (lf 9150359766565317345310) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 950362886877184042) (lf 101717107875993) (lf 101717107875993)) (node (lf 729159) (lf 1062946279015677972) (lf 729159) (lf 729159)) (lf 139104933028083)) (node (node (lf 10671579279) (lf 136350985551916) (lf 10671579279) (lf 10671579279)) (node (lf 105565935583414) (lf 6936606350433440595976) (lf 105565935583414) (lf 105565935583414)) (node (lf 778319) (lf 846773498377895978) (lf 778319) (lf 778319)) (lf 16980582593))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 129204227498123) (lf 7822284280641524072506) (lf 129204227498123) (lf 129204227498123)) (node (lf 7969930299079227113608) (lf 792714907673067532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 8781587028970692018232) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 102266796662930) (lf 1004417075240370184) (lf 102266796662930) (lf 102266796662930)) (node (lf 62127843434569) (lf 8781388847497343172622) (lf 62127843434569) (lf 62127843434569)) (lf 131957436268750)) (node (node (lf 31337759285257) (lf 102265185058846) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559979) (lf 127557510234216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826967) (lf 846773497975242788) (lf 1826967) (lf 1826967)) (lf 16712130791)) (node (node (lf 1315075283132653572) (lf 112162400469046) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 106115557171377) (lf 8781289765007005958152) (lf 106115557171377) (lf 106115557171377)) (node (lf 942187) (lf 8781496949281563050026) (lf 942187) (lf 942187)) (lf 3219847))) (node (node (node (lf 1677795335) (lf 3391821) (lf 1677795335) (lf 1677795335)) (node (lf 59927477723149) (lf 7822347334334842257472) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710789) (lf 792727002301153292) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 8560172060188781084734) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 9150359763266782461976) (lf 1006739465) (lf 1006739465)) (node (lf 135802505339063) (lf 1071972719187050508) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085573325) (lf 846773496498847758) (lf 123709085573325) (lf 123709085573325)) (lf 132507192074417)) (node (node (lf 12416393353) (lf 138549069316126) (lf 12416393353) (lf 12416393353)) (node (lf 9224218816401005428890) (lf 1004407183125233724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885013) (lf 8707718976887310499876) (lf 16711885013) (lf 16711885013)) (lf 16712114393)) (node (node (lf 127004935774343) (lf 112163071557696) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840344261) (lf 7231889363602151653384) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 846774598292176946) (lf 7315693605) (lf 7315693605)) (lf 3326221)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 116562057658446) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 7231970428395444469768) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1062953977476120638) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 136352864600136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 7674674273965792755724) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507057873101)) (node (node (lf 46730922074131) (lf 8855355973274968883224) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136297) (lf 950373881590972452) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 8560226076996030562318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846348531)) (node (node (lf 12684845197) (lf 8855364989270316662824) (lf 12684845197) (lf 12684845197)) (node (lf 4362592315) (lf 1062963868517261392) (lf 4362592315) (lf 4362592315)) (node (lf 2056403) (lf 7674674288259443916838) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 7084387493895012302902) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 9002947931467330224136) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7674692309255023198258) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3020005381) (lf 3539313) (lf 3020005381) (lf 3020005381)) (node (lf 131953275011240) (lf 136355548954736) (lf 131953275011240) (lf 131953275011240)) (node (lf 131405532684431) (lf 8707908114877520871436) (lf 131405532684431) (lf 131405532684431)) (lf 8855504637150434525356)) (node (node (lf 3691241495) (lf 105563719991326) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495894168) (lf 1004417077522071594) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 8781496937186935144468) (lf 974871) (lf 974871)) (lf 139104933028053)) (node (node (lf 12819095695) (lf 7527172396562072010796) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 8707493781512778776584) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1044931881982558250) (lf 1826975) (lf 1826975)) (lf 16712081633))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 1053944578930204810) (lf 7600977394952135344186) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443753096) (lf 7010501415318493364236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 8707718990081450033212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 253967) (lf 3416479) (lf 253967) (lf 253967)) (node (lf 1089973376620322962) (lf 1098994316682887176) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7583965263) (lf 7010510423617259749390) (lf 7583965263) (lf 7583965263)) (lf 62129856946281)) (node (node (lf 10330573028832560988168) (lf 7822338308443889827870) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399583387) (lf 130856045117550) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 1044931881579905060) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1117028513516142774)) (node (node (lf 1315106069726666756) (lf 136351656640566) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953526449) (lf 6936714436824497684488) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 8560172049193664806954) (lf 1990885) (lf 1990885)) (lf 3285391))) (node (node (node (lf 4899282953) (lf 3457359) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577771) (lf 131954281152576) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 8560054939110678544396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 8560226106682844512324) (lf 16846282987) (lf 16846282987))) (node (node (lf 149534520999944) (lf 105563317338136) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015642841239) (lf 122607358820366) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 1044931880103510030) (lf 123709085556937) (lf 123709085556937)) (lf 16175177961)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1044951124644003900) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272217) (lf 8707800041680603316260) (lf 15101272217) (lf 15101272217)) (lf 16712016057)) (node (node (lf 126455112851590) (lf 136352327729216) (lf 126455112851590) (lf 126455112851590)) (node (lf 125907571875973) (lf 9002776794681489833992) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 855785096081817656) (lf 15906709733) (lf 15906709733)) (lf 3457297)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 8781496930589865377800) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1062957276011003972) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 7449436199) (lf 116561923440716) (lf 7449436199) (lf 7449436199)) (node (lf 1062963875027648652) (lf 8560136003903971360780) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 130307900154029)) (node (node (lf 1243039678253408260) (lf 116558433779736) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023577) (lf 950362886608748582) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311307415701) (lf 8781695092272004923406) (lf 119311307415701) (lf 119311307415701)) (lf 2007157)) (node (node (lf 12684796045) (lf 131952670539816) (lf 12684796045) (lf 12684796045)) (node (lf 4362592287) (lf 1099005866588143720) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 7674728331454972461094) (lf 2056347) (lf 2056347)) (lf 139105067180221))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 9298077847537477845046) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455598217) (lf 6272532573176966791180) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 7231970454783723536440) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11610988683) (lf 3277173) (lf 11610988683) (lf 11610988683)) (node (lf 1378133375436873746) (lf 950349690455752712) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8781650092566125265038) (lf 8781316789903305113614) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1957999)) (node (node (lf 12282175639) (lf 116558836432926) (lf 12282175639) (lf 12282175639)) (node (lf 9150449853405433495704) (lf 1098994318964588586) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1777863) (lf 6936723459416915230756) (lf 1777863) (lf 1777863)) (lf 1135043461982863588)) (node (node (lf 1581215) (lf 7822338316140471222316) (lf 1581215) (lf 1581215)) (node (lf 175926223028280) (lf 6272532570977943535624) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 7674647268860702900266) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 138555110064320))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 792724803277864972) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 8560226102284798001212) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955787) (lf 7379409281792660979736) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930791) (lf 122607358803980) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 8781397854696597929998) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992464)) (node (node (lf 101715094462613) (lf 9150512888952648220702) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 950367285460631602) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 9002839860469435924516) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 125355869667493) (lf 109963645616186) (lf 125355869667493) (lf 125355869667493)) (node (lf 1613893) (lf 6272640657369000624136) (lf 1613893) (lf 1613893)) (node (lf 133056612319460) (lf 8781587021274110623786) (lf 133056612319460) (lf 133056612319460)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3359067) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 7822338331533634011208) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 828759097855115276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 8781695128555888640080) (lf 15772246187) (lf 15772246187))) (node (node (lf 149538950184968) (lf 116558433779736) (lf 149538950184968) (lf 149538950184968)) (node (lf 105015642742935) (lf 1062965520066510862) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609906966728) (lf 7674674275065304383502) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175177905)) (node (node (lf 1302683) (lf 123156577386536) (lf 1302683) (lf 1302683)) (node (lf 1423205656064114732) (lf 1098994320172548156) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9150593986187708924056) (lf 8781713118765142343716) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8389615723)) (node (node (lf 31338833174565) (lf 113263120072776) (lf 31338833174565) (lf 31338833174565)) (node (lf 954875284611965060) (lf 882802293115224072) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443613413) (lf 1062950678941237304) (lf 16443613413) (lf 16443613413)) (lf 3227925)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 136354475212896) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 8707718961494147710984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1062963873080770640) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (node (lf 4228177935) (lf 8855446074954330406990) (lf 4228177935) (lf 4228177935)) (node (lf 100949364644900102929465358) (lf 8560145011103226118156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104396091565)) (node (node (lf 14295441557) (lf 92369580261406) (lf 14295441557) (lf 14295441557)) (node (lf 11511308765289750265880) (lf 116010289283114) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 972894631594852500) (lf 792727002838024212) (lf 972894631594852500) (lf 972894631594852500)) (lf 13724936103172250681444)) (node (node (lf 10551960982613777399830) (lf 105564659515436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 6124949611188743929864) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 8781695105466144456742) (lf 8389402717) (lf 8389402717)) (lf 139104664527037))) (node (node (node (lf 11074183301) (lf 3326269) (lf 11074183301) (lf 11074183301)) (node (lf 3959791659) (lf 9298276005921082507318) (lf 3959791659) (lf 3959791659)) (node (lf 119311039013001) (lf 7674485122781442850828) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915945) (lf 9002857885863061717048) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758472325) (lf 3375481) (lf 13758472325) (lf 13758472325)) (node (lf 102816619585683) (lf 950362884595482632) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 7010501416418004992014) (lf 53331750412365) (lf 53331750412365)) (lf 132507192058063)) (node (node (lf 12282224791) (lf 1294366) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 122608164405308) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 7674611236765148987428) (lf 2023635) (lf 2023635)) (lf 1135043461982748884)) (node (node (lf 1843353) (lf 116559775957036) (lf 1843353) (lf 1843353)) (node (lf 106115691389105) (lf 7010402333927667777544) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843409) (lf 7010609518202224869418) (lf 1843409) (lf 1843409)) (lf 1135043461647171776))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 7822320312737077985344) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 7674593209172499939340) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 8707908141265799938108) (lf 1925227) (lf 1925227))) (node (node (lf 113259295359110) (lf 92369177608216) (lf 113259295359110) (lf 113259295359110)) (node (lf 101717107957911) (lf 950367282910494732) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223433) (lf 8560054940210190172174) (lf 6510223433) (lf 6510223433)) (lf 132507192107241)) (node (node (lf 10268876937) (lf 9298167906335885885470) (lf 10268876937) (lf 10268876937)) (node (lf 7010609527555859234970) (lf 950367285863284792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 8707709969688055742500) (lf 5973286937) (lf 5973286937)) (lf 136905775554793)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 7674593206973476683784) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047258181) (lf 8781713122063677227050) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 110512261111941) (lf 3440993) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812916909) (lf 9298077857433082495048) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 936845488912203788) (lf 114912724082829) (lf 114912724082829)) (lf 68727060930637)) (node (node (lf 10134659219) (lf 1245208) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 950362885400789012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670280) (lf 8707709957593427836942) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132506789224625)) (node (node (lf 10671579283) (lf 1376296) (lf 10671579283) (lf 10671579283)) (node (lf 139100906021037) (lf 1062972120357503038) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007691) (lf 828759099599945766) (lf 1007691) (lf 1007691)) (lf 16980598971)) (node (node (lf 57728185999399) (lf 1638472) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 1071953477465128968) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 882808892869345340) (lf 16443547813) (lf 16443547813)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p34365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301c38b88b11802148c16882d718363b9c608865d185208842fa8f0303b2309401d850d1e321bcc1e182ac8cbb00944588c0105a23c1460382d718363b9c608865d0f1630ac3e3c3c3112519760128f05180e1d4c2ee87cb179207fc30587c70c6e104c4598725116e1f3c42b86330e2e2b1475b8f1d184a00b41f185250cba268c3418c2a9e3b010c30083f88cbb1b342fd865d0d5d3ade3e58bc908ca3adc612802d07c53ade0128f05180e0b5c60d87cb158a010c30083fb0a42159c2b186cd07861ef2459c50b0a1a3094447c0430c020fea3e3c0251e0a301c3a985dd0f962f2444887c71166223c39248938dee0ac2291c7cb17920094291888f8a1a223a291cbdf004a148c447cc250feb010c75b45239e3a0884614860b004a3c1460387530bba07d43e58bc9005a148c3668633111e22443e187c710321fd422780070229148e3e58bc9005a0f5c78e82211852182c0128f05180e1d4c2ee81f51e3e20cc41a87c70f9e214c459889307c21c9429186329e3f301c18e83af0561148e0128f05180e1d4c38b87cb158a1e1c78f8c2b0d02269c4d185670a453c7e2fd86ad0cbb199c336865c9e3b00947828c071e0630942f48f1d18521d4c60381ff0c160abc366863311261f3c41a831d075e0aaa3e9c7d30ff53c760128f1b8bea075a78ccbab184a2b14615849708de099c29289b69e2b232440f48b18f962f240128f05180e03ec38382d50576209c3e1885111623c547818c250bd200b4286872107c21d443a9841318521bf432d4f15804a3c1460382d50e0e1f2c5e480fb0576209c3e1888f106207d41108c290bba1d4c305831d0c660ebc36682b08f97009401f87cb18563bd62fd81dc8f971f2c414c19117551f2e33d803f004a3c14055882917d207740ea87cb0b9e17d430085ff0416099c6128497182211bc77a8c2f180e30a43a98a0917be300416a89c71e1b1d24180853b0ee522260f78013049920a612f87cb815619ec01f802503ba1804612846f092e2682012c25304f609dc13c8269185630445d58be90cc6024c7868889184a18040ed81f5041608741108bdf180e30a43058025179220a43e583fb11323c523e5c5db0a16146c617878b0ea61c9445988b50f8e1f2c448889d0c6e1a2c209846507f13c5678a83fc905303e40818c0106820b541208821117a20a415b4f1580323c4e22d84929133005420481250ae61132012cc290bb6198c5d58c1104a6043401288991e26300478a846507f20ff42b2844d08123c5e75681989e2b1c340498663016a1f843e1881f04820cec166810903313c4e617878b17920094049866304a62b14789868b113f02d444f87e590f21f92789c46507f20ff4778c5650a4122660128093068203ec120881f0f861f843f980b5022a119428583fc90ab1f8c45e8854911309e45d5802904f630ac23785e504ee30441348be91e1a024c33182531112076c2e785ff185e1e2c3458899113a1f0c3e5881f10aa09041f1833b068214346008ef31791222613c8bab005209ec615846f04ee09a45f4809304a6082c1108bdf1852182c44487c31de122266158bab0bca024c3318c11103e222414a82410b922f04149833b06821c1460d8c01059a0054788c0171e1f06bc06d4f0d8126198c12980110036010c01f8c251792179423780b50fc21f8c3e187cb103e215412083e306760d042868c01185e3c2e38682cc9e0b08747818c251e0a075c784c03f179200ec5d5801b001e17342ec85fb0bfe30ac617846f0a1a0f8c42a87cb0fc609345f48f078126097c05a4f05843a0752781c0430c020762780c3c105613bfe05082489dfb22f44084efb8bce00ac0e74ef98cee029c1274ef78696304277ac34b1de7040c1664ef18fc202d2777cbc1185a3bb60508eeb8ce60932774c689103e232444c4ee7868a1ad616382c90022173c0ee46b18d62173435a4ee58fd2038e468880481c3038400980e29dc71c3439d4ee182f205f41664edf91f601b44fd4edd97c62fd414d8bfe9db7194c11085ef051d3b660bd8ed7814e166276ac0a30b313b4e0508ed18cda0942767c3b71182230c4234c278bfa0fea32ec65d052e30b420b8c268cbb2fa420b8be68cb719742e5865a9d9b1c041594ecb8b5614142b1854e9d9316ac2738457096510e621c842b0a9d3b1e33986c49d8b0d4416785d504a13b0e33a824c9d8337d436a8df69d7f3ad43604ebd86ce3aee3c187810bad060674b81b303020062227c60b03c11126227853708913ae628d85fd07f93ade30081dc9d5f033c7574eb58ce219bc2cc4eb388ba166433784b89d6315cc0b64eaf81a62362756c17902f60062755c87d10e7233c4394ea9830202a2753c8cf10f93a96229847290e3117c25c47d98fb221c2751c5ad080a115c27284b29d4316ac2758405096d3a7e3bf87a09d3b115c24746c98ce60942363c6c90ba21b1a74dc54f0e9a175a1b0c249049a05f433a86770b310d3e1a780a5049d0d7e1b0859706bd3a6633186869d2f04e40bf81b29d2b1a5435285d69d2702042254e918ac20c443ab4e87872a3a1a747c6d30da2397a746c5a50aa6166c2db4e8b8b3a13642dc4e8991f627bc18489ce9d0f04bc0cf4e858b3a13642394e838b4a138c2ad85ba9d0316742d284d90b67156c2d94099813202742cc4e7f807e077273ec1030595) (ReplayFast.packedGroup 6 0x1f8a412c08f01262fa413789b88fef063c19d8bf9004a2f4c3fb825304fe09bc1408c1106ca2fa45d583bf004e024c79388250482197c3328c2d1f0e30a475c8811117a20ec1bb87870d56172c3614f8797f2228611582b2904b00945e980271042209445e88411022228475c8c2917f208ac60882c505961c347c38c2e9e4f09bc5f482811756024c0128bd3004e094c37986e3185230b475c86651e4e20327cdcf2910193ae60128eb917a53dd62e782ca9ee7073c75bc811117a20ec1bb47f7858a2fe416585cf0baa1bdc35742c5831e00945e98017058a1fdc608834b069e2fa23fbc253004a2f4c12a82631d6d0cd62428598858b00945e98103179200ac0c782c5021203e4008833b17f22b145638f9b18220cd46158f73185e17dc7cf87870efe0ddc41d88bd10221fdc0e781150bda142c7ba4f9f804a2f4c01587370e7a1dac2858c29022a17843fdc7fb039e21e440a4f73804a2f4c01585eb039e204440988bd114620ec3fc811502260dcc285850d1ee605141d78c250cd20ccc19785f907f6175c2b8822b1df7101c2264335820600947cd8c111792063c19d8bd31df6204445e883b066a3d5c617433582062f2407c8bf90ed23e7c0a28333066a0efc10982a518363e8e3e58bde9f3f00945e98efb1026228c3fc802b02253e6e0c7801517f20d2c1a28be91f12306a7c9c1fb17bd3dce5628ac70a16143461285f91ee53e261498bdf042607aa7b6c22b0ed63db20c7cbf907a2063a7bec29305422fa43648c2c9edb1cec19c85691eda147a0c7cf9b05ba2f7c16d8c1b05c20b7c168818f17f200945e98ac5158e3df41668f0b0b9e1c4c61785eb1f12073c0e4801b005e00ac01381fb184a2f245d58c29087206341fc8483890616627c4c5d5004a2f4c40688c910323e2461481fb089e01341498bc11ef22fa27c4c5d30b9e08ac37e8f889efb3e6c16e8bdf05b6306c17082df05a2063c5fc802517a6004407c810902060b0c5e4802b1f3e30bc7c98fa30a1604543fc88a31026073c77d81c70bc23df461581f518520664379828105693e8e3b4873a9f2700945e985cd0bb217c40e78c29101a182c0fd88c910323e4a7cfc02517a600ac2f581cf101a204440988c9117a228c40c87e30ff20454285850d184a3e7c2e685f31852182c0fd8f939f263e861498be89f3f00945e98ac5158e0ff41fd8465087230a40fd844f000a1f2c05a80c317553e6e0c78bf9004a2f4c16482c70b9e1c3400880f9020630bc5e485eb0056073c40788131196228c44887f9022a044c285850d028a3094199832f07f61d440fa822b0426104c6148bdf0f2f182c31b418f804a2f4c5fc818f17d20954608834f84ae06545d5418f84a600945e98ac5158e3be47cd8c11078e0e240c78bab04ca30ac3368797069e16620c7c09b031e3d4c7c74f9b804a2f4c13082631f362eaa7cec26104aa098c5d58be91f3730ac04d866d1f1d3e6604d82489f2f198c3454f958c22175a7c9c251002e02841678bc105a201340f04f91877e0aca7c7c26d049d3dde3678f769f1b102400c4f8b812602d27c3c5d30b9e3e1c7c4c76f0ca93e1e0128bd30bd61b3437386f3185a30ac3c58f769f0b14341f04f83917a20440e74f818ba217540f98015059d3dfe616829b18353df60128bd30bd630bc386802517a617642f385e1185630a43cf876b0e6d3dee7bd8c2f1efa30ac2f381c89efb00945e981c70bee00945e9801b005e00ac0138c2517922eac28d8f509ef717ac0e44f79814209427bbc6610d0d3dd66128f739e9a0ff27b8c811117a20ec1b94f6f8d9a1aaa7b6c4390a9e184c32c4f6b8aca153a3afc615004a2f4c5628ac7039e071c2ec85e70bd617b40fa8c2b185e309438685d70d22195432b875f08720bcc02f81f09d7317840e748bb80823ae2012c02517f11f5e3eb88ba9ed3199c3564f67830e061400c47c3903e1f0c41c83729ecb175436147c18f82002a7b1c9b918553d8630786e50d853d7e16a82b88f8b1f140054f5d8bf61ab27adc0a101b53d666158f578f160dda7aacc2b013626e27a9c6750b313d4624683fc9e9f17a428683e29e9b12042cc48279192209a7a5c59309253d2639181150fa622e27a1c4651e853d1e2fa81da9e8b17ec0ed4f438a1614347a0c3fd18493cfe02e854e9e7b01842a74f3b8c1e195a79cc3e30e463cde42b8f35914622da799c05b03dd3cc630a8c289e5f17fc0eb4f2d82063c2a795c7d711413ca646488189e4f3c541204ee9812611bc77482409e4b010c30081da9e471d9432a4f2188ca02d2446c5c90fae223277bcef717d13c7e3558f198cd219ac2cc4f098cce1b0a782c5d7003207a42eb80190e9a3bbe0a083029dcf005c12182cc868f17fc38681dd00220b2a012c34704160092444c20b1dce07642e585cd11113b9e006800f03de17441264025804a3c0c61281d71e12075275bcc2b17d226e6336824c868f00945ef834711671f2c60d48b181f60ada3e5c2930f962fa2415c00f03b91f3e3e7882a912705f41b147cb85420a7c777465d98360a4c5ef45239e2a20e21a3c523185e19741a38c110bfe00940ee8c2b0076010c5d58c25092e11bc13389b8868f30ac2ff802503ba003c01d80431756309424b846f1342097c5f4834704911f1e7878bc08cbb00943e3452397be1f2c5e480251e0a)) (q (ReplayFast.packedGroup 6 0x232440f85d303ca186c61686650536306c78882cf067609040478f0e9edb07bc0f5861b05da3dfa7acc615042e3cca798c18f180e00945e981f5040a3cc40f74f5586622fa413e8bab012600945e9802704fe30ac33185e71e462f7c7a1805b0006094c5628ac70396203440788c91196207c41982411eaa306c1cc829b071e30b430d81f31e660bcc17a82a5054e085c3628c29095e153c0c78c07063a1d443a985bd185e1e6c3df4f5586622fa413f8c2b0cc6094c13e8bab0126207c120833b1e462f7c17683bb074d3d0e7918bdf00060cc45f48bc105320a7460d8c2d0c3622cc15386c29e8300947bd8bd29e470cc45f48f231e4f0a4c60d4f23831e00941988be9052e30b400181df1def3d84762c23702293ae605184ab1d33036c45bc0590a9d20f6451883c916b183c361400386622fa40018bdf0526306c14b8c2d052a2f041e08ac5158e1fee3e183531d691f0e0d783aa822b1bac1e182b28007063c603802517a604545d5827d18220a0461585e70cbe17441988be904a61fec0e781c9000607d44598c1b07620cfc3e1824091670bb40f647fb84fa304432f8253101a232440f87fb04820cec3af47fb902222f441d880f119620cc0c78c0704fa30442e88253012a2f0402d81ef03e607d415282a705a20bb460d83b1067e0dd418e87870ea21eda3afc65f04820cfc3fd8c1a822b197c1988be904a600945e98027012604546158667185a1d7c40688c9103e090414d833b052e306c5ef87fb85da3e023afc253031e301c0128bd3039e071c2f081f718521d7c5ef43e3835e0e9208ac02501560cc433d828f17a6179c01385d504a60f8c285837d059a03e40818bc90ff604523e3c7f91146204a1f1c02506622f4c2f38be90126009c32f85d50b9a094c1f187c70022073c40688c9103e090419d82cc90331d24382c5710ca21dca1f1c02517a6179c0138f268663094c135826f04da30446158bab06620f8c5e487050ca60b223e3c46508de3d02382c02517a6179c01381cf1026228c45b8811117a1f8c2e785d50e0a1c341288c2f001e023c3c587231e8602d2329cee705a209b45d5826b1822063c603802517a6094c1378c2b0bce009c0e7880d1192206440788cb1066094436485cd0ba2197c61686530f0e1e2c61787c718360ec47be8bdf05e60bd445981f5040a30a437e8f229167063c603831d0ea21cd41ea87b70f720a9c765885980c207ba3e3c2d1004a2f4c0c78c0705da2f7c0fb860d03c20a8c02387c68ca700945e985e7004e063c6038c11039e204c45188b7102222f441d889d158a2b1c1bc868b0d0e3ddc1d8846508de1b346148c1b184a0bbc178843907ea194c28587510eca1c9461747f785da0b3c76285d3002607ca1f1c10304a609ac608826f185609b45d58331004a2f4c2f38027039e204c45188b7059a3c2c2ea8705185e1e2c391850b024a003c1284331804a2f4c2f38027031e301c0e78811117a20ec19d835118360ec41b942c5814209320c7cbf907a21fdc60882c505ba2f7c16d8c1b031e0afc16082e105be0b445fc802517a60f8c1498be90662094c7c382631eaa2eaa198c29317d2304419d8859101a204446488bd103220ec1988c2f0f9622661378f5886632f2419d802517a62b145638331185207ec30581e10f96011c003826d0486006402283770bfa1e1c7cf4859804a2f4c5e4802b158a2b1c0e78eb90bd630a41988c2e87c70b1416e8bdf05b6306c5fc83e310b209bc7d04859858a0b745ef82db11650f8e16282dd17be0b6c60d83e30f9520a60b0812487c700945e9818f058a0b7c16d82bf05ba2f7c615882903222eac0138c1b05262fa440a887910b2179c1708ac5158e090c14f8bc11132142c1f18c250082145c79f8018913300945e982c505a21fdc60882631052203446482dd17be0b6c60d881905262fa40c7824317f20afc0c88bab102222f43f1889d116a11942378c2500820ff41fb80190be6226245ac02517a6009c05a8005116a07840fa81fb05661bf461448b5804a2f4c2f385c30c161a2461486cd114120a60128bd3116a009c41448b58fee30440128bd304c6179c0e743e388de0f8a3fbc2c505ba2f7c16d8c1b031e0d2c7d043318be23db2162c18f004a2f4c3fb8c2b058a098c12c8ef6858b063c5fc82c518220d2c1a28be91f12306a162c02517a60cc45d580270fee30ac1628fa7185e17ac0c7833b0f163dca198c7f7185600945e982c51f4e30bc2f5818f06762fe474c827d18221e2c1988f729073003478743318fee30ac5fc8e9904da2fa433182c51f4e30bc13e8c110f1600945e985eb031e0cec001802b04822f24410881f1cfa22f44648705102222d441c81c90e3e0dd40fa8751075e0cc274cc7f718560b147d38c2f004a2f4c74c802b179239f4389819718223d5e3c587a113513a663fb8c2b004a2f4c1628fa7185e17ac0c7833b039e204445e883b1d322fa41a58f5718213a6640888bd113a1fdc615802517a60b147d38c2f0bd6063c5fc8f8918360efc1a28c1105621e2c3668e988fef063c7c1817d0fed3e9e38682ca9f130a641498f891782016c5ef4f83858a209638982ca8fef063c5fc802517a62b1456387f708ca3d3419a8c25175617b401788251f0e3e0a7d2c87910b13e1e0128bd304ae098477b4f83804a2f4c793c0b51f06) (q (ReplayFast.packedGroup 6 0x26c775461f8c3e18742a746e38ce61b0a21cc5d502120b321e1c8c705332214401426b8bde1952001c00317f1063e336809b04ea093a001c02517a60a645d58027031e09ac00183c306760d447c38be9038e024c40688c9103e0904331866518561b8c61643c388720f0c5f4443984d6000c124824b002e028433987f7178230b41518bde878709ac1e184390dd630b414b829d17be2f0417683e2887309ac1e187ca869702942cc43319022119445e87e301690a6614c833108720d2a198c00305323e645f48331069706546084331869630ac135875f107230b414b8bdf05da016c198483984d6000c371c6e31e011d7e1a58c2b031e0a647a0880d1192207c1358003158e2f0404a829517be0bb43af829d185a186c37181f30d8a005403082cf0966173c24286ae869709ac41c8003069609ac44c834b04d6000c14a8bdf053a0bb4616861b03e60034062434b8cc600945e985e7031e3d0440888bd113a09ac00188b28533063c1358003004a2f4c19d8351068a2fa460882551e82203440888c9117a207c44e82991856179c3318241011e02545e0834b1167119434486cd1e0122661a58bc0831f09ac0c78c07004a2f4c0fb820517be1fec6144299958e2b14135835506a60cd41a88be900060a6441cc013012e2f0414e8295185a2f7c30d82ed03e50a661a58bc1053a0a643338c2c869720e40624299853a0a546168bdf0c361b8c361426b84d60a647c38bab004a2f4c0ca8c1104aa2fa413582991f0e2eac001802517a60d2c04d8c1104c63d8a14cc3d505310f2e2b8854e869f1bf4156429985322fa460d8003053630b437582b0853309ac60d8003031e301c1a58c110762267a135cc1b0006063c6038025158e0a641a7823704d630441d8843907aa26b419f8be9049609247c08013001e02841ce82f303022492135cc1b000609ac4ce838f0796267a3e5c00305610de6334833484d7000c13583788cbb19b4125434f8006085c7d1429998360d3c0c78c07004a2f4c10282991851194e7708598869f306c001802517a6194c5f4865d18220d3c001896c8cbb10e419f896a8ca7306c001824904961f2c00985d103de2f7a21cc0251f3a2f4a1bccc2b07961e741c44299804a2f4c001818f180e07d40fb8bdf0c2a3d645e0837905322fa21bcc249002607ba135c02517a609641328be91f322eaa001c18f180e00945e98253000605141bc826b04fe09f45f48c2b1756179c3318027012610e461482050396203440788c91196207c41982410ca6306c1cc838f0635194e1bc826b17d209f45d5809304a600945e9827f1856198c01385e7031e301c21c8c29040a072c40688c9103e090419d8811117a227400183bb0ca6309432e8f77185a0e9c1768ec48cbb3c3c0128bd3004e179c0c78c07040a072c40788cb106605143c3865d185e1c342fe8f2d0e7a14540b6465d804a2f4c1028753063e0b441d34653804a2f4c01385e7031e301c10281cb102222f43f188988873194c1bc826b17d209f45d58093004a2f4c013827f1856179c0018253031e301c5628ac70cba0d141dd87fb17be07dc0e58811117a1f8c7878439184a226623780b488733c8421c47fb85da185410b81ec8cbb0de41358be918363c9c5ef82991ded194e1bc826b17d2000c0c785390a9a1c440b68103059a39f41a282f50cb90de60018253004a2f4c60887fb17d209bc1368c2b1756179c01381cf102222f444e883b116630b43308653185e1e2c7bb868b185211942378c2511320cec1bc818f180e2b1456383af0762306c5e484391e1f04cc17783a4887317cc21c83f507f215a4020816c9793184438882f10ec21d3a44cc02517a61fec5f4826f1856179c1298c1104da2eac01381cf102222f43298c2f10762262329c70d004a2f4c129818f180e30443fd8be904de30ac2f3826d1756009c0e7881311461fe4001814517923c3c1d88c1b06a2194a5e4c70d004a2f4c12987fb17d209bc61585e704da2eac01381cf1026228c3fc8003028a0cec329cf2d1792194c08980f9059d3c3e3fd8be9004a2f4c1298c1104de30ac2f3826d1756009c7b881ce9def3d645e048b38ff62fa4339818f180e00945e98253182209bc61585e704da2eac01381cf102222f441d8ac70dd622cc60d83b11dee30bc3c583789def094c60887fb17d209bc615826d175600945e985e7004e073c40888bd10763bdc19d83729def1c343fd8be91dce0942459c67306a2094436186c70142029c30c84b28ff722cc5ef8297185a3c3c152818f004a22cc5ef8f27052a2f045628ac70ff63bda787c8b317be3c9c14b8f0e9e23199c1474f0f822a30b2459c18f180e00945e98c111e1e3c441028c290c2a3d644598bc10532306a788c003028a094c7a0880f119620cc7888f6d03da016c30d8f309e1f094c791861b1e1e3cc6616829d17813c8e0018145182207d41298f41101e232c4198f11101a232440f82a7054a07cc02d8bc1012a0a6460d829d185a0e9c19d82410cbe1b0a788c18f180e0b44176831b0762306a198cf0f03e5000e7918bdf1e86016c798800306622fa4129818f180e2b145638f5518223d044078811119622f4419883b1eda0a941538f0f03e60b4417682f305ea306c1d8833f05360c741ba8c2d0ea21e1c36287bf095e16f42a74f0f80b63db47988f41101a) (ReplayFast.packedGroup 6 0x5b2821c60107f941064378880a07f14b424e503d87ae112a81dc39b02ea3f3a81cc745059140de250849f0a5a40d62c0819ca067101427e503180aa08ca817c5930f4140b630786c49fff04347ff502b807a0fe2814c7131cf9201e09480d102961ffc4035027812e0312812c4770afe1e323e6c83d0f993ffe2af87170a4a0f5c2138fff0841408e296814ea043164c24a501f83ca1d34310501d806e021280dc5650e620fac7a050198ca2191c1fc501780a2021280ac0d10b4d404e4378808811b016404650119f7e1662807c48b018940362978756a01711642eb500981320312803c5d7200b117435e84b0a00719842ed86350d12219e4338890a00300cc0424ff380621242436c0b91fe5201e403886d0b4d3ffe2968753029d3ff62b385210e5e04347a0814b07ae3fee29684209ff300c4062801301093fde33d86d89f831c5c7e04ff59d6a12b42314ff388b612427f8c12b0622053a7f7c03707ed3df63148f7c9fdb17dc3564feb88b21662461c14111853fa6071887b0b6d3f9e2cd871b1d1a3aae755850e9fcb1444439887d0b6d3f8e288887310fa16d23ecc7d911593f8609c80189fbf19fc36c4fdd8ab616ea774c5710ca23ba42254fdb8bfa0fe239fc45709611ce639f85cf0e713f66229849c9faf160424e4fd58bc2072a7e9c5b51d56144a7e8c22d04521dca7e2c13902153eee77e81c69f3f17cc1fc4eef83c63bba20fc41f0ea93dde38d8e909e73053c3ff8f388a5720e42dd441f8a56107a79cc87f0b753bde3bf8f9e9dd315243b94edb80820fe2418c7c110613b1623e85989d6717cc1fa4e8b8e921dca4b5c405088916ce18685b291a300cc01b851e919f0504465c0570a9d23261f88f40918704ec00c48b38e5222ca460cedb0cb5169e2d38fc4917b14147dd48ab8bca3ba2451c5a51d15226e2d28ef6900b169440248978bd23ce20c0c5af0301222e2ad8ec4910b166c4b548838b5a3aca43cc5a5110520462f6881090ef176c7bb41a18b5206822ddc5a50b7512762d3849c8a27140c289450f8a06143a2dcc5a50b7106762d4819c834716a40d144a18b4e128224fc5a7093d218e44288628f9322f43e447c591961f12429c8cb10a5203e465880e90cf232c44d47ef91561fba42ec8c31181210646788668b0b23442c2483791a220da201c8410805216e4208896906b210442d47df90f21f7a3fcc8a310691f5645187f88f8323243e045c9911617222c2c8770b09100e42e840280171f5400547cd8f9a002a3e4c7c900153f3e097819f8b52067a2dac5a50b693f36386810705be0b2a7b1c5651ec53a463a18e909d0f16a474347f78a0a1fda7a7c02d1e9d206619488189dc717fc7714fcb8c363b1a438c5ad10e11c5628387148217142408545258a0a149228fc5050a3d12ce2d684b2896b16b425a44b18b5a12c225bc5ad096d12e62d684b897a700945e94c01800630027d8c3a31f61222613488889d2f16bc74b4fc98ae2192c3b941b38b5e06ca7e3c4070a9d3f160ce8581093925b600a81248b6704ac2ad85a5029e3dcc2d948c588ae124a430c0310105200e282873312d901c63178070900316b4202854e8eb710c42a7451d874604fc17f44238a1a2d4a1e1c13702d901c628280710ac20c641e1852f0a56053c40088031156221443088c708461d6c1eb87170a3916de2d285b6861f0c3c3a18756878714142b083190c5e0f0c3ac852d118a231c455888510c2200c211814907ae043428f43c38ac20c64038862f029e0f0c3ac4fc38b5204a40cf4fc1821a3db27dfc77d0ef6175a7dec5970f41217e461885e8a23140c2884fbb8a3a3d8c1f586ae8a43159c29047d1801621e43e84fb9825205327cec5051f3921ae035814e909f03dc3f8c84f0fe10546468886a8293054429481489f6f05343ff88468a4314142904f638a0a3d8a3e5c5050f953ed6443884d077122a645588a89af335e4664829d1b1125b61f5851c8a431cbc290481f872204a41d9881f12d93ece4ce884485fb158417e4fb18b5e04fc0c181b29f5f115c2cc4fad817e066217ec14d07861d5a17dc2fb0a9a0bf27becf7d0ea93eae281871b0a253ea640f83b69f4712a40704ef18a0a3bc243ac031018920be468882e8a63234443a85309f4330bc1db4f9f87020d8a7cec5690a412136427884c90df22ac4374f8980da053a7c3c6290eb13e0e28385989f03026400c4f7f8a1214140924f7d8a561092790c06d0295220e2ab84df0b692016421884b11a2221440288831e42067a7bdc14d1ee721fc3ffc8c30ffd3dc63a387450bad233646788cd0f213bde421884b11a222144028883033e15f42db4ec58b4a05d42da887b11a204a41ce8ec490173bdc402411d901604741da4f6d8a0a14827b1c3e50a393d56097896c9e8717bc3564f418a0a1472798c88511053c9e08182c6811b10242a7408b811600340464f2386120eda790c5290b6d3c3e03684209e031de41b6878e9def234443d4ec5900a067a753ce8d076630be441811d910a212a08cc11d023200625efc64b158f101422649ad924a1e3a4cec8cf119925b62d4839102ea067a4b5c5030aa6144c7558e8c924b3a9c46648b38a0a1cc475a85d6913b1c9c39685d691332214405483991062214463481f900a23444214811805e072a3fbc5650a3d1f2e1f2851e8ebf)))) (q (q (ReplayFast.packedGroup 6 0x9545b6514b8b5a16ac8a550798c2a082c2fa9078a3a30924125800f23a125660698958a3b309341b350b9813642e28ebc6790bad475602a8082a3a743f431951478076451a8e8c5cd03b1473e8da81cca39b17d48e5c03b03b147267da8e8ca38f018c00c51c58c2a07b28e1c3ad06c5470656b91bf9612098459f51bd82ea3f0a8ddc64d0f7546e62fa8227236f00d40ec47c782261f1c8c051b58fbe20528d9c6f7055946c62a285ab0a6a1ee43dd86fd0ee546be30a826b8dde09aa8d6c441010d2af65848abd040e2d228d5c05503e146668cc85af12920e7452445238482148c1bb46898cc21a228d4c05503dd469e02a81eaa34b01548d1c61503dd248e06980cf1245468677e9180a33f16ac3cc87baa33b0eac17f519b842a015430d81eea33316bc1cb838f128d465e02581e0a32b107431a51938b5a16bc07051918b5a1b1a8c7c60d03c146363669170a3171a5c2eb51898dd21b1a8c3c0a10d9146162dc85bb0af2149c24e50998aa642628c1c6cd0d8d460601381c681cb028402d80e49aab08146aa517f840e2fc20aac15521b945f601081caa2f719b413782c4a2f3009c0e55177886e3c728bac5c10b861a22541ca8314f613145495173820e0bbc1654a7589ae29d2260c4c1098e29e253ac4cb09ba29d2541c4bf09a22a0a8b8c6670d5545be2b3872f1e8145b635f840b096145ae22b84e90d320fc4247516981ae3aa28b3c43d0be600dc1fd507b898641ea8b2c557098a16d2080c101013e00628b1c2a31b0545862ab85baa2bf030c0cc441f8aba18a420f515d98f2351c1328e04a2b71c1c7af5159806e17cc21e83f8a2af19b42fd82730d5d455608f851ea27b22a4440497992f218a44b94bd9a27a081c0fd8bd8a27b44f45e551539aaa098464351519c06353c12a8daea287380c64082611a9d350e08182ce98e331c46a18c6904b231326a1c25f228531c664c8d5f04ae371262acc5504b609846a14c5598e2095462a514f83f607228a6c1fb1a8d372e36f826a9b7f069c04f80da98d736fc6358dcb04b63282635c25d04ce31aa6dfce4f1b7e097c649514b891613f28a4c15f010535266a48e0f04c637f28a3c5fb03b13f4e2a98fd2a28b1fc4443514384ca34f28a0c03b03a944fe339824aa27b080469a513b843e075289cc5fb1cfd44de2fd81d6a26b18443a7490f89b2138c48751338af216d2898c64f216544be2ce85b4a25b167426b85b4a257036406b8018a253156c26f806d0b763dcc7f8512790fe3a02892c03f0086147a891c5cd0d8941de068849c9f0f137c2dd4e918b3e167450547cb90ba1ffc748452b8ab213742958f8685fb15947b187cb0e2e043417e4fc19f821a0483b4fc194161a0c4d4414d8ac20532748c5611d223f040a642fd8e860bf2890c5f70e6d447e39b85fd0a3d44767df9064a237187c0f9511989fe444c27e51179d2e44540d981810b2a103425951158a9604f4259845f0031444e2b287caa22319ac231510f8aca1132886c10b0031442e2f683e1106a0732884c039007a147a814c36520520d7a862c03b2189441e04b80dea20b06dc49e51038f1a02cc82e51018ab616da87fc63521fb216c40b50fb8b26123a87cc53b0a96112a87bc5d50e753f1641a83de82ff05fc7e250f58fbe2252879c4a909f9127e229849ea1e31dfc1b1508f825e423a7f0c13d1fc143be35c8a9ca1db175435750eb82f2118c2cc48078802201a874c24921c11f8e77e87e2a1cf1a143c850e5850e3b4c14850e38d3e0a42870d0e121c6369c1308c66a1c7095412b8c78a1c3351c625825b1a75437e12a82591c09437607f8142a1b7174c39d50d99c12321c12d8db4a1af00344b650d5807e434e2ff81dca1a3274c1cf8399128d433e00780170249433602083fc900f01b440350cb8c2618442a750c98b36144a863c69d0d3e0312862c5fb050a0772861c12b029943060818124a17f158442e87ff0eb214bc0a650bd8e1a39f285dc00f049942e613a89b8a16f09142eb42fd82560bf285ac74313a542ce20284ed089942c627185b887670e54097889b076542be1f681230fed42868508444a15b0b0439e50ab801e0212854c0a100313d763368f5c90d70c6443550a781360932852c05510c1428e73e82cb0332005c00880c4a14300dc1fe48399eee20e4746509f80de03d284ec4df10f2033c84dc8870fe203d284cc59b0b69425e20d86dca12b033c07a50938a9a06ca848c2bf0031423e1cf908d819e068a7e7ce8d073605d443d80e31f9d422e2cc8365211319dc053824ca10f0e740d0508580760772841c07f0031100e32086490bad002e201800aa103199c2eb507f801e02e478b503581a240d424f40f181e20674055816f033141f62c08476a0f70344078437988b21244247818b06f141e60ec800d03dd41de33f89a08b6701ac2d9507587be073c41ac835102d41ce2fc83f8a0e310442a7506f87ae125281fd03f033941b62e98736a0d717f41fa506988b61252833cf310b6d41963858736a0c740ac0cc50618a92113282fc405096141762bf8476883f217442f841ea0b701d409a9044a0b300f41fb50578b2a124a82ac59b0aa613441ec8fe2a0a70fec2fc8492a0a3100480a504fa0421e8274ec4e91d3941361608714a09714dc2a5816ca093191c2eb504788ae12e2822c575065a) (ReplayFast.packedGroup 6 0x4aae33b84629d4b130c75252a99d761662066c0cd0f814a4694888fe9f673ecc3c852a7909a0ed2952c0d101e54a8e16f854ea543158c7b6529f8ad610142758446a53b15f4239c4730fd54a6e1b889aaa04b21044ce9024a5331fc443452978622270a94ac5bf1a254a4e33d8474a52327cc947c3171f51428627584050ad6428490b528d8bf217bc222528b83263db252ac3d914a94a2642383b6a50f02dc46152858c9e1c0a76bced706c14a0e3a1830b0ead4a063f181c6919b21142c188cca4ff16540cc4fa982523ea293ec19b038549ee2078620a4f31ccc35287a0a4ef1b24926927582f61662939c597033149c601d9102a0db172c836526f8b1a12e2936c1f30816186c25c41f18c3e07c2920c5cb248149ae04b9264a4d30e7c51e526784f244ea932c05101b5498e0e08a20a4c301bc47150438086410a92fc03f03b5497604b80daa4b700f40cc5259858219b4352824308f1418e2928ef1237a418a92bc74d0e963a520f6c7f700f208ea0f5c1eb03da017c30f52558ac63db47ed91faa4a710dc46883f8a4a306342cc524f8d0602cc641524d814e0942876c5cf21d93c16336824e88f30afc782447588ea15e423c524ba18a0662924d2450bf216643c186aa8c571b343154f9f886a3e7a923c6011cfd15562aa8faaa48b17e433586aaa21700bc88552438cda1aaa920c5d10d5548fe01f8124a47b14e429d82fea477102403c844aa47317342ea8736a46f44bc890523580a2020a315c62b12f11cd62e685d50e6948ce3c387b4a43f08cc90f823aa46309b42d2522f8bfa48b601e83fc85df0bc4177854ea43b14d42cc51bd8bee17e4292512f8b9e17543554fb988121132088c5652261002e00581111f722882859c4bf225d3ee608688ff025e3a041888f7302990446513800b1442044447f45a58136031223bc11b02460a4414681d3048a090c8de9212822304442d289d30ab20434740887f0ffe3ee4182887d10e616747d5812902960c64420887b02a2038c23b503584860d9223bc065025216744bf8a1d0552136403689ff0aca193c11c90b303c6285407080cf2426114c81a81a308ee0a6c4d5824319b146f6782874b1ddd447e0f28238a20717fc0ed50919de2487283dc5f70e69419620684b88017002c51050318b5a10147b5404fa23e3db2005ca27001640c446a804f225224c2027c04f02560c44740883910fe48a449b5031801615642ce85b7122f21ec481c0e3211d11ce4208472801724fc00588fe8fef40c411d400b944e002c26c87f70b3a222e44589e28fef05f41bd819901563a0444387f113fe01b407b400b801624fa027c7ab1279002e3a889d300163bc43fb83eb009e16942ac859d12051696740846790f6038c08789e2809f0dec0be83a10f564192005c8ff1d0221ec071800b070a0dec027810f13c1002e4e9800b02231eac516400b8016013a087c39d2379013e2ce84d9122e119c4f1400ba4363a0443e84d9220626ac0948e8110fe1ffc43583a110fa21cc20985590b3a28744bf85031f56043c088832302fa066405580bd016e230c00587411dde424417f400b89b23a0444387f110fe217443d80e3025215642d287570eaa14c40a380f10c12013c83d80c90015486e38d8a1c92073fa448146918d22175a818d0310109240e481839d2435245e48b888b14ad486e90d8902a457033c079507da0fa3f0a23bc685016611da846c129211940ce2259033089148a62b287caa44f17e4866522580aa021a427c88709b2213a755c4d107b23aac2da52238bfe1cda910c4b50972101428044678b4615642db85031fce1c6c43e899d10f616a42d181750ef21614233878ca43f01540f95103933a21042d1868522054196832873705820d8a90ecf1d0a4947862b491e0a43705d44a340f1825204340a380f0868708fc1a148bd8aca22f24a3c0cf03410e361c68946893f136c35c849f0fb23f7a24fc6b9093d3ece7d983b4a433003400780daa42f15ac2758ac69f53033c1cb8fa90345485673c8d310a1a39c282ec57b20b9484e08d8123003148462df8e58a41f16fc6f9520d88de384a905cd5121be36c2904c9f10e3627aa903c24f0b9a0772875c0170a1243aa902d1550ad23f6c8f04c87990e1434623520382f6117c05452019bfe38242868d22a3ff1024031438d87220e328fec5f307f92bce0288031010d2bc65798af10a9d478608f8f6ca1ef173487b438d871a250a760cec11be521ae2b0886a950719b48f044cb94ea2a0a260c4cb098145260199148a2ff08148bf4fd38b363f4a8a7c5e1229d3f9e2a98fe69fe315847f850498bfa41226e5c60f1b9505560298154a2d3117c8b4513b806a44ea7f1c5530b363f8a8fdc5630a3d200e2b288029ed714147b551f98b323fd60518ff4a3ef015c2168410a3cf060c2d791e6a3eb01b407a51f3849a0d928f8c5671e8147be2b18f40a3db087c0ec51eb838a31c41318c5486af0d5c2cc51e982fa479e3bf8598a2ab15a48aa4bd997b22fec6a781f91b09479611091cca3c7159c28f51e184de1aba0a1c1430a9d3e3e04d8f8e9fbf136c7ef51df89da25aa824c51b07f526ee31f9048936316b42d589b1137613244da49b1899a137c4d84b09967e2c2412a8b20a3bb003400980c4969b2cfc584826316993d4601e85f91ea1476e5888b2f965e)) (q (ReplayFast.packedGroup 6 0x34450940ef9f9e156496480ef13fe3e1c96491e10e2e27fc8aa83d710fe289c26e841e81df3f3c2ac80ef0b76137c96489fe81df03bc7e78fd30d3a45541eb91e10bfa1c5c964811f0a0a21ec43f80e302a227fc2628a150b5a115c274916d0926062c80844c590be21742b481370ab21314200842100ca05b4182900d202948ce1918a14a453137c2718a6094cf1334533521b8c321b128cecb6b04aa2cb281fc5330a1240fc00c516b892a125c22b84fea0a304dc193919ca07f01d4959503b8b621ee2817c5070e753ffe0be819501864ac27e9c7510b62002c3dc4fcf801616c493e4faf82fa0662758c0771d613eae22b84b49e731aa43d049d189c616ea2aac30b0ab204bc2aa499b892e124c28d902e922f05f495a48bf8ef2167c3ec89250f2103be077800b0ea216c43de48578faa215a287c59b0a1d0ece22b92c7097103be00585590b62066c077869d10d6274c1d988bf06d21c5c3d0877f0386478450e8fcf13c5222e26692a490d7002c4f94755922e3a32077c00b0ab203bc4f889d1025e0c2c2aac39511360eda077c0ef25b203bc2aa92d3138115562ac87d901de221c426887d10e6167c0cd85b10016070c0be875506fa15548af4755933616a61b885a88aab043408f8555139516a61cb83b481df15643ec887b01c6002c2d480ef0e86270a2d4c9c320762752077c5590fb221ec0a880e3033616c400581c30d9a11942d4817d0eaa04bc07789eb023e444c4f2832309be41444f447558016270a2bfc45709d2124a23bc5050906455220ac37107710c8e28285ad08ae13a48b6916a81df15643ec887f10ba21f4439887b0e3603ba005c00b061f06f447f42a98b5a3eba118c4cd01a2054407185830afe40fa078c3f30a3d03be18784150ea9002e11887ab001604a423b8a2c801716c40de819b04621b340058a0d079a04a42ac8a2d0fb2221c3f8887b01c608c407782a9021a444c19189ff019e137c07843239e7227fa154c1290ab21f6443f87ff10d6052c032806d12fe27fc278864f258903be1188a2d111605f409485590fb221fc3ff886b110e1fc443e88730b3e1d4439c921b1f5625fc08682a9064606640558dfb028e033c077488b8ab2222c3ec4fab9f5628727bec5ad08ae13a48b68e9d0d321a3c7c142318462289a7bbc45709ca4c0a79cc4df00da3ce2118c1bd046223fa23bc5590fb221fc42e89d31eee44a41888a1d245227fa118c2310ea216c4919423184623a0c43d80e3211e274a118c559025208c42718e8310fe217442f87ff1efa21ac44387f11fa63ffc1d0837b02fa28b44bf8a0d13fe1dfc19190af06ca0d8c91580ab01664ab44d582a524b211da7ffc5590252138c741887f10ba217c3ff8f7d110222a443d815101c64c544ff4f7d80da3df47ff814aa62b444c0c890371fee28527f3d1131e5a3d8a7e9ce83111721ec071908713c508c64458a2d143a0f4c0948e8310fe1ffc43588870fe2138c2ac897f04621c5c7e9810d255a02ac915423186f605f41d0877f06c60b041b281bd0f420f5485c8fe7255a3a540f282309fcf19b485c824d219e4ab2118c10d21ae433c081814b0032019401f823091173a0c43d80e309c63f9c2cd888aa6270f5411d53118d523ef48af506f8b2a062c24a4fe7a10e295a304c6a922be14c6086819120de3f8a281c54900c510562cf85590a063eac7f38531005a177c30484150c6a0f7c987c85311213df60368f7c9fef115c272930909261adc7fb5037819e1ae481b530d81861a9c148860109294c2e19f8daca10f05d4843530988ae139482f51339012038c437887b22661272983c5ad22da3e0a543ca8722262a72954c593092613c42cb859325f206628b5d16b25514016274845722da16b420290051f061a641f38e9c9f07175c75d8f82a60b15f42da530387ca444c0c88490a10f033c843527fa4fe1242980d0c525594bfe15f810a9b3730a46b681f91b353e062a081351f014bf6205854ea5f717e41fe431991de0c644b852f9892a41260209048a5ef078c03152f586d60ed2979c84b1e624582978ca0d25df415450e52ed8a3e3f6c7b651f7a3ee153a833d06710954bae01f81d4a5d30c5418b88dea5cf04bc1ca81a2a27b44f436d52e5a4263bc2971c03f22054b862fc85f71e81128635c84a0a5bf17e435652dd8ba21ab245bc05d116d4b6e37e87be94ab014400c4a4d949a29545295053a0a6124282cc48920b14b662ac87d9110e21341858395076d4b5e26f80f6a5ab0fc429252d38ab21f64443884d07220db41da52d18c3e07ba3f9c7f302254b3e1b883b4a59b17b40e752cb8132118a0cfc05b01b5047608e819e8b4316842aa52c987ca4552963c53d0b314b161f28448903f0c5c40f5283900a0ed2463cc2f0fb122fe94188bf118e038c7988e870afa16da961c6a10186124a3ecc59f0b6d128636d87d909414036294900ca0bb1a14059905d21cd40f61ff903ca5830e5c1db52bf86160c5c4754fd9897e3f621d9c55906160eca931d263037e288295ec391072a270292dd155240a047c92d52bb810244c295cc74d1f8d169613885a4a56f094c80452b586fa06621fac5f907e94ace09b832702d94ac63af8364a55f04dc04083271d614ab60be838103314a4602d8234a1cf168c1b890e6a4c7498c9484ecf87023a7a3abcecf0ead) (q (ReplayFast.packedGroup 6 0x1fc411883210e3a15e41c0877f015e1e8c4d8874906561b1c0be81370b520e2c22b85751552033c2718531120603ca2d3c0c30d52124a057c71d037a08c4057838102fa16c441983b30f7915e6057817d04621dfc1c0871d037a002c0cd857913621f121d9c4570efe169a057c32104620e043bf871d037a05f400583b3026e29c43d189b1137a1d241958457055216a41c58a6b14de3a3427180cf0c1202bc15884e51685240e0558ff68b530d94181861b0dc5169e34e84e9255e3df43d085fd260d0ece118871d037a002c53889b10b4d0c8611883810efe1c740de817d03360c842d485750f4626c448181370e920cac4df85ad08ae0aa498483b30a7a031c533873f071612ec2988e8d06462a22298c71d026e21ec43e88871102038c43987f11152068c0d085290afa287451380f513fe01940b6810d0a62144433d9096937f26c44df8e8d072e27224dfcb7f1429240e4d883810efe05f40cd87c58f8a240c74689bf1393126454e49bf872a28ea481c87b16fe240c4e445a9864208c43bf871d037a05f42d885a910671c7400588331d1a0c8c55592c9151d20ce0058b7f142115e61c0877f02fa066c1cb85790f8b26fc15445798f8a21ec746832309322a149648a9a8933034426684990b7615f42bc85270342404c83b47c596f62a8a190c23107021dfc38e81bd02fa002c0cd8a710f4626c44de85ad08ae0aa498483b30a8214fc91480c7137e0cac533838b015e3a348b08a5e815f0b4438e81bd245208c41c0814502fa002c43d888701c61fc40d081a302e605c40968a6b14ca1824915899f056203d40578b3b00de1f14419832094cf0d941818a398142067a4dfd2c1238526f64d887a3137a21ec7468a6a937b29a40a880e3099a40dc53749b1823e14822d4d03d0f7908c638e81bd046216a23aace8d21622aa22d4c5b10f7511de10b82b28463002c11892b48647137c8b042318e3a06f42d887b90aea05f42cf84770e920cac1188755064628e42a98e8d10fa221c439884d0b5204340c88511137e28522d4c32b0e9215d40be84c5136216a44de4a3993622a724dfc3d708ae13a424849b18b5a115c27492af22da3e0c321869925621dca3aac3230b3e0e5c24cc4cd0b723f5c43d43238e3a06f44f94231865604dc2cf857502fa142c8f0811f0e2e13140b6832300ca08c484e8a868463167c4f984cd0b7221ec43e899d253608c223bc71d037a11dc2c98783147212642d389d3025e0e543aa89b101861a842628493097614c23aac17d153a40142748a89260e155c34c889b09264b3c06189be8b4f28cc3aa8a6a89331c740de84771472164c24c8a670322167c4d885a7161b1a84278849294cf13144d844998b3e126251cc17d259248cc2cf85a793fe169c4e944778e3a06f42d887b9033611dc1d68a6701c22d9c5868a390eaa2a72586c19b075a167c5868e8d16ff21ec26683971fad2c3651d8b0d01a213341ca84f11a052d9e2cf849914d1299e0be845709d240f43708fff092512665b3849914ce21ec5bdc4cd1fad2d9e1cf8a3294cf3a3453385b8961b28ec2d38a889363274c4d58a1d025e0e541b8855311360ed223bc71d037a066c1d6817d0e3a15d40de931b23c21c5c964859f13e60e5c23b8369226645944ff4477a2aa0fcc964811f0332457c43c8477091a4b1c5bd8b7f161a26c45b3531b82fa48ca4d8c263136144ce43e899d10f6167c118c2310f1d21e60cc84890a3d169e09784cd01a2155c43c840110f644cc0a885a69ef73dec2dd53198a12049298bc5ff0e794c561948772a6070a347a282869017423c40585b8a5e3040c91f52d9937608ea4c1c06d13054b5686a91390f414b4e2fb873ca58f434c96a81dca58b1e043c189bb1d761d1c3b94479858211e2960c5090a0e0b2a183c307076d4ad651690418f4628aa24ed0410939419620584b29f87115c832471980d61c6244ccf31113244042be8fc28e3b1c740cd85b10386002c3d38a2a944b159c7b6471da56a23fc38e887b110e220407181510fe222a451384e3019e40dc91591f5142a02ac7fb89fe8e3b156c74187d914491c66186814e8b931c6438e85c8a56b066c2d881c300161ec451552b18bfa123a957c7830d7a40f27ebc15101c603440d181a10a5a3f5a953c12903454a5e2ad87d8a07b16b422b84e9258e1cfa077c4e301dd3f4e94b88ee81df30bc2dd400b801603bc2ac8a0d1fd2278a7e7c87b01c6421a435c59b1405002e00587510b621ef42ac80ef10d63f3c7e9903d141a16742db8887109a4b0281ec5730ab20c541858a0d13a625fc2ce84d90102193c89892af0b6e2854086811f10f621f422980d1143a0544439849d207a14427e9cfd301de3f3c1c0817d24b61564506859d0b6e21f4420859d07021dfc50e89ff25e213441ec8eab021a1c5c95687a1252702ac94952a5862e23fa29ac5330a6a3b5a322c6170e9d18e632286388b4b00ec2d2507d81c6210483e527d873a28ba7f4c59d1fd2421a31cc6390bad496609a816ca02b4a9c443500d88b602a24a3c397128d3e1e354828e9117103c80f45138d42124a077c00b0ea216c43de80ef143a3a3443d80e3210e03bc7e989e307021a743bf87a10e2e156450e859b1d1a21f444388730fe2144c287810d07ae4ab474e80ab1116285226ec15f047113160618916883f) (ReplayFast.packedGroup 6 0x426c2dd537980fe4dde2b891309e43157c7905375a24a434a5b3cf3d16cd4dce3a4854e8883110428053718926025c7704a5f8046297a9b7c1f304714db66c08ce7052a369a84cc03302493dce2ad871982561c622d9c4d90b6506c67b99098813f06c404f936b9dc203829b4c4891f3d4bb60a3801f00e513e61fb8fdb25424bb428084f90a6e1bb425c53678a9e0bac0f84483807a120c8045365812a01243e0535984a64d629b1c33b059d4d862b48f40a6bf00ec9aec25303a918c644a86309f0b00b47c2535b84a61fd29acc5f521094d5e129803503a94d56129913a90af3d3c016850d10ad0576029815d01054d4e2d587bc9de300f41fc8ef107f947b601a91eca6a300dc83950f58c6e43d4039534f8ea623ea9a6c5fb1cfe42429a5c5d50d65215e42b8116a693104c0424f4981f61c1c7a448978a1a00b438388969f1301b418b84e10c520edc423885f0ffe10947c447c582561f121a1c36b06854d1e90283f6a68b17b41f0883510214d0e02d80dea6833f842a7533f89c2425406787e90fda038c42f842503454cf608f856902d94cee059868508e94ce62cd859f14354bce97983b6918f0db446383b496a72cf43c58b52a66f1944995533586be0d940c28fa6a667432c32b533192f216e2997c9471dca48aa96bc06d25ad19c63388462a5131ffc944532d8a521f62400c5711001413e354904ea65715c4226532989521b1a52fc5df14bd0aee004800505aa0aec993c5c503c14c969928d6f04f232aa992c28104f6314269cd3251a7208046cd5325838a081c6cd4d0d9a1e2f0420d8d0ca647373420d8be8a643002c931531f8bde1aaa98ec3e5091d4c6e1b69198a37746ec3b9530fa58239f43898598a5eb0e3c97a53059df219b41a5824e9ec713f47b184fea5bf0db451452dd927a0db449652c38a0e0b32250c0d309414afe05180de9c1b383470886cf1c1d4af616a922c90ab215405a52b58c5a27ea958c5cb25b91cd639a8feca41348244f752af8a9e486e75a921a826704dc09983a49f0304c47c0529b8e020ac2747c17d06b23b5a1e5c6570caa1d241e54e619cc23a3c72b86cf1cb1398672d8e610daa398a86fcd4721be369a83ac02f20e93c6e1108f1aa4c30064926cf6720691af635e905ea48b06bc0705233803e177420d850d07c24c3c31b416b82d6056c2a751f782ca47da916c021232e3e6c0e54d59843a3562914c277227547de0198229246947d62f3826522f10c96192874905fd475e2e586150e7a1dca8e1c2172345419e83383b4a37b3fac2eb5199871e0ed28b6c32d0e093ede0a980ff024914be18b8757076e14bc7db51658d32175a060c0bb018200628b0d1bd0a4a3db4246856520554576283858d0b1e475a79bc5e91e6d260e8ae806b13054576930890aa28b17cc1fd513388d210641ef51158012044a357c2530d5d3cde2868f851e6e1c92864c5f32459356613b81d698e3198c1204659887a196262ac013001e020a624cc7118aa099c12e8c489a571b443444d1b9a3600ac0178d2a9a37346c0168d58a18717ac01581cca14717840e6509d83ee073284cc309218519662f986589f13157c7c4509780a2441a849c177036541de83b90330a01422e203844aa0ef15c42b68500a0e3117425c504d802a005c06f503785121e8474f877d04a1404e79281db0bea112a7ffc4d9016627e64518979a28a03ca315c62b12f218bc4fc44e988ae13a49614ff78bb6182c20e86d50c693fd6114816701052dfe40781cc96f72dfc5bd4fd7a3f2424a212c5290a5a10927e7c675049d3df62ac85ba9dc312c425a840d01b51cde39e91e30e6d39b601a8f4696ff2dfc641826122b92dfe131826518f12dee6a88c4b04ce45725b3c61f20e12cee1d792bf1d112a8e33a824a92d713944b54a9d8a0a2a6e283873c950f13848fa4a8589be47d2537c393076d29a61e9833294cb00742ed846f14bf106c1ef4a5786a21b2251dc2731de91c761c0871c946719b4162471d8efe422a24cc6a907e70e1c3d0439b8736133450a439b942a1c740de8a3b015e299484c8a5709320e441cd8a6b07e628ca52bca6521321c740de8a3b015e297c24c83f314ad297e0de80af14be12620d0c1a3034214a49824a6590f6038c84380af0e3a06f443d8fd7072e29221f9c32b0e920e2c09b830305fe15d4282915523c24b2408f83f30e520b340b68015010e07948cc91f694bf4af45244a5d8b3e16e251dc71d015e002c52e8a5f099a28ea52fc00b154528ee00581bd1476297c5324a67899a3f5c532c87b0931297e7eb8a3b872229c24e4c1450e392326398856711910e3695e838c937f16547fa49bd8aa64322287c5530a1d240e3a5904c9067120492247cb8cee49323e2c3110f951d5677090a285fb0c4417e4609827244522d4d2df092115e622c86788a63156c7e785ba819b1c3439e40c981920332068c0d114290c860058a2a846339b473586cf1cd102be190823107021dfc38e81bd02fa15e409b80af0f4626c43a4832b0d8e16a4154838b0a623a34191875515522a242be80cf09c613940d08b4310120ac445480c31fed14c611883210e3a06f42bc83810efe02bc3d189b10e920cac363817d026e16a41c582a908ae15d43e286090562289c2718b4309ca033c298460981861aa430484bb09251f1644088a9110e))))) (q (q (q (ReplayFast.packedGroup 6 0x14340a384191215313650d83d913f92c06299854102da2e145808b5f170e2b0c3c5814711f92f9628385050f6e3a7c2f8873a82670f045f287bd07820acc115822d035e070c825822105624914323865120b641146df80db0266457c04b80a101461404956828f22e212c254aca7d152a137c2cd933097cb16f40d79219179e036c02c805d037e0f0415982b10c4649142d6838b0a9e432c9d383ab02fa245c13683ad05de3af4324939f1dbe27ec511933f12752f6e93188fa979f004c04b8f16918300840e391b500e519862c9845d0bae17c43d0400980120cec198c3c10f8500266268f5900120cc458b8297164d0cc600486b7066219823eac5991e3e1dfc1d54661989a0f04159822105620a3c2f78661248a16b43ea88c10b321e5478f48c18cc231341e082b304420ac414787d50bde49142d681af0d2e457c45a840b1f060eaa45ad30907820ac42d684b109ce070c0b181530a9e432c9d388c08fab0f040d7817d07550cc600486b70cc231345e783c105660884115822d0562094c7ac92450b5a06bc04b80db1dc200340238059031616649b481f50322346c1d583550f060eb416883011f2a071c2ec880d10263ca478a87d50662463c5ed4331866235ec3328d1c866318349164009878206bc1d583c1056608b40048abf182e06bc7d18661189a0f041598221056249140be88b5051e025c9d4400987820ac462680090566088414792450b5a094c0fa8bcf0cc200840be85ef0226371c5ba8c9b0126166478c877f0d560cc40e341138cce3d82004c66107820ac492281af012e0a040048b711cc63e8c0c593a8801306445e7802107820acc0fa82b104a6246440987d5101a3c540d780970cc2313411592450316044c0048c71164e371c7d193a8822700845f28fa327522d740898afe97cb008471e8d2f0227051c0894661989a2f3c1e082b3044208ac11681f50562094c7ac9245035e129422f84ad01b6011c62d867b0bce0a3c0c88c69067619846e38c171c7a34bc331802122fa051c40688131e2a1f5488a82408cc32f9433085e7004245f44068813102a205c78a87d50fbe3cac68e82971b7637046908d2b09aa3f1268ec0211af6363468e8241028e4452634c3c10755316e1e082b3045a07d41588c5b06760eaa62dcc5b050237146c982971cc5316e1298d3d17ca358462d829718d135866b080ed1b8135863328093048246844104d3d9cb6305c0768c9a9913104c8394be597b60a5c5f24c4d979e0f04159822b045a07d415882531eb249140d7826f04da313469e87cb095a0d446448d93182a38ec7318e310042183416a81c71f36465a644c5e7191247d46c8880d08da3ca46b04c8998b62e9c64d8c8d1912183495e4d918bce47d440688171e523cac6b08d2b01da305a6b0ce5b1b2238e46088e2f0c1a0b548cb4d3d81423b8469bc60f0dc531360d780a101b6016402383c1056209b490c826f179e0acc115822d03ea094c92284a5189a13949d18494989b3e7c2df81c3028a06fc2808413189a008403987dd101e204448c8e54989b303c60a8ba708de35fa5e7c1af078249142d682b1056608847ac8d37045a2f3c8b593a51ab62c2c0768c4d04da030c0c58d3d275226fc14b8d60a75316b4770860f1d6a1b0a9d2c097014234f414782971ac222d633388b4a2d73d6469b81af1f4635848b580db01424e928b5c3c10dfe0acc922916b0ca213ac3de516b80b200341e086ff056608ac15881af1f4635849228f591a6e4e8c2df916aa74f1d241d6516b8a02030c8b5917b274b0a5c69e53a39f3e4514273933d03850d5e1ac8356a743003406d53858f7a1eec3b287a09f2b1d2c7ca4c87990e31f29b1c41b07c14d0e18e837505a24d8a38fc02f2146205c42d8f2b10263cd42f482630f161c7c39285c70b8a1a2c1ec863690ef025c254934290cf176c303887710ce18d279bc02d1e6d35fe0178d7ea70702849c244c98abe13222d9c59d0b654d160179344a26717948994eab8b3a3aaa455c25f11553d761398f5c8d7b117435e4f858bd23e124dfc58d137d4c4601a9382a3cb09e48f25147850a451a955c0a725553ff62af8ffca4ef19cc93b41ed801a07b224fc0d3093d22ae33188aaa5d30e1c9884319a5d20c624fcc4d913f14e7e2d881b924c624fa9bfc7e90fde038c44081a081df04741da852901dd4a0e0ba859f06da4a0a481c781120543fe87f81c6a21f08948814fc5828e01ca6c2c09310a935fe2f68fc5102115be2b785750f7d34d601e8f51091a443c83949198bce072a487c919121e35140ff8d4e923334d46bf82051b09243e0fd937e921b243c48c84db12194e762f3917c98af315c64282a31871361e6c38e29054633c2896cd351aa60a8c65d441188261042403c5bf1a2113262648806985f156c5378c2f22594e6e1028bcaa73315c422550bf862e42fa8f5c13f21250d0e1c783429d57154c7554c49a3d631229cbc0df212539b61138e6ca72b1e6435553938b1e16242a745b592f216d29c8c38f14b14e3e1bd835e8d231a6c348538d8e921ef29c5cf191e854e2613482b0a70f177420d8f84819b17fc0665385835e49929c1c22322054a260bb82a894df0c2453748e9825601b42af83092512053a468c1bf251e23a2467c8cf11a2020a9c0c317134d4dfe0fb8df4a6fb166423f9008a6f7) (ReplayFast.packedGroup 6 0x11bc5c04315835e486419383c100e216c40e19205248a0e2c06383ab0f7a1ee40be87010dee1bac3bf8381013e1e8422f87170a5e002c2d380ab018a0a9c3178e8d110e21344f983b7062a247a317c9f9129d169e1c0817d0b62066408688850cc114be29780ab033204344428aaa8a5f27e454a409f8962027c50c4327835e49141e083270a5e0eac3de87b902fa0e041d9452fa48a115c1e081af09ce12ac37b86eb26e112ae15885a70f6d0c9e922845700120f040d793a7064e139c2de87af07560eb415882b3098a030c194849120921dca193c1af07820c9c1d543318bee2a72193c1af0782070c2ba93a700120c9c19581370ee60cc43bf834914521eec0c886f725510cc60be81af0782070c9228457243216b463483311f46045462d905286630f040be924508ae40f415887bb01861aa497c84c4864f06bc1e083ac80e30f040d783ad06620c9c31781af243206fc80b85bd02fa002409983c1248a22ac03882b105661edc1be877f143214bc48b84ab024a41cc3cc91ee8a5f486404b9231033e34741b344ab87820ac41be81af0266486492285ad122e28e409282e505ce14142a7407191560cc4193862f037e06bc90c83c1248a1bdc3d480710e2e1ce42829255021a06440c984ab0a5e4c84497452f835e0e2c46885610a5d234699088d4895727bc2d6838b09560a9c48d88d111cf0c4c4bd48d1876e211c3ff8149133201bc54744ab9d1e31244684071864e1bac37b88ab066218bc0df85bd0b7e00240d79219248a16b41e0894b07ee141492a8191032601c41ab8c49051e267c25588d191ce249c9c08fa88957234449440718a0a06bc90c9017001249142d6859308be12ac69788c30a9e0b9c11b897f145627fc03888fe9297240c09992190b5a3d043018125116a163422f845d0956036c02c8e9a916b05f490c84b11dc227d450c48ab86620c9c31781bf0b7a16fc0d7813324320f049228f1d12961bac3d488ab0b261e041a48ee124462f3c7a090ce91570c9c92283c1035e486409983310b7a06fc317894b0f521bac37b86cd1e3a405c2df817d067616b41c58a191a5e12c450b858d08be230c2a7874b24463d0409289a5211240241b38369115648241da884510824e7c45a48ab940e28244558da3052e3782455c8ab1ba20a5c6cc4a0998ca0a5c63a48ab91562fbc0768dd8940f39d46f18cb5115639ea4d2c279122d252e0be85ad05621edc9c4837d04f21dfc48b8a1906ce049428282ee8c5f06bc90c81bf202e16f42df800907821ebc9d387a505660ca43b9862f05ee08dc4ff89a5140e23cc270894a934b23fc26a894b80da0092317c3c105660ac40be92450b5a18bc50c894b0a9e2a744c9c5cb0b9a1b0a317c37d035e49141ac8355272628a4180840b0322082c5808eba864f0cc40be8009035e48641e081c3240a04dc19387bb0f721c0437b86eb274e15d419587730c5e06440c9894b06b21e0439e85ff18920a3c4d2494ba48a06bc50c8d2f142e0c02317c137248a06bc5148a091a5e0d141804327835e48641e081c3268e4814198817d05a20024922877f0702286419387010dee1bac3d18e9f1a5e12c422f926512964ab491880c504f20d9c12982a705821cec2ec862e929712c422f858d0782070c09b817d05a216b40b1854f142e1d2c1b3873b06c209a42ec8253054e18be502894b09aa29e41ec8993154e18bc6cd4a79984a39bc7398d971ad601bc303922c9297252c5464327a48a0cc40be877f14320e040d783c1038604dc90c9347001216b4159938d0a021ef419385750ee628242a787990322057c51c81c514f234f45c08adf08db11b45c24d3d97122a2c26d8b8d08de2b825c4c4d517122f4a53cc50114f22a642708bd317022e2620d8b889a5f016c0cf8dbf014628642584d21812e067a4a5d321129529ee26f84e314f5347616d823698d314142cc4a3987820ac40d7828f147231a268dd05f158e117c9324c9b8ae602045634c6987820acc1588009051e4e0c11b4c5b812e06440c5903f0b312f9626d84e314f12c062fb828e945348641aa834906022f3c0cf4a198b5a14f42558598942f16b4177858d096127ee20d89fa941348640b68bcf24c927d61a48bce916b269c4fd8a09145228641ec84d52675002637e80088cc3285c50c800b126d00261e082b100120df41984133802a005c06d4009878206bc1d5800903120f04159822b05623d640d792450b5a0eb4099826f01420d641a880db00b20c0429f8611274e1d2c2cc86610f6d04ce0d783c1075a04cc004818903220acc110822b05623d6490c92450b5a0a3c2f789f51602070c0a98be50b321f541aa88b50a920c025f2c53d09622f9428086510f792f9635487ba960306240c881bf1efe0f04159822105620a3c2f785ad0b321f5445a840b1d7527d60d783c1075a062490c92450b5a16342c9845f08ba12ac1b388c31f2a040c177816303863b2c09249338b7e1402099c00903220f0415982210562183c36186e31e2100261e081af075606bc1e083ad0266163c2c883c1056206641368367035e486429982b3045608b42a0816d03860a048af85050012188c1c58be50c7e191c328901922ba3e8c3d290ad1602316c49989f5140e23cc036933e98b714146268c5b173611a45c84c5b8a6615040b685050f162c0c5658b63171a)) (q (ReplayFast.packedGroup 6 0x12e42588f590e022cc494d85e1040a094c0e488130ff20c743a885bf0f790a2e59483b1060a14fc2a08b2305fe0cf41698a2e84ff104c20d841d1656416459641df963e077c55c819315f600ac0008b150a0a466c10a8b3504fe2cc42f082052146181c40b885b0516001c59986cf0c661d443cd873885172cc4182853f0a662cdc3b9875312f509fe10a91a483bf064c57d8001162a0c142a0853300ca080c0a3816d11be077c13f8217163d09fe59b83050a7e14cc5988773269d077e0ef827d832a2b4a0efc0070156039c57581df0bfa1e6c54e41df965617b456980270406073440a8fa500022c540e2858d16661254132846f14ca26845988f590515001e3cf83308003000428280070bda179c2f08b2b16662cc47a8916710362b4a003c0010b822c7c0ef8aeb05462cd4000800705aa2c8c28382d10a120b3c1a28b2704fe2b4c1e085a704a60a0459986610c5e2cc20efcaeb05462cd4000800705aa2c8c28382d10a120b3c1a2827f15a6077c18281c50b1e2ae40758b2d163e0f0437682b105660a0415c8236800f09fc5698007101a3ca400081f705762c9c18d88b11572465c3068b35163e0eec13e86e7056122c64588b1e91a306bc93548b1877609f411682aa86372cc4305844f232e013455c88b515d50aee13f8ad3000e204c3fc880d1e5200040fb82bb0636064457d8147157222d4575804d0546113c59a8b31163e18be1e083e38dce08b415942bb86d2001c4068f29000207dc2c7858d0a7a0ebc58f800915d60134151844f166a2cc43738f610d8e199c25982b98b7e4e1213fc1f70002001c4068f29104e205413f8b2b005e0ae415d8369015616442828509033200cc1dec15f02490aee59383bd03262bec31781df060a14fc2a0830116460b5415d80fb11621f4419d804d07c62baa317c5070a120d1416642b99036000213fc81710b600040fb81c505722b4c468827f164e098440d85070a0a459c598860b124e2cb431784130c6a18dc36a87510ea62ccc59b879920f518be2c685050c5d249e593858f0a0a10dc1fb8c27090e2cdc599828f1ead09fe15c8ad311a2205c42d81f70a0a09fc4938ab922ce10dc7f78b31184e0fec243860b166e172c2e68b330ea618cc36686cf0d862cd2493c5c500012346000803710372ae42e2c0e715d617060048b1e84ff0ae456981f7165a09fc01b85c084ff2cb4569881710b6163428285c51662182c13f84130c5f414c1fb427f8c6a18dc36686d50da61d4c58f8b33166a2cdc3cd85f704fe3da22e2c50522ce17060768ab88573205c42d88150fbe07dc282803d0b822cb415c8b3122ce451455c84130042012c15bcfc5056d170601e850526d21224598922f07ee182c59b84130ea618da15cc5051ea22ccc01e860b0daa18d431984130ea6309c59b42b783222bea003c00703ee141415c400183ee1414000881b101e0adc15cc5ed0bce17ac2f08b2b16662cdc5988f5115a646041298261163e2c9c379879f0eca1cd215bc0011036203c003d09d0056009c57d819115a5000659482d703ee14140038827101a000422781e11662170484e802f00422cac8b38ab8800307dc2828001009642748518ab90bda2cc48b38b2a800f0adc0038b1e856f0ae45938b2905ae14fc182854103be0c0c2e282b716463d7c1c78b1f0792270a15bc53f060a15040ef83032581001e15c8b2707922ca416b853f060a15040ef830303ee141c28481e1000e18bc59482d70a7e0c142a081df06060adc1c789c285732ca416b853f060a15040ef830303ee16442c785070a120da41b282cf16460cf415b82b9000e4c9a330c3d503be0c141b485910b1e141c284853f0a821984004836506062ca416783b105ae2c8c19e8a2e8cc3188c2f381f703922034794867b060a0da4283853f0a662bac330804d05462bec2278b3505a20b545918d43217a3a7c3b986eb0f6d22d601885090fab025c52a4661805607dc0e3880d1e52141c2848aeb009a113c16882d50c5f0b2c59145a785620a8c3758b3489570fcc589825d16090fce131825516650d2657f8147157d0c9e299921c822b04541938c6704ba31e2193c26704be369a08acc831b62096c702409fa5c63d02038c6070042081c20e90fe8013002492283c1035e01c4202832708ae3ddc2729309013e1bac08a82b109564cdc1d580c3122e433c9324327a48a01c42028009035e48642d683c1064e070c27592170b7a111468d805124d63fd491a821f095a1bac6df82b10756245c1be8a39251a489c28287d4864f49140388405001206bc90c85ad078206fc2b9809f0e024a6c766862f0102112c18a8f6b27260ff497d85fd22da0fcc3df4315a74e1ef204fc5731936045468d4071835e002490c92450b5a0f0419380710b62070c9028315274e15d42d3862f1156027c2c7939307560eb4205805d095e0d5c1a4832b1d76036c45a87730bee17fc04b810d0e2e312414788851345027e19380710b6222ac0d783c1248a16b40e18315274e15d42d39219075a027c08a8c5b035e0f0418a93a700120c9c03885b1038615d492285a70b5a18bc33083ad06561dcc455809f0dd61eec3cc83ab05620df438b9219268e481448b810d02be28e444281c5152e2a2426c8b89170122ae38085008cc3153c2cc805d1b7d18be09b83ac8b4f16b42c68eb88a5f) (q (ReplayFast.packedGroup 6 0x126c010827f102e3cac40a8fa5039a2cb40008b250456065c129858f0b1a141c28282b30de61b9c5998b350cf2179c8998d2b0c722cac2328eb2839b2c7c0008b25079e071458f86ff0002228459241c5963e0ab455c8021032e000459281c516621784103827f102e216c15c8413083a07345968ad301ce0adc5758b33051e0f1c1a783f30c0a182c15d8b1487e718cc1e8c7510e021ef21a7c6cd0d9e13fc2548b3485732cc455c8021040e09fc40b885b0bc22c7c1568001164a0d3c59682b9166a181c31a86370d9a1d441e887bc869f2ae4010820704fe205c42d85e1163e065c0008b2501da03ac5698aeb05022ccc36a8ff70c6a2c5430282bb84263cca15ccb3115720084103827f102a1f7c58f82ad032e000459285910a1214f42a086ed05722bac02480e700e62b4c0a283cf038606cc05e80b71f22084c8e342b9963e1bb45988ab90042081c13f881710b620543ef880d1e521784156819700022c940e2853d0a6612a487984ff0572112c243828f078e0acc1098b150096182c22780730c6e0b440a2875106650ae60cb825305710ab61568b1e857311942448d7f16550ab655c8021032e000459282ad079e0acc0fa822b042609fc5988b15102e216c2df8b2d1fee03b4599828115a50ade282841308362cac24383f4855b008436686f71666179c37e8b31040e09fc40b885b0dd61c0459a8b2d0c0e465213fc19704a6000459281cb0bd6178459b8375166109f630782b6832f126c58f827d0562065c58f86f70f5e2ccc15c826507e62b4c0ca8b2684fb065c3d4862e839b141413f4197893609f42f58b1f00022c940cb85c1157200841a7822b16620ab40e6881710b60aec317cb1f09360ac21a7c1970b822ae4010849b04fa17ac58f8001164a073440b885b069e2cc415682b505771b3415d45c189362c7c0008b2504520aaa0cbc197093609f438b8b1f0b1e07d431785c123661e82317c1f509360d3c58f45c1832e1e74599827d00022c942c68505166207ec1038b151572170457d862f006200dc5698b2b092a0994286846f136d18be0008b2500aa17267fa8b1e8b83141418dc50903bf059484c4197893609f458f8001164a170459882ad03be2ccc18d85c9165a1b543dc87510c5e26a43c58b27032e07ec1038b151572015401b8ff48c5f126c0008b25163e170459881df0b922cb43dc875116661b5418d82ad04fa0fcc1328b2715a600f40cb81fb040e2c5455c80551fe9065e2f58196857309f415c89a88b93126c94d8b1e8637077c5998001164a2c7c24d85c116620ab413e85eb165600bc2e487010f7e1d44317871f06361a1c5938683032f474c0cb45c996562ccc598858d0a0a14f42998b2d088a123c20b846914fe26bc1ef8a770cfa3e942e441df80022c9458f849b0b822cc40ef86f70f7e1ac43a8862f08ca1984595868780022c9458f849b055a09f42f5868b1f4a205444a90c30c6e2bec209841b0d0e2ae2345cf4f14be0f7c57d8ab908261a1e11481650115198658f86f70c5e1ac40ef8001164a126c156827d0bd617e424386ad165a199c59a86d30c662dfc44842ad8c16181c58a8b3504261bac1564197a18647d457d819715a518be24d8b1f03ea0ab22e0c76f25b5126e58f8001079e2c9213ec27d163e1bdc59b8001164a09f428287690f321cd213ec9ab07e62c9c599826504f90dd628385050be21dac39d431d8b22066218dcb2b005e2cc458f8001164a0f444cf853d0a6625a40e582290426205440b8ab908962c547d287df10b6106c305804b245a297c4da8073185e18d215cc505134e1c6c4d1400180022c7a15bc5070bde42020efc505005e009c5958f5115a500061ea849b00022c5415c8b3523362ae410180210c36077c59381c50b1e1634282853d056e0ec459480090dd612cc361929b0b7e197c333847704a60a3c3dd87bd1666071c3c387a10bce205c795868b08ca48bc83b42b780022c5415c8b3523362ae430d83050a0e14f429f8533056e199c2eb85ef0bee17e45988b370ee62cac22587530836298a15bc001162a0ae459a919b1572080c01081df164e07141f98b33038e267c4098815051e1fe441e87df0dd611dc59885c106361b54596887715d6012418e8629056d0c761ba833b0a0e142418e934305a20e9c145431b80022c5415c8b3523362ae40108203038e205c79585e70636170c34345c18a7a07140ef8b2707e6267c1478001162a0ae459a919b1572080c3758477166200840e388171e5620547d28b330a0a14cc3c58b370b820c6c8ba8465245e2cac225841b14c1170628286d50cfe2cb452f8b2b091248ba2d3c6670d89126e15c8b35068b1bac36343318f321dca15cc6b7066214f42c684b907aa00240ef8b270b22163c5948365076229241cc82b886630cc41a28ab90406264435d86b9132e0c6c37e8b3087771b3415943458662077c0008b1500aa46a430a8b31040a2c9c0e289910d72265c38086f7165a0fcc24d896915d6441c147433180022c5410b8b3103ea0854303831b0d9a1b4c3678b2d166614f429985bf09fa13fc243844a86372ae401090a3102e216c2f081df164e0c140e285050a8214cc31986350ea6104c20e841b166e2cb45958701184e41ac824803d090e2bec0b683f3051e051c47242bb8c6a1c0420e8b2c8573000458a858d0a7a) (ReplayFast.packedGroup 6 0x3aec8de4a778e8e3dc475d8fea94cb1d242b383292375298e28292e11e3d298678c86ac94ab15cc95d4a498c9615c48ef4a39a0aa27fa514c2a31af112862508fb089f741c427d4a17940e282624b849307ce402a42cc4e70e7d20c630f885880d301a4418831e884f18b42134a078d4e462a4fdc4e7118927d674b82ca8f3b1e743df43bb8776339a4d6c9ad0fb11b162e985d50d89270e30c861b0a9e1dc418149c18cfe3eca289c4f30a25239e2df87028943239c2a74401880212824dbc45d0cf126d68778aa89367488427e49af8b2616541b149a98da6380a405c4e31015269e18983b8934b164c24849a38d1e4592379c37f0de520862fa85ff0ee51f263e4882118e126862789284933f122414849999332267c6ae826718a5267e1318265192d26666578d7504c2397a4cbc291050e4b8492149959f322dea17bc2f705f22d9a4c8c6b91549239e02e853d0b32286495f4319863223ec47389ee9313454c70449799b5a353412a8e0092d31c243a7494f84aa36aa4a5cbf304aa2f8a4a2c5370a7218824a0cc471746051c63b49298efe0d9a493cdaf1902096c7014921a1be24846a8825d1a75248686f8263241524366f68c7704ce37da472c6730d95238e04d824e916312c477690890965076685d81d8914337b46d282551a892256672809118ed20ae59f8ad704b62c8240dc74b00320b0c38a47f58fea206a412c24b04921734415481ba6ea3d023e9c5ff21091e7e0be83648f3701b4490476b89c6426c741473789c625e4741473589c61b720ddc05101c2037c0dd8c548e4f035c438471f8ba63d9237cc35f104a0d92379c77f1e711aee27184d913111a2e37a93948d1304d475846879bea080c6a7439f849a422412581870b310e361c6868707320e7c4a24687a4fa250233ec53f1fad19868fc81b28843157c42f87ff2046108232bc05109521722319c6cf0d1118be2f2802907bd181636790028b93028406f45c5895213ea2e0c5fb04f647b4243827b111e3c0c110844c8397178410381ca84fb09f425845a98e4e1c52297c6a9032d126e2b383fa88db159c2a742e585ca153a235c5f50442195a1fac147121907960f2830287e7101c0b543c7871e0e4c4e0404f8ac6013a1dfc05b22350ef62ff8736877736041518e0686eb16a4358401f803e3d221a7c50925850ab6156852f17190d1e19d8ed2863710dc7f742db85b62e4a171cb03173614345c242db97361d4c5b142bb8f162e5a15cc58d0a0a410c447843509250ade283866d0bf6175a15ac5050a7a14cc97d83f5006e1132156c46b08d90a2e5c6878b1721073e2f581ce84ff083c8d442778f162afa0efc5050a1200d41de41c58a8214cc0c8816c82cb08947a341178a0a14f4299844b089a12248214001963e000458285070a12045c55c816504f209dc5698b27038a08741528b2503be0b342e2828a83bf045c55c8001160a059413c8ad304ee16442c785c506c907160008b0502ca09dc2c8858f0a0e14240ef81c5059a0b2c16d8364838b0004582816504ee2c9c591858f0b220d9c0ef827b166609e4569858d1e4a2cac24a846f13b2071419e89e7077e2ca20e2c58d1e4a12542c8858f06da282c0e287a083bf0004582816504f62ccc13b8b270b1e077c59b87a10f1625f40008b0502ca2c9408b8ab904f22b4c0fe8209162a2cc47ac80e715d5077e0008b0502ca09e413b8591038b4b8c0cc416580022c140b28f2f022e2ae40008b0502ca435457d801f03ea082c10e8221162a2c94598804b0c160714595841b1f8a1f6c79481e105a20b541a38b22838b00043fa8b0482cb045c0008b050a7e14cc59b8165038a08741108b2516621dcc3a9924716622ae429e85331656112c4fd41c580024bac582416580022c142c88165164a08740e28b310bea47346ac8198838b2bec0008b0502ca2c9410e8f031656143408b8ab90a7a14cc311841b08960f3c0e2914115a5071628289b30b1a02ac0598a770922125437c82b482cb045c55c8afb003e000458285050a8214cc182814702da05940fa820b04422c54598804b0c1617743a992331656223c20990f482cb045c55c814700022c142828f031656143447181fd04122c5483c8b30822f0004582821f022e4bac0008b05043e045c9718b370b1e1634282827904ee09ec59387a116661e2c0b28b3315a61634595849508de282a08bc001160a16440e28afb022e2c940008b05043e141429f853323da46e478185cb0bfe2cc45958b370ee614343a9899503fe46a458a411780022c1489d8001160a045c2c881c584f209dc0cc4165a086223c21b8492822f00d4282850902ca0492000c5050a12000459281c5022e077c57d4117855a00ac08b8b310bc207140008b2502ce2c7c11483cf0116104c15b8b1503f6182c13f881710b60eec31a42b7838a000459281670452022c1e781170b2214f42a0853323aa00dc22282b309ea469c0e182e303650ab61568b1f00022c940e2816700a2045c2998229079e315404580df23be0aca156c001164a071402880370b91065e01b92fa822f07140cb825300022c94282822f22ce2cac01785ed055a2bec1ba8b370a1a073c40a8fa50fa63e14209808b028a045a156c1c50a0a000418d8b24839b104c04541c59572073459681c501d62baa0e2cab9038a2c7c7ac8b1503f2)))) (q (q (ReplayFast.packedGroup 6 0x389a7fac48f217212427f9c55f10fd3fc689e85b6884f01bc213475b8ec21d6a7f7c6cf1c413f1e3a38fc69fd70f4c9894fd780d61daa37cc2430df13f4e28282a89f8b1ae450a4f738ffe3dca2dac4d90b69021e10c80869d13494c18d4b3b903e4842260cb3b1d1112f626084bc9e7f142479f4fb382824bda3cec81f0f39378e10a8de29a73083c69c4c25891a30922d4c77b0b51128609f84a094ef14fc53b49c18b4627024e1c747138519f62d7867c9b0b097c6c24afb8e8e2bea200c4e1080117062e09042884b15943e2442180da10920a6c42110fd007e0a68ff11d1a007a186c30d1bdd15ee44c884b07690d0e2be857b06853e8e6938e170a1a38aa7cdd0a9030126b62cf89ac808b01ec02245b58b3a02cc2da49259146249445184d910fa210482e4ee581ea3b949534f998b96436a4facfb113e9219643284709f2302cc34180f3253211d27c5c85f0ffe3ff2764d01d1fe52a3e02b8ec8903f207c466c3cd13e5207e0df83690372207c47f893f151e278a40fcf5703720df440f8a2706d223fc49f89ab02520e5c4664f858b62254649f926314551a16340868512a121664fd86e110b13e0602980571d953a267e98e889e933d245384f7f96862aec0768ad49eef208484248cd8d024b3c08e857d11990f0e19583c29ecb06fc47f4f618ba2174c3c2481f903e28b43d28a2a8713094c1c442e585ce0b9240fcf570ea20ebc3db88ff03720e041b4881e95570fac55540bb88b602ec2894f579eae1ecc4f94f579eae1ebc5154f5f9c1631ec0768bf49eaf06fc0dc8f56903f24fc40f89e29eaf23fc7a9d28f127d3d3e67680ed18713d26931892e97774a3c48e4ba5980e2e940748bba9e8f0a741518bd69063152c4184e5181ce3142636cc6d1a2603b46224c6d81d6039c6564c379ca231b40758c369ca3039c0768cdc981f303c72842e9816e3ab40c8910c82bb0ba40ae4875891614022efc0230bbd132e13a8874897b132c5458a99097a2a7a79fc1790b313cee7db854e9e43041c1634e519cae304420d8e5094eb3efc38a8e94898329d42604ee19dc231e2788c03503b53bd604588610ae2015c2224ee199ce03a47004eb98cda3ae432e4ed3802642aa125c3a1049521d604d88749d731dfc1cf4eb1850a025c8074e9b97e631e40768e009b2336446c04e99833205dc0e14e97842217d41e5c3cb23893a3e38492229d07059c8524e7b9a8e2fcc1038e029b1b36345f943cb8c2a468c03083ca849b094c12645038a9a140a6c6cd8d1c01324e72680ed192539d620985009cdf002472748cb80a6232a6c8cd911a8d396e2b38571111d0f2e02f83ca9ca717d479d4e3d861223ca717cb1716ba0b545aa434986922d726f1c031244919be33786c29bc3356474c4be589c22f926e3c199160a16441b04633805218ca44fc6010086076c15381dc8c67227c3194c0f9b8e394c20e8c0e9b8f105c20c8c129abb357472f415781fe055c0924dc39b8e39626aecd5d04b2370a6e8c5e1040e474c0e5408d811a441a236c50508d9099672c8d5b04ca32526e3cdc104b2356a6ddc673205934f60c58eb51a79368e20d8f369b3311bc1ef4d9183f22fca590cb2118f136360758ce69af705a40ac854e9ac32c1426282509ab316bc9a04d439fc206ca365c6170d9534f69658c96859f0d7438982ce9a771c2c1ac8b2a9a7300d48ea4d2f91860c02695c0c32399347601d80430929346e06e8f3f00b2037265ac1af03852bfe5bb8b690a1a2bfa043c0550062021a64dd3831c9d0fe620983f8992f062c2cc4c75882618d20ddc6ed095206ec159498f8ce6316a4c6c98f09c62632632cc650fc71f8c8bc4c67803a02d2632c0271f15316e13690a6906b10d478e480f901e428a220c6f108810bae8618835270d0576175854e810f0574043842f087e4d9a629c031235929ee26c8a7a83df172c0f74c47843e3c9242ac26901420d821efc02910aa0f7a613c2531de930962fc902a97df0b5c2274bcf83720382544c39715112a8647c830913992a06018819894b312a476349058a1a260a062c2530189238633a8f788983130454084d31521235e35c8aa0873329641cc8a3c91a7241403788e08f371e6c46b806f11a51e6e035879a951f04a40ba8a8e972f19b45c8c7cb069609425c4c4390b312e063e58f5296ff173c2ea86ac965719d43c2455f80da157c42f87ff16552cde1298e9f0f423f3c49042b184a60ac259ac5cf26952cce1498da696633d9c00c8ebb20692606036806b13012cb622b931c962b3aec58a4425884a3c82595cffb1e412ca63a582c10a392aae2768aab206107963a681e4964f230c8184b25872e24fa330c5af0cc12c8e77e914e96432fcc0738ce6963f1d4c70144dd82c213723a1c6951d2a100c845430b8e860c2c3ab4b15a16e0d92589c3912505219e36788668c67176c31945df8bbe4d8a0e5c021039518be237862e8b531d142d44b05802641fa090c56902412c0601e93688d7b13b435e49bf8b0e26fa57dc5d323ad1c760be871c95d7151c7c04ad380ca34e2302c6070c092ae67c6844c955715243a590069553061c22d8f82954f3d348f74aa58b5a1d3497e4a97894e153a54ac2a91d7d2a3e1c8811c951b0f9424b4a898726250a090c12101e1233e28288ce94ff413474b44a1830616bc3a484a094f3) (ReplayFast.packedGroup 6 0x26aa853c25325d528ce1298a32a14b094c9be509d84a64d3284dc25323d9120e1298482a11f4c944d5504fa09e26aa78dc2531e3542161299084a117094c94d4fcf84a63f3a551c253154513a627489aaa06f40dc4d55089a60626aa841c25321111c76129871ca103094c96a507f84a6434a7f6c2531fd9126624c89aa898b13144d54917922e26aa83dd2e9135541e698689aa9daf094c76b507384a644e232ec2530cb9417612990eca0b3495c4d5505384a6481a825c253237140fe12991cca07b094c8e8503584a644fa816d15f13553bb61298eec9f83094c7e0502b84a644da77fc2531dfd408e12990d48eab094c3aa501da1c626aa7fcc2531ff122f612988bc9cff094c73f42c584a60b123afc2530ebd3c0e1298f029dcf3b9c4d54ef984a63be235ac2530d693b0e1298ec29d2b3a544d546978d2e26aa34ac69513550a1614289aa84f709ec4d541d183a226aa0eec25303b90a0e14189aa86ff0dfc4d5427184e226aa13cc27913550a0614089aa84eb09d44d540c3818626aa05ec0bd135509ce13989aa84d309a44d5426f84de26aa136c26d1355091612289aa848f091c4d540b7816e26aa0ebc25303ad0aae12982aa8493094c12442a7854e26aa350c6a113551ac612986b08d67094c359424f84a6093a148c29113551a9e35389aa8d4b1a944d541d383a626aa34dc69b13550a1e14389aa8d5b094c356436184a60d82121c24313553ce679c89aa8d531aa44d55017827e4ae2569cad31355403e0df87bea0073dc43b94f2f80022cf412a8b069a9f353c24591429713112427887bc870b094c5c441d580ce26ac801826103aa2c1c1c280ab1e5d40264bb897b0016247a801c06713560e1405581d5167a3cbe8708b7b237e3ae20eac0671e5e07527f9ce231282096c6d281471a3d388e5d1825b17c5321e12e8da8963f3fcc71141d5870a019c89b914103aa47441ea811483ab019c0ea8011001e075c2e785cd070a44dc7de877f163e0b2c1d091f2963f1dfc03391d8932f43649008997190d291e523900304ba382458f8deca00736d46d287531b5d3fce12e8dae9fdf09746d94fd791da0dbc47e4f93828e080c8e780729dd719cc2eb4ed591860c0a6a0cc110da6304a523ce23148e37da4a9c9531aea09546ed495384c609746a0426584ca254c131826718a1353e7018d4f04c6388a6d5ce231c06099c6404d9984ba36aa5c4d1d11b312c46775828e95fb151c2a080591ece3b5400c439d873a252254fc54f1ab206ac754490fa356243a54cc5750ee5108e5a0842315f92a4e8f191210a492a461a78b88906320c422649539ade098465546858d0a254a4b1cb0f162216624a9c9630d06254a261ca911526130c2668a989523133c26d84e315212a4e54f84d915251a7e34f89aa93a33ed44e84289851224844d546f38de626aa598cb31110d3e1e2e591229e471334035c06b26f5366e421884b01c63cc499681a29b3344dc0ea803b02292f967968ef30e261e82508ca1124c624d21bec37d13550c461ca8f22803f04ac188801e948f1d4c715486b87aa24821c3c41718390a361c389aa822b045414689aa8b7321ac2dc4a4584e20a0c1af4a43948e290c1ec8a44851f0a3c62489aa96632134537469d80761f4c9639090861f1a7418744df89be3fcc1914b2da55a4a4c74f414d80da0c8c26f814c964f42bc7c68f6a82a3210c42581511e624612569c0c31f0d2ab65458e1d1c461b447124a8b95161b543698e2895173fbc70f4a7b8b7e22aa520cad31b363e4c5e9499784b6347c2868daa932b1164249496584b636a229ac0a121123b0c2cc435b86b614d24a6c99512410abe03382ae830f061c1218928904300440818d2e8f37033c3cd41e98c7e447a031c1e900c5202e2f28d9889af163c2c490cb1f7d019e03387a70382202a233c403047607b48414383801624fa1b9c5691e4a44948819360861f139459642fd94f60bf2033c1c100ce135a17ecbe51516135454c42a5817a4a1a0ced0af164d019e5108a2d10160c3c033859f08ce4402033c2fd0f62289c2cf910110f6038c09480cf033a05cc0b885830b020e841e987b1015e0cec44387f110fa2674420838304a60ebc2718fd7200648ac03380ab06e6287448b812302362084152897e9043159c3a489971042076c77780191662090c920828c86e70dcc506491b819e138c9bf90028aff030c2bf480b9456288400584d685fb07044e982fd14411f3649f8791836a23fa17ec2fd09af06dc49f43738b36135c33f879108e20dcc1ee87cc85fb0bf43d88a2d0b3e202a41cc1bd11f91f164e489d885fb06dc17e8aad037a0bf4558891b1482156c3ec887b01c62592212c0c32012457a17ec1b71442403c41c830f00161094894894d0aca0bf43e2912712a5403e005892a884b156489487d910fe10944984965a11e2592804c6a120ad20e60de81b7144228ac005893d11aa24dc41c892a97032e0412850078daa380a7dcc0791f71400e27180f49663074c0e88b309ff73fec2a5840d03013fee43884b90b2a350a546c4f115193f1e2b88fc69fef49a44b0480b9016289a3adc75b266521ae2ce886a9c4f16542488285091d267e243899e82ab05542a746f9830e005c37c4dfb8186457c981803f050d288e009800f249918ae315897b256a288a6aacdfb1aaa)) (q (ReplayFast.packedGroup 6 0x15860a580c3032202fc0e087af0f52207c1fd83390ac11686155824d0511158639c8319145a15841b884ab12e2482437b86ef1aa915860458e37180a38fc4828d288297030c0c884f3038216ac0a544ab8e7215820a5d1130cb212ac49782ab0b5613cc2d08f03103e052a497c5ab09e6064488986590186207c37e8d2b0297052c1444845960e1ff659e8263169512ae40f80c30b5613cc0c891130cb216342478f030ffa12ac0008b7104b22c2a3fec0c303820aac0a546599ea21bbc222853d0b43112422288610a92232a2b0c3710ac248246ab45618f0e0dc413192091c95132658d8b1d0f162c5a15dc58f0b1a211415d8b6e825313cc2d590831fea04a404d803d049a17341b081c10a661424282801907f6052c37e8fb90555052e2d5809b09e6420c7fa803d13be0d8429981b901c209342e687af0a0a0fec29e853f0a8207040df85d10ebe42e440f87031342196469588ed06320ce44e88af0825313cc84184930dee1ecc4dc80a50cda197434c93070b5602847fa87af103e06fc6e381b9021a0e447708371099229c448489490ac204a40a587fd10e6168453544c987ca27a449789e5099223ba458d083116212d429e840d1b7e14d2540c4b1096e06bc4d74a7798ee33940748df29413014485449d98722276401249fd8dca4c224efd08306c214f445849d987fe2ee24ebc0bd03a20a4247ac8f51c3d2746075920e87230e447a749ada0022a0404249a7a4264952476cbfd11da2f2a47ac2631a9923b61318bf28c77102c31d901e919b1aa424b48c7812e016c00c48999ece0d9a437cab3156a1662422cb951726166241bcb4716921662402c60f1dd51e4611193568ce31d2454c44a3894619c23c7c7751d9202123bac051151d149e071887b101221bc85985271fb1167e2cc861f08c2175a2c1c32d153115fe09f8f208113104c044457b8b5e405a294c41b082e301a1ffc0e917450e46075911487071a1c1038d44870321b4909437d89b6289a1b4c16b038503c6282856701e235621a6cf190bf21aca1a1c56711663db2077c0ef103e288208ed35b092903be4668343069a24fc1b4811d01de167c589857b076a419c47688451b3620142ab837d133a031c06a858311e2439c47a8ea311e503be08e80ef11fa0d0c1a6893f06d215ea08ec0ef145a0d0c1b49015069a24fc3ec85291d1a167c1a18369076a04744228583133a1e3c38b91e114390d0e1a68b2481df0d3449f839701de0da41da884b1e623a3450e40ef869a24fc1b480ef13620e5c1da884b113223fa077c383144e0e041a6893f06860da44ef839102ea03ba1c1c34320810d360da88ff069a4a5c443884d07060e2698d89e2869b066c1a18a2b145a0d340c9852087070e045168383036a05dc2d7819b068628ac47f8a0d069a156c94b88c90a0a159c43f8a77071203c442f87751fa6166450a845b1ab20ffc0c991e322260f5c4ff84cd1e1d0e261b4855b135a1c5c9454383870228b4492837c86870e0c7a98369118e15644e88a2702ee1e441c491c90772212c798832311463df4266834313b627744eb830f13b10d0e463836907120a341dc884b1e6215642db8843106e0d0a1c4c383118e0da47da81770f220ebc1c48369118e15644e88a2713c2269c2ac85b71efa3a4426686a10afe284a3c8c38306d2231c2ac89d1144e0e041dc884b1e624a5c19185b71efa27f474884cd200a284a1c1c7910705231e1c181b5254903c609180f0869b24fc1a688c7036e27ca4d3c887109a4662463c9e3036a12841b4838f134e466442188c720ce20dc50d83430519269e1c78369224512862a9855b11ed0d3649f834d134e12840da836911fe274c18483931d4d269e1b489cb06f60e040da89eb1436447c47b434d943a0df41a684a186f627ca1a6c93f1ffe3a344438381036a06543a4884d06d20ee4182851d069a04fc1d18b29075e1fc47d880c7103e23fc4d38a8512fe27fc0f288190ae212843dd800709e228227ffcfb1018e3ffc50651238b36419a88fc3091f6b3ed494b46df8dbe36ea88dc77f07021e7a88acced01ce31fa880c673049d43fe2fa8f1b210a045287ac5fb0d59321e6fe8c871c1d3e5e2fd8b348bcb17947cb50ef892e12442fd84590d5943b67b8846c9d53197475450e98c42175a872d02b092d40e69ad848e83fb07f46c04f698e8a1d1c7df8e950f41238e2ba8a991d1640e2129c25311c52c461298b10966b094c7b44a4584a62cd234ec2530d3926ae52289aa830f061c4d5453584a614d24a6c2531299438e93c89aaa1bf094c87442a5854a26aa1adc25306b515fe2bf89aaa16f42dc4d54a17942e26aa586cb0d1355389e71389aa884b10944d550dba1ca26aa060c0c1135537ee6fd89aa933f267c4d546f98df226aa511ca231355435693089aa80cf019c4d5502784a6409a7bbc2531eed434e12992b085d30ba44d540bb817626aa53aca751355430e12991dc9d73094c75c424b84a6092a85dc253236d42be12991ca9b8f094c6e34b7f84a62dfa6b0cd6113552c5658a89aa8e871d0c4d54a07940e26aa530c25314c126e612989b883b3094c0ec45138a2626aa458c25311611f4e12987d2904b094c412439f84a60e7a3fac2530fe914be29789aaa15b094c9824f4384a63d0a1bac25306e93c161298f04a157094c9c546918d22) (q (ReplayFast.packedGroup 6 0x1c742bd90b6825f0ebc81d87ae8257007c09f80ef0e920ca43d18b2903ca3bbc516837107b904a647f8a1512fe156c79140c986463a342dd84bb099a2804507812913ed007e4e987af0192007c5158555127d007e1d787af019206d42608559145623fc85a839302560edc1858843108e212c417885d0ffe3cc416c87590fb2177400f40c993a61ebc0a6814f025e06d406487af0f46053499c85b7110e2134183883103610c1e443884d025e06d406487af0f4628b43e692cf036313a426f412f81921ebc3d1814d26720ebc2d880ef094206c42db810d110e3a6442680c3106228b43e692ce81931e8c3d7814d2672032425085b7110e213453788fe81931ebc0a681b5143a283449f84df0aa63a341ca812f113621ec43e830701c621044bf80c914aa28e20a6c7a30f5e05344e98a2d08a623fa0d8ca2d0f5e23fc2ad81b1252d05be2d883af1d3202ac96b414d8f5e1e8c07781b5029a274c51689ff127e137c097855706460e5443d889b01c64b3c743816f09d2496a0a6c1b5029a1ebc18884df93a624fc50a839514cd0c4632585670b5a10142768ac70d7a0564876414d8f5e053480d873123c228948f8810d07ae27fc26f88fe829b1ebc0a6814f8aa628720a6c7a30f5e4ce42e785cd0b6e21ec43e887f110e038c4208873133a1ffc426814d0c061c5c3b4931710b2274c50e8a2d137a3c0408680c913c624fc26281b5141a23fc2d98309025625fc0a782a700ca4b620a6c7a30f5e4ce42db8699110e2134300885907ae1e8c4e987af267216dc443884d10fe1ffc43e8873108221ec07180ef143a144408680c9127e06d40bb88ff205a0c240958719029a28340a7897f13fe0194153857122620a4450a80ab1d4903261888f551d0e4b9c4f180c9015e2832301c7a30f5e4ce42db8699110e213443f87ff0c86180c45881d313a625fc18387190d3522c63d18887109a21664188a2d259e274c3e6c3090d370e543e646998f5e1a6434d8a2d124a2832418c4151459208604d824c8f5f1ebc51043dd82ee2c540e983dc8f5f06e43d7895081ab035450a47fd81c64a9c47f449d85122d3424e47f3a5564444144436b86e20dac4f045598ab6156447d452d86123e82293c7e920fa1faa25fcf2f218a109224ed0b9013609341b085cd0ffa421458343dd854e1a4414489d71f3503262c08171019202c41ee8e84819303243f9445396624a5a0d0cfe91415035622984bf072e035429381a3034214b424e46398d7a14142b29031154a1d2c555863923bd1ece861886084af095c632479b802e20821adc35d06b5109e270842687ff03ac1ff478f83fe2fba146c28d15a50dfe01792cc8497092c033418786fe061a3c1c03b1d61086610c8e828dcb438414346cb8e1a175a35fcead0b311a3e8c88a948cb32cdc81b463b89b63e42174c0bd05d118163528a748b431afc31d429196f60a4226ac4d51dc9158609982868a270eb481444f392962f2a212c001167a09745a54381867e0d046f4433385420a6c5eb40bb837202ea12cc2bf0665052e87081338dee0a3a05dc0bb037e13cc22b881f0266231428984910dee1b841c0935b21c104ce2798457103e04cc25a86eb0dc23a74274875f26b62482099c09709e6109412c845726d6486409986eb0dc21b944638e9d029613a49ad8234884b13cc2b58ea3080a27f4226926b10b10e0627985ab1161096622b878e82530f941c09112817704a405d87a90f6629ca094c7a90f5e02ec4b38ab1037e2eea05dc7b301c21ebc279881f0b5606fc0a581290d4202ec0618425054e275c2de8513052227642c68459044e083c11188e714ee1b2c26088cb10420062094c129037e052c070881f0ac2168406882588b43158409481bf0296038440f895b01a609622b0c7b306e227ca255c0b90151096666d8ce70dd61bdc6808cff04b232f410582971999120e08a907321c1107e20f895885ef3c949af90e48403030c3508496829716f4279814b09061a8424b8f25103e13cc241842502961a8424b80410a26116405d84e9037207043d784650d9a0a4414786fd0dd60384128856105ee0ce4100831909562e942d08e4319f203a464845a18c1607ec2f081cb102e168442d8c748b4307ec4c2879b083a33da17bc58d103e16ac0f5883105ee230c4d782f516cd08062d086051766331c660841d040118163028b9d01d22f4a302c0eb1ca116865ea8cc301d635b2100ccb9198a2ecc10086048ac3052c24186a1103e13cc21284970082022c8a48a8d12d912ae62c8ccb01d2363a241c14b09e6207c24186590b42207c279814b090612ac0c481c10f5e1ea437b86ef0d1e022c18c833917e215841c1837112f91a3e40f86f721c21bbc27987830d1e31544dc468f8902207c37b90e10dde1a3c34c84f30b56113429e84071e9a3e0c55147838892111402b91488b43207c279814b0906168432cc493210631222d0c4f3103e052c24184ab031216ac37b90e1167a14d477044ab960a06640be90570dee437a241cf0321c9052e061935f0296062c0618191017207043d4881f0b5612ac28291fb2542120c61286590f06168232cc70b103e2cac48245619302234a255c14b0116030c0e087af0f52207c2b086990cb224bc18c8a2d0956301471f89830e363b7a497c7af0f521ce2482c2ab051119660e087af0671) (ReplayFast.packedGroup 6 0x3c6c110806705650a0e049880a83b314f4299819103b2479413c935508950766862803b03b2163c2c685070a7a14cc141844b088e404c32785f50806084484282710cf20dec87984a9179d0dee05b8306850707642998e6d06f60a0c862803b0a1202dc00c923b24e2108c2c787a10a0a2d2c5a98a1a86f716940ca84be83b3142429983b503b200ec9af90850bea48ec1a541d9876a0dec27784f10b1a141c29e8533092a309c815803508963c6c201865103b21a4c1e687be83b317ec1ee8001056e19b432081d8882b00041eecad504b62cf21dac5910b1a030c24a80ef04e61a5c13d902d007e164481685070a0a142429e85331bf604942018e9286f7163429e8533091e1244223844520960a120f6c1b700ce197406a41d587aa0ed403381d506f619720eac3b5082a07543d5915683ab0f4c20a8067076a19b429486af0f4e0f742f785f709be41748e08511031206f43ca83c50aa2093c878810303aa08ec0f6846720010756033914309aa0754229897a8aa3003c00b80a718d20492294c7ab082b1054033451d921e0822288d273255a06642c890ac876b0ed403383d507ba03bc24183d307ba0f5407780670dca42748218997140602cc0de85fb0a21002e48888db0016244a288c1dd11ee00d44a0450f86de22fa26fc0671312450c3a983d309ab31dc6f682611a89133670082611a99114e1028c4a882b007c35843dda18a42e41dcc1b701a90ed63cc80670d6229143d891208767309c81c420984124e6a1d7c6d30769035603380ef07aa0e2400f83d303820ebc8a888a10dca3cbc584818b07460354358848b076625e21dacdb30736381a1d9ca2709c6288206ac3d500ce1e9c3ca86a3256e00c47f580d520110e8e78c83a314c10ebe3728f2f161217bc0c58f1921560e8e357879506690e6e12a8d5286ab0bc43a7435386aa0d4c19a4395817e0d2a1c4c3d5079a0a221a5c0b900310c8e6718cdf0da633720b7c6d50da605ba190d35b00cd0c4e20e85291c810476841806902390c462e69084861f1aec51384db130d0c2e4658082860f150429e8509238d0b668f487b484c7370c16c825d04c634fa16ccdd504aa35ba13fcde3244a00d414741d78f2a29820b7ccb31cc609846bb40d181a2034c4ad4151a1060d5c099414f92a635720a6c66d0bf61aca099d08315460d2c124412fa6ba075c0088f7482532ccc6fe40d5a2fe08245e540699372003c51d401f803e06dc7ab8a2100d20322035c06d09a901a63d8801f93e601ac3d780c90f4601ac49f812f0f5e28b40998a0d01aa05343d78133141a136409488870fe2213443d80e30ea2007c1688397019e03d403487fd00ca27fc2ba8bde829b1ebc0998a0d09b204a444387f1109a21ec0718751003e0b440a684ed13fe0e5c034c0cf128e48ac07a83b7254e427c0b88173016201a20a6ca0d01aa1eba099c7af0252221c426806b073613a459292ce8253228c1918e8d252e28344ff8a1d259223fa064c321127d01ae1d787af0b6204a43dc806b060a007c0da87af0e92053406481331f62147415f80c722564de413f87ef11020c8c4ff4133803e0534326812900d60c141d787af0b6204cc7458a650aa24ce42db8887109a0e245164133819204a40da87af0e2e04cc25093390b6e21f44438873109a287428783d714920e244f08c4d25ea13a45054133803e053406485a1025201ac182813f02ee06d42d787af01de141431c87290e62175c22e8599165627fc19188870fe223fc3a485b1075e05bc96b8a851e5a048c08d80ab018e054418040c9803e05343a4812900d605dc2d783af0f5e16c4077814f07160e8c16c83b510963cc47468a1d0a0a299406487cb1a761662064c7af0b6204a41d7814d003e03bc0358749029e0e2c1d182d9076a212c7988e8d143a29942b3864d060a04fc0bb81b5026644240c891e3196a0324180936d1e160a9c44f8015002e031411b8fe71359032628288a3027e06d42d781e316ce0324889855b11e504ce3d785b102520ebc0a6801f01de01ac3a4814f07160e8c16c83b510963cc47468a1d14ca0c1409f817703323cb4099830085b328b41b689e28267007c09f817701de06d40a6806b0e92053c92283a3071604a418285af075e1ebc2d8810d0266054408d84a12672419c2db88870fe2287444287171f9206c4069827f91fe2a144ff41b194260db44ed415183c6006409280a90a0a159c53287290e62164c2cf4133807e04cc372414f860a04fc84981e51dde0c0c88385c9029e0544153820b0295054608a86e50dea09fc74d414f8762053c08a86e50dea09fc7af414f854e1bdc635414d80d625fc0da831311fd04ae1d88e0a825301ac0da92a5208101ae0a687af025201ac1db884b1e62228c1918e8d141a27fc1878a1c80d706d447f814d0f5e04ac2ac801f025204fc0bb80ef07160e3c84989e3018e03641d990f1141a0afc16084d90b6a01ac4bf85a107b905363d7812b075e40ea095c7a30f5e007c0da8129027e23fc516855b0fb2221c42687f1076e10541c584e92126283406384d9150a03d403589ff00ca4ddc4bf4129942a007c09f8177036a16bc1d787af0b6203bc26680d302a223fc09483b70772156c1c5838f0b76424c53f89e3110e1fc40798a85015627fc095812f21e2446c74c82c10b92435c28285651006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7208bc5910b1a045a049d07304f500760ec85070a0a142429f8541003a024c01f81251de60b2c0c9819102be07844448351060507862c8858f0b1a1e7c1768009022f02a4183409381de024c28280c1111e0c7413c8117210a2bfc2e6825d18b60002049c01d0a0a0304447850901260b8c0668f0b255a045e3e9827881271414060888f0b1a142401f81250322057c0df849515ca2b2c07688ab17190076077801d16b20ae42c88b71012600040cc8889163607fc0ec8b6305aa09a428280c1111e2e1481185b30bd21c1c08b833b22b620b43e7881d111a078432f82c515ed07fe283860d0c162e645c985f51009078658d804d03c207d48534117a06a3bfc5cc82a315ed024e5b88b5903b22d8c57285050182223c5c2858d092a16442c7853d047a045c1a0836700ce290c1d88b7d14f6002415684b3171a292c5278417098e2e4c37e8a50803b163428280c1111e0ae424a85910b1e00741058889000203bc1b38117063a4b8c3d081ff01260a0c13f82768507198c5b48b5708460d04291427784164b8c4448001005211bc26f8abf14162ddc0ec80c10e3609dc30a86fd08d509de29f85330ee62dbc20d8a7c83ff1414060888f05050076201819303fe100c29f854103b20c042c685050182223c15c84950b22163c16d826900020d9c13b87a1003a0a0e56f8add15b20f341a08a4c84ef019c01f80c10a0a14249718125054e06d40df83a5071a0bf42808b78803b163c2c8826906ce000429f854103b20c042c685050182223c24a87a1003a09dc5b485b516bd09de29f8541060200a423784df1c5e28da00ec58f0b2209a41b385050182223c0ec80010f420a0c22984c904ee108c14b801d0b2209a400080c10836106426f82bb16d62dd411086ff1ca50b6e201853f0a820764180858d0a0a030444782b9092a163c16d8321079e408c16a87a107b6099c5b4846f138d0f6e28280c1111e2b7c1e68a3707b228d20ffc4030b1a1414060888f057212542c79229043e4b8c3d090a703b248a410f846725c61414060888f0b22163c134800106ce0a0c1ed83d903fe137c56c83cd0682294a0ffd2e30a0a03044478e6d03fd137e0498f070fc21f9c78a8f2b18e217941a0878b16b5119e97185050182223c5b48e6d0ab1100e15c831d81de0c721e7cadb04ce2d72190cb5504ce2b6216dcb1704ce2b4215cc5910b1e00ec15c926701de0d9c1b188890136002418342b983220b6c000827900761414060888f057241fc17142b984f203bc12e82b885b709e401d888901363e3c77f85cd21360c1a15cc27900761414060888f20fe2bfa0ecc1d904f208741e782aa856f00b42ef936510a1076607785050a120c7401f882881830764060935b01de137a060c1d901823c9212fc53d0a7e119a060c2db0f0e076428290430c02141c29e853f0a660c840608221043e113427884ef0e7a1c143df41178a522dc412f8adc818303bc2d082b7022e07642829043018208e406182b881831634284843700f2030424942b7822e07640218505208616442838509056e1a5c20182390102049481642b783b20b6c3c3853d0a7e0f742db8f5d0b3e0ada190c32103b116ce57482671735167e3708620822f0764190850503b2410c29e85330422083c22684f105b61e1c30081170a0e141429f873d0b06403a08bc211041e045c2c883b50a0a0764021931885b703bc16d859f03b2141430085070eca1cea2cfc2db03b21414821858d0a1214cc2d985c10b3e1aa424980c11f7249c22cfc1d90086141482190230b3d170616d81d90a0a180454d45b385b614140ec904309de13c4272843709121c5c02185090b6604340928a27036a1b1c07085c10b7716ec57345c191ae22144da45bb959a039c57c45b383b24d6c28290430b2240b216dc1d926b6076416d84df8086141482185910a1220a481642db89be0b6c2d0850503b2410c2c684370186124a26fc5b305b6163c3d085a1022e137a16dc1d926b614f429985b303b214148218487089a3d4416d80430a1216ec040834f024a245a2ddcf2503b116de29e85050a6607642e08f0307ba190415b45b383b210d428290430a0e4d6c79286410186285a1eec505000210947a883dc8b3f3c0c2c885090a66066458284891f72006226fc0670a0a0764821858d0a7e14cc26f42db83b2167c9ad8505208616442c78f3905b62cf459c8b4b04e600041b3834113c10b6e28290430b1e3ce42c8853d0a7e14cc2e0827904d22dc45ac82b900020d9c3b982db0682296a2d0d35b03b1167e0ec935b0cf6019c2c787a10a0a0764821858d0a7e14cc06184df8572124c586877309de1efa13bc277159d0a0e26f8b6905062b7226fc53f0a820c042cf85a10f1616d426f8ad90b662b422dacb57163216ce1a082d5146116865c384df15d1167e56d84df16bd156629f8541060214cc3b98b8716be2d5c58c8b830f160b543a98a3e83ff14fc299877316d22ddc5ae8b6f15ba2c5c237875303fe262a2aacad5167a099c5a54551842240fa294c25d04b62b9226fc02908de361431744bf816e0062233c62122b9114e1e6846f08472e1c3c58b68879b2b743c58ae883bf02a400c41d983b216440ef83b581de06620efc58f0a0e1414284853d0a6600fc09281df0896404c32785f50ca2077439d80670326403c3a187a086f7) (ReplayFast.packedGroup 6 0xa9c3dc86370ea21ef43e6c4bb16751ee607780970826106c72a8489007a0fdc4d385008f5f01c438080ef05560f5415982151b260a5c1508c9b1b891e0e70281c79cbe3d646c9407181de071c72f8071182a007c3d68e04838f03bc72c86d30799060e07781c71abd01c607782ab1abe38140c180710c6b3d646c980ef05560a84737407181de396435b8e5f1cc21784038418381de381431a878316e60aac5b88eff0d6e0284841936b030614d23c1c0ef05563d646c986b3852e371231ac0ef1abe008472c86b71cbe39842f08607040e107431a880f11210aae07782ab1c091a3607781cb1022397c5808e54810f021c71d42ab81de0aac67f87af0d650aae0778783182a0f5467f82ab042a1a323c1c06501de33fc35987830f5f09b414e8dc48f0703bc60a8cff07aa03ac8458e588d6703bc67f87830d651eb611687ab87aa0aca3cec1f50f411e0e0778c990f0603bc148879d042a1e861ea8ecc8f3b03bc346478b87aa422a3c2c3d505551e0e0738c148d97104c82446b381de33fc64c80e91cb11a361518d928a7f17c436544fb9e3a410c35e8f6a89ef27ec82b8ebe80c303bc03090230dca19b43cc8fed0dea17dc35981932382420c24e8ed71fea1c2c28d92d2850703bc14140618f3203bc030902321721ac47f68b091e5e12143349250833303bc2838f2f0cda175a030c0ef204617dc37a879921722c24797853f0d6613ec24685d303321d743b3806110da13da0ccc0ef0f32408c85c8b091e5e14fc27d85d3224101862e9819903ce018229fc6690cd6494227dc0ef20461e6485c8f2f161217dc359848524a21c2c2eb44f7a4264b4a235c53f08d512f67978c96896b12d434981d50d2a19b4346818b22963c6425e80ef05623cba25ec53d0cce1e0c06084fa896b431427b84bd037219a4333866b096a1e942d88a11099e0f3227bc695031613da25ec6930cd61a54333868d0b9a12f482f90850316130c27bc0ef0cd619b4334896309ee2cbc78c44f781de467225ed0c509ee1a4c34686690cd6173434a866d097a0bf40c583a312c6095400044f781de1a4c34686690cd6173434a866d097a0bf45b58c96896b12d4258818b143112f607785ab0b5a13dc25e908523b51d660778ce68e9f1bb4159474381de2532399c0ef0f4112762c8817d0265119e077849c87070e0c233473180621f52394c2231e210bfe23f84a28497092c17f471d9df24d6c68e84950136414a38cc5430c3222ca382c5d30b9e3efc79c46ff9c0226a470346f78b7e360a35ec53920c11aee5458e1f1dda03a467846a38cda1a6c7a18e8a8d3717dc34c4185802e420c0998ec3030a166234cc66d0d5919e65568a268ce327541b789f0870f0e1c60d8e65083639a21c3c38718321074733438788320e1a331c09b06c119360a880668c971cac39985d68c8737dc1018d508c73099c5d146158b9a42ba301cdad04ba38022f4c25d1a3d179608a8289007641fc87f8a468b8b025c68d45c18b6e2c7c12e86d51b5916de8038e008b6b3824715825d1b69149661c8cd904b6339a13fcdad04b631fa0f7c1ef215d066637786e124f6268a005c27f07721e9c3d6806720e616d41ea80ef07a606f40db819926b6309c2928997001a00d40058ff31b7e2c821d0cdfd12ca31ea13fc06704fe007c5bf427f8772019c613801120e603bc16682cb074209fc03480668b6b408c3868799262e4d6c54945b3931a133c51343b98772019c2da80670b4219b41ea80ef217216ca2dac35d154516ce8e08193073d16861ea80ef05120a4404d80670b3f21145a683608ab300d461345298ace4c52291c3291e19137e2d68a9689b31b543678e46899b0f1c48444c98ab63dea235c53d0a0e43a2234ccab19521b3c6564467981245fc5e644538e9245bc2b393151e490cae195867088474e4453644038a0a40ba1edc17d14f10f3e1e78f2486034e3418043cf8ca2223a1e6c01f144d0f2604d8ef91f9e325a16ec6c1155904be16e820d025d0d2607787d302290c860bd846118d10bb6394873121da103c2eb42e3850e2e5c148406180c2017c9b981ea85b730844338c1e858b3a7c5f242bb89161ac215ccca3193e1b3c65042ad91ea3802141c4cd18fd09fe939879e84c300ec813425f8efe3f3a0ffc7930f0907f63d9848d1de9078676790232559076626c80f70fde220445141b3836627d42bf41c581de32320cacbf303fa37b20c9cad5167a098458340938186125200ec5050a1248fa003c3d5012609e49aa8093032a024c0ec81c50a0a024c13c91e5003a0304447858d0322064c003825d00021694845848e800f024c0c891e5003a001c0ec85050182223c5c28b6317262b2c581841b028e242a0c9c00703b21414060888f16d22afc1a48b6f0836242a049c59103c2207c0cc85050182223c003801d0326024c08bc21f0565024e01f81ff0a0a03044478007003a064c2c684951406024c08b85c505620acc13481d30416097a08bc01d0a0a03044478007032609dc9c4811684ef082c15941ff8a0a03044478007003a064c11082b283c30304282888f003a001c2c684951406024c28081938a0a163424a8a030e02024e1568adf15ca11a4570401d81de1644049924a800f007437b8193003a09ec1e4853f0a66076478d80070ee61e720c9c193003a164492541938126)) (q (ReplayFast.packedGroup 6 0x3bc86a48b181de324a455c0ef1cf522860778b20913703bc74c489181de4802446c0ef1ac122260778fbc910b03bc4d7487981de2662439c0ef12510456077811490d703bc9c2486781de25e242ec0ef26d921660778e608cb303bc32c429181de0a4242ac0ef2111213e077899a909703bc939483981de21e2418c0ef20f120be0779062905b03bc8e0482981de2c2240fc0ef169920760779142901f03bc8a8480b81de35223fec0ef20511fde07790d88eab03bc3aa46e581de1b923f3c0ef16091f860778f168fbf03bc75e47d981de2c5a3eac0ef1cb91f3e0778dfe8f9b03bc67e47c581de2dd23dcc0ef1c0d1ec60778c16851f03bc147428981de0a223d7c0ef1a451e5e0778b3c8f1f03bc59f478b81de2db23c1c0ef16d51d3e0778e4c8ddb03bc55f46e781de2d92143c0ef050d0d96077836486c703bc1b146bb81de379a359c0ef18191a760778e568d1b03bc609465781de380a31cc0ef1c1118d60778d808c5703bc6a3461581de3802306c0ef192917a60778ba68a1f03bc6ad44a181de304224ec0ef1b150fd60778e38877b03bc63c438581de2fca1b7c0ef18750d9e077836686bf03bc1af435b81de3702192c0ef1b4d03560778bbc814b03bc6f6400b80c2019c0be80a503c203bc033806102fa02941fa935b00160f4c1e2890d037a06dc064803f1cfe408c2fa80d5135e224c24a8589003e0f347e082d923e23edc1928dab1906383c6f586bb1fee0b4c83b88eb138e019424e41a18f6215c417e40d5807e040c092835b0fe903260778fae814b03bc03381d520e63eb4613400b81de045400583c5271d018651081b700c21e9c064406180ce06841ea806126b6029486281910fa61a741e68681000a0dbc7d189dc814b01841ea81b7037a019c1e68681014a00141b78fd7125a493c3e240a581de019c1e68681003e4d6c7ae907316fe2a4c1de84a1132e143c4ee406181de0e140db81bd07a60f5403380d50e86063c782866d03aa064c8e0800f014a2c1400f8061219e42ac45e87f6870b03bc0db81bd07aa019c1c280d50e863be40c78f050cda07540c991c1014a2c1400f8061219e42ac1ba8699117a353c464862a834320e488289e10ab627240d0455581de43d47ae86690cd620ac20a8598897b03bc25e8d2289f32ff412e8be2897b17a4693449d9d0202cc42744778c722ff2133ce1f01de38041338c7e889f162c24e440f8c2a094a1fac0ef0aa90f8e14686c687a333c412e8cd887832ab443884fe8713235c5134063881e018a17fc45b24e90ace2b882ab8c7a3bea146c45720c909de8b791ef0f7907e607786e509160a220e3c1c7051a007c15880ef051a1b9414484850f2a03bc79786e51612325a0e3c0ef051a21ac3ca81c683db138c1e641c78712071c07786e503f207b20e3c1c70b5e03520fcc0ef07821e7a0e3c3d501de121425e828c837705ec806419f881e153c02f8620830703bc1c5835f071904a62f081fb0f2d045e077906f2059021e07781291b0101c6077914d1c0501360778d90800b03bc70283d501de01c4731804d182a0f8c0028e5e809b03bc0388e63009a33fc0e38c9901da39643769328800b03bc0268cff038e01c473180050cae06ec10f828e800b03bc0268cff010e364c0c181f9038e326472c80091c9e067c6af80271faa203440a8f290fca045c1148e3b0f1e00141e684db0169045e0778071022e398a0cfc0ef00e2398c10f8116830703bc0388e6303ea045e37582b2809b03bc0fc81c71932021c6c980711cc603a402680e71cb23054376811701de01c473186ed1932357c1478027033e0acc11682291cbe38ec0c1880d1e521e3c2278e4f05a20b547188351074d07e615880ef00e21bac73141c781de01c4731898f1b8a021c6c982931c9e002414a8cfe833f03bc0388e6303ea07ec15986e71cbd021e07780711cc6466c60a83d5010e067c3768277038e33fc0738c9901de01c4731919b182a1bb413b81c719fe01246af84771cbe072c40a87df0e9e084c71d81f5016e030c05e819105fe34b49768413083613e472a41c781de186c43b8a59051d067e077808700e2398c8cd8c150c36396407680eb193233fc6908f3304260a9c71d80ef018606440da81b907ea34b2043c0ef07aa01c473186eb056101c603881c7010e067c1058784810f03bc6c9819f01de07e460a80871cb201c45b88b7301d633fc42a86b283f3071c9aa8070838f03bc03881f91c0a09a400481c683f303bc0fc8c99010e39640748cfe83f303bc03882791c09021e0778e0500e2021c3c58268810f03bc0388dc50f42082c04341c79b8a0a6c727419f81de3812043c2971b2501c60778d5f055601c40cf81f5038e305402880870f420a42043c0ef03ea2dc45b98c531cbe07ec10280871b25071e077820703f21e0a0cfc0ef1c0a0aac03881c70f16067a0e3c0ef0c1a181c0e3419f81de0aac0cf86351cbd067e077806705561a3414780a10f5e30540388d5f16e22dcc2f081cb101a205c794885b07a2374431b86cd0826106c72a87b9115611ec0cf81a71702479c3dd419f81de02845b88b731eb6067c0238d93089e0a841688e4f06ae0e921e8c06707a21ee63e6807087a30f44038468d81de1ebc60a80710556357c3c580670d1a09b440b8dc510b60a5c6c9805b1eb2397c2f086071d9a) (q (ReplayFast.packedGroup 6 0x366470b44fb89f619c6224894113fd0dae1b58670931b2ab41e642db85b630724c5ceb706fd1fce14487f30f2a16624c4c3ad22350e7e3bf839e930f106c4ff487d90fa1b924c2c77f124a4c0243ec82d03263ae2268ce8d10fa210482a810d09a123ae2828aa689a3134475583d90e2e23aa0eac1351d5a2bac0ea498380022de419f87829303030c354829092ff01e44ff497d821a0ed24bdc0c3022925e6128828e8ef30db43bc838f13820f324b9c01f0f7525c67d08fdc901710144ff4801900227fa340c681101515ae2b589fe92db0914121847885730ae4478c0e71a110b4e6058c0318421ec4169833d076223c21c4c3891fc626d2189c3131c8525ae0dc89fb01c10cde2b58444845f08bc19b427792d23bc2005c00b04ed060e00581828847002c21144cd80161332180c00b060119c6005867092cf002c7a442598016096218cc00b0631144e005851292cb002c5c4436980160da21cec00b0739130600584c08f87002c3e1431580160c524b1c00b274d15be005856e90d7002c435495980164e324a9c00b26a5253600592da9297002c82849498016467a4a2c00b236124c600589e69257002c4f449078016241a484c00b12e123c60058a2e8673002c19c48ef801627aa476c00b11dd1ede00587b68f77002c3dd47bd80161ef21d5c00b07550cde0058336875b002c1d6481b801627ca39cc7391035237651986e491ab4d6c148449b8ae2126a447c5050182223a44dc4030f462a7240ec17902fa3c2a405c37100091f7e488828887ab0f541d4c44913fd0e36005838d07522422040c08113fd1efe22b87b5a0be27fa3d9c4a118360cf460047a78dea2502312c62504ad1d562fd86aa8d370ed405580b7017a1cdc1e9c0c707a514b62968fdc85830e5c84641e58efe224c160832903ca227434d41c38016070a351c67b051d0e9e00583a68d373a5476740678a7a16345bc8067168519362c98732897f02f425f42b180160ac2321c00b0f7d1686005889a8a3b002c00f87bc89e7002c4f744d5907a0dda24ec031006a0a42038c0710c690aee37a82ba87ab219c407841d09e5094e148825305110f4e0bb8d42878b3ab48864143a1d6050a1e0c17d0fbd0ee600589ec865f002c19743a5826e04c4165435d828e06443d740cd8a161ebc44880fb0d763b8c066801f0f4a41da1a5c289022a00ec1c28049018e06443d7889125da0294881820d10b90c3609a8f3c85af0a347848faa855f0e5c979424b82ee0ed20fec1fd0dca0a443cc869a83fb408c9ad811d022a1e645bf8a9325a507560a983b48383004c00790cf0fc106f62ca83b4836f002c1d24067801212ca030c2d705a61272005c00b07720f141e981c100c2019c0be8ef7015f007c3da406787aa007c0de87a7015e01840058067078a0ee41af406780ce434c33690b91e86064c416864d077206dc90f41bd801616820d0cc5b04c502be3d38061034205f400f800b00ce0f141dc835f06c6163c2c480af09aa0a4486990ab103a06dc28e897e836f48f435140af80c20f1400583b906be06f40d0817d06c619d42c4858f003e019c04d81b703aa122c24690ab03fa112405780bf070e092c4788973061a27120dbc00b00ce0f140d0880b003e064451381bd015e1ecc7e088ed1a4e37dc0a3864311bd02be00583b900c20f141af809b036e007c51381bd02fa0d8c33a80bf049625fc7fb84e311ba02bc43f88d51ee624aa125c7491186092a0d0c01f055d002e0d0806703824d7c00541a1878a0682188c3d10eb1096e12d8db285bb11f477c8114857f026c126c311049906860d081c100c106864a28067210a17340d0882106bd068600f8067128a1f4c8628ecf037a06dc0be90850b9e17342e5935926b6070401d83d307aa1ed40d083cd057e4b041658755002a0f047bb854505ba0d7487d8993218a1f4c4848f770a923b3c9ac935b126225ac82380c71fee02bc1a588dc926343143e989091d9e4d6c05584ff1dd2019407b87ef11023fdc46ecfdd015e297446e42dd8552429416e43c18ae202149b7434b910e1fc44988a8711a90afe15f87491d162064777853724ba1b0c1e080188343070476787b502fa0f5403384bb03424b043aa90fb05521b0433c41a187a60afc3a48e8b1dde0d2c0d049458382002a382cebb0f0226ec4a292c480170f5400540ef81de1c121ddc0ef07751bfe07786fe928303bc607492f81de49fa2e0c0ef0b8116de07785b68b3f03bc2cf45e581de1792301c0ef0c05149607785248b6b03bc2da441581de1052493c0ef124d0ebe07783ae85c703bc17144f381de13ca0c9c0ef03252116077884489ab03bc26a43dd81de0f720cac0ef03290b1607782c48a2303bc288482b81de20aa449c0ef1125109607784248fe703bc3f9416f81de05ba496c0ef150124a60778d8c91db03bc476414f81de053a131c0ef04c5120e07784828a2703bc289489981de22620a5c0ef029515860778560924b03bc840492181de40b2489c0ef1e5d244607790fe921f03bc4cb43a181de0e82156c0ef05591e7e077879e921b03bc80e490b81de3da2484c0ef190d2416077904e91f703bc58848f581de2f92132c0ef04c923ce0778d4091d703bc59648e781de438a46dc0ef21bd234e07790da919303bc4cf48bf81de4cd237cc0ef0df122f60778a229167) (ReplayFast.packedGroup 6 0xb0e3a58035002e0b0c3948d2e80d301a413943a19d720dbc1d583a0879315cc4ff4199851219a433585d10b9a0664414859887073694672829d1bf108261c182090d0e2fea1d1c6130c1e12da1cec17d06cd0e1e1c383a886df0dbc1ce89e286df0e3c4f1435da73227fa1a6c59b1fc90d2e3dd87bd0e5e3b3a19ace1308363872192c567116e484a187c60f1f7e1ccc3b282eb8b7e1ef215dc0eb01da0dba026c4a1009a1f3215bc01f05610ad604d840485570ad432082aa856b16f477d82ab9f7e1eda0a7c00510b2263c13186d5029d075e82b884f076904be2b2872f0e660aac7df40fb8ed208da066c04d09c21f32011c01f0045013607580e70c19008e15880228073163c2c4859703ad008e011830f00723d4428285f9184a123401e8087009a033407d86ef1a6903ee37a8022819b150c2048ead069901361878023007212342fc8087184a3d442b285050dde013437a87950f3234d47dc854301324b9204ac44b13fd01ce85c81c6807300e433880230bde01cc011830f0f1e1e5c0c583a280e71bbc0114039804601cc3e786f5061e008c04a86570c560e14455848b0d6212d435785f70c720334062803905d61eba066c023061e1e5c00782ba812b122c2f786f1010f1abc25a86b080e7008c862830e80470c3c19a85b30f1e1e5c0438551088209ac4ff8073004616941e4847f09e213bc8f487ba80e70c3c2d9878f0f2e021c2a8844104d627fc3e780050cae176c1c2833504c221dc23284ef0f720ad452f89650c0e3e943a8863080470c941c284410f9e008c18785b30f1e1e5c043855104d627fc32b803b066a1d64024809500e611942778a5f10a21f0407c80b912ca3e349cc4073864a1d6404a83850092110418785b30f1e1e5c0438551066a430c0c884bd019a01cc0fa81ee80e70c3c1c28049064a11043e780230b661e3c3cb80870aa209ac32b834b00e60adc1ae80fb025e1aea066c3850f9e008c32b87db0fba1f0442980cd0bbd11069ad85b2810f17142d9844126b616cc19a830f04d627fc42e808704c213949224441888216ca2e2c663061d16ce233830e866b0c3c4948097066a132e422881f09950cd6187935906690ece2c383b289970d84144435d86ba0292220d359061d101612f87ba866b4d6c338424f8bf619b4127800f03b90c3e0ca830f066a1bd424384650f2e22842df81fd146620ac3fb84050f2a3b140d381c3031205143e788570f5d101619a8195077b1bd418f4337a3d226144164335861e22840ca8115014216fc00f81fd0f76097c399430f832a0c3c00f831f8b7e1eea187c8a1061e045477f81e105210c3e45088dd0f2e0c3c18f86b0861f17ec187882b063e1abc3cc8f19077a02cc84e81892086243c501431f8dea0652187c1950dea455a185c4f113fd0aee15d848b22961e5495b42d58efe1eea15ac9970f7109ae1c287310cad07c67928290832b0e1430a80ed077905a65fa8c7b01ce33a2046c6f50f75022e1828635032a1aec18082d512dd01c64b783cd121225d446f8c2f12ed01360c5819100e21bbc2f7808b009a02341d185ef0dde266c8a380c3016e09d478f87990f4a1fcc7788dcb0cb64a7c1358ea0811b266c3cb404d80e21bbc04585ef0322062c4cd9147011a122c43a8b010882104c02687970c561f3c1d18f1f268a1e64448408d80e21bbc04585ef0316266c3cb86150746030c18782fd009a110c21881f08117266c3c7407193361e3c038818b1336007c045808d02d21e5c19a823d8f2a1eea0b4c99b09960c92046c08b003e01c44cd804d0eb6023418f85710f7902364cd89290ce2025c246803d018a0c3c13a835a8117007c0c8818b133606e42de85bf01161d6c49486bd242e02342e2408b837e21840458409011a0cdc946848d0615023629e85051ea21112038c08d006201c42de816918aa022c2b887bd218e02ba038c99b00e2309411e89ff0dea266211ec08d00e2022c0df8c2513fe266c43a899880e302344cd807109161bd42df842f22961e5c0f8c0310f4e1eec3cc8795256e1a9448587bc80e3266c8a381f100e206440c5801f0f1608f4202928d088a123415a830b9de21e6478f423d9336451c0f88071003e1e2c0468031047a1fe424680c3088a244c43385490b6606fc18547f99336451c0f88071003e1e2c046823d03161fe40df886118aa102419b928d056a1fcc78f47f99336130c30a478b8b5616b42d9878a8f4f35ec185431f8dea452c18f408d8eb6266c3c787970ff21d6c18f89290d7a2b1c046431f8322062c24586f50b7e40cc3d38f5083e306440c5899b0f1e1e5c32b8f1903e21d6c499831f0a9643e4226848d1ea217e437a9395105d24ce3ad87f98b7a15c42b28f510ce21bd43de431f8eb6062c78c92d1001a004c00a84091572112c2a786f50b7e17e4168cf710f7907c68a3899b0c5606443d7802b0f2e1e3c10c8055014a2184102814502d206d40ac81bf214607c440982d10ff20c7c3a890088f4f298c3cc882e8eb727fc61287a70ce2122c499426b8dde00c413592348407185436887b8809b451c02688ab235e1dbc0528385040618aa398c41b0f9d09ae5798573232600c40df85ef0e62190c135879503aa432a398caf30ae6464c3ad81310e61266e3c282809333185432b84170f9d1e9e37787a6932f1b3c32b49418f9e)))) (q (q (ReplayFast.packedGroup 6 0x1cac0da82e913120b220cbc7992121040608080a3010905663d487330b7e0aaa043c11f208502164a98c6880f301e40af807902ce01e401b934700ee056403987e105d206fc8ac8085010e48bc767801f11c61ef2043c079136206fc28e408580f200dc9a380770fc2065c3cc916080f3021c01b825307fa17f444480850e663b3c2c7858900f2433c0c8824e80f3021c01b825307fa17f4399858f1d9e0fdc216843b0b9e01cc42580b704be01e400c8261038605fc6ac82c904ff007c4ac42618f4a098212fc087006e094c1fe85fd0e66164c1fb842d0b9a172c18d9159246a12cc00f83cd0d821eac5564253810e02148ac803704a6097c45d85fd1fb61cbc28a8e89085a09fc19c8319003e289c3d58ec084ff1cbc03980b700f23ab413080190e5e14140e1817f1ab201cc3c987bd054e1c0c1448a570cf9097e12f85212542147212fc19104a7021c042915900e60a4414782530e663b3c3be884b0a2e097c11482a704a23b4c40181830f7a09860dc8f8484bf021c042828f04a61ccc2c48ecf1112141462a8b8084a722ec39783b50b4205dc7c2424f97020a3a0c3c2e12545021e9a8842d086e00dc0cb808522b21e640438073049e41642b28505018a233c7b5822905be230c0c380b70f2a0b8a127c5651eda141403986a50d2a29a4197807904521e5406290ed01fe006425f824e810f15947b68087018a0f3403986a50aca1a540c184c10a0a142c34f84eb1be6094c5418e7d1e4e1c4488d8f6b119606b486e425380e61a7c35287871c860fd47248e2d1be617743838a830e4636f43eb8341107e0dda127ced9050d021e03990590d4a159434a8183018a3dac09f8f850385021601b8073111e410c78e9177010a09ec34f828504e634e442a8079018a021c27881fd9b5a360c0cec29519d9060e3979002810f1f8490980a30f2a1afa042cc47010a3c7421680370c0245dc821888f22b2021c79280790f260314397872b262201cc13880991d5a12fc28e87a9037219e475a8d3d0bae185c765819d020e13040c183ad1bdd03162d785ab0385021e6238085208606448484085822a3c748218565006e18048bb888f22b201cc69c8f250e5201e43f088bb24260b143998ecf0142091c7df8a772006130417d857b075501ce15b80870c0e0adc043846703fa1e9404387a3056e01cc825824f0e663b3c15a8085065606d41c64085856e021c0fe824f0f4a1e8c39982b50b6a1d44039849d0f0e02149ad80c51ff245bc20990cf097a3cdc4a0424f80e60adc043824e810b021c1298733010a4d7a129c087056e0d22042c073010e0adc0c881fd0a421e940e18635093a02e47f084650f0e1dec3c985b5044612f469c904b093a4d6c1298085002a0b3429189410a1a225c42b89cb11de0c246f2425380f2206435a83c483fb07f404d82b7010e167c12f81fc849f127483f41fd803e021c15b828900e61e443de8087056e0a240fe8aaf032216fc22584e10692021c15b84bd05121e1c2da8f3726b625020fec087056e17920f0cb1f0cad021e0398559010d063e13f8614810f0adc043887c81830adc043841d00e5021e85c8073010e15640e3409da09603044ff85910b1e2d045a18417106d021e0398031018a0adc301855900e70adc00f809d03c2063c0fe8073010e17bc2fc85bf089101ce0fe81e1013a01ca0fec1e1013a0adc144809b108a063c2d58360831f078404e801f056e063c03990b9010e17e42f781fc831f063c04e82b7108a0a2440f824f0cee47a2127c09d056e0a2440f8845073e063e04e82b7031e1df43ca8252831f078404e801f056e1d0c0c7824f038e17bc043424f83c2027400f82b7031e20a40e38913256e00f40fec30f07a9078604e82b710fa0a4204ec2b7013a09840f081fd0b5a02743ca824f124a1442127c26103fa115c2d68795013a0adc20a82a9066e0e820fec261013a007c15b83d10b7e07f43de84ff018214042fd86930f2a11f47b88337049e20ac2cc8177038645b48154501856e078608a81e10e390f46130809d056e14042c8858b07a2415a1d0c1770741140604e82610a0224941da45018f2a3d2a130c261013a0adc00f9157105610542fd86af1e320f460bb817d0741098604e82b7022a0984050857284c3027400f82b713b216fc13085f50c020c3e83b87bc84c3027415b89d9003e16fc28087bd0c564d6c83b409d856e008c31885a504c2007c33184f907a200ec062809d26b616fc4d987bd20ee17d418743d1889603ac1e846638bf6021a318c25f218a24449ad87d30e6643ec2df82b70b6a008c58f84f9003e1e1c3de87510c62064425e46319b46250212fc09b04be431431846398b1a223c2474635807641fc7674573856e0a442b98114889342e41ea441da09621f220cd323082e10745f343359ba6373c20c8bea834b11244ff81a50c6a0cd45fc4635882e10745fb41a5889218d44ff4181834a060231ace1d17f6106470a46318fa61cca315c86b0f7a18f47df4607852204540f0882488ef11dc01146039052244c3ca80988bbf219c40784171332253c6a545db938e38f449845c5890e4bea07dc76501f506a624483fc8303069c0d481808b67039c234459b89c20f322b9c1e1049113c651384eb89b6283225acca7175632a422489868897180c70f444189d627fa202c9591da9) (ReplayFast.packedGroup 6 0x27fa198c64f13fd01fe03f89fe865719044ff432187d627fa18dc3e713fd0c661f789fe861f19244ff42fd8c7a27fa17dc43113fd0b7e22189fe859b10f44ff42c7886627fa15ac43f13fd0ace21d89fe80ef01dc4ff407d80fa27fa155c56513fd0a1e20489fe84c3101c4ff424f8ae227fa015c02b1f2508468c88ebe841b01cc1ba40c1818242aa0e5c0731215069e002828f0d9e0884346418182be1f820adc5930b2a4aac1b2413b82764bfa0a9c6cd0c85050629e926e826f19444ff412f89ea27fa080c4ef13fd026604c8ba901d22efa04cc0eb01da30f2008c7a5013200443d1854b0a7601e40b48101089a0bf4094cd03193a039c60d4101802204042d088bb0a9a14ec3b981c3027e03fc53d812910060b1c2d4810a825301040ab41018f4615342a5853b010e01e40ad81530ee6040429087a5113a41ac147844d0cee19cc4d940118be604a48fe90cd00221e942d08137058e16a43b2810a825317cc2a6807900e61cbc290804102a63b6c7cf87a5038604fc0978f210c0902662e580990c7a3acc76d852081331e8c03c816901321eaa080c54d0a760cc204cc5d10b96153429d808701321dcc0c183fd0f32003c4bc409980f205a40fa85cb0f4615342a5815b04261884363809911761cbc83590a10b4102662e580730f461d4403c8169010e1e940e185a100823b6c86686090826069c137810117a230745ee8c23175217ac04c9178820304040738d07197e333c6828099273904066278c5d193e072c04cd0fd0251021e03c80730086180444790431e3a15940438099060a3c940b2820d043a040439785210f4a242c229810d02823c9c2d4810b0566101c31084bb0302461c13882730e6616249c9812706d206b40b481db899a13241cc4181841a0594203862105661cbc29087a30f4a087403981811f8e076c14290f3034d076e0c88114821701cc7df810a8303150c2d684fd26550506821804301320594080872f08a614840398ecf04e605042d7858b0a25050603980430c02410c080872f1d9e09cc142877f013205944858f250f461e94290821d010e3c7403c824f08523dac07f8afd034d04460a082a50fc10406080851c82173a543994101820216ac04c904300861804792821d02ca3c742b2888f00f216fc77d8fb913b23efc3f081db242504162db8004820301e48218f1d0086021c04c81651e4a08740808073050a485c3d485ab14d2159444782a5016e2c9c2a781790852486c33c41018b7e1af204cc08720863c742b280430c02223c03c80730222040421582611e4a1cac397864f0c8208442eb911d12a6041413882870a9e0aac04c8439226a0bec0c083aa813301e478e810104c23c9432782110c8201cc821872b1d2a18042eb872f223a04141388087022210ac1438565111e254c2a782ab013222ec75a89b702160ad416682c912b216c453f8950856b0bec4b4410ba0863c742b2842b111e254c2a7804306aa042c00c87c323fd0aae0be887317920d92143c88f12a6180488e809904e2010c4618287117e45cc1ce4287911e254c04c8043118613047f081b70555041682182610e5e3c740808f250c9e1804039864112a644743958e95106a0444021888f00f204544ec8ed9216e2e041438059020a0062143d04304c21cbc78e81011e4a193c30080730c82254c88e872b02223a5408a90b70bae19dc548888f00f220d44ec821108561594143854e855743446f74287a26a1f0c17d4261820220d408880430c023c74821807900e6424479290190c9e19047df89530e660a144ec87bd04c20624634426180e61a54051846304c203647c2426181464b9212fcd8f1b7a0a5c72341db81461afa0acc6d11bf1040682180431e3a1594088888f00f20404792879902b23bec3258565089a150c7dc898d1d5a3ad20acc079022204047929043117618040218f1d010e223c21481590b7e159403985a1016e065e6ac81c282b308e42b2861d0c9615142a6879302b20c844b481e305ea0f12080c6012086010c78e856502b2044403c81010d7a065c3998fbf0c3a08e40ed419780e61a7c1754101a086010c30090911e3a15940ac811100f201cc0cb869f0f2a254c12785bf00f2010c8218f1d0c02044484881970f2a15940ac80730d3e254c080824f80e60a142b28efb089a18142048103003205ec63480a313b10406039869f2086010c30090911e3a15940ac84291ed603fc127805902020062127d0431e3a10a47b5807304e60a1434f8043010e069e7b181c324063f820cbc56502b21ccc7df8565034e3bea0acc0730e5e242c3b94111a0863c742b2860100e609ec08887a30e5e1e94485862b0ee50446021860103b601cc13d90431e3a010c3008079054e044445d81590f79044603982a7044209e42b287bd0fc216fc7dc4087a0863c74021807306e6021c0888279043a1a243f0411180f2010c44790431e3a021c0cb90910aca01cc088816d0d12151c0988019049e12fc08a424f8f263b62088c07920863c740438111049e094e2c583b4849f01e444790431e3a0dcc0439091032e044408a872b0aca4acc29082530ce6191412742538086410c0439091032e443c4c68521034f16fc28e41818302069c8ff424f87e6192a088c3730a42093c0df81b50f7a0444070424f82b60dcc10690910aca4acc8ff807304e2)) (q (ReplayFast.packedGroup 6 0x16fc2038073045e024c12ac45707e508be10280730e0208bc2c68831113508be37487010df61e8c102870d080e01cc0618117012611348348f2d217a161c77185ff25c6484c44583da843323d44904205880e081210bc24f06161ef2102c2c50865080e8929109051d07ee101800483ef1a9c1f641b18ad6202c17841678d9a1eaa09ac1370b0503ae09a8552809717ec85d402b879a138407481f70f560ac4191826d04f203ac0d887ad042e08ac0b381fb1a32335c6638cfb0096179c0158191196d07ee3688ce1052e33520b3c5e9178d03ae1e680e903ee0ac413683230f5603ac0b381fb040a1b44369829d1bb5081661986d5186107ee10b8f4717da0a545f041f7879a03a40fb80eb02ce2ffc3688bfd21720a745f141f7879a138407484db036233cc3ac8aef15da1b4467890b90bde336414b8d791d2e0f2c65d81f504aa35fc675848d141906c607483cd03621b443698cef064634520d8c0e9079a345c36a8cf3064634620b3c0e909760f3427084db0362059c0fb8b51131a2d3c71290b9045e386412b91471aa60ebc6bf81fb040a362410c838284af38641e68b4f16a212ec0fa825708560ebc1bc844284af0a146bf8d52845f17e4246807903163c7a0fbc3cd0f560ac410a832304da07dc36a8d9f052a37720fbcda1052a377a0b3c7ad079a138426d8257061e026c0b3904b09d9059e5a782cd1c322d4417d82df04e2354c6bf81f5234a362414f81f71c2237e417281670ede08ba187cb4f16a236cc1448e97052a362212bc2cd21720c8c70c8db304ae0a146a985ed20e9095e3dc904b073506c607484bb079a1b4436981b12172095c191830f043628a2191c2b105010c3e85c830e84af42e43d58257061f0a746d74257a172469451441b183621eac4c691a51b0d06c60d8898d0436361a0d8c2b1042a08b41368d9d052a376a074c3cd09c2136c1ff81b104ae03a419186d10da60c3c65787ad19050c3e18787ab19022b5456b85ef0796315a187c1f506723204166830f044e31f4372864918950ce6158821504de08b4630829518dd0c8e07483cd190a1eac1588215045a318c65886d5052a32cc1378c7284af12ec1e683ff0362136c19c8c4519e61eac158821f03ea08b46638d170daa178468c825704de0c8a19cc3cd07fe06c436886d3067234546788525845a158219cc3cd0da612ec27083ff0362136c32287ab19de2bb457785ef0796332419c84490a490ce61668ceb067232ec2f2829719b10ce66bf81f714ee059c3b783388c8b07d43228cef059a089c1878ceb0dca32ec324c4491afd19161e682b1042a09bc1168323052e334a1ffc3cd097603b4075839118da1eac15886d10da6310c620826f042e30dc14b8c3483630f3432286d10da6192407483ff175e2eb43d582b104de085c0d88295173d19261e686d30da22ee45e28bc30f560ac4137821703620a5c5da4645976203a45e345e98da22f1206ac5e901d203520d8cba101d22eda094c9e3009a300456283410b321f2c5f440d383621ae40698c6d178d026604c8128826304d4098464198d21174325463d9a06372414a8d948c6b39d427e824f10163562318d05b208a04c609884be8c57278c4b3836d25be2eec96e461d84c20f9a304c4e10f05181e36682b08c0b18141b8892a8c0b01cc50946038676234a2f2c5fb089209ca271c3cd06fb0df42718a048b9f0a2424686e48b8309041bb865f0f0e1aaa2dbc33f13c516d600f87aa8b4b009c3e3459f8efe02ba2c8c01f08550ca68c384b08113232c04441e9865207a22bdc749116e3eca099caef15da04cc2924577803e1e1c3dd45758cfe0f322b9c4410a19147e1f2807907cd027e792809f0a3d149e26d83970a4e48aa2b8c45709f11596130854e8ac31bf43d5407b871a45ba03ac07b00ea06022acc11f07690f0e2ba83c28aab17f41f64553850e153a2a3c7ab0dc9150e06183f889ff211c42487ff0fde052427f80f68a5f202c25b452d879a138c1c9852c8a5305dc039869a8a470bf404a43258a0a0c92288c24f0a1b202c1f3450185560e3428f42f187ce47f41ea42cb85e21c4416544ff815625f227cc80b096513d62d1902489e30d444b6414f829e0412189c313075113be039855489db26e42cf44e58a86486a264c44721dd113e2278ed68307159c0c144bd9a1a0ea2255c5ab11d5127633d85c0836306c4495447f80e618120ebc40703ad0d362a9834c85bb11fc16e449989f2008a0c2c509030911f63a4852883ff1c2c0ff446782f612aa231ce230045114e0398684835300f40d4444d80e626020a6c14d04e506ee05c81ba881f103c13840ef80e603ba224c0730d31111e03988cc8297052c2b0444580e63e5a221c07321e910fe039890c887b01cc482443b80e62cd221cc407092510de039852e886b01cc7a1443380e641ea218c0731d2910be03986ac86d701cc1b5442d80e61bca215c0730d6110a60398498883b01cc473441780e6434a209c07316fd10260398694880f01cc35443fb80e61a7a1fbc0730d490fce20984fe87df104c2bb43ed88260fea1f5c41307ed0fa6209865a87cf11344ff43e5888a27fa1eac44713fd0f461f689fe875b13944ff43a189da27fa1cfc43513fd0e6621b89fe871b0f944ff437587d227fa1b9c42f13fd0da621689fe869310ac4ff43378852) (q (ReplayFast.packedGroup 6 0x124c326905712421b2c2c6809303ae17f439d870912a601047db854f06923e6407584f708b6231414381b901ba0f3401580d101f7344c68786cf1a2103be60380e719ed03ae3de8093806a101c03980c30926111c82b81d70b1a161c22c864d124222743b3875d00821b2c1308f3a80ff1eac148403581de01cc06180f1052a01fc23d8035012604040e185af02ee479c10c8598812700d4078807f008603bc2ff86cb07da1454102403581de03c42ff807f008603ac01a809281d70f242b483ec806b01cc06180f100fe3c9403a847b07ae03bc2ff803504d205ec3f380a10ab206d40b086cb06160cdc1cf80fb09b9024e03980c301e201fc7928075008600d413484070126131442581b5256607540b68225079a06dc86886c91c1903960708168812701cc06180f100fe3c9403a847b07ae03bc2ff803504d2146c36583ad06160cdc1cf816109ba06240da80e501f501fe03980c301e20a5407785ff006a09a42038093022e41a42c3845725c616fc03f915502c6057c08c816101d61c243ae873a81d70c3407582390df60fca03fc0730186101c2df9069022e024c077803500fe048428c876707de042a090c12101e203bc2038073022e4b8c06185bf007e024c22c84570b0e41a414a85ff006a09a423283f303861e8c37d86e91fc2060c30f8f990236484c0cf874d14d2130411c8a09112a37d46fb8c771be218cc6fc41838c96175c86b87090822153a090c0730186101c08b80ef012641a401a807f02170c2c08540f180e6030c077803500fe101c22680f10126045c8348701021716fc22b83f308b2161c2c687cb110a042c0e1831502c603ac08c410b8b7e06b43de82170eba159444e40f181de11ec078851b0d9601040808793021604940e185af1e7d042e0788161036a03bc07886cb075a113403987a101c20e642fe851b073e0cdc153847b07ae08dc0c480fb806a0eb47e58101021a0f3403980c301de01fc25d84070f2603ec2d4875d0712048408c824306de252c1d5810a8243079c7d990b7074e4344085c2b905a503ee20189531db20b645c040f180e611343d082a7079a030c0778717006a12ec49084c504a61f9c425831d111a16fc0bb86c906de070c03a80f10fc2075482d90f7071a4cf428a9119060a3f0c45b874101f615742958757077103ee50f84f3055e24ea078c47b001a04841ba80db21ee0fcc07d83c324d903be01a80ef01e21e8422640f1885a103c792843c81df16fc28e81570866101c32680730126010408680c303ea10a43be8589085a03bc01a84bb08ca1d4400f89bb0406142c8f083f1030611f408581cb060a09548768127038603c40d5813d035a076c047934902d209a40e48c23194a039c68541c98392178c2ee85eb1ae9072603987870e4a22e479a87e5102607246278c6717a1095620583f2840703bc214877d1376007c0ab8433080e193403980930082030c2c4858f111210b401a83ed0b961b8c1f98b811ef212e40e085490b05055e21984070c9a01cc049804108520c2c10b838d066e0c6c3de8fb703964e4a01ac40700e6071c01a820304aa193468e815703a60fb40494157880e071c12a864d00e6055a12ac1c7080e01cc12a92e31e4a045a12ac5bf038e17fc101803500e607441f680c3045f101c0398115054e095424a42038406159c2b1840700e61ef4380897a8407071c2038073040610a47a0877d091218047928115054e0874110900305d5080e2038203045e071c881840700e6030c08a80750f2608740ea933c845f101c01a80730186045438082050a36024c22b85bf07e5081641c810782ee01ee2df81c2806b0c2c01a82ab071a3d040e3850125c6101c03d850500e61e4c4a980c305fe484c08a828712fe088404a4085849e1ef201ac0350202085a01ac07f006a1dfc1ce4035806a04041d6830b040a086420387bd020e00d40e38101075a0c2c10292e304321ef43ae840710d601cc130808484331df40ff4205838e101c03980ef085219343de810902af3c9404941098efa00fc03981d31376042c0e5900304c2055c9c94035886600d418581010f7900d63c9830b075a101c01a8107913a1b1c2bc40358eca071c1308107008600d404a410784c21d943ae83ad038e101c0399103010b25ec10591890c4101fe11785bf042e01cc061810900e608143868085038e3b9c117830b080e0a4424a84590432041c7e681e31f4e0bcc3d5807f046e0cac29f4219880e042424a84590b2a161c2c685bf040a08bc18580730432098444e87bc8433153c4ac90bd1241078e08388c31f4d042604281c7040a1e4c117870d00e60e341ba85fd08f61cec3b48109258213c41a7410980e61c340e386530b1604242788245217a2232084c40700e60862042c22f040a101c12b829503c6347424a808522060e3419b83990b1604247718f0b1f4e15ec7b341e384ae0a5410285ff045e0c2c1d6870d0b7e161c23d84590bae09843de875d0eca1b1c2a780950c42067c1d28035041e020a042c295040a17fc3c9822f06161c342df840700e6347424a80850b32440c19b839f07323b8c2d785450ed2078c1058269232215e487441e38e1a101c039811504723b9c0e189210232078c85e4295880e1634447849484af01cc061422f845e2074102422f840a01cc11786cb124102163978084845f) (ReplayFast.packedGroup 6 0x6e43dd40078f560ac400381b501de433c0c881b902ee16bc01a81090b1e02943bf877b0f2a1df43c988f50f7a0a3c4dd803f2086087410581d30602400c7b8824f0c6a01b42668386821300d4849808b0f5603bc0dc81b502ee16bc50c8109094a39d41938f3f024a01043de8137012904260458177212628643d582b103720424137873302da0d8c12290bd03ca1ef20b6c7cb0651042604581772126286401a87ab079a001c0da80ef032206e488d89e309c6260c3308061051e23d41109043043a082c1d4823106020422030c1b900c200d427180ef244e446c4f18035037206d40bb85af130619840b681a10e22153c3de876d0ee2093c1c3831300da0ec447641a18b521ef20b6c409223606e40da85af086206841d48387203e042603684cc811706d407790d7219e4e5a003c1b501de435c86781910372424c0bb85af01be001c2c7801f05621eac05282d513c6022c0908e750f761dec3c987950f7a0a3c127810881170f3404587b301a223144d286970d4e1384321880b1ee207c2003c01f036a03bc86b90cf2126037c0308191037205dc2d782b10f5607d40b6859910de14240038ab7158204940208ac3102220547d281a722f61e7c2db8000834f2b0c1e68acb092a18bc73a84e1158905b61e680ef0372424c0da817708ae129404589e30f3e0d8c137810300060494270804110d60ea2045c3cd06fa1eca030c1b501de435c86781910372424c0bb85af00c21bb4359808b01be05b42cc84ad094a1ec425083cd0da223cc0028f5922f60cca0b6c0230b2605b438086eb0dfa13a42588671101601041f5416d8b261bb40bb85af079a1eac052823d034e0a3c3d88221095212bc24984fa814b0b545c0408b870a01860da80ef21ae433c0c881b9212605dc2d78061032a1e5c04580df094a16642cf8b81022a1bd43ca8642811716bc3cb819521ae433c06f816d09be1d843a287490ec639f41df80a5003e08e4045416d832a008c3b6824f04d6093c02083eb1cb62322030c1b501de435c86781910372424c0bb85af02da07a406f8061038a22c40fb85371432102c405806d040219c43b980410aa908067ac85610c8e0c0c75d84cc83ef008c0f886710ac204dc3b683cd0c12153a0f8c041024a14242a7824f09360fac35388c4838b06d484981b9032203bc86b816d03d2018486780df0e021e8425381211cea093c09b809511761dca030c0230a7215243b087470e8a1d243ae8e7d03e6018438087a10f7608dc0e981ca80c322c40e283e700c201b448041e982da06d407790d7219e424c3b787630ee207a406f87a10952137c10987c50dce0a843ec41e9804606d407790d7219e424c2d7867100820494284854f01be0f34257880b10b207dc1f541c5838a03b41fa41d789c20f520eac01f225d07468608362839329a42608ec0834326ec19583ef2195067e07781b5024903be077816d837214720a7c2010d42048e380829081df424c0dc8191003e159c09181770b5e1eec01a916f0e5e021c07781cb07f211b4192826101463efc63440ef8f764b8420e828f06962382066c06509c2033404c833d19ea039c645408981de172c075814f003e05bc28b85d102da400c217812301a206e40c484ab1ec2018c13d82731e8a088c0f4851280c703ac0a7801f02de0344077818909563d842d585d10b9610bc28b848100c611f404482430df21b94004846681131d1c2829213064a0f8c0cf406381d6053c00f816f01a203bc0c484ab1ec216ac2e585170ba2400c3a3842f071a047c0918505065e02240d09213064a230c031416d81d6053c1c683d7023e043433d862302d90686121854682db0f3436e88a70abe23fa0a7c0ef01a247c48f780ae81df03ac2e980d122421d9428d886d0922161c06880eb0ba6448490985050e8e14644658457033e0d140d240eb8ba6172c06880ef0e7a03ac82b84970a360ed2075c5d30b960344077873d20da159c075863f003e030c842814f0c320adc4c6414f81860f340a782b10391053e1c683e48217016406d40ef821603bc24b83cd0ba2172c061848f210a053c22b8605099e0684156410b81de125c87d80eb079a172c19580c3091e4214270858d0b0e113c13140ef82da042c30786130e7e174c07585d11376184419583cd0b960724115822d03a2030c82b828f09260ed43e584e1048616342c3804107da47849098517116e3ecc26080ef191d07462e880230c0a131c131882104c9072614880c309c20ab20b6c10b0c1e174c07585d113760cac1e685cb26b618e4110822503a2024c1f680c323c2415c24984c11242161c22d85171186432a085c10b26b603ac0e886390186124c462858702da060e00f816f81a21eda0b6c5d10b961d1c24d9003043a088c08a89d9209a22dc854410b8216056600f812181a21eea085c01f01a2042c3db41178ad6158c1f6410b8b560f342e885cb0e8e15b4801810b022e0482085c0eb003e030c82b8291092623141da8f1304261634363810a8243099443c8f1311f605ba08bc0b9056e132a075c01f022e1eac0754119871a3eda085c0410b9618840cf810a822f030c17b80b90f0a132a085c26124260fb2075c1f1092d034600f8034812737dc0ac8df2806b00d403980c3080e415c49084930c9a111c36580d1012615ac3de40d1880e00d403980c3088e))))) (q (q (q (ReplayFast.packedGroup 6 0x34404340cda3d2278a042c0850751027e1e089e2810b106419a40618e1e2caa00dcf6111c900460088017837225ca008c177003a002c4f180610322021400b813d027e03fc2a585410a7616bc3c380731dee47a43bf8243217a115c459864d0036010401f8033036609bc1e685d3114207cc00884a306ee44b441d8efd06fe073c70d401187220f5427080028017005c0d5833b010a005c2a5854102ee220c04f8061032206e409f854d024e14ec0da80cd00221c0400b854b010a018400580118f9612ca005c17700c2021400b854b0a8216bc00588711701002e25d81b5002e14ec09385410a96153409f808500c206e40c8809f02ee220c06685af021a1b2493b90351a6e07fc13487bb0f7a1dcc18290cf01e2035c008800a819b16bc0868291007e356488b8ffb1db212ec37481ff0f7a264c69b8773060a497c06b822302d1027e0308085002e152c3368f79013e1b8437a84b6813f005c03081b90a8216bc11e8b9680c3027c4f181b900c1027e00b813f02ee1ff2030c33b010a005c09f854d0a9614ec790819122d23f84020803f0066052c372828f0f56027c04a80611cea08bc3dd409f8f7a1d9431f847f0f7502160848191010a052c0428119002e14ec066809f0fea0a9a066c03f1f6d021600b81ab02321eac01a8191037213f40848017027a152c2a0853b036a05dc2d7808500661eb410f93490a3e0a3c1f285f91e3d02160bb8035032206e427e84c3079a042400b813f0a9614ec2d78085029201041ea930f0ffa278c06687b28293064408480170a9a152c2a0853b0b5e2a7a042c099009a164c0ad8129010a278a08cc191021200d400b813d0a96150429d81b502ee16bc0dc86e5007e007c27e81ab0dca04542fd89d91e3e020c9a482270a3d042600b813d0b92007c08480170a8205dc01a92ab0b5e16640c881b9027a06d426184fd072204645fc853b0066020c0a482910f2a298c7db41498a9a14ec11182270ee61ef2084c0170a8205dc01a92ab0b5e16640c881b9021a007c08481198f261eea084c7ab0a8205dc95585af0b3206e42a6853b036a1ef47e882b104de13f43d584c3079a19d409e813f0a9a049c29d8099009a04248e1876f0c7e191c76387051f7e034a084c4c30ee60c1406bc7bb1d9e076a052c42b04c900d600b813f01fe15040bb85af006a06e40c881ab014a3f84020803f0afe03443fe8361029e1eea052c2ff059e06ea01ac1b9003e07c401a408b8f66013404c8085867e30da01ac1770322005c2a085af006a4084834836317020a3c01f8fe0806b06e40c8801f006a0fcc00b8041023100d600b854d0a96150429d85af092e3d2c02082ff1ab100760d58017836a424c0c880070066014491a9349002e088c8fb86e50522007485486f50dc2040c045880b125a05b200ed093000e00cc0da9235002e088c01a8051269206440dc85af0dca42a428487bd049e1d8c2a7836906e607a200bc035003a005a01ad093000e01440da8033269248d40dc8331026e1ef200ed093000e01440da8033269248d40778191037205dc2d7820f042a1b9414880a121520614768810306c6167c3c08ef7003a093c57d8690802f424c0038051036a00cc9a4923501de06440dc81770b5e029410f80170116035c40583a1038a00d4274904307ca093c05740358322277c241401781de06d40528007212600cc91a8051269206440dc9099002e021401a880b209900d61f281212085005e10f803306e60ad40bb85af002e14246ac8109094a00d42cc87bb03a61ef43c981ca8213048427e40a5a126001c02881b5006648d40c881b90b5e08cc08480a503ee14240bb85af209a12942cc87bb003a1e5414740a5836a424c0038033246a08cc2d7819100a2042405283d703d2001c019819e814b16bc8498191000e00cc02881b5246a08cc084934901de06e40bb814903ca42640f480a520990796849800700ca031c25d80f50fde220407781b9036a043447c834d14ba16e40688914829316bc8498191000e00cc02881b5246a08cc08483cd00ca06e4063810d0ed6079425d80f50fda1ffc0a481f7002e1014100caa1077107de504912b051e13f40f8c4070f7507960dc8007212600cc0da9235046616bc0c88051021207940f48a092256006443684c31b9a39941498d9683d3424c0038051036a00cc9a481b9209a202c04283e482131c0408441e58372001c2d79093032200cc02881b5246a4d241cc810901de05dc052904d14120792052c0330b5e035c895839906d2142408180a503cb0a3c21b87ba814b02941b1816c8213052c15380a12152277c826406187520e1c338833f067a10646dc403589de14d408a401d8b1e0284052400781de06440dc9093036a05dc2d78007003e022c0848a190f7600d403084a51cea166479f83270a0e0074092829100821ef4291843080c3022c0bb90930212286400f8007036a03bc867819103723dfc030816d06c64bc40f4829080c306e400f81090b5e05dc8498191000e022c0f287bb14321b9408a8edd007e01847a24109803e001c0da80ef219e06440dc81770b5e163c05281150f2a04220f4c66d0b5e029450c82a90b32489c25287bd0f760fdc7b8854f0eda06920f2c4ad09523dfc2cc41c587f610fc08a870325e23bdc3644007803e06e400387ba834f23b41b688fc8213) (ReplayFast.packedGroup 6 0xefc11b414b93261c9a0a4c5090b1a44ac4c984b88287256409f9393026b1ccc3dd411182ee0442093c0af090e049c09a817702863d4491383b4828705dc1d085ad090e17e419b82c70a0a0f4478c8f1f0f2a31a422f82d11ab104d609385ad026a17e40d48505090e062c0c88f190d163bc209ac0af024e0e8409a81c3090e050c1da87bb02f61e647ce80db001a17120a1c11f244d04d60e185f9015e049c1d08487066e050c35587950d1603ac2d6800723c2489c95682e30f5604d43de41438cce41c2097c5590385024e0bb813d0769022602d8ead012615640444127890e1bd427e411b9ab204c40e141178b2a044686681a9076903be057839f0732001c0fa81110f3a001c0578399073e2af410481f5066e0b1c08b80ee8233001c0618487051d045e5a38b07040e2aea088c7a117b103be0ae81ea81d71414866831c81cb034439e40dd82fa156448b8011038502be00f85bf024239d2054cecf0f75029e61088f1194501ee01e8542809f00f406183ea808717f406883f880370cac30e4007803e021c3dd86010086014c1fc888f0296410c00383cd0036013c2df85ab016e09e413882850556263408281b90322062c8488eb506861da438c90ed0c3a186c760811103c601ec0ff89ab11a2176c26d86f7033a36b203dc39d036e278c1b783811b51013e04387b68037010c02980871e4a40643db40078c02010c02983f9010e3c9400d800720320cc432140078036001c13d808700a6053402186012086024c1fc814b1e4a223c00f91711066013c02b828712fe12e427e89d880af3ab40ef404f809e3ab478f85af0385013e155828712fe0f9c0e1802581b213f200dc00704f6021c02980430c02410c1fc8f25111e16ac00d801f037216ac155912f1e3e05f4756818906de0a1c4bf804f07ce15ec22081b701c9006e300804307f2410c0438f25111e406419892371e3e062484840078036010c30080532086024c1fc82ab02963c944478057113e09a4110820b00f6001c0129203101600642818196804b0f3427e84c307ce187401282871d5a08440ad40078556029c27e80e107ce05dc2a580070769029e0498089a256070a03dcf2500ae088400d80532086180402183f9055606e403d857301c101ee02980430c023c940a5904307f2006c02b8269043a0884105889f0126022400987e1117605ec0dc85ab0556021c44780a92406118480180a701ae06e4155807b0b5616c41e6854b066e4abc3158858814f05ec05484610b26480c02980430c02004c3f088bb2086024c1fc82ab0296223c45e88990596029c2a58261066e4abc2eb802b1206130412f40a785de050a049c01502361f82044c2ab00320a1c03dc5bf07cd015e00d80532086180402183f90556052c0438f25111e045402b8013050e01ec04481b9012616fc4ec40938b56014c821860100860fe41558087111e22dc0708287088205b412280d68113004c14387bb00f70cc41f3812f07424aac2d080c5038601ec1ab801080f706240628b8080af045400d80532086180402183f90556052c043888f1d5a1f8490980c5014e090c08c89e3066e0c7c09781c3001606b4030401b80a6410c300804307f2052c0438f25111e087c113917712fe0da408a898d0fc2484c06280a70486028476c84b30035014e0a580871e4a010c300809300f624840bb808912fe015c02981c307da3b2c950875d1d1d02260618089015e09ec24389d8815f01ec49081770186052c0e185950b7e124a044c07b124205dc0618253003e024c30080430296021c44780590386045c45b808907da3db4384922305da1a5c4b540898202415c34b80d680f70624049814b21ae0e3428b801f00261804021888f018a01ec0dc8fe101de06bc044847b07e616642068fc301ba153a044c01f079a024c0a590d7071a138428b851b018618040438f25111e022422b8459090203ac05788cb004a2764108822102b50226061849304f61a5c4ec82270e52400c0b7407b803e0f34049814b21ae0e3427080c50312145c28d80c30c02021c792888f038601ec0448149004a01b40b28493024e09ec45b89d882cb007c1e68093018618040a580871e4a223c22b84590902035c45b89d904223abc11080fa8293089c3948f81024e116480187b6824f030c24981650b3101ee0a5807a81bb1c3c09340618a9e16641ab80608127007c02180c30c021f8404983ed2426052c04380dd2692030c789827303761a5c13d83cd027a070c2d584e1032a02240128aa900da069c4f1413d8356001a06ec5bf0291024e043801f012604043dd40938086030c3f0838d1f6e052c00f809304f61a5c09e81c101b905963878a0681bb010c3f0838d1f6e2764003808702ca03741e78510800f06bc00341658c8606e406d413d810e3c94300888f044e0acc1b487290f6e3dc43b989490a9d024e02180c30c021f841c68fb7003e0f340a581250382021c792888f092603ac09e88c51e96161c22c8093043e089c1078369058607247b882b30a9d024e1e6812502d2088409b8165022a1ce476384c1012505a61e686c5209a00ac012815b8b6603ea0a5c01f0295053e92c87e0829706fc0a4c0870f7504d67b88134827b03ac8058492824f3ad430b85d6815f3dc40574119822a02844ec410989c218b470e40f18a9e035e7b887b6810f)) (q (ReplayFast.packedGroup 6 0x2f4c5d587ab004e02440fa92810169005600d80c3004a00dc00a84390112010c3264015803606fc01b9349002a009406180af000e01842fc83f1051e04944464061806e01841f6408b879a006c27080c3004a022c2fc85f312d603ea045c3cd003613840dc85ab004a02bc045805d9f561cfc22b853d00ba102c06d85d7014205ec17f8aa90e26037c4f1836f015102be06186971329022e012801b037203841e684e11f8a344a02bc8cb2691006e06181b9037e16ac2328025000e0dd42b5831b0f7e0384015801b0b9e1134148866d01ae33b401280e116860e440038bf918fe353416688cb0122009c70e8083016a17840fa87e28037001c06180af051e1a5c24081c7037200943df80e10056022c3d5831b0ad60dd42d580570036037c0be83aa81bf3e0c1d540578ad608a410a822d12fe0da42358056815f1eac18d856b06ea16ac061802504de124c2c6845b08b206f4057897f06d2006407f80d101e102be06181b9004a1efc070802b04de124c0de845908b6163418d838d0ad60dd40df85ab079a435c00c80ff01a2035c2a7834901f611a40738c2b18521b3c616408b871a0dd40df80c3004a022c13784931e96415c3e581d10379022e3d5831b0ad60dd40618025000e071c14781bb09021a5c0458229042a25fc1b480af13c6260c02bc1b90b56015c06b87e10f360552057c0c906be05f423c87fc8117006c04589e31d761e7a054ce330e9e0d046e4407b80f604ba053cc6d186e0a5c66880e718bd024e42c8231067e37546e986cf1bad0226203807880b3141402c82ed116e432c7ca896880e3158c2b481c280c3035c7c0405b8bf214147a880ea804b16fc0124035828e2302012c025006a02bc1e880ef07320b1c02d81b523c2017c3b4900880bf047c99e8131029d016e0128035015e0e34282812701de0cdc1638007003e13f43d585ad052201c415289590a9d009602f805b011202dc00380af058e0e6419b839f01de049c01a83d1071a018428281c303220314534813f030e0b9400f83c5004a424a02fc089031600d402d8089016e001c05782c707320cdc1cf832107a20e34282805f012616b444180a68127007c27e405f816e017c27e80df054e4a4202fc0b700be16b43b1846c80bf3f84085405b811202dc01a80af071a0f442828127073e0cdc1cc82c7000e08dc11d826d054e13f42d6805f012602a42e888831d6a016c46389b701b607cc09c8143272502a605b8035015e0f441908505066e0b1c053d0ed1ee2046a049c18d0a421eea02fc0af006a0e341cc8007073e08ec15384fd0b5a08dc04483d10642141419b82c7012605e40c68ead118e3bc402f8fb303ce25a42a74093815e00d41c68399000e0e7c11d82a709fa16b411b8089016e0f442828337058e024c252805b118e166490980db027205fc9c982f5077d024e0578035071a0e64003839f04760a9c27e85ad046e022405b82c7066e03bc093832107a2018428281c31fc2350c6ac861f03220be413b4089800e02bc1638399066e0e7c093803506420f441c6850505220a3c15384fd012608dc04480a9014e1ef2054c5ad0b2a165c0be92770971029e1da88831176400a049c0af006a0e34003812705220a9c27e85ad058e0e6419b839f01de0c841e880610a0a029c0e1817701260ed44418011035a43b2053c035015e0e3427e85ad0a0a0cdc1cc82c714d20b940e1809323d501860a281b523c2047c9598061051e156448b817b1d5a094436481b721a20f34023905b24721e1c16d88c11ace35a43678d6480c30184098933c80c30cb403082a70f790186098811f25660cb48f08505046a007c27e85ad02d6187c4b44035814e018401a80b7024e001c00f87ab0cb21eea01ac01f00c200d405783990386064431887bc80c300d409380af066e001c14780a900c20eb41fe8117001a003c06d84b90ce60462030c127014e02a403080e50b1204d2072c0a900c213f423d8127014e001c072828f0222166433a8118822322243dd40a9803e02bc18d85cd000e049c14784fd0b5a02a4425831d122e2e42054c007024e0a443d5828f006a02bc1cf83990152028406d805b0386058411b40a9824e029c05480af063613f40038127022104660038127051e046486683fd001e245c1284119815e029c03081570f7503962c78134814f17f40d480e5014e141c09140e5800e049c2fe81a9051e018401a80af066e1754339824701ca13f41fe93a120e103962fe80e4814f001c09385fd03520a3c0308035015e0e6425d83d70292174c385814b02323de4128800f02f60ff41d689210d1e04341b78389014d052e386870b0232224a0a4c007024e17f40d4828f0292039445d92ad0e7905262fe8251001e03941fe41238bfa039407541198bfa06a4030803507561eec95680d1117504461d68337051e1f2c25c86c9001e264c1fe4035803e00d2030c127000e06a4091403582ee16bc09380af073e0cdc1cc82c7000e0f3408884fd091211ec464831b023224843d58035035e06b403083450b7605243678ae315ea039c564414995ca2b2c0738af680c30d5c03086c7074e407c8084143829208dc17c82f50285052617082e7028700440bf4111815e0eb42d78127073e0cdc1cc82c7000e04442fe83190f7a050c0a4814b1ab23f843b189930f76193432c84b90f56) (q (ReplayFast.packedGroup 6 0xc1a01cc07b01a20f3405c801f0bde014c01c81810056058422c8013192e02d203dc0d1079a02e400f80530136029c03d40b98b560232053c0130a6614f41ee8415168622d40eb407b803e0f342f780530302004c060817902ee03843df873f09c210341ca80b480a7007c2f783cd01a2004c06180af01ae02e4372805301d621b405489a5092224bc1548587014e01ec4ec80711a3502e6061801f079a004c05c849102b2044c00a40b9824a00fa053c5bd0eda054a03dc15f0066034406b805700960bec9098f3a803f004c00f803f002601ec08a811b092501ee1e6803f002602e403d818f036607ea03dc3cd01a2004c144844b207e138409b80ba807f0f3401f807b0c1e004c0578106807f01ec01f84e100261efc01580e100e2050a04fc013000e09cc24b407b807e1384267801300f6026c04f8607014e1d7c0fd40a78026029c77685710c09029e00987bf0c09027e03d809b09c2004c24b838d22ce181c009829108ee27640768eed19061b44642407b80f6027c2f7816902fa181c20a882b03a1027e1478f1b022901ee03d82b70fbd01ee15b85ef02fa04640b08485091a138400980fb017e027c0c98199064e0ecc0e4904b0a7a0f5201fc013007e181c5a28b4300f6219c22585f502d205f40e8407b807e181c009809b00f6099a04dc5ef036d01ee04d803f0026181c5a18b4506c100fe06180dd007e09bc0b780fb0026042c08080ff00121fec03d849108ae029a03dc5ef0d2e09bc07f80d1090201ec2e9870d128a04d203dc69700f5042e34b811700f726ec0b3403f81ba00fc0b7813901f617bc00986e5027a269408b81190216010440282fd0022005403d83ec827b037401f86e501f6004c09c813d16860aa436f839102c6120400984651c4235347098bf919da17b483a815f039a086c8b1416381f6004c5a28598827b004c03880e108ae0aa450c827c80e306bc008403f827203ec009827304f6014c01f8491015226944368587020203fc736810313b20064165813d116e058c03892f0814f004c0ee808b014e000a072c01308ca35346bf8e1281bb03440098f4b20ae125c0138007051e059c1da88c503d600544a6804101ca17cc09b89bb1ee21b2c1f6871501de03720f8c56b07c9007e06180268027004c061801e80ff1b3403f41218d9a0482025c6cd009507be36685a683d71b346dd40eb8d9a03aa045c6cd011502d636680b481131b3404440158d9a005206ec0dd13c5035e36680d683d31b341bd41a18d9a06820f3c33b078d04a619d812883cb1b3473a40a58d9a02920b6c33b02d9078e36684fc83c31b342e040d38676034a074c6cd01d100ae366802a83bf1b341f4416f8d9a05ba0eec6cd0f59076e1ce89e283a713444f140398d9a00e20e8c3db13c5073e19d8f6083971b3433741c986a6278a0e3c6cd0ea9071636682d683770cec21141b78d9a11220d9c33b06d506a619d836e834f1b3427240c98192278a0cfc89313c5067612c89e2827704ec4f141978d9a11120cac6cd0885064e3cf89e2831f0cec880418d8d9a10aa0c3d11b13c50616366845283031b3421d417f9166278a0bec6cd082d05ae3668e9682d31b3420941658d9a1c7a0b0c6cd0869057619d8f7882b71b3410641578676461a0aac6cd1e3d05461ab89e2829f1b342b7414d8d9a21aa060c6cd0181052e366931e82933b3c4f14143898a278a09cc91713c504d67c189e282671b34920412fa55a278a093c6cd1065049619d87ca8247278c3669248823b3ec44f1411b86763be208ccebb13c5045e3c089e282231dfc4f1410b86b2278a083c6cd0d8504061b289e281ff0d9c4f140fb82fa278a077c35113c5031619d82c881771b343db408d8d9a1eea03ac33b0755015619d83a68097035c465401f8b7e007a00ec0e10012007200fc01f06160482011c07700fa060200fc013004a007c1f98457092a101c0464013856e012c011804b002600ec03a811508c6031405d8054818b0454039808c80eb012c01d811c809701cc1de81f90522026c025402380460afc08e4023984e008a02ac48b09de0404273806d037205f40df80e11d5e04ca011c013004601cc08a84990912250402a80c506e20f34077825d00ea139c36389911b6503be0098499022a12244a080c5079a01cc03a84e70d8e26447144055822a1224009849912820154062c30b08361bec0f04055822a12244a0801309320f3403a81bf0202139c036841b0802241a009c0130172012c02a80ef018a02fc0ee80f1803e264a077c0bf212e014493583ad036a4d2202ac20f00aa07ba062c0c50026122c1dd8d791b0e0c441518fee818b004c05c824d009713b40fc4013809605f41da803302be031407781f9032613b40a8801300224d2408081c281df012c0be80f1017613bc07740f1803e01d603987ba809701d40788115009607e2078d03d0cba0a4203ac2dd13c601d40788013001e1f9c9a481010732070c24a800b035e3aa2078c0750492236c08a81070dea13ba077c11d022903ae2648e2681cb09144f1408b9f0e1b1430788050b4e022c24b40df84b6321205ac2830bca063a054c58d0921009e01384968117001c14740899ee2184432a406191aa125a013c0070521006e28481250639005600d80c3037206fc1e68465004a138404580c71f563abc036801517f2) (ReplayFast.packedGroup 6 0x15dc2d580370b4615d43c38005051e0a2c73c8b8f171605843c4880d0242209c72283b11cd603bc0a88e3508a21c1c0aa80fd0579012640d801f00c60f5c01b857501560a04136847502f221a442087f1006b2294079829d013d007640d801f0b6a07d42bb8063030a00dc01285750f0e1c5c0298091027202ac140801d211e13d47228d310fd603dc07980490069061640d8779003d060e00f85750aee16fc73841819082229404f417d803e15dc2ba85bf1add05e600f85770aea16fc6ea416f803e15dc2ba85bf242905ae49f8169837215da0b3c7690e65059609481370295058e451801e80d701ac00f4161995646046b7415b803e483470f411d82520472040c3c9010202520acc3f70e5a1cca0aac01f0b0a219204ac3e7004a025200dc24f0e92006a08cc3c9023104864b981b9037e23fc40d83051f5224fa020c0410241054e405844103e1014e3b48052829f062406a414b8252052a041c5f70105053610f85b4822f0f8438d86368173110408b409d8bf202e404e87b4828715ac2208142825737cc09586148297049c012880b06b9050e405811a823b202c093400b82ee00c400583b5015602f405b83d301e5024e2d8851c804f03ec039811d00e20364013812e80ff01fc1e6408981120f3202dc0930799000e001805a827b3f141e6413b8006432209ac1e9079904ce0d083cc8253000c0f283cc814b0f3400180a4824f0f3400181e2824b000c0f083cc8247149c1e6412180060faa08dc0030a3d046600182f080f3000c03c4117800606c208ac00323f9044e0e583cc82170f3400181c6821313641e64107834e0f32082c0030b21040e0018185079903fe48d83cc81db109c1e640eb9fe20f32074c7350799039e31d83cc81cb05ac1e640df91ae0f3206ec9910799035e39b83cc81ab0f34001815481a705341e640d18006410a061cf8907990306001814b079902fe00192fa81770f3400181328173049c1e640b58006048c1e640af80060752054c49f0799029e00191f8813f3f7c1e6409d879a000c8c6409b8006433204cd0b10799025e00189be8123000c45d408da3060f32045c6830799020e0018f6f079901ee26983cc80c7136c1e640618dae0f3202ec6d90799013631483cc80971b6c1e6403f8dba0f3201cc3cd002214a201bc003079a06343404031800613ac1e6402b820e0f32013c13b097d006e2a7846d0035008e06d84f8803f000c506401d800600f41f583f90bfa4a8200ac0031911004e425873280070f340188013006e000c27080e90f7e0182001c0d1000606e404640038026000c018816718fe009c676809107222fe401b8fab003a387400f8465124600e4313802307be070c00a8e12804f000c0b38013006e2d1400f8031004e1a5c3538061007e0172001c01f002600c401b8121002a125c031826f013e24bc0268061005616ac00180330d4e02a40df80af03ea034407285bd00964d22031c04d00c200dc01581210b56007c00a80030062004c03d80630dca083c0fe407b8062004c01b801f02420054497804d00c200ac2d580030066125c353886d0152269405780d103b6040c00c85bd0095018e01b804d00c200ac00f81210b5600540018215037206a403a80130c79018600f803f01c10136009801f015e00dc01885ad1f561efc462803f09c21a9c02e4039803a004c0844037824200dc8c140038062007c00e8013092e269424884bd096a16540738129034a000c13780fe806f004c0188457092227ec01c80370eea01340df81b92692036c1c681c0809b004c0e24039809a018401c801f002600c422b8491000e27ec353801d0286010403183ec807303440098061003e00c422b8491000e0134270801d0c36290414689fb0c060d1c0e780090072260c94481a880c3007c01889fb0d2e041a026c01d002615ac2864039803e004c01884570922001c00e8099007212bc2b583e6807300c400e801308ca13847348c9d1b9218946b140318186007e15b83cd003a004c00f8031131a00e4270875f089500e6009801d0062263400f875f003e004c00e8031131a00e401e8425009a0a241d99183007a0c6c06880130ae2202c04b80fb1d6a023406b856b1bc101360098031003a127411f8db08073004c00e8031020a013422584cf0072202c302404d8062004c00e898d0ebe007a018c01f2172007c009801d091a05f401885df10ce203c1d78039101607ba01cc01d01a2004c0f883e5049e054a018c01f0026007424681a5006212140ca83b3013a0de200fc01d002600e405a801f0dca249c0cb86d301be1bfa00fc013003e00e60098060803f19b4841815a803b0f3400e80d10ede02ea00ec3cd01a2004c00f80b90072030c057801d045a013403d82cd004602a424b892f0bde00cc025808280f708b40618013039a077c3b291e122ce057c497404d81a20b7c0a781cc803b00e4061801f079a004c00e804d007e059c070808b00f5013602682bb01a900761e6801f02ce00e406183cd002601ec00e88c5038a022e01c803f0026030c46285ef079a138405780d1017205bc4dd816500b900fe0bb80711241007600f8039018600fc070801d049500fe0098039007e0f34061808b01a2034a03dc1370305014e05d83cc80730adc00fc3cd003e014c0b0809b08b201ec2338039082a244c05f904b0aa2)))) (q (q (ReplayFast.packedGroup 6 0x62c86584d70c81004e013802f00e6004c05e8019009e010c8f04019803e004c0558027005e06d403981bf000a455449c89370262076482a806500de043448f90450a39004e00f8027005e06d403981bf00c6001449c8019010e455449b83d920aa3aac709810d0e2e09ec0094019803e009c01781b5037e001449c859d01322204454887f10be155c039814500c601048aa893707b241540e98d6b194e03b408685a5123e06f41da80f9008a00dc0bd840d003101060178027008201240974041823e0102024c01f000a009c01781b5037e24e42ce809910fe217c2ab83d701da247c03c8881115206f401b854b208a024a01bc01f00c612c425986b702ae1a8c02e402f804e00140da801c804f00bc01b81b911fe206c00f802f006e05dc031806d004e0e3c0618a210b3a02640ec887f145602ac42f87ff076a3ff408692ee808f015401c40279036007c0368063004e011c47480c3139a273c2ce809903a621fc7c589ca808f206c1c583930072273201bc1c3006b1e947c2402f8002001400b893c8053007c031810501160adc70f4009803e018c15b8008804b093c400876102350076000893c801304140818e1e800b007c40d800100c616b41cb8067000a00740128029005e16d415b800903ea358c732874f1d6e2042017c01f0002018c30a8e131a9a262c016c105055900a640d801f072e018c0168029020a022c70f402d801204d40a683868053007c40d802500c6066c709802918fe4cbc05b8191050a09c40b9817101b6349470f8dad008e00b43e44029803e206c0318025019e0e5c05680b102b601a46d680291012251c0d18171025a1f4441182410cbe19940858e21012e0332014c01f00c6056c0348dad1c2611bc3f788a901ea01940d2862301ca018414b8d82804b206c00f80cf072e018c0ba9087265e202405580b30fde22a407a8065004a06943018e1302b6188c072806908de01846c182971b59009600f806300120e1c732862308de00fa00ec81b003e00140318397019e066c6818021003e018c67682b70039008600f806319da04d40a684bc8007007c0318ced056e000a002c81b003e033c1cb806303360f5c0738007000a340c00ec0750005001640d801f07ae008405580cf01ce018c1cb8067033616b400e8597000a17e43ca80d48043206c00f8063265e48ac2be858108e5007640d801f019e0f5c0738063072e019c0cd85ad002a00140558c97265e48ac228929c802b16b42fc801d01b600342068051017e0054155809d012a22dc2048089026e0cac2eb87111f0a04ca00ec00f02f6028c63480be800b007c000800700c60a44147807f001202840fa8d630e9e327473580db01622464206881302da1352001c01f0002018c67685b519821f3400183770a4a085441d8d0f16463342001c01f0002018c3e68ced19822f041bb85b5004220ec0fa8fba8003206c00f87870aea00dc2bb85ab0002018c0c280fb0006009470f8b430169000e00f881b030a03ec2bb8063000216ac2ba87870092387c5a18e131e32030404191ef000a054c1ec802f0005001600f80010092018c054816901c233b40678934800705a44ae40019036007c00e8575006e00041408279000615dc0b48063015216d40fa800502fa064401491fb221625542208e708053206c00f8063006e000413682810156000c2ba8179032205bc38b84f50fd600d200ec81b003e15dc001800100f606448fd81bf0aea00dc14080ab02d2168c0c183d9126e048c47b4001903615dc00081850192043400e8623005205ac017c0cf072e01ac7b24029803e02a4001857702d200140a9895a803b007c2da80a9000615dc0b48029000a00744ad813702a500a600f857500c600fc4568863053215dc2108f64803b007c2ba8063007e229c2bb81bf0152000c2b58005003a054c220880b0a4a0f5200ec81b02d2236485f8956800b007c40d80630aee05a42ba80cf072e201c00480e1088239aa000c81b006e09ec13785b503ea000c0c280c9000a0124048802906fe00042fb801c8053007c40d803704f609bc03185770b561e1c5878d3f029e03c46b8829b053a358c0048cc0803b007c40d85b503ea00dc137827b0006001402481850122018c4068f15000217642f7801d005e34fc6b98c511ada0904014804c8003206c00f8813107a203478a80fb0aee018c2d580370f0e03540008ae1015a049200ec01f1036000c2da81f5006e09bc13d80050bda205c42d880d104e01240c28577019202440df80630b5617bc017801d010a37646e98033045208542de8dbd1afa0ec43a9915b0c16372431b8db7011e000402b408f8f0e02bc05d816912c60d5200ec81b101a3c5401b801d048100be00f806302d2023c05680cb096a499461f401d803e00bc2f680630b4615d42e185c70eee199404f88a5133a1e3400e80f11ced024640d801f0aee061406480630b5600dc3c3850f0c1a1e0c1ad837f0bda00bc056814f101a17bc2fb8f150d3a1f54120804d8b86171c00e40498b7e15da00ec01f102e216c40a8fa510263cd408b83d9009a1c82002c1850aee16fc40d801f00c600dc2d18575194e37346b580ad2302203478a824108aa19940c084708007206c00f85770b5600dc3c383d7000e00940c280630b6a03ec0fa801d009200142fc800301a9001600f881b030a) (ReplayFast.packedGroup 5 0x140a081290041007e0018017027e288400e81af02c6221c3f880ab25ae007c35b813d002e04fc0a080218a3a09fc400401f8006001c00b8a2102c6221c426813f003a0e2c00480ab003e051c0328191002a07b42ad801901d6188c0108005029628aa010c127011a34ca00ec00302ee424c00880c7076a02ac06b40178386003e0a2800391fe000c0da893e8007005c00e816310f6038c00790870005003e003800102c6003c44088a910f6038c002851d01fe421c03281110296188c069867b01d1007600b8a208007066c067812701c2000400180870041005e00087a50b6206fc5ed400780e6000600b8973000e166c000806d003900060df8000803b009484a801c804b1fa4071802b0039001e4b98031000e0094046801701c200a494a40018002247201bc1e71035007e0ec801e805f14b440d402d92e2206a015c2c1103500a6000841e804f2a2440d402580020372011c46f003d00662ce801e802b0c5c40d40138612206a007c397103500361c9881a80130edc40d4007800a11044b940058002003c002893d001e004c00381c30286002429784f9074611740154009803e004c003800f0386050c311800d0156018c06380f30fe222bc025803f0d6e19ec3da864d003e17c40098063000e003c0e18623001a02ac06380f30fe222bc02586b70f6a11740028009016e02f42b585ad24d602e402c80da801f06e44b9801f1036003c00381b9035e018c00a8e0b02562d0c063800d015627e401480bd01b216b400c859308ba008c0c3817f033e09d40b3819c8047007c00781af00c60054705861502ba4c2a00cc1bb019900560dc800f001a004c00a87b5035e06ac01480d902ee16b425f82e90a12029c4b981110ef6044c28e89c30189005600f800f035e0034014826d050206e40bb80630b26025c08080d300b5003e00f800d00c6003c05e803b056e00b2007c01309f2117c22e85930b1a06e47f089730a3a05647b88800801b00340dc80131016003c27c858d037a00440d6851d004a25ca007c07104950036002893e800f004c40583c9000e0f540af80050026202c1e4800707aa01f403b81b50fc2007c0df80650156076449c40078002007c00983c9037e202c0028007001a02ac01e813b0232046c03281b503b2257a006c1b5003e001c0688063014a004c1e4880b001a046c040809d00fd003600985f3022a026c006800f037a008a003c013000a14140da811f004e001c00c81bd109604e43da84f902ae00541474027836a002200cc001003e02ac00983d123c206d41e481bf000a00644af805303b2019402f401980260c848f085050792202c2d6811b0262)) (q (ReplayFast.packedGroup 3 0x3ec33d80110026006e0018007006214740168009109213fc4548065007e017431180df0296001200cc001001e000c00380fb022200c428e8015060a059c197867b002200b4004884909fe22a4032805d02ca001406f40118002001c00a838b004e061c00882750271004e00180150026274a00bc0030012210c071810f12c1005600180011442058c44088a9110e21340f68017027e00741c58009002a06bc00f802100ba28ac00c8005011a31b46568c2d004601e473940198006003c003801702520474510855b003207b401080eb0c4605dc00f83b5027e16bc00d80330295008600b8a21027e00740d786b7027a) (q (ReplayFast.packedGroup 2 0x400a8005008e001e00780150402001c00a8005006e015400488490fde002c0028015006e005a002c0010006001c018851d022203ec00c801101a605243b38013003a003400d800909fe0194036814b012a00145b08e43020e0422006c015001a28f200ec0030002004c0188015005a0e2c01c80268023) (ReplayFast.packedGroup 1 0x206e40014001800600d40004003800600540188005000e00bc29889430006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34365 : (runProg 6 (evenMask 217) (s34365,get4 s34365 0) p34365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h63 h64 h78 h80 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4465 u26 26) u63 63) u90 90) u127 127)
  have u81 := (R (R (R (R Z4466 u26 26) u63 63) u90 90) u127 127)
  have u33 := (R (R (R (R Z4467 u26 26) u63 63) u90 90) u127 127)
  have u97 := (R (R (R (R Z4468 u26 26) u63 63) u90 90) u127 127)
  have u23 := (R (R (R (R (R Z5520 u26 26) u63 63) u87 87) u90 90) u127 127)
  have good : Claims4 f s34365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,(R (R Z5625 u26 26) u90 90),Z999,Z999⟩,⟨(R u43 Z1789 43),Z6833,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z7654 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨Z1137,Z5797,Z1137,Z1137⟩,⟨Z1975,(R Z6977 u24 24),Z1975,Z1975⟩,Z2749⟩,⟨⟨(R u65 Z437 65),(R (R Z5001 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,Z6206,Z1410,Z1410⟩,⟨(R Z2101 u72 72),Z7142,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u128 Z2886 128)⟩,⟨⟨(R u109 Z659 109),Z5373,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1555 78),Z6630,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2310 45),(R Z7503 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R (R (R (R Z5646 u26 26) u63 63) u90 90) u127 127),Z1028,Z1028⟩,⟨Z1859,Z6860,Z1859,Z1859⟩,⟨Z2626,(R Z7675 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1166 23),(R (R Z5846 u63 63) u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2021,Z7012,Z2021,Z2021⟩,Z2776⟩,⟨⟨Z500,Z5199,Z500,Z500⟩,⟨Z1438,(R Z6404 u24 24),Z1438,Z1438⟩,⟨(R Z2204 u110 110),Z7218,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z2970 u26 26)⟩,⟨⟨(R Z748 u16 16),(R (R Z5435 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,Z6718,Z1599,Z1599⟩,⟨(R u45 Z2335 45),Z7561,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1067 u17 17),(R (R Z5706 u63 63) u127 127),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1882,Z6896,Z1882,Z1882⟩,⟨Z2664,Z7748,Z2664,Z2664⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨Z1293,Z5998,Z1293,Z1293⟩,⟨Z2052,Z7076,Z2052,Z2052⟩,(R Z2834 u127 127)⟩,⟨⟨(R u107 Z558 107),Z5248,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R Z6466 u24 24),Z1471,Z1471⟩,⟨(R u107 Z2234 107),Z7418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2999⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5587 u26 26) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u80 Z1659 80),Z6742,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2490 49),Z7599,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,Z5757,Z1112,Z1112⟩,⟨(R u109 Z1936 109),Z6954,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),Z7788,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4942,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1390,Z6078,Z1390,Z1390⟩,⟨(R u8 Z2068 8),Z7103,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u80 Z603 80),(R (R Z5306 u63 63) u127 127),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1514,Z6546,Z1514,Z1514⟩,⟨(R u43 Z2252 43),Z7458,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z960 u17 17),(R (R Z5606 u26 26) u90 90),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1755 u33 33),Z6803,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2526 49),Z7628,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1009,(R (R Z5629 u26 26) u90 90),Z1009,Z1009⟩,⟨(R u107 Z1819 107),Z6843,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R Z7658 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z3765,Z191,Z191⟩,⟨Z1143,(R (R Z5806 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1982,Z6983,Z1982,Z1982⟩,Z2757⟩,⟨⟨(R u65 Z449 65),(R (R Z5020 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1419,(R Z6304 u24 24),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7149,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5393,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1567 u90 90),Z6654,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u109 Z2320 109),(R Z7509 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3165⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5650 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1864,Z6869,Z1864,Z1864⟩,⟨Z2645,(R Z7682 u24 24),Z2645,Z2645⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1245,(R (R Z5859 u63 63) u127 127),Z1245,Z1245⟩,⟨Z2032,Z7022,Z2032,Z2032⟩,Z2780⟩,⟨⟨(R u43 Z519 43),(R (R Z5221 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1448,Z6418,Z1448,Z1448⟩,⟨(R u43 Z2214 43),Z7248,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2975⟩,⟨⟨(R u80 Z753 80),(R (R Z5441 u26 26) u90 90),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1621 u127 127),Z6723,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7570 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5716 u63 63) u127 127),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1886,Z6933,Z1886,Z1886⟩,⟨Z2670,Z7757,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z302 8),Z3866,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1302 u81 81) u90 90),Z6010,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u8 Z2056 8),(R Z7083 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R Z586 u16 16),(R (R Z5276 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1496,(R Z6476 u24 24),Z1496,Z1496⟩,⟨(R u107 Z2238 107),(R Z7426 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R Z5591 u26 26) u90 90),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R u80 Z1665 80),Z6758,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7606,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3679,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1122,(R (R Z5773 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1955,Z6962,Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z7803,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4965 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,⟨Z2078,(R Z7110 u24 24),Z2078,Z2078⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 Z609 80),(R (R Z5314 u26 26) u90 90),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1519,Z6574,Z1519,Z1519⟩,⟨(R u107 Z2272 107),Z7465,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3091 128)⟩,⟨⟨Z982,(R (R Z5610 u26 26) u90 90),Z982,Z982⟩,⟨Z1770,Z6812,Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z7635 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z5635 u26 26) u90 90),Z1019,Z1019⟩,⟨(R Z1833 u97 97),Z6850,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2603 113),(R Z7664 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1147,Z5818,Z1147,Z1147⟩,⟨(R Z1991 u110 110),Z6996,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2764⟩,⟨⟨Z474,Z5042,Z474,Z474⟩,⟨Z1423,Z6328,Z1423,Z1423⟩,⟨Z2177,Z7159,Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5402 u63 63) u127 127),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1575,Z6666,Z1575,Z1575⟩,⟨(R u109 Z2324 109),Z7533,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z5661,Z1036,Z1036⟩,⟨Z1873,Z6875,Z1873,Z1873⟩,⟨Z2649,Z7701,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z260 8),Z3842,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5872 u63 63) u127 127),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2043,Z7028,Z2043,Z2043⟩,Z2784⟩,⟨⟨(R u107 Z542 107),(R (R Z5238 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1461 u90 90),Z6430,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2225 43),Z7279,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2986⟩,⟨⟨Z764,Z5474,Z764,Z764⟩,⟨Z1626,Z6728,Z1626,Z1626⟩,⟨Z2435,(R Z7574 u24 24),Z2435,Z2435⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1094 u81 81) u87 87),Z5728,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1890,Z6940,Z1890,Z1890⟩,⟨Z2674,Z7776,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z309 8),Z3881,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1360,Z6046,Z1360,Z1360⟩,⟨Z2060,Z7089,Z2060,Z2060⟩,Z2843⟩,⟨⟨(R Z591 u16 16),Z5288,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,(R Z6484 u24 24),Z1503,Z1503⟩,⟨Z2242,(R Z7430 u24 24),Z2242,Z2242⟩,Z3052⟩,⟨⟨Z921,(R (R Z5596 u26 26) u90 90),Z921,Z921⟩,⟨(R u128 Z1669 128),Z6785,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2511 113),Z7616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩⟩,⟨⟨⟨Z161,Z3686,Z161,Z161⟩,⟨Z1127,(R (R Z5787 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1964,Z6967,Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z7819,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4982 u26 26) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1399,Z6130,Z1399,Z1399⟩,⟨Z2087,(R Z7114 u24 24),Z2087,Z2087⟩,Z2878⟩,⟨⟨(R u45 Z631 45),(R (R Z5342 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1534,Z6586,Z1534,Z1534⟩,⟨(R u107 Z2276 107),Z7476,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z986 u81 81),(R (R Z5615 u26 26) u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1774,(R Z6819 u24 24),Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R Z7645 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3498,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1023,(R (R Z5640 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1850,Z6856,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z7670 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1162 23),Z5828,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1996,Z7005,Z1996,Z1996⟩,Z2772⟩,⟨⟨(R u78 Z486 78),Z5047,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1433,Z6374,Z1433,Z1433⟩,⟨Z2197,Z7167,Z2197,Z2197⟩,Z2952⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R Z5416 u63 63) u127 127),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u23 Z1583 23),Z6690,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7550,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3598,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1040,(R (R Z5692 u63 63) u127 127),Z1040,Z1040⟩,⟨Z1877,(R Z6889 u24 24),Z1877,Z1877⟩,⟨Z2660,Z7735,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z282 78),Z3848,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1276 u17 17) u26 26),Z5978,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2048,Z7068,Z2048,Z2048⟩,(R u23 Z2797 23)⟩,⟨⟨(R u107 Z551 107),(R (R Z5242 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1465 u90 90),(R Z6450 u24 24),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2229 107),Z7405,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5487 u63 63) u127 127),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6736 u24 24),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7583,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 (R Z3313 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,(R (R Z5746 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u109 Z1924 109),Z6949,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2678,Z7783,Z2678,Z2678⟩⟩,⟨⟨Z344,Z4930,Z344,Z344⟩,⟨Z1383,Z6058,Z1383,Z1383⟩,⟨(R u8 Z2064 8),(R Z7095 u24 24),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u80 Z596 80),Z5296,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1507,Z6518,Z1507,Z1507⟩,⟨(R u43 Z2248 43),Z7454,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z932 u81 81),(R (R Z5600 u26 26) u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1742,(R Z6794 u24 24),Z1742,Z1742⟩,⟨Z2522,Z7621,Z2522,Z2522⟩,Z3337⟩⟩,⟨⟨⟨Z177,Z3756,Z177,Z177⟩,⟨Z1133,Z5791,Z1133,Z1133⟩,⟨Z1969,(R Z6973 u24 24),Z1969,Z1969⟩,⟨Z2731,Z7838,Z2731,Z2731⟩⟩,⟨⟨Z406,(R (R Z4986 u26 26) u90 90),Z406,Z406⟩,⟨Z1404,Z6158,Z1404,Z1404⟩,⟨(R Z2097 u72 72),Z7132,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2882⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5348 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),Z6606,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),(R Z7489 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z992,(R (R Z5621 u26 26) u90 90),Z992,Z992⟩,⟨(R Z1780 u97 97),(R Z6823 u24 24),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7649 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,(R (R Z5626 u26 26) u90 90),Z1003,Z1003⟩,⟨(R Z1807 u33 33),Z6836,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨Z2574,(R Z7655 u24 24),Z2574,Z2574⟩⟩,⟨⟨(R Z188 u72 72),Z3762,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1138,Z5798,Z1138,Z1138⟩,⟨Z1976,(R Z6978 u24 24),Z1976,Z1976⟩,Z2750⟩,⟨⟨(R u65 Z440 65),(R (R Z5011 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z6218,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7146,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2889⟩,⟨⟨(R u109 Z660 109),Z5384,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1559 78),Z6634,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2311 45),(R Z7506 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R Z5647 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1861,Z6861,Z1861,Z1861⟩,⟨Z2628,(R Z7678 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1167 23),(R (R Z5851 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2025,Z7013,Z2025,Z2025⟩,Z2777⟩,⟨⟨(R u78 Z503 78),Z5201,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1444,Z6406,Z1444,Z1444⟩,⟨Z2205,(R Z7229 u24 24),Z2205,Z2205⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z749 u16 16),(R (R Z5437 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1610,(R Z6719 u24 24),Z1610,Z1610⟩,⟨(R u45 Z2337 45),Z7562,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5708,Z1076,Z1076⟩,⟨Z1883,Z6897,Z1883,Z1883⟩,⟨Z2665,Z7754,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z293 78),Z3861,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1296,Z6002,Z1296,Z1296⟩,⟨(R u8 Z2053 8),Z7077,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z559,(R (R Z5257 u63 63) u127 127),Z559,Z559⟩,⟨Z1490,(R Z6470 u24 24),Z1490,Z1490⟩,⟨(R u107 Z2235 107),Z7419,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z5588 u26 26) u90 90),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u128 Z1660 128),Z6743,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2495 49),Z7600,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3318⟩⟩,⟨⟨⟨Z139,Z3658,Z139,Z139⟩,⟨Z1113,Z5758,Z1113,Z1113⟩,⟨(R Z1939 u97 97),Z6956,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u49 Z2688 49),Z7791,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4946,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1391,Z6082,Z1391,Z1391⟩,⟨(R u8 Z2069 8),Z7104,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2870⟩,⟨⟨(R u80 Z604 80),Z5308,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1515,Z6554,Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z7462,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3085 128)⟩,⟨⟨Z970,(R (R (R (R Z5607 u26 26) u63 63) u90 90) u127 127),Z970,Z970⟩,⟨(R Z1756 u33 33),(R Z6806 u24 24),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2527 49),Z7630,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3465,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1016,(R (R Z5630 u26 26) u90 90),Z1016,Z1016⟩,⟨(R u107 Z1827 107),Z6845,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z7661 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3773,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1144,Z5807,Z1144,Z1144⟩,⟨Z1985,Z6986,Z1985,Z1985⟩,Z2759⟩,⟨⟨Z455,Z5023,Z455,Z455⟩,⟨Z1420,Z6314,Z1420,Z1420⟩,⟨Z2155,Z7150,Z2155,Z2155⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z5394,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1572,Z6657,Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z7513,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1033,(R (R (R (R Z5651 u26 26) u63 63) u90 90) u127 127),Z1033,Z1033⟩,⟨Z1866,Z6870,Z1866,Z1866⟩,⟨Z2646,(R Z7683 u24 24),Z2646,Z2646⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5861 u63 63) u127 127),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2035,Z7023,Z2035,Z2035⟩,Z2781⟩,⟨⟨(R u43 Z522 43),(R (R Z5235 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1449,Z6422,Z1449,Z1449⟩,⟨(R u43 Z2222 43),Z7258,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2978⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z5442 u26 26) u63 63) u90 90) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6725,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7571 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5717,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1887,(R Z6934 u24 24),Z1887,Z1887⟩,⟨Z2671,Z7764,Z2671,Z2671⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3868,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R Z1304 u81 81) u90 90),Z6014,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2057,Z7085,Z2057,Z2057⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z587 u16 16),Z5280,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1497,(R Z6478 u24 24),Z1497,Z1497⟩,⟨(R u107 Z2239 107),(R Z7427 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z906 u17 17),(R (R Z5592 u26 26) u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u128 Z1666 128),(R Z6781 u24 24),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2506 113),Z7608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3680,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1123,(R (R Z5778 u63 63) u127 127),Z1123,Z1123⟩,⟨Z1956,Z6963,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7804,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4979 u26 26) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z6118,Z1395,Z1395⟩,⟨Z2080,(R Z7111 u24 24),Z2080,Z2080⟩,(R u128 Z2875 128)⟩,⟨⟨(R u80 Z610 80),Z5316,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1521,Z6578,Z1521,Z1521⟩,⟨(R u107 Z2273 107),Z7468,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3093⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5611 u26 26) u90 90),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1771,Z6813,Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R Z7639 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1020,(R (R Z5636 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1837,Z6851,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7667 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1159 23),Z5819,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z1993 u110 110),Z7001,(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2768⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5044,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1430,Z6334,Z1430,Z1430⟩,⟨Z2178,Z7160,Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5403,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u23 Z1577 23),Z6674,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2325 109),Z7535,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,(R (R Z5671 u63 63) u127 127),Z1037,Z1037⟩,⟨Z1874,Z6878,Z1874,Z1874⟩,⟨Z2650,Z7706,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z263 8),Z3843,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5954,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2044,Z7031,Z2044,Z2044⟩,Z2785⟩,⟨⟨(R u107 Z545 107),(R (R Z5239 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1462 u90 90),Z6434,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2226 107),Z7280,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2989⟩,⟨⟨Z776,Z5475,Z776,Z776⟩,⟨(R (R Z1648 u16 16) u64 64),Z6733,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z7575 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z5730,Z1095,Z1095⟩,⟨(R u45 Z1892 45),Z6941,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z7777,Z2675,Z2675⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4921,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1361,Z6050,Z1361,Z1361⟩,⟨Z2061,Z7090,Z2061,Z2061⟩,Z2846⟩,⟨⟨(R u80 Z592 80),Z5290,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1504,(R Z6486 u24 24),Z1504,Z1504⟩,⟨(R u43 Z2243 43),(R Z7431 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3067⟩,⟨⟨Z922,(R (R (R (R Z5597 u26 26) u63 63) u90 90) u127 127),Z922,Z922⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6787,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2512 113),Z7618,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3326⟩⟩,⟨⟨⟨Z165,Z3708,Z165,Z165⟩,⟨Z1128,(R (R Z5788 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1965,Z6968,Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z7820,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4983 u26 26) u90 90),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1400,Z6132,Z1400,Z1400⟩,⟨Z2089,(R Z7115 u24 24),Z2089,Z2089⟩,Z2879⟩,⟨⟨(R u45 Z633 45),(R (R Z5343 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6588,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2277 107),Z7477,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3102⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R (R (R Z5616 u26 26) u63 63) u90 90) u127 127),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1775,(R Z6820 u24 24),Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R Z7646 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z1025,(R (R Z5641 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1853,Z6857,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7671 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1163 23),Z5840,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2006,Z7006,Z2006,Z2006⟩,Z2773⟩,⟨⟨(R u78 Z492 78),(R (R Z5055 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1434 u26 26),Z6386,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2201,Z7193,Z2201,Z2201⟩,Z2958⟩,⟨⟨Z724,(R (R Z5431 u26 26) u90 90),Z724,Z724⟩,⟨Z1584,Z6694,Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z7552,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R (R Z5697 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1878,Z6892,Z1878,Z1878⟩,⟨Z2661,Z7737,Z2661,Z2661⟩⟩,⟨⟨Z283,Z3849,Z283,Z283⟩,⟨(R (R Z1278 u17 17) u26 26),(R Z5982 u24 24),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2049,(R Z7070 u24 24),Z2049,Z2049⟩,(R u23 Z2806 23)⟩,⟨⟨(R u107 Z554 107),(R (R Z5244 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z6454 u24 24),Z1466,Z1466⟩,⟨(R u107 Z2230 107),(R Z7411 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u80 Z809 80),Z5489,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1653,Z6738,Z1653,Z1653⟩,⟨(R (R Z2460 u16 16) u64 64),Z7588,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1103,Z5750,Z1103,Z1103⟩,⟨(R u109 Z1925 109),Z6950,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2679,Z7784,Z2679,Z2679⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4931,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1387,Z6062,Z1387,Z1387⟩,⟨(R u8 Z2065 8),Z7098,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u80 Z597 80),(R (R Z5297 u63 63) u127 127),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1509,Z6526,Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z7455,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5601 u26 26) u90 90),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1746,Z6797,Z1746,Z1746⟩,⟨(R u49 Z2523 49),Z7623,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3351⟩⟩,⟨⟨⟨Z181,Z3758,Z181,Z181⟩,⟨Z1134,Z5792,Z1134,Z1134⟩,⟨Z1970,(R Z6974 u24 24),Z1970,Z1970⟩,⟨Z2734,Z7849,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4988 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z6182,Z1407,Z1407⟩,⟨(R Z2098 u72 72),Z7134,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5349 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1548 78),Z6608,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2300 45),Z7492,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z993,(R (R Z5622 u26 26) u90 90),Z993,Z993⟩,⟨(R Z1781 u97 97),(R Z6824 u24 24),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7650 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,(R (R Z5627 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u107 Z1815 107),Z6839,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z7656 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R Z189 u72 72),Z3763,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,Z5799,Z1140,Z1140⟩,⟨Z1979,(R Z6979 u24 24),Z1979,Z1979⟩,Z2754⟩,⟨⟨(R u65 Z443 65),Z5012,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1413,Z6298,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7147,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2893⟩,⟨⟨(R u109 Z663 109),(R (R Z5389 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1561 78),Z6638,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2312 45),(R Z7507 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3153 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5648 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1862,Z6863,Z1862,Z1862⟩,⟨Z2640,(R Z7679 u24 24),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,(R (R Z5852 u63 63) u127 127),Z1238,Z1238⟩,⟨Z2026,Z7014,Z2026,Z2026⟩,Z2778⟩,⟨⟨(R Z509 u90 90),Z5212,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1446,Z6410,Z1446,Z1446⟩,⟨(R Z2206 u110 110),(R Z7232 u24 24),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u80 Z751 80),(R (R Z5438 u26 26) u90 90),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1619 u87 87),Z6721,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7568 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨Z1077,Z5709,Z1077,Z1077⟩,⟨Z1884,Z6898,Z1884,Z1884⟩,⟨Z2666,Z7755,Z2666,Z2666⟩⟩,⟨⟨(R Z296 u72 72),Z3862,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1299,Z6006,Z1299,Z1299⟩,⟨Z2054,Z7078,Z2054,Z2054⟩,(R Z2836 u87 87)⟩,⟨⟨Z565,Z5258,Z565,Z565⟩,⟨Z1493,(R Z6472 u24 24),Z1493,Z1493⟩,⟨(R u107 Z2236 107),(R Z7424 u24 24),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z883,(R (R Z5589 u26 26) u90 90),Z883,Z883⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6744,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2496 49),Z7601,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1114,(R (R Z5760 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1943,Z6957,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z7797,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4962,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,Z6086,Z1392,Z1392⟩,⟨Z2076,(R Z7108 u24 24),Z2076,Z2076⟩,(R u128 Z2871 128)⟩,⟨⟨Z605,(R (R Z5311 u63 63) u127 127),Z605,Z605⟩,⟨Z1516,Z6570,Z1516,Z1516⟩,⟨(R u107 Z2270 107),Z7463,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3089 128)⟩,⟨⟨Z971,(R (R Z5608 u26 26) u90 90),Z971,Z971⟩,⟨Z1768,Z6809,Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z7633 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R (R (R (R Z5631 u26 26) u63 63) u90 90) u127 127),Z1017,Z1017⟩,⟨(R u107 Z1828 107),Z6848,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z7662 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3774,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1145,Z5808,Z1145,Z1145⟩,⟨Z1988,Z6992,Z1988,Z1988⟩,Z2762⟩,⟨⟨Z459,Z5031,Z459,Z459⟩,⟨Z1421,Z6320,Z1421,Z1421⟩,⟨Z2175,Z7152,Z2175,Z2175⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z702 78),Z5398,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1573,Z6658,Z1573,Z1573⟩,⟨(R u109 Z2322 109),Z7522,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R (R (R (R Z5652 u26 26) u63 63) u90 90) u127 127),Z1034,Z1034⟩,⟨Z1867,Z6871,Z1867,Z1867⟩,⟨Z2647,Z7691,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z251 8),Z3831,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1249 u87 87),(R (R Z5867 u63 63) u127 127),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2038,Z7024,Z2038,Z2038⟩,Z2782⟩,⟨⟨(R u43 Z530 43),(R (R Z5236 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1459,Z6426,Z1459,Z1459⟩,⟨(R u43 Z2223 43),Z7261,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2983⟩,⟨⟨(R u80 Z756 80),Z5454,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6726,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7572 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5723,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1888,Z6937,Z1888,Z1888⟩,⟨Z2672,Z7770,Z2672,Z2672⟩⟩,⟨⟨(R u8 Z305 8),Z3874,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6018,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u8 Z2058 8),Z7086,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2840⟩,⟨⟨(R Z588 u16 16),Z5283,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1499,(R Z6480 u24 24),Z1499,Z1499⟩,⟨(R u107 Z2240 107),(R Z7428 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z5593 u26 26) u90 90),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R u128 (R u80 Z1667 80) 128),Z6783,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2507 113),Z7612,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3683,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1124,(R (R Z5782 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1959,Z6965,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7805,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4980 u26 26) u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1397,(R Z6122 u24 24),Z1397,Z1397⟩,⟨Z2081,(R Z7112 u24 24),Z2081,Z2081⟩,Z2876⟩,⟨⟨Z615,(R (R Z5326 u63 63) u127 127),Z615,Z615⟩,⟨Z1523,Z6580,Z1523,Z1523⟩,⟨(R u107 Z2274 107),Z7474,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u128 Z3095 128)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5612 u26 26) u90 90),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1772,Z6815,Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z7643 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R (R (R (R Z5637 u26 26) u63 63) u90 90) u127 127),Z1021,Z1021⟩,⟨Z1840,Z6852,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z7668 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1160 23),Z5825,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z1994 u110 110),Z7003,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2769⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5045,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1431,Z6350,Z1431,Z1431⟩,⟨Z2195,Z7163,Z2195,Z2195⟩,Z2942⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5405,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1578,Z6676,Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z7540,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5678,Z1038,Z1038⟩,⟨Z1875,Z6887,Z1875,Z1875⟩,⟨Z2651,Z7719,Z2651,Z2651⟩⟩,⟨⟨(R Z272 u14 14),Z3845,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1253 u72 72),Z5956,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2046,Z7034,Z2046,Z2046⟩,Z2786⟩,⟨⟨(R u107 Z547 107),(R (R Z5240 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1463 u90 90),Z6438,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2227 107),(R Z7399 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2993⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5476,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6734,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R Z7576 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1100,Z5741,Z1100,Z1100⟩,⟨(R u45 Z1898 45),Z6942,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2676,Z7778,Z2676,Z2676⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4924 u26 26) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1362,(R Z6054 u24 24),Z1362,Z1362⟩,⟨(R u8 Z2062 8),Z7091,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2852⟩,⟨⟨Z593,Z5292,Z593,Z593⟩,⟨Z1505,Z6498,Z1505,Z1505⟩,⟨(R u43 Z2245 43),(R Z7432 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5598 u26 26) u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6788,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2515 113),Z7619,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3327⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1131,Z5789,Z1131,Z1131⟩,⟨Z1966,Z6969,Z1966,Z1966⟩,⟨(R u113 Z2725 113),Z7830,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4984 u26 26) u90 90),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1401,Z6150,Z1401,Z1401⟩,⟨Z2092,Z7122,Z2092,Z2092⟩,(R u128 Z2880 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z5344 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1541 u26 26),Z6590,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2278 107),Z7479,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3105⟩,⟨⟨Z989,(R (R Z5617 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1778 u97 97),(R Z6821 u24 24),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2552 113),(R Z7647 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R (R (R (R Z5642 u26 26) u63 63) u90 90) u127 127),Z1026,Z1026⟩,⟨Z1856,Z6858,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7673 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1164 23),(R (R Z5842 u63 63) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2018,Z7010,Z2018,Z2018⟩,Z2774⟩,⟨⟨(R u78 Z496 78),(R (R Z5056 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1435 u26 26),Z6394,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2202 u110 110),Z7206,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2963⟩,⟨⟨(R Z746 u16 16),(R (R Z5432 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1586 23),Z6716,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2331 45),Z7557,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R Z5701 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1879,Z6893,Z1879,Z1879⟩,⟨Z2662,Z7738,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z290 78),Z3854,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1279 u17 17) u26 26),(R Z5984 u24 24),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2050,Z7073,Z2050,Z2050⟩,Z2816⟩,⟨⟨(R u107 Z556 107),(R (R Z5245 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,(R Z6458 u24 24),Z1467,Z1467⟩,⟨(R u107 Z2232 107),Z7414,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5493 u63 63) u127 127),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u80 Z1654 80),Z6739,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7591,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,(R (R Z5751 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u109 Z1930 109),Z6951,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2680,Z7785,Z2680,Z2680⟩⟩,⟨⟨(R Z348 u72 72),Z4935,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1388,Z6066,Z1388,Z1388⟩,⟨Z2066,Z7101,Z2066,Z2066⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z599,(R (R Z5302 u63 63) u127 127),Z599,Z599⟩,⟨Z1510,Z6534,Z1510,Z1510⟩,⟨(R u43 Z2250 43),Z7456,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u128 Z3079 128)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5602 u26 26) u90 90),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1749,Z6798,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z7624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩⟩,⟨⟨⟨Z182,Z3759,Z182,Z182⟩,⟨Z1135,Z5793,Z1135,Z1135⟩,⟨Z1972,(R Z6975 u24 24),Z1972,Z1972⟩,Z2743⟩,⟨⟨(R u1 Z423 1),(R (R Z4989 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1408,(R Z6186 u24 24),Z1408,Z1408⟩,⟨(R Z2099 u72 72),Z7139,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u128 Z2884 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5350 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1553 78),Z6614,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2301 45),Z7495,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z997,(R (R Z5623 u26 26) u90 90),Z997,Z997⟩,⟨(R Z1782 u97 97),(R Z6825 u24 24),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7652 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,(R (R Z5628 u26 26) u90 90),Z1005,Z1005⟩,⟨(R u107 Z1818 107),Z6842,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z7657 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3764,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1142,(R (R Z5801 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1981,(R Z6980 u24 24),Z1981,Z1981⟩,Z2756⟩,⟨⟨(R u65 Z446 65),Z5014,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R Z6302 u24 24),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7148,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z664 109),Z5392,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1565 78),Z6646,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2319 109),(R Z7508 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R (R (R Z5649 u26 26) u63 63) u90 90) u127 127),Z1031,Z1031⟩,⟨Z1863,Z6866,Z1863,Z1863⟩,⟨Z2641,(R Z7680 u24 24),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1240,Z5854,Z1240,Z1240⟩,⟨Z2029,Z7016,Z2029,Z2029⟩,Z2779⟩,⟨⟨Z512,Z5219,Z512,Z512⟩,⟨Z1447,Z6414,Z1447,Z1447⟩,⟨(R u43 Z2212 43),(R Z7234 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2973⟩,⟨⟨(R u80 Z752 80),(R (R Z5440 u26 26) u90 90),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6722,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7569 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z1078,Z5711,Z1078,Z1078⟩,⟨Z1885,(R Z6905 u24 24),Z1885,Z1885⟩,⟨Z2669,Z7756,Z2669,Z2669⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R (R Z1301 u81 81) u90 90),Z6008,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2055,Z7079,Z2055,Z2055⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z579,(R (R Z5267 u63 63) u127 127),Z579,Z579⟩,⟨Z1494,(R Z6474 u24 24),Z1494,Z1494⟩,⟨(R u107 Z2237 107),(R Z7425 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z5590 u26 26) u90 90),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1662,Z6745,Z1662,Z1662⟩,⟨(R u49 Z2499 49),Z7602,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3672,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1115,Z5768,Z1115,Z1115⟩,⟨Z1949,(R Z6959 u24 24),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z7798,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4963,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1393,Z6090,Z1393,Z1393⟩,⟨Z2077,(R Z7109 u24 24),Z2077,Z2077⟩,Z2873⟩,⟨⟨(R u80 Z608 80),(R (R Z5312 u63 63) u127 127),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1517,Z6572,Z1517,Z1517⟩,⟨(R u107 Z2271 107),Z7464,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u128 Z3090 128)⟩,⟨⟨Z972,(R (R Z5609 u26 26) u90 90),Z972,Z972⟩,⟨Z1769,Z6811,Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R Z7634 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5632 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u107 Z1830 107),Z6849,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R Z7663 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3793,Z194,Z194⟩,⟨Z1146,(R (R Z5815 u63 63) u127 127),Z1146,Z1146⟩,⟨(R Z1990 u110 110),Z6995,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2763⟩,⟨⟨Z463,Z5032,Z463,Z463⟩,⟨Z1422,Z6326,Z1422,Z1422⟩,⟨Z2176,Z7158,Z2176,Z2176⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z705 78),Z5399,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u23 Z1574 23),Z6659,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2323 109),Z7525,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,Z5653,Z1035,Z1035⟩,⟨Z1870,Z6872,Z1870,Z1870⟩,⟨Z2648,Z7699,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z259 8),Z3832,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5870 u63 63) u127 127),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2041,Z7027,Z2041,Z2041⟩,Z2783⟩,⟨⟨(R u43 Z531 43),(R (R Z5237 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),Z6428,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2224 43),Z7262,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2984⟩,⟨⟨(R u80 Z758 80),Z5473,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1625,Z6727,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7573 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1093 u81 81),Z5725,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1889,Z6938,Z1889,Z1889⟩,⟨Z2673,Z7772,Z2673,Z2673⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3875,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R Z1306 u81 81),Z6022,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u8 Z2059 8),Z7087,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2841⟩,⟨⟨(R Z590 u16 16),Z5286,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1500,(R Z6482 u24 24),Z1500,Z1500⟩,⟨(R u107 Z2241 107),(R Z7429 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z5595 u26 26) u90 90),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u80 Z1668 80),Z6784,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2508 113),Z7613,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3684,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1125,(R (R Z5785 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1962,Z6966,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z7818,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4981 u26 26) u90 90),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1398,(R Z6124 u24 24),Z1398,Z1398⟩,⟨Z2086,(R Z7113 u24 24),Z2086,Z2086⟩,(R u128 Z2877 128)⟩,⟨⟨Z618,(R (R Z5340 u26 26) u90 90),Z618,Z618⟩,⟨Z1528,Z6582,Z1528,Z1528⟩,⟨(R u107 Z2275 107),Z7475,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3096 128)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5614 u26 26) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1773,Z6816,Z1773,Z1773⟩,⟨(R u113 Z2549 113),(R Z7644 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R (R Z5638 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1849,Z6853,Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z7669 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1161 23),(R (R Z5827 u63 63) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z1995 u110 110),Z7004,(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2770⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5046 u63 63) u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1432,Z6366,Z1432,Z1432⟩,⟨Z2196,Z7164,Z2196,Z2196⟩,Z2946⟩,⟨⟨(R u78 Z714 78),(R (R Z5414 u63 63) u127 127),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u23 Z1580 23),Z6682,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2327 109),Z7546,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,Z5685,Z1039,Z1039⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,⟨Z2652,Z7734,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z281 78),Z3847,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1275 u17 17) u26 26),Z5970,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2047,Z7050,Z2047,Z2047⟩,Z2787⟩,⟨⟨(R u107 Z548 107),(R (R Z5241 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1464,Z6442,Z1464,Z1464⟩,⟨(R u107 Z2228 107),Z7402,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5482,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6735,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7582,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R Z3312 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R (R Z5742 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u109 Z1918 109),(R Z6947 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2677,Z7782,Z2677,Z2677⟩⟩,⟨⟨Z341,Z4928,Z341,Z341⟩,⟨Z1365,(R Z6056 u24 24),Z1365,Z1365⟩,⟨Z2063,Z7092,Z2063,Z2063⟩,(R Z2863 u24 24)⟩,⟨⟨Z594,Z5295,Z594,Z594⟩,⟨Z1506,Z6506,Z1506,Z1506⟩,⟨(R u43 Z2247 43),Z7451,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5599 u26 26) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1731,Z6793,Z1731,Z1731⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7620,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3328⟩⟩,⟨⟨⟨Z176,Z3733,Z176,Z176⟩,⟨Z1132,Z5790,Z1132,Z1132⟩,⟨Z1967,(R Z6972 u24 24),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z7834,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4985 u26 26) u90 90),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1403,Z6154,Z1403,Z1403⟩,⟨Z2096,Z7131,Z2096,Z2096⟩,(R u128 Z2881 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5347 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),Z6594,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨Z2294,Z7483,Z2294,Z2294⟩,(R u45 Z3113 45)⟩,⟨⟨Z991,(R (R Z5618 u26 26) u90 90),Z991,Z991⟩,⟨(R Z1779 u97 97),(R Z6822 u24 24),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2553 113),(R Z7648 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R Z5644 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1858,Z6859,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7674 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1165 23),Z5843,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2020,Z7011,Z2020,Z2020⟩,Z2775⟩,⟨⟨(R u78 Z498 78),(R (R Z5195 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1437 u26 26),(R Z6402 u24 24),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R Z2203 u110 110),(R Z7215 u24 24),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z747 u16 16),(R (R Z5433 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1589 23),Z6717,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2332 45),Z7558,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3604,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1044 23),Z5705,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1881,Z6895,Z1881,Z1881⟩,⟨Z2663,Z7739,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z291 78),Z3858,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1292,Z5994,Z1292,Z1292⟩,⟨Z2051,Z7074,Z2051,Z2051⟩,Z2819⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z5246 u26 26) u63 63) u90 90) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,(R Z6460 u24 24),Z1468,Z1468⟩,⟨(R u107 Z2233 107),Z7417,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5498 u63 63) u127 127),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1656,Z6740,Z1656,Z1656⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7597,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,Z5755,Z1105,Z1105⟩,⟨(R u109 Z1931 109),Z6953,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z7787,Z2681,Z2681⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4939 u26 26) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,Z6074,Z1389,Z1389⟩,⟨(R u8 Z2067 8),Z7102,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2867⟩,⟨⟨(R u80 Z602 80),Z5305,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1513,Z6542,Z1513,Z1513⟩,⟨(R u43 Z2251 43),Z7457,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3080⟩,⟨⟨Z936,(R (R Z5605 u26 26) u90 90),Z936,Z936⟩,⟨(R Z1754 u33 33),Z6800,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2525 49),Z7627,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨Z183,Z3760,Z183,Z183⟩,⟨Z1136,Z5794,Z1136,Z1136⟩,⟨Z1973,(R Z6976 u24 24),Z1973,Z1973⟩,Z2748⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4990 u26 26) u63 63) u90 90) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6198,Z1409,Z1409⟩,⟨(R Z2100 u72 72),Z7141,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2885⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1554,Z6616,Z1554,Z1554⟩,⟨(R u45 Z2309 45),(R Z7502 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z998,(R (R (R (R Z5624 u26 26) u63 63) u90 90) u127 127),Z998,Z998⟩,⟨Z1784,(R Z6826 u24 24),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z7653 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34365 ok34365)
