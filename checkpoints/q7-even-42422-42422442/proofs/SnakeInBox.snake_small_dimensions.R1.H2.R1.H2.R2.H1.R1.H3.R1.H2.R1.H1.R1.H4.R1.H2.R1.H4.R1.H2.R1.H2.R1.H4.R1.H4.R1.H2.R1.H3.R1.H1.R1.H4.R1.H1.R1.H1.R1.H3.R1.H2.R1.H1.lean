import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249034485) (lf 936838887815544844) (lf 57349)) (node (lf 417827) (lf 819744752982736926) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 7084369463003828371480) (lf 4362592317) (lf 4362592317)) (node (lf 778319) (lf 7084387493895012302902) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3293461) (lf 140748226986004) (lf 84122371432583)) (node (lf 128105521160329) (lf 107214598504502) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 9371720695450234617886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 8855355995265201438784) (lf 16443547845) (lf 16443547845))) (node (node (lf 87970662170760) (lf 3424585) (lf 7010591500505180471332) (lf 87970662170760)) (node (lf 7583834157) (lf 918821195066474526) (lf 7583834157) (lf 7583834157)) (node (lf 8781650092016033906830) (lf 139649252048936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 17181179987) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 119309428072601) (lf 3408249) (lf 140750642249788) (lf 119309428072601)) (node (lf 864792845495894168) (lf 1008916277358231624) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778263) (lf 8855355984270085161004) (lf 778263) (lf 778263)) (node (lf 141303419363561) (lf 140748226887688) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1204363) (lf 141304358985967) (lf 1071950177184858124) (lf 1204363)) (node (lf 1026913085091496068) (lf 1008913530189774888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1614019) (lf 7379562404179991855128) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 918834387595395126) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 936839992696242214) (lf 7379454313395251101828)) (node (lf 129204227498123) (lf 1008913531800387648) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560226109437932765320) (lf 7084387480700872769566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 8855355999663247949896) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074131) (lf 3408215) (lf 8781532974780047196196) (lf 46730922074131)) (node (lf 133603213598867) (lf 1144006673993547816) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573321) (lf 8855301938875533361192) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177933) (lf 950360687853895722) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671579283) (lf 107212585435160) (lf 1153052359242137662) (lf 10671579283)) (node (lf 105015911211163) (lf 1144037460319125600) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 131953610063926) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 7674647250169005228040) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630814725) (lf 17248821441) (lf 140750642249740) (lf 4630814725)) (node (lf 127005875298439) (lf 12483584058) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 918817894920978456) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8265006138411358617658) (lf 1990885) (lf 1990885))) (node (node (lf 1206988890263601156) (lf 3244337) (lf 1071957877122252856) (lf 1206988890263601156)) (node (lf 3020201997) (lf 1008919579315667022) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 900806794946347038) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 9371900865823608832078) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2080563219) (lf 3539297) (lf 1044928579018129450) (lf 2080563219)) (node (lf 105015777091735) (lf 13825605710) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966728) (lf 8855446054063609479208) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503584177088541573198) (lf 130856044576828) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10551960982613777367054) (lf 131954482741360) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956091) (lf 6715371531134182948888) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 123158187999296) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 8560145008904202862600) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 7231871352502177021966) (lf 9597689991)) (node (lf 31338833158153) (lf 15033172035) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 6862945487022662680606) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 9371873833230728282170) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956871) (lf 3244349) (lf 140751448309840) (lf 9731956871)) (node (lf 11476983951) (lf 10201727000) (lf 11476983951) (lf 11476983951)) (node (lf 129756131049668) (lf 9371954882630858309662) (lf 129756131049668) (lf 129756131049668)) (node (lf 7315742795) (lf 1004417075240370184) (lf 7315742795) (lf 7315742795))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 7674701319752812838968) (lf 10330573011789929414664)) (node (lf 66524279136297) (lf 954865385248292922) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632852) (lf 7527091331768779194412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718415) (lf 1062924286097981448) (lf 17114718415) (lf 17114718415))) (node (node (lf 123705863954577) (lf 878307490654584856) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 8264916047727113371672) (lf 12953575583) (lf 12953575583)) (node (lf 1007643) (lf 139651667968076) (lf 1007643) (lf 1007643)) (node (lf 113643491687329514818043960) (lf 1071934784021839884) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 155655) (lf 140754267570412) (lf 1098968476816801804) (lf 155655)) (node (lf 1466531) (lf 900809546275553310) (lf 1466531) (lf 1466531)) (node (lf 106115691389089) (lf 8855256894083166552088) (lf 106115691389089) (lf 106115691389089)) (node (lf 1827023) (lf 7822257256844736544822) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370119) (lf 3473689) (lf 140747420958740) (lf 110511187370119)) (node (lf 1044936279962468488) (lf 954870335869190202) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 109961766567966) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 8855365002464456196160) (lf 7449944167) (lf 7449944167))) (node (node (lf 936836693155233928) (lf 3391821) (lf 855774093315112996) (lf 936836693155233928)) (node (lf 167133283975208) (lf 86871083253790) (lf 167133283975208) (lf 167133283975208)) (node (lf 62127843434573) (lf 819747499211669544) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 1004403882979688484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 140751447654460) (lf 7969822190145161576596)) (node (lf 34638710399019) (lf 927853683088670796) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038938879508502) (lf 954857687056285740) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856721) (lf 7010501413119470108680) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 9445881521099734106334) (lf 1062950674377408524) (lf 1597587)) (node (lf 10847144912192706764834) (lf 11543273516) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 46734412161093) (lf 8855301930079440338968) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 9371873831031705026614) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3211559) (lf 855777398426681386) (lf 1138699)) (node (lf 1417261) (lf 918844288233209928) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7822257243650597011486) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 8265096218100487585864) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1243039678253408260) (lf 3539287) (lf 8560118003799113007142) (lf 1243039678253408260)) (node (lf 1089973376418857106) (lf 900814493138354220) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 7600959370658021179432) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906676909) (lf 950367284923760682) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627467) (lf 94567664214060) (lf 1153049061109858372) (lf 12550627467)) (node (lf 1126004372998078634) (lf 6198817661073102192664) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 109963645616186) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 140753058463756) (lf 11074183301)) (node (lf 31338833174565) (lf 12886237248) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 927825094175735832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 7822320309438543102010) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 3195187) (lf 127554087092284) (lf 9887797121270128132100)) (node (lf 7315234829) (lf 116561319755860) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 918821193455861790) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 9372026969911710318676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671562903) (lf 3309923) (lf 140748897353770) (lf 10671562903)) (node (lf 100617327796375) (lf 1179768) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906933904) (lf 100067101294636) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194347) (lf 17181696060) (lf 16175194347) (lf 16175194347))) (node (node (lf 8191075032088930599054) (lf 878288798956634136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 7527028270378879615000) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 112163608428616) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 1153029265873731592) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 8781478919489890746382) (lf 10134610055)) (node (lf 7046897705) (lf 16107724912) (lf 7046897705) (lf 7046897705)) (node (lf 57729259987013) (lf 7600815249972386922526) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1008908579166224442) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892722831) (lf 3440961) (lf 140753461575790) (lf 13892722831)) (node (lf 16040419471) (lf 900803498022076440) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 94569274638376) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255266859) (lf 122606552645644) (lf 8255266859) (lf 8255266859))) (node (node (lf 10330573028832560971784) (lf 3342703) (lf 8707908139066776682552) (lf 10330573028832560971784)) (node (lf 66524816023577) (lf 1144016569598197818) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 7379535393577343860780) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 6124958618387998687240) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15100813465) (lf 954852741401444376) (lf 15100813465) (lf 15100813465)) (node (lf 105015911309471) (lf 100065759117336) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826971) (lf 13825409102) (lf 1826971) (lf 1826971)) (node (lf 8523833459) (lf 90170691190796) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1138821) (lf 17181868268) (lf 855775192826560524) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1008913529518686238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272032) (lf 7379535382582227583000) (lf 106115624272032) (lf 106115624272032)) (node (lf 12986944728738600517712) (lf 9371783759039157452854) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 3408159) (lf 828752502127525924) (lf 110510650499205)) (node (lf 10994520700901422022666) (lf 107214866939962) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 123155906297886) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 954868682172563520) (lf 7986798631) (lf 7986798631))) (node (node (lf 1812111379) (lf 3440975) (lf 1062939679261163556) (lf 1812111379)) (node (lf 63225878470707) (lf 864783497096069160) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750395977) (lf 7822257249148155150376) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177963) (lf 1044957720103157796) (lf 16175177963) (lf 16175177963))) (node (node (lf 1269787) (lf 3416479) (lf 1071986461069115452) (lf 1269787)) (node (lf 67624059232307) (lf 112159850692684) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023641) (lf 1144008871808794668) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587536) (lf 8781388844198808289288) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 127550328635404) (lf 1409359877)) (node (lf 12282306727) (lf 918828892922937388) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115941660810297348) (lf 7600959361861928157208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1008906380142968886) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3326247) (lf 97867272781874) (lf 2885804043)) (node (lf 7315234859) (lf 109964249989192) (lf 7315234859) (lf 7315234859)) (node (lf 5302214667) (lf 7527136360068471586846) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642281) (lf 9372026963314640552008) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268876933) (lf 3539291) (lf 1062940778772791334) (lf 10268876933)) (node (lf 34638441930791) (lf 1080958478233501740) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912724066449) (lf 7822338313941447966760) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 1071972721200316458) (lf 1957999) (lf 1957999))) (node (node (lf 10738679956) (lf 1179715) (lf 8781713142954398154832) (lf 10738679956)) (node (lf 35738222026797) (lf 7084261376612771282968) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385241) (lf 123157785346106) (lf 5973385241) (lf 5973385241)) (node (lf 1675403390463279188) (lf 882780298319200264) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1105927) (lf 3260675) (lf 738678309348737038) (lf 1105927)) (node (lf 2751782921) (lf 13423370312) (lf 2751782921) (lf 2751782921)) (node (lf 5302198343) (lf 9371900836136794882072) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 7600977394952135344186) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794823) (lf 3424567) (lf 936853186835775550) (lf 43432789794823)) (node (lf 59927477723149) (lf 123158389522528) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114897932) (lf 8855364983772758523934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461608) (lf 1004392885984198664) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12282159251) (lf 3309929) (lf 1153022671622438962) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 918834389206007862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745107) (lf 112161729380396) (lf 1745107) (lf 1745107)) (node (lf 140203907735759) (lf 140753058463827) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8191210140077751713934) (lf 10200834072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11732417495893935570974) (lf 756688308335345688) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 761931) (lf 131954818023496) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 9002947931467330224136) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 7674728318260832927758) (lf 13356032135)) (node (lf 92919941079177) (lf 17047249022) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 9371702681051725103134) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 7527172407557188288576) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955783) (lf 3178821) (lf 7674593222366639472676) (lf 113810124955783)) (node (lf 16040583311) (lf 1143997877900525592) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 105564391079976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 14965768204) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349911) (lf 3482023) (lf 9003074058645175894072) (lf 101715631349911)) (node (lf 106115288719529) (lf 954868683783176256) (lf 106115288719529) (lf 106115288719529)) (node (lf 9002984002601856041108) (lf 837764096744439852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695761) (lf 8781289765007005958152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 106113677861009) (lf 89620399194136) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551866527) (lf 112160387203096) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 14228062292) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 129753110380556) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 882798990016725004) (lf 1138823)) (node (lf 125905692598437) (lf 1144021518340046878) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441873568) (lf 8264979098121896673304) (lf 140750441873568) (lf 140750441873568)) (node (lf 1585320401457315920) (lf 7822320307239519846454) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261177481) (lf 3522847) (lf 1062939682751217700) (lf 110512261177481)) (node (lf 11611234443) (lf 900827140743299136) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 6863008537417445982238) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 9372026958916594040896) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3391829) (lf 8707718976887310499876) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 954855489643642920) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858317001) (lf 9371783751342576058408) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307900154029) (lf 116009617293350) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 3441023) (lf 140753863868476) (lf 1302683)) (node (lf 32439015923739) (lf 1080980468466057300) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728663) (lf 112162400469046) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 8560036922513145774088) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483134469) (lf 141304358904033) (lf 17180360716) (lf 2483134469)) (node (lf 127005875314855) (lf 1144021519279570988) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 900803496411463704) (lf 112713432342661) (lf 112713432342661)) (node (lf 942147) (lf 1144014369366933558) (lf 942147) (lf 942147))) (node (node (lf 11476885643) (lf 3309867) (lf 855785095008075832) (lf 11476885643)) (node (lf 33538124898317) (lf 1008918479804039244) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 864777997927317534) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 1008918474770874444) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 954846693886673028) (lf 3440993) (lf 7674674290458467172394) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 12483428410) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353737) (lf 9371864816135868874792) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324303) (lf 140751649833016) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302559) (lf 107215269789760) (lf 1153051262549065832) (lf 1302559)) (node (lf 173727132655660) (lf 8264852997332330070040) (lf 173727132655660) (lf 173727132655660)) (node (lf 8120901705) (lf 109964048269376) (lf 8120901705) (lf 8120901705)) (node (lf 134706416615636) (lf 1071931485487333384) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 6125057700878335901710) (lf 2617368583)) (node (lf 57727112241161) (lf 13826023502) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 1080947481506611224) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 9371864826031473524794) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365067) (lf 3391803) (lf 140750643003460) (lf 87420906365067)) (node (lf 15839109290) (lf 139651063988344) (lf 15839109290) (lf 15839109290)) (node (lf 130306155323589) (lf 954849990474891294) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 122604673794056) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 6715326495144419672198) (lf 3178861) (lf 936849882932019256) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1144014370574942262) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 11543707692) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 765686706262343688) (lf 17114718443) (lf 17114718443))) (node (node (lf 15100813471) (lf 878301993096364056) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117051) (lf 6862963498122637312024) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007699) (lf 116561923440716) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 738668406630367244) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9740061028098481635332) (lf 3293455) (lf 9002947934765865107470) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 918841538581725238) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 7527046288075924013086) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 9371846814931498893376) (lf 15638241445) (lf 15638241445))) (node (node (lf 88520417992841) (lf 3342661) (lf 7674611236765148987428) (lf 88520417992841)) (node (lf 130854635782286) (lf 819742003264143390) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125297862) (lf 116559507521576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 950352989795991572) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 3277173) (lf 936856480001851452) (lf 101715094446217)) (node (lf 864792845495894168) (lf 1144019868133081152) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974937) (lf 8855337969871575646252) (lf 974937) (lf 974937)) (node (lf 13577312605488510992464) (lf 7674512142180183867400) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8265006124671624741008) (lf 774708756708950046) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325151) (lf 131951596797976) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 139653010145376) (lf 6510321749) (lf 6510321749)) (node (lf 17114816747) (lf 765702099425329164) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 90117) (lf 17249034477) (lf 1044925280483049484) (lf 90117)) (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 7379517368183718068248) (lf 4362592313) (lf 4362592313)) (node (lf 1040479) (lf 7379535399074901999670) (lf 1040479) (lf 1040479))) (node (node (lf 92918464454791) (lf 3375385) (lf 765693304540315668) (lf 92918464454791)) (node (lf 828755251310133384) (lf 1144021519950659638) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485861384) (lf 100066161770526) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 918839885153534016) (lf 16443547813) (lf 16443547813))) (node (node (lf 936836693155233928) (lf 3457353) (lf 8560118002699601379364) (lf 936836693155233928)) (node (lf 7583834153) (lf 927828394321231902) (lf 7583834153) (lf 7583834153)) (node (lf 1712209) (lf 6863008542915004121128) (lf 1712209) (lf 1712209)) (node (lf 62129722662989) (lf 17181597856) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 119309428007049) (lf 3424633) (lf 1044949469739221052) (lf 119309428007049)) (node (lf 105565532782744) (lf 1080973871396290632) (lf 105565532782744) (lf 105565532782744)) (node (lf 974919) (lf 918828890037256236) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 6125057697579801018376) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1335435) (lf 141304358953199) (lf 1098971775351734284) (lf 1335435)) (node (lf 1026915284114751620) (lf 1144021519011135528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 7527136356769936703512) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 9371864823832450269238) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 140748629737510) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 1080969474624847936) (lf 12550758539) (lf 12550758539)) (node (lf 8560262138234951729288) (lf 7379535385880762466334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 918844283200045128) (lf 15503777959) (lf 15503777959))) (node (node (lf 46730922074117) (lf 3424599) (lf 8781587017975575740452) (lf 46730922074117)) (node (lf 837769598262853778) (lf 11543904300) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595529) (lf 864783495485456424) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177901) (lf 116009885728810) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671579275) (lf 107212988088350) (lf 8560226106682844512324) (lf 10671579275)) (node (lf 138001528610987) (lf 131951059992688) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 12214796342) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 7231952413996934955016) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000343173) (lf 141303419248833) (lf 1062963868517138444) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 12482797626) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377182341) (lf 9371864807339775852568) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 8855301948771138011194) (lf 1876163) (lf 1876163))) (node (node (lf 1207006482449645572) (lf 3309873) (lf 140749837697080) (lf 1207006482449645572)) (node (lf 7315234853) (lf 1144027565989544014) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 9371846796239801221150) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 8855446074954330406990) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080563207) (lf 3162467) (lf 1062942977796046890) (lf 2080563207)) (node (lf 135802505339063) (lf 14228258900) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265082710607389065360) (lf 1008898683561574440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503584177088541540430) (lf 17180549180) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 86441664369572064459407374) (lf 10939924600) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 6862945483724127797272) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368537) (lf 131954281152576) (lf 14564368537) (lf 14564368537)) (node (lf 8523800691) (lf 1153025967338799112) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 7674593210272011567118) (lf 10134560903)) (node (lf 57728185999397) (lf 15033983072) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 7084306415907579953182) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 8855392020763685584954) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431687) (lf 3277119) (lf 1071984265401319528) (lf 113809185431687)) (node (lf 16040419495) (lf 819738704729260056) (lf 16040419495) (lf 16040419495)) (node (lf 129756332400836) (lf 1080950780041494558) (lf 129756332400836) (lf 129756332400836)) (node (lf 7315742763) (lf 1044951121154342920) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573028832560988180) (lf 3162479) (lf 1153025970560024632) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 1008908580776837178) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974708232082422267924) (lf 8264961094718503436332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9372026984762366017742) (lf 1071931485486940168) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 123708011454623) (lf 900827138058944536) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 8855211858086892765208) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 116562057658446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 765693303332175884) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 155659) (lf 17181917428) (lf 140748494503948) (lf 155659)) (node (lf 1351717) (lf 900827138461597726) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 819738703118647320) (lf 141300197744825) (lf 141300197744825)) (node (lf 2089183) (lf 8264979114614571089974) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 3490073) (lf 8781587009179482718228) (lf 110512261111943)) (node (lf 1044936279962452104) (lf 1008908582051905594) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035271) (lf 112160789856286) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 927847084408291392) (lf 7047274567) (lf 7047274567))) (node (node (lf 114359947894920) (lf 3457357) (lf 882795691481989156) (lf 114359947894920)) (node (lf 167133284139052) (lf 1144001176435408926) (lf 167133284139052) (lf 167133284139052)) (node (lf 53331750412361) (lf 7084387486198430908456) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429734148749316948012) (lf 116009483075620) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 1062977062656868412) (lf 7969822186296669536392)) (node (lf 67624193466427) (lf 954875280852942924) (lf 67624193466427) (lf 67624193466427)) (node (lf 1777875) (lf 1008900882584829996) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 7231862342004387381256) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099733975230) (lf 1071957873766367244) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 13087637548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042086981) (lf 864774699392434200) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 8855392018564662329398) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3227943) (lf 936842191719497770) (lf 1006739467)) (node (lf 3020251173) (lf 954873085252239432) (lf 3020251173) (lf 3020251173)) (node (lf 5302231115) (lf 8264979101420431556638) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 8855392028460266979400) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10268876947) (lf 3359067) (lf 8707691956389057855526) (lf 10268876947)) (node (lf 1499191) (lf 918828891647868972) (lf 1499191) (lf 1499191)) (node (lf 132505178595473) (lf 7822320299542938452008) (lf 132505178595473) (lf 132505178595473)) (node (lf 130307497500845) (lf 950373881993625642) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10805797013) (lf 107213927612460) (lf 8707908152260916215888) (lf 10805797013)) (node (lf 1126004372998078618) (lf 6346391613663047041048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 112162668904506) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 8781478916191355863048) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 1099008059235991564) (lf 13221666949)) (node (lf 22542605918217) (lf 12885450816) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 8265096191712208519192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 8855337977568157040698) (lf 1892547) (lf 1892547))) (node (node (lf 1207006484530044932) (lf 3227955) (lf 129753110380604) (lf 1207006484530044932)) (node (lf 33538124849165) (lf 1144030866671910996) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 9371864810638310735902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 1080987063925211232) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893319) (lf 3178857) (lf 8707718980185845383210) (lf 10268893319)) (node (lf 135801968418983) (lf 17046831230) (lf 135801968418983) (lf 135801968418983)) (node (lf 8855446076609772716176) (lf 102266124582956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735783) (lf 950373883335802942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8191210140627843104918) (lf 878294296514854936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 7600815246673852039192) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 113263120072776) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114783975) (lf 8560226073697495678984) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 1062927584633257998) (lf 11208351879)) (node (lf 7046766601) (lf 1335416) (lf 7046766601) (lf 7046766601)) (node (lf 40136939708425) (lf 8264898036627138740254) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 9371954898024021098554) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 3506497) (lf 140753864228980) (lf 10671480971)) (node (lf 12819161231) (lf 918817896531591192) (lf 12819161231) (lf 12819161231)) (node (lf 43435743043599) (lf 774711502937882664) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 116009885581324) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520954929301) (lf 3375473) (lf 8781695115361749106744) (lf 88520954929301)) (node (lf 66524279021593) (lf 900825488254632000) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098997070630109380) (lf 7600896322462261133356) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7584211053) (lf 639585917903945736) (lf 7584211053) (lf 7584211053))) (node (node (lf 12953329809) (lf 1008913529116033048) (lf 12953329809) (lf 12953329809)) (node (lf 140200551866551) (lf 102264782405656) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 139651802185806) (lf 1728715) (lf 1728715)) (node (lf 8523833451) (lf 93469226123276) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 936839987327189004) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1080971123556745246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140750441922744) (lf 7527109335172172431384) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 7527136373262611120182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111941) (lf 3440927) (lf 90170691387428) (lf 110512261111941)) (node (lf 10994736881380184383522) (lf 1144016570873266234) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668906181) (lf 131951999451166) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 9371900858127027437632) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3457359) (lf 1098968476816998436) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 900812294115098664) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843418185) (lf 8264979106917989695528) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 1062972118612672548) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080595987) (lf 3359103) (lf 1099008059235991612) (lf 2080595987)) (node (lf 34638576115755) (lf 1144026465202847820) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 102266795671606) (lf 1777815) (lf 1777815)) (node (lf 1153054011731837136) (lf 1153011673687425032) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 2483101701) (lf 17249067249) (lf 129749620326412) (lf 2483101701)) (node (lf 11342766215) (lf 1008900885470511148) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115943859833552900) (lf 7822320290746845429784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 9371954895824997842998) (lf 843843) (lf 843843))) (node (node (lf 10403045515) (lf 3162411) (lf 855781796473192498) (lf 10403045515)) (node (lf 33538124898341) (lf 1144024269602144328) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893214411) (lf 7600923336363444011038) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 8265069198701746569292) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14295441557) (lf 3318163) (lf 140748628918310) (lf 14295441557)) (node (lf 34638307680295) (lf 94567664648236) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 8265060171711282511912) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574827) (lf 1098994318964588586) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1310874) (lf 1597584) (lf 1153051260938453072) (lf 1310874)) (node (lf 1423172670715281452) (lf 7379409281792660979736) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288969) (lf 131953878499386) (lf 6510288969) (lf 6510288969)) (node (lf 1675405039932047444) (lf 936823494652952584) (lf 1675405039932047444) (lf 1675405039932047444)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 882793497424855054) (lf 1006706695)) (node (lf 7046766631) (lf 13691543628) (lf 7046766631) (lf 7046766631)) (node (lf 6912860231) (lf 8855446045267516456984) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 8265060181606887161914) (lf 1925283) (lf 1925283))) (node (node (lf 1215988393071165446) (lf 3506487) (lf 1044939577892864062) (lf 1215988393071165446)) (node (lf 130303739125925) (lf 1144037463741677664) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 927828392710619166) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 1004393985495842824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546503) (lf 3342697) (lf 1062947375842558002) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 1008906381753581622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 17114734831) (lf 140753462091886) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805829785) (lf 10939990040) (lf 10805829785) (lf 10805829785)) (node (lf 106115691405495) (lf 9371702677753190219800) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007709) (lf 13422755912) (lf 1007709) (lf 1007709)) (node (lf 66528440393833) (lf 1153035862943596552) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 8781532962685419290638) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 878304194132918326) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 94568603549726) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 7600959383852160712768) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706439) (lf 3195205) (lf 8560036937906308562980) (lf 13892706439)) (node (lf 104465014505614) (lf 756691608480841758) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644900102929432590) (lf 109962437656616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 129756532932620) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462601) (lf 3506545) (lf 1062953972912341052) (lf 101715094462601)) (node (lf 106115288719513) (lf 1008911879311720512) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098995421161226388) (lf 7527172396562072010796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7584194665) (lf 9002650693891923230728) (lf 7584194665) (lf 7584194665))) (node (node (lf 123705863905425) (lf 107212585238552) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292319) (lf 113259898847256) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 139652204838996) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 130852622024716) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 14093884494345342271550) (lf 936842186350477324) (lf 1204359)) (node (lf 774711505958748292) (lf 900827139132686376) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1597507) (lf 8855274908481676066840) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 900819989085880374) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110512261243017) (lf 3178789) (lf 1071946882005975076) (lf 110512261243017)) (node (lf 15772000427) (lf 918841539252813888) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 7084369466302363254814) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1144019866925072448) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 3473749) (lf 9002866882067200196644) (lf 12013756563)) (node (lf 102816619585683) (lf 1008898685172187176) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 7379562412976084877352) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177957) (lf 1044957720237375526) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269907) (lf 3473791) (lf 8560226103384309628990) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 1144030863249358932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 113261912113206) (lf 1827015) (lf 1827015)) (node (lf 8255348851) (lf 765686707470549000) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 4630618117) (lf 141304358904001) (lf 140750239547404) (lf 4630618117)) (node (lf 127004935774343) (lf 12215148598) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377215173) (lf 9371846792941266337816) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 7379562422871689527354) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3326251) (lf 936849888300892216) (lf 13624500363)) (node (lf 59927477723179) (lf 1080976073842098252) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772246155) (lf 9371810767442782191646) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 9371954907919625748556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 3473761) (lf 1153022671085568042) (lf 1237015)) (node (lf 105015777091763) (lf 12886081600) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085524113) (lf 927833890268758056) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438291535) (lf 116012436029500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10551960965571011592206) (lf 109964250185800) (lf 1153052362060709992) (lf 10551960965571011592206)) (node (lf 1564735) (lf 711652312061558808) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 112163071557696) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 1098953083654209544) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 7231862345302922264590) (lf 4764852231)) (node (lf 3825541157) (lf 14228414548) (lf 3825541157) (lf 3825541157)) (node (lf 15503794375) (lf 9372026936926361485336) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 7822347331036307374138) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956875) (lf 3522875) (lf 1044949473497514064) (lf 9731956875)) (node (lf 129753983303844) (lf 711652313672171544) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062963875027697860) (lf 9371900839435329765406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1925227) (lf 936823494854443016) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3195245) (lf 1062950674377441336) (lf 1253401)) (node (lf 35737953558569) (lf 864793392700719162) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 139649520484396) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452495) (lf 74770817318920) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521357598865) (lf 837759151089598488) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575607) (lf 7379472332187444281368) (lf 12953575607) (lf 12953575607)) (node (lf 679963) (lf 123158993305676) (lf 679963) (lf 679963)) (node (lf 13872496543863466164312) (lf 747675606019325964) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9740205152082650513412) (lf 3178773) (lf 1153035863346249742) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 927841589735833654) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 7600833264370896437278) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 7600977398250670227520) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 3211591) (lf 8707628904894762926116) (lf 114908697059465)) (node (lf 130854635749518) (lf 837756401773658142) (lf 130854635749518) (lf 130854635749518)) (node (lf 8191291231262545068174) (lf 123156577386536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 116009886548010) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280490633) (lf 3309941) (lf 1044942872669356092) (lf 119307280490633)) (node (lf 105565532897448) (lf 918844284810657864) (lf 105565532897448) (lf 105565532897448)) (node (lf 729111) (lf 900814491527741484) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 828750301493657608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 878296495940796446) (lf 303139) (lf 303139)) (node (lf 9371810785588751548574) (lf 10201530392) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 16107110512) (lf 6510321741) (lf 6510321741)) (node (lf 17114816699) (lf 828752495148040204) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 155653) (lf 16846332141) (lf 1062939679260966924) (lf 155653)) (node (lf 1368227) (lf 878304192522305566) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 7822239225953552613400) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 7527109351664846848054) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 3408153) (lf 8781478922788425629716) (lf 110510650499207)) (node (lf 1044936279962468516) (lf 878307492936286266) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614661) (lf 102265185058846) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 9371864829330008408128) (lf 15369543845) (lf 15369543845))) (node (node (lf 114358941237384) (lf 3490121) (lf 8707691955289546227748) (lf 114358941237384)) (node (lf 167130062749736) (lf 1008893187614048286) (lf 167130062749736) (lf 167130062749736)) (node (lf 44535523156041) (lf 7084369471799921393704) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 1004393987374891044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 1062963868517138492) (lf 6789122479188201341064)) (node (lf 1531963) (lf 109960827437128) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 8265069181109560524844) (lf 581655) (lf 581655)) (node (lf 141303419363537) (lf 6789140484234552836104) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1597579) (lf 141304358953151) (lf 140748897206284) (lf 1597579)) (node (lf 1368103) (lf 11543085091) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7600923333064909127704) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909216) (lf 7822347328837284118582) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 801734202898137130) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 1080971125838446656) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769480) (lf 7527109338470707314718) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 8265069196502723313736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1243006692703223812) (lf 3473751) (lf 1153051257985663012) (lf 1243006692703223812)) (node (lf 1089973376620322978) (lf 819749699845537836) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858284177) (lf 9371810772940340330536) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057627309) (lf 122606955495466) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550660251) (lf 94567664025635) (lf 8781587035567761784900) (lf 12550660251)) (node (lf 102816351084699) (lf 1144046256412147824) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 139650191573046) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 7674674271766769500168) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074084997) (lf 1157564758318907584) (lf 1071971067906097164) (lf 11074084997)) (node (lf 1384489) (lf 13087752250) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 7822347312344609701912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 9371810782835944980538) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121270128132100) (lf 3326257) (lf 104464342564924) (lf 9887797121270128132100)) (node (lf 4094009357) (lf 1008922877850550356) (lf 4094009357) (lf 4094009357)) (node (lf 59928820162573) (lf 8265060166213724373022) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404841) (lf 1008919574282502222) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3691241495) (lf 3195235) (lf 1071950177185005610) (lf 3691241495)) (node (lf 101717107859607) (lf 15033565280) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 9371954888128416448552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735787) (lf 17181597756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521357615247) (lf 13087408248) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 7084306412609045069848) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 12885884992) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 7674728314962298044424) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 7674647253467540111374) (lf 11208302727)) (node (lf 57727112224777) (lf 16107462768) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 7379454321087469649950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 954865383637680186) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671497359) (lf 3350935) (lf 1099005863165591656) (lf 10671497359)) (node (lf 12819193999) (lf 837753103238774808) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 9372026940224896368670) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 1044957718224109576) (lf 8255299691) (lf 8255299691))) (node (node (lf 84628054252196339615170568) (lf 3211631) (lf 8781532985775163473976) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 1080966174814896186) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307415701) (lf 819749698234925100) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 140746615259144) (lf 1974385) (lf 1974385))) (node (node (lf 10805780625) (lf 918823944382414872) (lf 10805780625) (lf 10805780625)) (node (lf 140200686117023) (lf 774702706844860440) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827019) (lf 123159127523406) (lf 1827019) (lf 1827019)) (node (lf 13872496542763149099064) (lf 81367887151116) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17181917420) (lf 828753594659684364) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 918841536971112478) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 141300197744801) (lf 9371765728147973521432) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826975) (lf 8855274924974350483510) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 3522841) (lf 747687708834709540) (lf 84122371432581)) (node (lf 1400875) (lf 1008913531397734458) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 113260301500446) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 9371873836529263165504) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3359055) (lf 936838887815741476) (lf 1204243)) (node (lf 167133284139048) (lf 11275468840) (lf 167133284139048) (lf 167133284139048)) (node (lf 62127843434569) (lf 7379535391378320605224) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429720636300764741676) (lf 122606552842276) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 1071984262045827132) (lf 7969822190145161576584)) (node (lf 33539064487979) (lf 1008918476381487180) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 9371954890327439704108) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 7674584199774221926408) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1089541) (lf 9445881521099197104318) (lf 107756703416332) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 837764099630121004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 9371810764144247308312) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 954863184614424630) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3260711) (lf 1062942981286101034) (lf 2885787659)) (node (lf 4094009387) (lf 1008916280780783688) (lf 4094009387) (lf 4094009387)) (node (lf 7181279307) (lf 837756400163045406) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642341) (lf 9371900862525073948744) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108257235091) (lf 3391835) (lf 8781478932684030279718) (lf 117108257235091)) (node (lf 34638441930803) (lf 927836090902626348) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 8265042157312772997160) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 1044951123436044330) (lf 15906480301) (lf 15906480301))) (node (node (lf 10738679956) (lf 1179683) (lf 8781695128555888640080) (lf 10738679956)) (node (lf 1126004372998013082) (lf 86871619387416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 113262180548666) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 1153022668803866632) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 140753326931980) (lf 13221798021)) (node (lf 57727112241189) (lf 13087801408) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 8855392002071987912728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 900822188109135930) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3277107) (lf 17181179964) (lf 1171471)) (node (lf 59927477723173) (lf 1080987066810892384) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827885064449117683724) (lf 7822347315643144585246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 1144037459111116896) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282175639) (lf 3211625) (lf 8781478939281100046386) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 837769595913191478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 105564659515436) (lf 696403) (lf 696403)) (node (lf 132507192058063) (lf 140750642372676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8191210140627843104910) (lf 774708756306296856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705567) (lf 7822176175558769311768) (lf 69823216705567) (lf 69823216705567)) (node (lf 778333) (lf 116561655005256) (lf 778333) (lf 778333)) (node (lf 17114783927) (lf 8707800026287440527368) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 140747018305550) (lf 13355835527)) (node (lf 57728185999369) (lf 1597560) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 8855193846986918133790) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9372026955618059157562) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955787) (lf 3522881) (lf 6789149506826970382372) (lf 113810124955787)) (node (lf 16040583335) (lf 1008889889079164952) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465414) (lf 100066832859176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133265261412394) (lf 122606955347980) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84122774184073) (lf 3441009) (lf 1153049060304551992) (lf 84122774184073)) (node (lf 11511056563710617518104) (lf 918839886764146752) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 972894631594852500) (lf 7822257251347178405932) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7584211049) (lf 7231763262812585050120) (lf 7584211049) (lf 7584211049))) (node (node (lf 15100813457) (lf 1080953530968047640) (lf 15100813457) (lf 15100813457)) (node (lf 12819325087) (lf 105563317338136) (lf 12819325087) (lf 12819325087)) (node (lf 2056403) (lf 123159530176596) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 10737909772) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 828755793682972684) (lf 1335429)) (node (lf 10773348923200854310916) (lf 107212987891742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231119008) (lf 7600896311467144855576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457348696) (lf 864791192066850870) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001391241) (lf 3473695) (lf 882795697656070180) (lf 92919001391241)) (node (lf 10994736873683535806474) (lf 1144021520219095098) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119310502109321) (lf 10604183582) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 1008911877701107776) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3490127) (lf 140748494700580) (lf 10134659219)) (node (lf 11289920815357227327522) (lf 918826692624613416) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62128917192781) (lf 8855274917277769089064) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 950352991003951142) (lf 15906726093) (lf 15906726093))) (node (node (lf 2080595979) (lf 3383707) (lf 140753326932028) (lf 2080595979)) (node (lf 34638576050203) (lf 1008919575893114958) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728711) (lf 105565330604086) (lf 1728711) (lf 1728711)) (node (lf 1153054011731804368) (lf 6789149491433807593480) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 4630585349) (lf 17249067233) (lf 130849266171916) (lf 4630585349)) (node (lf 15503532199) (lf 1008913530458210348) (lf 15503532199) (lf 15503532199)) (node (lf 117111747322053) (lf 8265042148516679974936) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 1080963974181027894) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3195179) (lf 140749435043890) (lf 11476787339)) (node (lf 24741897609229) (lf 954875282128011340) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 7822284265248361283614) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 8855365009061525962828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108257235077) (lf 3375457) (lf 1153025969352065062) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 1144008873016803372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 8855355982071061905448) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574823) (lf 140751649718314) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261716) (lf 107214598701110) (lf 1153052360450097232) (lf 1261716)) (node (lf 1423172670715281452) (lf 7526983234382605828120) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8120967257) (lf 12483231802) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 1044909887320457224) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1098966279539032078) (lf 2617319431)) (node (lf 31338833174537) (lf 13691805772) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302181895) (lf 1008889887468552216) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 8855355991966666555450) (lf 1990851) (lf 1990851))) (node (node (lf 1216014781350232070) (lf 3178809) (lf 140750240350270) (lf 1216014781350232070)) (node (lf 11611226276) (lf 131954482544752) (lf 11611226276) (lf 11611226276)) (node (lf 130306155323595) (lf 8265096195010743402526) (lf 130306155323595) (lf 130306155323595)) (node (lf 1049465172316979368) (lf 950352988990685192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282224791) (lf 3391851) (lf 140749434224690) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1080963975791640630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 123156845821996) (lf 1990867) (lf 1990867)) (node (lf 16175194319) (lf 639585914816921608) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805829777) (lf 10201096216) (lf 10805829777) (lf 10805829777)) (node (lf 12953575611) (lf 94568200896536) (lf 12953575611) (lf 12953575611)) (node (lf 761883) (lf 139651399532616) (lf 761883) (lf 761883)) (node (lf 66528440393785) (lf 1153049057083326472) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1122313) (lf 3162383) (lf 1153029266276384782) (lf 1122313)) (node (lf 101716168335497) (lf 864791194952532022) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 6715389548831227346974) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7822320312737077985344) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892837519) (lf 3227973) (lf 1153012775078117412) (lf 13892837519)) (node (lf 130854635782310) (lf 774706006990356510) (lf 130854635782310) (lf 130854635782310)) (node (lf 131405666967695) (lf 112161460944936) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 17181696012) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520954912905) (lf 3195253) (lf 1098982770468175932) (lf 88520954912905)) (node (lf 101717107875993) (lf 1080969473349779520) (lf 101717107875993) (lf 101717107875993)) (node (lf 778329) (lf 7600959372857044434988) (lf 778329) (lf 778329)) (node (lf 7584194641) (lf 1152999579059339272) (lf 7584194641) (lf 7584194641))) (node (node (lf 123708011454617) (lf 1144003925751349272) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325175) (lf 116558433779736) (lf 17114325175) (lf 17114325175)) (node (lf 2056347) (lf 131956428636256) (lf 2056347) (lf 2056347)) (node (lf 2056379) (lf 17181179916) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1044928579017981964) (lf 1335431)) (node (lf 1026915284316102818) (lf 918841537642201128) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 565315) (lf 837753101628162072) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 9371846809433940754486) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 140748495519780) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 954868685058244672) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 819742001653530654) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 7600977402648716738632) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 1153025969217847332) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 1080956279210246184) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 7527136365566029725736) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823949) (lf 140752454991910) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3506559) (lf 9003056047545201262654) (lf 1269899)) (node (lf 94905178124557991190806554) (lf 1080987065535823968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023647) (lf 116560447045686) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 7674611221371986198536) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483200005) (lf 17248952545) (lf 1062957271447273484) (lf 2483200005)) (node (lf 12282290311) (lf 13087719478) (lf 12282290311) (lf 12282290311)) (node (lf 117111478853765) (lf 8265060162915189489688) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 7527136375461634375738) (lf 1892581) (lf 1892581))) (node (node (lf 909820593553129611) (lf 3178801) (lf 1044936279357980728) (lf 909820593553129611)) (node (lf 59926403964941) (lf 112163273244748) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 7527172388865490616350) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 9372026965513663807564) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080579607) (lf 3490145) (lf 882798990016872490) (lf 2080579607)) (node (lf 101717107957927) (lf 13422952520) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 9371873823335123632168) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503584177088541573222) (lf 129756532932668) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10551960982613777399830) (lf 112163273441356) (lf 1153052362329145452) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 9371657641756916432920) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 113262583201856) (lf 8120901657) (lf 8120901657)) (node (lf 8523817079) (lf 140746615652360) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 7674584203072756809742) (lf 2617434119)) (node (lf 2751766537) (lf 14228676692) (lf 2751766537) (lf 2751766537)) (node (lf 13490512007) (lf 1143997876692516888) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 8855364999165921312826) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431691) (lf 3178813) (lf 1062963872007028816) (lf 113809185431691)) (node (lf 15839109284) (lf 756688309945958424) (lf 15839109284) (lf 15839109284)) (node (lf 114362968260804) (lf 8855446048566051340318) (lf 114362968260804) (lf 114362968260804)) (node (lf 7449976939) (lf 950373879711924232) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759285257) (lf 3244397) (lf 1098979471933276216) (lf 31337759285257)) (node (lf 35737953558553) (lf 900822189719748666) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 6863008545114027376684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 882780298318807048) (lf 17114718439) (lf 17114718439))) (node (node (lf 123705863954585) (lf 878304192119652376) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691372703) (lf 7527046284777389129752) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007691) (lf 131955086458956) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164280) (lf 828740400519954444) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 9740205152083657170950) (lf 3227925) (lf 8781695092272004923406) (lf 9740205152083657170950)) (node (lf 128105521160357) (lf 954870335600754742) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 8855211861385427648542) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 7822338327135587500096) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817679) (lf 3375433) (lf 1153014974101405732) (lf 114909770817679)) (node (lf 4362444841) (lf 864777999537930270) (lf 4362444841) (lf 4362444841)) (node (lf 8781650092566125297806) (lf 131952670539816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 116012436684880) (lf 15772246187) (lf 15772246187))) (node (node (lf 119309428007061) (lf 3252619) (lf 1062957271447273532) (lf 119309428007061)) (node (lf 105565532897432) (lf 927851484065415240) (lf 105565532897432) (lf 105565532897432)) (node (lf 680007) (lf 7600977387255553949740) (lf 680007) (lf 680007)) (node (lf 141303419363565) (lf 855771899257929736) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 139648178307096) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 139654083887216) (lf 6241820749) (lf 6241820749)) (node (lf 16846315707) (lf 90163980304396) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 90119) (lf 17248985325) (lf 1071946878649925644) (lf 90119)) (node (lf 1400995) (lf 878307491057238046) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 8264961083723387158552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 7600896327959819272246) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325703) (lf 3424537) (lf 1062930883168141332) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 918836589504331834) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 105563719991326) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 7822347334334842257472) (lf 1892455) (lf 1892455))) (node (node (lf 114359947894926) (lf 3375437) (lf 1153022670682914852) (lf 114359947894926)) (node (lf 1369155863667114024) (lf 1080950781652107294) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 53331750412365) (lf 8264961092519480180776) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144620) (lf 950352990869733412) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 1071971067906097212) (lf 7969714099905612644488)) (node (lf 34638710399027) (lf 1144024266179592264) (lf 34638710399027) (lf 34638710399027)) (node (lf 974871) (lf 927836089292013612) (lf 974871) (lf 974871)) (node (lf 141303419347177) (lf 738665109706276872) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 101159096745996) (lf 1335443)) (node (lf 10846928731713944436742) (lf 11544059948) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1613893) (lf 7822284261949826400280) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 927841586850152502) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 93469226270762) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 107215269593152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 7600896314765679738910) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 8855365006862502707272) (lf 1908841) (lf 1908841))) (node (node (lf 1243039678052057092) (lf 3490135) (lf 7231952430489609371686) (lf 1243039678052057092)) (node (lf 1089971177395601554) (lf 837764098355052588) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 7527172394363048755240) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906676941) (lf 950363986388828202) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627475) (lf 94568939913260) (lf 1153035866970128452) (lf 12550627475)) (node (lf 855786745484361882) (lf 139647641436280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 105565599039546) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 8560117987306438590472) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 1062977062656868364) (lf 13221568645)) (node (lf 2751782949) (lf 12885426211) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 8855364980474223640600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 7600959380553625829434) (lf 1925351) (lf 1925351))) (node (node (lf 1207006484530044938) (lf 3162419) (lf 114359947362364) (lf 1207006484530044938)) (node (lf 7315365933) (lf 1080980471888609364) (lf 7315365933) (lf 7315365933)) (node (lf 51132458639373) (lf 8855355976573503766558) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608430249) (lf 1008922872817385556) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893331) (lf 3228003) (lf 1098971775351881770) (lf 10268893331)) (node (lf 135802102669479) (lf 16107307120) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855446076609906966672) (lf 9372026945722454507560) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 17180647484) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 105014166282383) (lf 139651064135806) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 7379454317788934766616) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 139650862661696) (lf 15101272217) (lf 15101272217)) (node (lf 17114783987) (lf 8560172030501967134728) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 8707691943194918322190) (lf 13355786375)) (node (lf 3825541129) (lf 16107044931) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 7527028273677414498334) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 9371900854828492554298) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124972175) (lf 3375425) (lf 140753058922600) (lf 113810124972175)) (node (lf 16040583339) (lf 864774701003046936) (lf 16040583339) (lf 16040583339)) (node (lf 44535523139599) (lf 1144001175227400222) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449960491) (lf 116009482878988) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988168) (lf 3285391) (lf 1153035866164822072) (lf 10330573028832560988168)) (node (lf 66524816023593) (lf 102264246042682) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771093) (lf 9371765739143089799212) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 6051171642093026263048) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12953329817) (lf 918841536568459288) (lf 12953329817) (lf 12953329817)) (node (lf 12819325111) (lf 9371720692151699734552) (lf 12819325111) (lf 12819325111)) (node (lf 2056415) (lf 131955220676686) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 1062930883167813644) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 16779215084) (lf 91263491948556) (lf 1106053)) (node (lf 10773348923201055662114) (lf 954870333990141982) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 141300197695649) (lf 7084387477402337886232) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 837769594302578742) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3359007) (lf 765702107344224292) (lf 92918464454789)) (node (lf 58827831861259) (lf 102265521111098) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107132035269) (lf 116558836432926) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 8855392024062220468288) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3408207) (lf 1044925280483246116) (lf 1543675923)) (node (lf 1466419) (lf 837761899331797032) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 7527109343968265453608) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148748914294828) (lf 1044951123033391140) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 140753058463804) (lf 7969822190145161560200)) (node (lf 33539064487963) (lf 1080976070419546188) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777863) (lf 1080958476622889004) (lf 1777863) (lf 1777863)) (node (lf 1153054011731837160) (lf 8560027915313891016712) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 872488965) (lf 9445881518900173848766) (lf 114354578489356) (lf 872488965)) (node (lf 10847144912192639614982) (lf 878304193461829676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 7527172385566955733016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 9371900852629469298742) (lf 876647) (lf 876647))) (node (node (lf 5033271307) (lf 3309863) (lf 140748898172970) (lf 5033271307)) (node (lf 3020251149) (lf 1080973874818842696) (lf 3020251149) (lf 3020251149)) (node (lf 7181295691) (lf 9371783745845017919518) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642313) (lf 8855446071655795523656) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295408787) (lf 3490139) (lf 1153022670817132582) (lf 14295408787)) (node (lf 31339772796967) (lf 1008900884195442732) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 9371846801737359360040) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855504637150434525356) (lf 1062965521945559082) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10738679956) (lf 1335440) (lf 1153049061915164752) (lf 10738679956)) (node (lf 1126002723126591642) (lf 6862900447727854010392) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901717) (lf 116560715481146) (lf 8120901717) (lf 8120901717)) (node (lf 13724918087124272316500) (lf 855758700152324104) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 882795696851320965) (lf 3252619) (lf 7674512145478718750734) (lf 882795696851320965)) (node (lf 3825541159) (lf 13423108168) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 954846691940007960) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 9371846811632964010042) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794827) (lf 3359031) (lf 882809991307231294) (lf 43432789794827)) (node (lf 59926403915789) (lf 1080987068958376032) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 8265069173412979130398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 950349690455752712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546515) (lf 3228009) (lf 9002839868166017318962) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 900819990696493110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942163) (lf 109962706092076) (lf 942163) (lf 942163)) (node (lf 16175194343) (lf 140752455336016) (lf 16175194343) (lf 16175194343))) (node (node (lf 8191210140627843072142) (lf 878296495538143256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672799) (lf 8855193843688383250456) (lf 69823216672799) (lf 69823216672799)) (node (lf 761939) (lf 123158724870216) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 8781587002582412951560) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 1153025967741452302) (lf 11208417415)) (node (lf 101716168335525) (lf 17046986878) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 756691606870229022) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1144016568390189114) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 3547567) (lf 7231871364596804927524) (lf 10671480967)) (node (lf 16040386703) (lf 83572548370456) (lf 16040386703) (lf 16040386703)) (node (lf 100948774286038799349235726) (lf 102265856147496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 14160461836) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462613) (lf 3457393) (lf 8781713129760258621496) (lf 101715094462613)) (node (lf 11511308769138242404392) (lf 927847086018904128) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098997070630109332) (lf 8264979109117012951084) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584211025) (lf 7674485120582419595272) (lf 7584211025) (lf 7584211025))) (node (node (lf 15101075617) (lf 1080971123154092056) (lf 15101075617) (lf 15101075617)) (node (lf 17114325179) (lf 109961363914776) (lf 17114325179) (lf 17114325179)) (node (lf 1728667) (lf 131955623329876) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 114359947362316) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597573) (lf 14093884496544902398014) (lf 93462515236876) (lf 1597573)) (node (lf 95119098552453) (lf 1144003926154002462) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922720) (lf 7822257240352062128152) (lf 140750441922720) (lf 140750441922720)) (node (lf 1585320401457348688) (lf 9371810780636921724982) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187435657) (lf 3490079) (lf 936838893184614436) (lf 110511187435657)) (node (lf 12550774955) (lf 900825489529700416) (lf 12550774955) (lf 12550774955)) (node (lf 128106595131529) (lf 139648580960286) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 9371954901322555981888) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403094675) (lf 3375445) (lf 8560145024297365651492) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 927833891879370792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192777) (lf 837761897721184296) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 1004403883113906214) (lf 15906726061) (lf 15906726061))) (node (node (lf 3959676955) (lf 3408255) (lf 140753461166140) (lf 3959676955)) (node (lf 67624193450027) (lf 1080977169931173966) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023635) (lf 109963377180726) (lf 2023635) (lf 2023635)) (node (lf 1153054011597586640) (lf 7674593206973476683784) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1409392645) (lf 17249067201) (lf 134148203708428) (lf 1409392645)) (node (lf 100616656707719) (lf 94568939716652) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 8855337958876459368472) (lf 125907840344261) (lf 125907840344261)) (node (lf 876611) (lf 9372026953419035902006) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3244331) (lf 101165807665208) (lf 13624270987)) (node (lf 59926403964965) (lf 954875284275494988) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 8265006123018195828766) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820872) (lf 8855446073854818779212) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14295408773) (lf 3408225) (lf 8707664936990316838954) (lf 14295408773)) (node (lf 93696104703966975552176150) (lf 12214992950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579089) (lf 918826691014000680) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574799) (lf 140752455024682) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1310868) (lf 107214867136570) (lf 8781713156148537688168) (lf 1310868)) (node (lf 173726931304492) (lf 7822131139562495524888) (lf 173726931304492) (lf 173726931304492)) (node (lf 6510288921) (lf 139650460008506) (lf 6510288921) (lf 6510288921)) (node (lf 16443547861) (lf 1062924286098374664) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 140748226936846) (lf 4764803079)) (node (lf 57728185999399) (lf 13825761358) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 9371954879332323426328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 918836586618650682) (lf 1990819) (lf 1990819))) (node (node (lf 1216014782356905994) (lf 3277113) (lf 936856485370658884) (lf 1216014782356905994)) (node (lf 129753983303844) (lf 1144046259834699888) (lf 129753983303844) (lf 129753983303844)) (node (lf 130305886871749) (lf 8855392005370522796062) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110232232) (lf 116007604027400) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12282159239) (lf 3457387) (lf 8707718984583891894322) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 100065222787126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 131952938975276) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 738665108095467528) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12953329823) (lf 13087473688) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 6715389545532692463640) (lf 106115691405471) (lf 106115691405471)) (node (lf 680011) (lf 113263388508236) (lf 680011) (lf 680011)) (node (lf 66528306077785) (lf 87970459795468) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 8781587005880947834894) (lf 40134926082057)) (node (lf 128105521160359) (lf 878307492667850806) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 7379472335485979164702) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 8855337980866691924032) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 3260741) (lf 765702100633337892) (lf 7600770206283894702214)) (node (lf 130853293572238) (lf 10604380190) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405532717199) (lf 113260972589096) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 116008006680590) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715631349909) (lf 3228021) (lf 140750239547452) (lf 101715631349909)) (node (lf 106115288604825) (lf 105562780926016) (lf 106115288604825) (lf 106115288604825)) (node (lf 729159) (lf 8265042159511796252716) (lf 729159) (lf 729159)) (node (lf 7584161873) (lf 666607515668217864) (lf 7584161873) (lf 7584161873))) (node (node (lf 123708011454609) (lf 1144021517937393688) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551833759) (lf 123155503644696) (lf 140200551833759) (lf 140200551833759)) (node (lf 1126021966727823514) (lf 15033368672) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17114816755) (lf 747687700647411724) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1597575) (lf 141304358985975) (lf 1062942977795899404) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1008898686447255592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 9371783742546483036184) (lf 581699) (lf 581699)) (node (lf 141302345375905) (lf 8265060179407863906358) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 828753601639153702) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 954870336271843392) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 9371765731446508404766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 8265060189303468556360) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3359063) (lf 7674728330355460833316) (lf 1220629)) (node (lf 133602945163411) (lf 92368641392680) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858316945) (lf 7822284270745919422504) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057823917) (lf 950357389318963242) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1532059) (lf 3539327) (lf 1153049060707205182) (lf 1532059)) (node (lf 105015911276715) (lf 123154966970464) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 123157516910646) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 801715504489578504) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630683653) (lf 17248952513) (lf 1071964470836232204) (lf 4630683653)) (node (lf 15503646887) (lf 12482723875) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 8855355973274968883224) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7600923351756606799930) (lf 1925349) (lf 1925349))) (node (node (lf 42334217674763) (lf 3211569) (lf 1062950677867495480) (lf 42334217674763)) (node (lf 4094009381) (lf 1144026468625399884) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 8855337962174994251806) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 1144026463994839116) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3691192343) (lf 3514795) (lf 936842186350624810) (lf 3691192343)) (node (lf 105015777091751) (lf 13691387980) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353681) (lf 9371900844932887904296) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995278) (lf 129757338239036) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10551960982613777399822) (lf 123158389719136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 92369177608216) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 116561118134336) (lf 15101272277) (lf 15101272277)) (node (lf 8121147495) (lf 7674701293364533772296) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 8781388847497343172622) (lf 4765048839)) (node (lf 7046766629) (lf 15033720928) (lf 7046766629) (lf 7046766629)) (node (lf 15503843527) (lf 92369580261406) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 927843785873408058) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 3195197) (lf 1071971071261786192) (lf 87420906365063)) (node (lf 12819194023) (lf 774702708455473176) (lf 12819194023) (lf 12819194023)) (node (lf 129756332400842) (lf 1008893186003435550) (lf 129756332400842) (lf 129756332400842)) (node (lf 8255283307) (lf 936823495659749384) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 140749836877880) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 918836588229263418) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 7379517379178834346028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911055) (lf 936823494652559368) (lf 16040911055) (lf 16040911055))) (node (node (lf 106113677910161) (lf 864780748853870616) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200686117047) (lf 7600833261072361553944) (lf 140200686117047) (lf 140200686117047)) (node (lf 614427) (lf 13691191372) (lf 614427) (lf 614427)) (node (lf 13872496543863466033208) (lf 936826793187459084) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9740205152083657170948) (lf 3277077) (lf 1153049057485979662) (lf 9740205152083657170948)) (node (lf 128104447385737) (lf 1008913531129298998) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 774706005379743774) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 8265060184905422045248) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 3408201) (lf 828752495416639524) (lf 114909770817673)) (node (lf 7583670313) (lf 900806796556959774) (lf 7583670313) (lf 7583670313)) (node (lf 8781650092566125265038) (lf 11275272232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 122609506451536) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3375481) (lf 1071964470836232252) (lf 101715631349897)) (node (lf 101717040758936) (lf 954873081829687368) (lf 101717040758936) (lf 101717040758936)) (node (lf 679959) (lf 8265060173910305767468) (lf 679959) (lf 679959)) (node (lf 132507192107217) (lf 936836692550746120) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 352291) (lf 13087522846) (lf 352291) (lf 352291)) (node (lf 35738356260921) (lf 6863008534118911098904) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 17046683768) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 882795691481792524) (lf 16846250171) (lf 16846250171)))))))
set_option maxRecDepth 524288 in
private def p39450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352c02483a1036904960878635065609f47e58931048a0b4c7d98fcd1ebe1dcc09292691ef118d6464810f04fa3f2c1378f970d1a07f4498824504060c5492b83130c5a18d43ce8f7900123f44024822d0d06088c45382d310923f347af89590ee649ba464c10f048a09bc7cb827d1f961a34464884d115225d2092c8dd10f6044c01b81250766056c1fe837c92eb07f4114822b066601647df82e51edd24c67d982c51ebd23d634792a4911b07f41988229044e1a3c02c8fcf05d23dba43ec76d0d71131e4ba898f12990886932830c843b1074336855b086504a610191c48223135c2fb410f8406043c154821d24e2043e93e8fd11f664a1c1108013005a01340248f5f1f8a3de42ad866d1f4a080c76f8edb021e0ee41db8401070a3efc088885502263e8419d83228223080c3cc879d1f420cec193410f8ab619b420e88e1109e21f447a8977024e04a421884330f62043c08885bb098e13043cd85e3126221760b3863990ba2232110d27d1fa24a747e6866724da3de41018edd252218d431c927504423f1433c855b007e3f2c3b9870712ba213c47a897708621ecc35a92a2a52349f47e8929d1f9a199c9368f7924ea3f142ad803f252213247af52a585ce3f3a4bdc5f109bd21563d8812710aa25ea94bc7b1097e4a5a950c6dd0d124a8294fc203253d4a86383863b12b226344a1529f8cf20882936c20324ea088433c867f1f96128494f8797250e3e9441f926d07054a7e7e687731ba233f435a8dfaa50f4a1c93e8fd11fa64a847e587871dba49f47e8929f00923de40268fc50ab64a847e592870cfe4a9412792991f2d4a96024804d254715cc67c52a184d21f6467f529fa50e4a7633f929b8406088294cc69b0da14a5e2ac855b089a3f1294ac42108994a3603885a6a50f49d47d9840524fa3f447e692871ebe080c7e2928d1ef2012411052938d2a1b4a948c41d08661ec447b928f92ce25e2946c4c900761074333855b077210cc91d88e0a5170bb47df52898e0e0c1c941895aa50f3f3433c8fcb0ee609a467e8cf1107e1e5a93ecfb324fa4a041699287052e3d7c7e692751f8a138c2648daaa50f49f49408f5f05a63f343418203070a49d41108fc509c6004c26492391f420e1c7df82e5020a2cfa942c86d2507263c45f52818d0649fe101821ca4fb3e7434182031f6649f41c2838d1f4248e40098220a4fb3e74341820304423d7c01680ad03fe497c459884910d6030293dc119247149e67e7896185e23dba42bc85712c149de4c688a6a4eb080c0268685044149ce34a86d0a4d322f4934522f909e22aa915c20304461a147e2867f1f9a3d7c27184c9245e48aa938cf5f0cfe0b247e6526f8e1212fc26492031f8949b60bb8f7ea4d71b8c1495269860e0ff47bf817706f9499e37886f30bed4996453898d1179090632d802b0482196c01587cf24c7055c1aa526184061a0c3d0822300260c9a92fcf5f24bb02b41578290a4b722a492cc98f1169495e0898312a4ab02b415c83b30522491c46e52538406088a928d24710d5493e210804d0d0a1122926c8271089492e210804d0d0a112a440c1fd0451215642a8880a493080c33c821ca48f263445952459152263c464431780120c5a921d1ff036949064af8871926621c291fc5c10add48f6437923b92fa23d291cc7a10651086e101821aa46f080c0268685043d48d64ae923392fa227a918c6fd01760a9a917c6a71462088c33f8fcd05d21dcc3c88d80928f213c4a3863aa45b1c24459898d12b148ae0828b2aa45316fc311522783fe01641155225932a223a911c69523c1488634a86cea43f19f4404521d8f421ee290bd21d242e144c2828b96a43b485c5c1850916f92f061b3835f06d22f0290dc36106d6300290cc2090336067c194521797122e3c2868b7aa42b0154346822a99d733ac3598d7aa4270a2414186790d9d31b60ce8c65817617da30ec983130a23a230dc6070c3a186c41485f109f1216e6368c6519821ac465f4859930e262442c885b1206222c240858502c948464c3920f92e2240a906c6070b8a14ec3114c6f991232543578c9281bf037c9044c6da41a31bc3578c6ca41b1acc35a8ce28db31e3436bc6d90c7a1b5a905c253048e3e3a904c1990391481e30491f08927124c24385a6a40b1bdc3b144a78ffe1ff432d44a1894e163c2505203884215a4340844c8df3080c34282228def1be437b85f6a40317240c551ff8336067401551fd8b9206328fdc9370d83264448c46bf8d8218a435f51f98972140248ac85b122916062c38581102d47de30484590966146427d51f58fea47ce14b83aca3e3116427f51ef8ff620b28f6c6070a5a18828f5c7f5101d47a630587cd0ff620c417483aca3cf18142de813d06d207040b391e5911e265444151e38c0a065c3f681bf0753205c0c7c897127e26720c2c18f0b2606121d3c3a90bea0e9a0d0c14f034207428f0c6750d9d477e38a87270cb5477638b87290cb5476e0d281caa3b329b4535865aa3af16f41b187dea3ab0f0c8e551d3826607942e6c187031202541bd45758a9a15d42e68560a3a317fc2d585f90c29473e0cc81caa39b2fec6e2835d1b45472e0a281bca3933f3c3b58fcca38f16dc30851c58092088a8e1c1ff07120a4a8e0c119064d46fe0fd82109ebb46fc01c80331eb946fe7ff802f1f15) (ReplayFast.packedGroup 6 0x43419183270f423f4431880371f1a19bc1c281fb04263e741cf8fbf1f6610041d9820e842722cc4538293052218bc003822a821b22cc10480371f1a07ec01080130052043408d81191ef200f418b83b9064a190432787990f4a1e847e8866f0426227c450897d12ce257443f89790c6e00dc7c6866f089a3f3494b870c889b00dc7c6803d1dba3b8409385590ab63f14088844c8c6f00dc7c682a905560a9c7ce43b9806e3e341dc8631857e3eca1dcc385006e3e347bc803d03f60a4c7ce839f1f7e3ecc20083b304190c5e01b8f8d02323de401e88b3114e3e5c0fd862b0c5e08ac00380591ede0c5c1c2836d1f3a0e7c7df8fb3057e100410983b3913e25f447083b286db07ec1558290862f04647bc8021041200dc7c6803d03f618ac109889f12fa238436d836d1f3a1b9c1558fcf05220bc418b8fbe86db0b941538fbf05523ecc20083b8845300dc7c681fb06560cf47cb82470451088e2e085a6824b1dec369410f8096480a01bc10f048a24c40928f9d03fe00dc1378fa51f6610141118fbf0712497c4bb88b284473d7c087803704de3e947d9840504e63f2c0928f9d12620914056836d1166212445e83070eda088a1b6c037024a3e740ff8931052a1b9c111c2ed1f9d06a646081a792fa253a02ec1a9034e00aa01bc10f048a24c40928f9d1f2e00dc13e8fcb0d1a0db41478849117a01747cb810f006e09f47e5868d048a04947ce81ff12620db47af80ad052a22d442688a9244e3dbc7d986310802088a318c10f048a24c40928f9d1f2e00dc13e8fcb0d1a0db44bb828e86db04947ce86e71f9e18dc1b68f97021e00dc13e8fcb0d1a07fc1228fb31ebe02b43188fbf05e23dbc02c922711522234426810d0232212c3484631824a3e740ff8389080249521b6cfa11f2e043c12281251f3a07fc01b827d1f961a3446488b5109a22a411483331f7e489c7b788b3109222f449882f100bb3f3c3b68308806f04947cb8f9d03fe043c1228fa500ba00dc7d0832f045222a442688b5119100de02e8fa5024a3e5c7ce81ff021e091401b8fbf066208a4454884d116a497c18bc3891f650a3e0ff88a7116608ac0038294806f01747d281251f2e3e740ff8931021e091401b8fcf0dce0a3c115800706da0a52147c1251f3a3f3c37381ff126222a442688b5062e0a5201bcfa5006e0bc47d98105080a0f6c59d4037824a3e740ff884724be00dc1478630806f080c08781251f3a07fc423925f070a0c8c08c8f791f4a24c41228fb31ebe00dc2028305250a0302427c98f10d9211e087805d024a3e5c7ce8245116a2134454922712c101767d28f970c5e1a3c7e7805d06623efc318836d9166212445e836d080a3eca348c00d006e3de2318c1251f3a07fc498863086db043c4988245060901760928f9d00ba0c5e0568f5e84470bc47df405d821e3e5c3478fcf0c5e04947ce81ff1262091414a88b5109a22a411380591ede0bc47df8f97024a3e740ff810f048a24c43178295116a2134454822700ba22cc42488d5117a088c34786910d260a243538fa51dbe3b6c201830706de0db42de8589123e217c4b588470ef1088e7cb868f1f9e1a1c319862f0c52043c14486791f4a04947ce81ff12620914111802d009a01247af92571f8a3de405682f1062e0a547df8fa11166100c42488bd11e20c1c3b2921308ce10c42ac855b243a3f42318c29501622582111c10f04060a2433c8222862f04947cb8f9d03fe24c408782450c5e18c434682951f9622d445b827d109a213c7d288a911960cbc18b8226919304947ce81ff24be0e347d9488d821e04947ce81ff1262091410188a71152212442688bd116a497c1c2838906463efc19d8fa5080a0c12423c6ff05b10ed6423800c824b299c0928fa5021e0914101922b04e619e47cb822324ae0ba41728fbf080622348e288a72392212437a88dd119224c41c283b51f65495e498810516454716087922b04e63e5c0928fa51262091420191c4a457299c0928fa51262043c7e5828905be08c47df8d49065a3e849308fd10fb23562533c1251f4a3ecc20282d31262043c1228a6705d20b8417291c91f2e3efc8e2c30724ca2232533c1251f4a3ecc202810f05a624c41228f6f020a26b418288bd1092229c47a8f9704e60b8c8e48791168d23d644680591f7e23d411541259262043c122826f04fa3e5c7e581fd0d1a04947d982e705d23efc7b7840100b208ac4538977931a22f418241ad90960032092c10f04fa3f2c7e7876d024a0e144988203035a355c3c8867f0dea088c464c011054d06b6087827d1f963f3c3b6812505a63ecc7e68791035a3e841c38fbf05ca04145a341ad821e09f47e5876d14ce1b7432f838504de3e5c0fe8931040606b420092a11f7e1e6419d8324835b043c13e8fcb0cbe24c41229288824b043c13781251f4225dc464827d1f963f3c3b682e51f7e06b416982970f2236ca0d6c10f04fa3f2c4bb8fcf0eda04947d089310406352c6ab83a50f221e547d9867f0802088c6a68049081e06b2464c93111920bec1cf8d4a92ef043c13e8fcb04de3e5c34681fd126209141748f6f00b208ac453884911ba0b9c7df8fb308020ed2464c297020a2ce231ac40f1efd0496087824504de3e5c13e8fcb0d1a049442488a712e90496087826f1f2e18d41998fbf04fa04947e589312456)) (q (ReplayFast.packedGroup 6 0x4a460b1928b92724a264c28886a50f04bc015489f913e06f2941c7f5101549f618783aa9dbb239c4758995127e223c49e81bd0baa18524a7c3c5129e3b7231bc637132549ee09f83c924f10f9630583e5239d3e5e7cb888ea4f316dc2ff81971fa206f2938c7f90fee196a937c5550fee1e9a936c5ff0a22184a934c60b0ff60fc4418525f8aa215ba92bc4350ad5495628f84b309b948ae20290b8a45312a4270522780ea059a901c1551f9547262a8856aa38b24fc49e51c383da1892316c6ef0ef618b27e9c11906453f468f281629f9b04f447f4fcb83aa473a7e2c60b07f21d4c41740a788ba169a052c0a5001e029a7dfc60b07f220aa092c6950ce604927d2c57b0c293e863ac875d0cb53e763a988288e8b1d143a5865a918f180c4634f97932a24d21eec60d07ba05540e548c78c2a24d44ca888f1326231a06fc15301bd068e0d180d903913dfe0f481b0910b16c42a688849ef34744203893d127e23aa7b7c9351ebf26544c94ee18fea3b7e390880c9dbb180c3e283c5102d3b6e08f81b094cf24d48e84979826606c24bbc6030f8a0f3c40b4975854a196a4b5c3e902aa476a4b0c5b70c29257640b894f932626544738406926304c4095802a9233116425248ff8c0a0efc0cb81bc91e3120c46ac919132223fa466c54d0b561584465d1fb23a122162b081631232264444248c7837a161c40b48b587de20aa459c6951051225e49f889691571f7c453c93d127e262244fc4070d7b223c31bc99511cd18d625d85f68c63181c9144211808208421dcc5c10ad90db621a856c86670da42de8166862b01ec189c8a7131a2182147c6a30d42169a10ac7fb041f1f344154005806e3e34318800480e32624004c93f111500160028f97006e3e3412380711f42083c7df8333116607ec1dc889b131a229c463822700120c4a002c28f041e3efc7bf8fd308063e941fe88b3042a3f2c002828f062a22cc01b8f8d116e2304184876d1f9e0b8c1778f9d06da3dba10ac0711f4200dc7c6827704290c561078fbf1efe100c7d283fd116601c47d080371f1a091412f8fcb042b1af47bc803d02260dec34d80711f4200dc7c681fb1dba3b841958345068e0c4c46a88cd1f8a259c33888a104290a3e459820f1f7e01c47d080371f1a07ec31a8f6f051e3e5c17782e11f9e3e743738293116a263c45f83050616091412f8765113d0a3e1998247060a23044be8315051d18d61078fbf00e23e8401b8f8d03f618d47cb8333048e01641829265044d18d631a86371f4a3f4c455800592fa0012455c8b3006e3e3445b88c106da0c141858f9d048a097c3b282e3113f3f2c8e4869b0cdf19cc3684005916601c47d080371f1a07ec44f88cb0772097c7e5869b000a0ee412280711f4200dc7c686750da21e1c7e6866b06f60cac4554637806e3e3412d830511e20ee2002cfd10cde1e7410a8005063118d601b8f8d0c6e23044be889f0772096c31a8fa48c6f22cc01b8f8d060a0c2c122824704be1d947cb8fcb0d361b4432e86730cee47247e282e3008218dc7ce48f58162034a459c20f1f7e01c44598fa091ab19dc24986d48c5b19cc39743158c5a07ec465831491670e1c7d948ab83f60c4c002821490bf07ec1c982b724d50ece2b487b8841f083c12280371f1a096c1238fa51f2e0cfc7e9840b06f5083e01b8f8d03f6083c7cb82df05da0bac7ce8fcf1ede0aac42588b712fa227c1dc428f83f6227c45582110002089a107cfb3051e3e7401b8f8d05660a3c7ce80371f1a0ee4107889b1ede263417883b2851f01c47d080371f1a0b9c7e7868f12ea229c4c6889b0c620ee2038c0371f1a07ec0388fa504b624c446a889b131a229c42f8f97129e3efc1478f9d05ca23d47b7428f929e3efc42f8f971262235444d898d00e23e9401b8f8d04b60a3c107927890bf253c7df893111aa226c4c688b3006e3e340fd82df05da0bac42f8f9c929f24c446a889d131e22fc0388fa5006e3e3412d8403060923c6941889c91ab01c47d280371f1a096c1dc48c9817217da446c20924f5217e7e78f6f10971b9c42f420f80b207ec446822b0c5218bc107884b10bd22360fd88a7115226344c7889b116a083c315885e90db01a42d3461b8b1e164430d485f81620a52426c41d099210ca425d2471135212610487a1064d211e10487a5064d1e6693b889a8e1b07ec10a46db88b6129235ec1770705113634686bc862f1d9c18b410d88ba00aa038c0371f1a04341238f97048a0cf4104825f1f961a6c121806f00e2006c76e8ee1089a0c9a31bc1fb055602c414888b712fa227c10a444d8c821e8c2d3837f0b921b52086c10d0c6e1132348c1fb041d18de08680371f1a0b8c16f8fcf1f7e3ecc15f86910eca47243b68fcb0ce609dc94c436d81620db231ac6351fa511367ce8fb3006e3e34155844d11362634459863701623dbc17782eb1f9e3efc37391c28d231134200889d25060c1a31bc0371f1a0afc0fd829506da1b9c1c4928b1f9d0436086898d11363ecc226c0371f1a0afc1dcc0371f1a07ec10680371f1a00e47af421383f619bc107410d9f2e084c08643b39f9e0a3e34786e7051d0c5e36e8706845302ac06042139166229c01b8f8d03f60cac11482270c5e1a3c00380591f9e3dbc18b829504250c5e01b8f8d0556084e1748f9c821b3e5c10480371f1a) (q (ReplayFast.packedGroup 6 0x248e49485889243248c2c448fb924e1622428c9210b11115e47d8456801b2144006537d8f7a4bfe3f6819725fd4dee346822d83fa08b2308c5ff0c214de60a281bd8c0a06f2309c5ff0c254cce0108328a4af170492b530d8332074c0a481ca9037180c40d51d78f82475a8eac60523a922ce30588b2a533181c94c52e3907a4cca8f8c52323e14ae63f7930ca56f07dc97143e583ae0f927e9c2091fa50ee62a883b8a473182c95b421d8c0e4ae201fc03f0439212e0ff884a81bf183406f52098c1a482290ec683243947e61049238a3df182c8f74f8d8c1247e2222c4210889112e210844a8f4f15543d3411d8aae047210fc203043d090e10282428c4f181c31346238c0e188a310c6070c4115ce2a885728adb15442b645718aa215c225ec4250979111e21084468893108422444fb8c1213ea232c42308c90a9e10382a689fb182427e44f98c1213e227fc60909fd140630485009063182c41848298c1620a2416c60b105900de01b8f8c86530824194432784120c9a191c20906450c961048324a38308248e041cf8c1a073a8e7c60d239d072630681c8839718340e541cd8c1a0732415c60b105520be305882e916b171445a52fd87d24bf21eec1d707b94bb61ef92eca4df1f1c9375231840e48c28f6c5c523d9068630681a0a6ef00ac4989375828e061a95dc60703da4aea9b9c04709b94dc60aa83f303a318340e8536f8bf222127e5c60d02aa0fcc7e5536d832e0eec9a7536b88b6169a2efc1bb0bbe13ba9b4c4590a4a12929b3c4ab09954d9600d8138a38f16dc2ff81672516471a9b1c5b710ba47429b0c4b309bd217642e8940a4f304f493c535f81ca06941f6860d03aa07329aed2d50fbd480e30583f724054d6e11f86a4a6b303fc0525343900e138a984c6490da1258609f8338927b15443db930891671f2c45947458f6e1ed43a24903826e06ba0afc6b502bd235638892d2834718340d148b58c0e14b4311488b8cf21b4a443c60b0ff622d22b5c8d508f511fe2ff8961127a24e449f89851312221c9a1415f8aa201dc2de836b02be161c2c181671112222c4b8893f1206262423f87e5084e1ea42b553438b7a0dac03b86b526854d5e250849f0cea1a6436846158bfe18529aac53d012e061c2d184a4930f0d843e087de82bf15442de836b0d6a4d4c3f18585130e26244b8893f1206222c23f815f084e047c2b653538b7a0dac03b86b502ce01c43f153518a36136a9a7c605027a06f29a6c11f24bd4d2e3f987f10cb54d262fa880e920326144805347a516057a1bcc37922bd4d0638d9340a68b16ec0b35343a646059a9a0c7110cb547c63aa91f0a5d3180c9744f9d90661fbc7ce533f8a0a35fa974c7ed25d11896303883d0c494cf63f1897f132726543018993102d4cee3038624a64f182c3a993269f3b182c7ce5339914e1f8a99bc7ed0c060f2c3e28816918f231c99ac57b0af20ea2999c60703c24aea998c7cd0c161cc41fa8830a4531de427686ff24514cbe30587511052168407492a6a65b16d43f683cd118d4cae1b093298f821f8a107c60d07ee083a993c3f9105947c630680f523e1157e2a6855e83bb18342e381dd0c494c962b5925708761cba991c5870fc54c8637792d29af31ac435a8d78a63f10a48d4531d88a21202983c983130a25b2447c88f132a25fc3f152f1878e1ef41b38605027a16f498392f090a700344998852a62f1fd498b52a18c0a4a8298dc13d02c515be2a8856ea63314f4084531787de4c328e5c605079e472a10ac60b04294c560c29313830e05341bd53118b46061a987c6d721cd24364ca890c82d30c0c598415f82d215ec0af530d8c164c3292bc55124ad0db62a8836ca61b20cc3a9882c92df25c44b7530b8e422022984c43b0ad54c1e4ca897f11061f8c1358166a60b148c90353038e42203a44fc605113d1af61df813d080e1af447f53018fda4bfe1e683a98c060ea21a7c5bd069d4b7e96f87de92bb180c4ae52fd8c1a05540d281d0a5f71abc24052f9907e104a97bc4b30bed4bd6096802aa5e71edc3da865aa5e3223c4c981bd0bc2205a1a7c16300e21f7a1a6c34d0b4a0d3a977c13d11090ea61d481bca5db1f3495f52eb826605342e18188a57f182c41b92be92d718344b5421587d60852974c7bd07822572973c0cd02014b9604b91fca5c7181c42192baa5c347fc0d752df8d82260296ec08d010200aa96dc83f0831036630681990392037c06c80fb1262061a91fc551247d23664c888d8919f265446752d9833206ca96bc75925a54b567af897e923f265448f8588a5a71f1c3e5865aa5a317844bb456f8b8615ba967c7a90fbd4b3630385390b8a1882965c76d0fc523b647788eca593220c76d8162a58f0dec86152c59336244e4b88912a5871c84960c53709bd4afe3f7882aa57b17fc3e087ed0796205c7b78614a57714fc31352b9908218928edc60d07e2476a95bc8350c494ad62dc92b38d5e1f8a955c60703b24aaa4bac4a712e90f760cc83dc8c2316cc28b8610a56315542fb497587ce0eac1d6831d12e94abe34d86d2a55b47fc0d952ab82aa0fcc8e752a987b61052953c52b09fd4a96024802a87af18341eb91daa54703a48fb4fa591ce23ac4ca893f111e24f47d281bca543258409e8941037a22664778898a53314d431152978bea202a468c98511a1) (ReplayFast.packedGroup 6 0x524e0cb8935244a4de2a48c8d311a2225ca47c99925a1231e0cb83cd0fda231aa46c7bd0fbd115e118828480b724a402d8456a917067c0da54898512022c049c0930055521e3ad8d4ca90b1ac46745483823e06d2365c6c70d96196aa40c233050551fe1f1947b0fde20dc990c80d0cf64afc990882ca8fb1ea4a3dc83728f31fbc4055477875620343d094758cf61ee2a39c011248551c63fd83aaa8df48f4217546d86d61ac43f2546b8ec220c2a34c1910369519e15283aca7f7065c9fd546587b6104a3adc1eb16451d5e3ad87570cb5518e33e8448a8c31abc2dc87bd0c0612ac228873709da2444489944b1336176440a545f88ca169a9f3c14527cd4f66488899927b1512e4a1890112421f8c240813b06b2512aa2ec8fb1311516e21384e0a8b312dc27054579132262aa2ac989238a1852a29c7210e361122a28c9430fbd513e3fd8830a89b1684252544b80ea0632a24c69923c1511e22c84f8a88b052c0c3537fa4be15b43d4842726fd510e2ee84cea883250c480937ea87f079404b818491ab1c6c46a543d8956249aa1dc5910b4a061aa1cc7210a6e1e5aa1bc5f309bd50d6228925ca86717e42d5851108524eb2a18c04b089550be92a84b3285b112c33e84dea85703ac077802aa6571ad49955429a7da203aa13c3eb106150963aa895aa437033490d54239f2e184aa10c0950309068e0a481a301be24c2a0fc0950319507618e87a6a8371d8428054198d0a4a52a0bc5a503195056489893aa827141c92e5411884e128aa07c3c9281b065c9bc537782964ddaa05c731106103660a480d8a8131bbc397540780ca0a12a02c5a10a01500e3f7940190664f320e5c3f703954c063de9300a7ff17c440753fd9226266c40d48f1885217f4478855ea5bf4b7c2b053fb879a4d3a9fcc75509f14fde27692c5102903c60789208a7eb12a426553f38a72171431153f1833205541f981caa7df1ea42ae53ed8be213829f5c2390f9e1a929f4c7cd07ee20c27dfc7ef1f7d4f860cf87f527c14f9e0cb93a2a7cb018404f53dd8f7a4f72053c069014d4f8e9a585f6a7c3203440585f70cf61bcc39753df8b0e1f7a9eec73710294f6e8ef84b509b54f6627693d78bba20529eac5e1102d4f4e9128f5f25a34b448e553d18b12483c24053cf906a1fbc9e6c7cd27970fd441553c98b7e18823a3c7470cb54f1e3de8814a78b25dc96a91d6a787010c04f53c18fda4efe3de8816a69b1ea49a644f78dee13dc25e532986c64ca29dec45909f54ed63d493b4a77712dc26e53b9827e0d8c0b3494d925225329dbc047088d4ed6213855c82a3055c0a85343a4ae10d49a153b381d20422943c10b0106023c94351fba3f61572943c4b324aa47fc26f8107035e1c7406e928708954ec67b786149237157c36089370c29242e214855f0996242c48d53af844a0a1a9d6c55f0d8224dc309456b8bfa10a42b5855e8bc7178c4ce491589da1de448a8972829f053c01553ab8b6e18629d4c921133220729d3c68108914e9625984f8a7471fb41e483a8a74312ac277539f8cca46fa9cec19f03614e6e30991fb0ac14e661c88926a72f1fbc416539590a624aa9c9c0e909fd4e4641a8214a71f08c417d538d84620d52931c23724c54dfe9bf87daa7171abc2415387805e4e1a9c4c7a923ad4af64a192bd26aa109c3d48572a70f08a443888c3060921ee1da887aa70b1bec15346f9809a1be2996d28926594e0e3f7882aa703229c30c537f8b0611ea9aac6af0fc94cb649c8618a64b489449a8618a57b24044a186af08f6160c3f152a78fde20a2935c7451051497625584eca453012c224521b896613ea90ac4d50bed482e39b84eca3d319dc22251e3914621c406551d38062048403d81ad10c515c60518043008e15c28e1c043008e15b27d2c1571dbb019c2d3415182a200aa483c4cb09da243448349958c0248a22efc6010bbd26462a8932481b3076c06c498f8b86474a4c6c5ff1db926162ff8fa490b316ec42c49838b924d524bec197265923362fc88cc92e316d495e496983ce4b624b3c3e723d1258e1e691e282d30bf40b4495b8c124a9a108c6710421255e30391c2862f197c18b484d8cd221324aac3672435254e128920a9293096490a493f83fe4972477c1ff24d506fe30281be844f07f411346198bfe186218cc201063108ae0fe822a845f07f4117429583fe0a52148c1ff05210a4e0ff8292885f10742174431883a10c2219c41d0865158e2a6856289df180427745618a9a15822aec54d0ab9185e2ff8616902f180c40b41c38c0a070a0ddc6050375070630281c09033180c40c48158c06205240ec603103913ce30084f289db180427644f18c0213c2106c1fb0419236e47788da8bc724fc2f148fb927e23ea482c93f120921964be88649253263c49441ad931e06b2479c98f11e5237e4c788de913b263c44e4945931e256a376c9710dd9242e4b8890a924326144904943930a260a496c991125924964c88924921326444844927932a249a472c8e512d124ce472895291f3239447c4879926621e2433c93310cd238e4b388e291af259c46b487f92ce21fa31dc98d0c750ed64c683b4925f26344b14875931a21d2376c9570dd924b64aa86ec8c77250c31d492b929218ea494c9450c75178e49785e2924f24ac2f14925925a178a2c4c9250b11)))) (q (q (ReplayFast.packedGroup 6 0x248e9d489231b494ea69d48db70792325a9d4c3cb079e3212491c9231b254e8e9d182ab05820afc80b53a3a7463fe416290f6a7470abc1568ffc82b304540ac536f8c921ee29b2c00f26c94bbe0248e0f8d06494a234c46925b2383c4208416a5bf004401081389c7351ec3f792bf101a1e7ca3a4e0f88d20ddca7b811f06e20d6420b883725be32766fb8c9d1bfe36d41e59524993b383c71c8c9d079a546296fc37708d2105c41b94f706e2389c1b894f7023e0ddc1ac8e2c9c6b17e49774e2d9c5a36945fe8db724f6325a716ce2d1c6a364c64183cd2a1d38d62da8e3517d604fca6281629c6b17e44b84e2d97ea3674647927b1b5d38ae1e692789c4f36c470ecc91032e4e8a491c3cd190511a61bb94f706e20d6420583e307c2248c2348e1d189716d46254e1daa561ea408f83bb1c3a389ca73811f1c3a38ac60c92df182d38ae08f950b17ed389e6c98c8317d20eec08f92791b3d38763e094fd29f61ef47089279193d11a6491846907c2102c1dd837706e2047c1ac821d0c4e4aec2d4952b1c4e549c021804903660a1c0c882251c561f0470e4e2b95c6320c710c13d1fa24d3a70ece1d028a04fc5d64e1d8672234c004889702c64de45d6492388d20f841f1840b07760ddc1b894f7023e0d644918e1d043a189c95d85a917f654ac713952700860124143822516ae54cc7104e278d921e243dc87f110193886a7083389c3b0d6408f81b30bea202c3d4936e9c0f54a44064c0d80964a52491c923181a1f1476695311cdd3036a8c8e3092474aec5d387c516ad11a61f083e308160eec1bb837129ee0d64a8b9511043a189c2d485c508d2248c2c18c0d0f8a37fa606ce271c1e38e471a87ed0e6e2064281899b122613b42558b570a6a3882491cbfb1246389c70d8e0f1c7238d464e8e2d0c0211443f68737027a15349d44923aa6637fc6e98df10a9a180c6da8dfb1bd21fb439b8451275111a6313811f1c3a11a44918c091c0e3032491cbfd17de2fe435787e312fe3d7c99b881b0aeb1cdc60a4469823e189c70e84690aea38947158e2f1c321cdc357881b10b34b543f145759be637346d78def0d5e53743f14469823e189c70e953910b23754a96813f08d21b044c087e10d5e37f2234c54d0aea158c4918165110618e448f898b08d1248e23584752a6d216609f86270a06047c49188591b961cdc40d8999128654b43ef48598c06153435787e310b225fc4c08f5f123e1b0440b846b0ba6157a491c603027e15346e8892312fe247c2288de6924704fc6f387e30c06153422888511246248436086391332059423a855f0ba6205aa9ccda51b42381ea9c897f1ebe205c40d87ed0e6e381aa9cc7e30d5e365aa9bc91f12fe1f8270ec5030b061f04a8187bd1c6e3874357856b1c4614d45ac55358ba61852a99c145027e2eeaa98cce724f63172625c5af0b7a312aa97c5fd0ac1122e24c848b0b4d1a6634c86970b4d54461bb840b06e2047ca7b83bb07c60f841ac95112a5b1ea4a95c80b2a5317d40d9551786ee545ca93c139033606caa92cdb517f649e464a551faa3e13eaa91c5f90ac1548662785b71d8d547e17884f8aa2b1a0c3dc5511aa2a54442f093a2aa3b1fb49e2551b9212133aa87d50f1b2554667078c9d24f2302aa8ad511192237e46fb8d9f278a2fdaa88d36f0b6a54446c995151b5d52fe33a94beaa2f102c0218049036617cc2fa880b101a19ec3dc86492a2e0b7c17382e5050e13f4280848b23c1545e1bb840b036617d4405880d0cf61ee432787a90be606441b883e10092012c1f183bb29ee047c1ac82d50e5e137492a851b27464dbc2da951116714e8e6488df91b6237dc6cf8bf7027a1ef49d155158f824b7aa89c7c51327264c30948858bfa22129b7cbfb1b4637c46fb813f26dd5446a8787c125be2fd493c8c8eaa1f2fa493c8c82aa1b1ef43e08b58aa1753f43ef897f1ebe4b7c628933718094b7e2fc92dea9ef067ca7b81b2aa1304fc0b154f786e2102420794f6aa0f067c0d955058852157a9aed35d102d540e3de87c11c5d54063ef94ff914e184aa7ec7bd0f823032a7dc7bd0f8238caa7cc5bd12864a243f1858702c51e8e3fd94d310561e8c8e054f7833e4a0c3fa83ab29eb1e848e054f3827a3272a78c0b1052153be2938626a9db17542e983a8a9d70f548f954e9852e0eba14fc29f0cb5539e09f834ea9cb1f046d254e38a66189aa70c8d30012058aa6fc5c52675537696a9336a9b711d486c5259a4b222faa6cc4590a4612924c6c3c3028a263420354d781360dd40a691fca9ab14c408254d3833e51c2a68c43d026e0ee2a67c4ff0b1e1882a66c8570e11532e299872112f63b7a4c9c993126953267cb94a0a98f1c8426d54c5a51224e48e853218fde0f649909282921716b448554c3816a00aaa60c3d3082552fe3398810a97b03d428054bb8a4e1d543ca54b98f9a52a2a3bd477250552de1ed92f8a9631e84a5854b5a7a624d2a59c51d09f952c68e081b4a8ff51ec41b87ef101a19ec3dc86570caa51faa57d47b106e1fbc406867b0c16067c1ec91ef075a4afc37782070b2e4b4ca56c4250bed52ae1b88412a9531d4c417446988d21f82a4ad4950c29529e41d83d9294b1d4c8f754a3914e4742a50c5f90c25527e7cb91d0a93b1ea4941549b8b4a0742a4cc23d0055525e8e894958792) (q (ReplayFast.packedGroup 6 0x275c99092bfa92a2faa93dc46906da472c0a9958f2b060ddc1ac927b13a6275c5f8932125a22fac5fc87c10b6a503c9c0889317de250c9679256a4f7204c1b681530f82472cac795830b6a11a41ac927b27024afc93e88931272185430c85d50a1e4de41dd959329ce52bc6d452bfa81e224c93ec943271251e293dc469239649ec6ee8a6514d21fbc406880b0e4e1c543da92d30cb61d74414527b8fde472c76f91cb24fa563cac187ef08d2054c1b687c10b6a0d645298a55264236ac93d83c9281e047c4498943257e1a9c3f087a910154afe9d7924f25ae15ca93ec7ef08d21b3493e8a5314aa2034935880aa4fb14bc390879686db472c0a981b92b1e560c234837706e20d645f494f324fa365c95f836d1b314b5e93587450f1d4afe6cb85fb0b820d6449e92f31b4a0f8c3f78a3b147a4b5c95f52f38b6a1ef446386151b2624e49418943259d4b463f78edea4fb563cac1837706e22fa40dc94f32396054c2da927d1b324b4444989390c2a17540de8b3707765532968c37706e22fa4ac795830b6a11a41ac92892b22059c08f8075166e558c2da85030a6e4af46d0527dab1e560c1bb837117d206e4a7991cb02a616d41ac85fb0c2a24d449c922525122cdcac8811f2a9a0eec204934f032206c28e5d58f2b06054c1b8835925e6472c93e8d9727021ef441b8da4a4fb0dc40dc837723962fa4a79840b2b1e560c0a9846906b20db493e8d9886db170451d8a3d0b6a0db408f9591251224e4aca85030c3149f62e081b929e616d42fd86151272250c9449591023e497c3d487df0f761ef495f8da4a3974bcc205958f2b06054c23483590f8251c49c09531281e05143e0883725a237546d483cf2922472c3fa8335032249f2968c1450b6a1704a73934d133224e496886150bf637829a6c94325124d329c0c5b50a2e4e0495954e78b82495c1b687a9023e539a19bc1fd04020cdaa38c15325e6102cac7958306ee0d64a3883cf106e2ff2a38c1450f8216d4a98940f037a2fac0c885d50c2a24d44678f5f066a4b44187947117f954c62da8893244a250c49a87e30eee1862a8dd51b126d4bce0a9837125e620fc6d052f388160d6441f81450f8220dc6fe83cf29224f9c19a8db3033e54c20a9d2f302a620fc6fd415396924bcc207958f2b060ddc5fd85b706e206e40a98da308d20d64acc8619126a24e49129289281e058c6da811f27395666281850f0a2e14546f48dd31bbe11642e08099086a127a979d59b0812563cac1837717f60d641b8959908d2368c979959d823e06daacdd54d16914bce2db8a6b14da49ec7168db507760f3c6ff91ef0eb21d7497955999692065c6da83d52a99565e43f8126ab2b53442e0843506da4eec097802b0116117424f558f83de563aac9cde11b56375c3b091eeab2316f40b1558f88d256362df821ca69b16f49a691d6ab171774276534da69a058aa73c7c129cd560e2348b452b06103cabb9574ab072d14ac1954ca5e74bcc94155898fbe561e96a8814ab0b1d4c417882d0b221f2c2b6925f0d0249c2ac1c3711b3e37dc3e083e107c60f546488df927ce36c2ac0c4b9005555fe27f84fd0b4617cc0e8557d8b820db2abdc6f3097955e632386ceaaef04dc0db557594c6297c9569573810655c60708100a4d71fbc46a926a8b1313bc4898588aadf08cc179556da5a620baab5c0db01c200aaab4c19d0336559e047808300555596298810aaac707ac0855561a4e2557e41592d7a5ae20b2aa9c76709e1552e37c8286a8ff16dc30a54758c820c924b8c6bb12662292234c37728ea25c41b88be917ee11a4aa58beb2aa62eb4a4b8bf49c3b1fb44c94971a8ea11a41bb837112e2552caa98db128fe3872aaec1a50399527e2c985a3094525c6234837112e2527c6d1555b89b617c4985549f9be2552caa98db5292e325271cd49f26f125c6234837112e2367471c87a92ab6323c8eb897f244a552ca078daeaab711a4aa94e3988d2554c4b88c8f12e20dc46ce8469027e552ca3d8daf26fa37ca4b8c46906e217e471c87a912e2552caa9947b1b26320c4be8da492e338e43d4846928f625c2a51c46101c613ea4b8d4a30bf225c48e88935244a3d7c968954b2aa63212a51d54b2aa636dca4b8c969c7338e4a5191d6aab3322c2838c8ca75f04fc94488d102ce0ce403a93ae9c7317e423483712a96554c6c98c8312fa065c6d28e390776527c9a747998cca46fc3cc822aa6bb1fb49ae55578c9e1ee264ec0991939555641f8ede9c7320dc71c555383ae553aaa8c53d0215553e0cc81b0aa9b07ac20b554ba73a1024207819f0fea51daaa4c1eb2739551e14b82d8aa8b1cb440655438e5a1382aa0c6bb00f654fe4338950915718543d488aaaa7b13d42a3553b8a0e54e625584f0aa6f1ea41a755338e462032a3ac1ef28e954c6187952d8fea0eaaa92c5f1105953ce09f813d1905054e09f94f2829f054c0a7520b8a2612ac228920aaa3303940e655178a52189aa88c3d5082d073e1f080e5039d5176a2e87e2aa1f1cc441453d18c0211449e8550b92861f8aa7ec5350c4d53de03a849ea9c3114472d54dd8c9e1cbaa62c19b097a17daa3ac469036d3f461f184169c5b05147e893789c4f48cc4374c9d8d9a14f42504469a9ee0ddc08f837106b211a4204840f03de075c71c8c9d1c5a389a9d4c72305b9) (ReplayFast.packedGroup 6 0x572e02c868d045552862d594a0a84717eca1155c990ca2302ae3cb170a0e2c52ae2c0390419570e2e3933aab8300ec217923d018556fe01991beab7b20fcaca52358cd656e491a8708ab7702b492c55b9807246faadbc491249d4966373830924b20a52adac0592b6903161849285018956d634695b3861256c6932822aab5f01ec47c8868ab5b02b414a41df87c2077aad5c1e7036d56a62e381f325312ade228850b09dd2ad655b8ab50055077e0ef9518ab4f03d497e4eb58b4a20a4176882a9d4f3a9c750850b1d693a7628a8e9c9d3f14242868e9e9d3b143c28b8e9c9d4f141c2888ea68e9b03ec2a5416d80c605b487c471d8e9a117c27c451d8966147438e843f09b5569624b8677008e112aad1c1e927e5045e08b80b3005556862d98618ab3f308492b8c228aef15dc2c286131f2e06f2a20c5b90d5e51029fec73724161f149fe559b8b86023409a8186ab33011c33b84970891565637a867f05a61cba696c6b10d5e34b2ac4c2d324d509863de958884ab04cc2b642498492440c87982551f1d0926aca824904c23e62acacfa7049644a2ac9c96f1275563e103820305a9560e23386ceaaa719f43408810aa6333f43578cf2a8f3097c129826b1f0544368869115058240e2886c2bf058a402a87ed0fd221e0b0481850fd858a0afc8014d798e4e2032675cce91af233ac6c750f98086028a159c2b321fa40941659148856743e415c82b3201543e6a3c9114a1ef43dc88682b5205d43de15c82b320010af689f901b059643e215bd531057a405c15b8ffc857b0af487b5531a066444415a9142a1f754c415c82cb21f554c680f82b3200953fe2da85152a0153b63bd866ea9cf1fbc406511995a21abc5565109a9ce44641639108a9cf0afc161917295832b04a738aaf0a2a2aa2a73c5170a222aea560cacf155a1434560539b8b564e6aa64c5ab299153661b0926ca96b20dc97684170826079c99c549d8bf649b2a4ac51b0c4151e681c82b5229151c60fa821ca75f3fac1598fe8a7134434160902ea1ef0b3c87b537988d20dfa99cc0e306fd487e3db921f239149eea7f87e2a4db16d435893390c29009e013802925a549ae33f927e90f7389c8df46978b7e4cea2ffc6970fa1054e2da861481c70ddc0718153175a175e0eb92d88acb49ac40643d78ba2184a0e7c11f2af9038e0a9846906e24de40e7842101c628ec64180df166d038e0e7842708424de4ac795830b6e054c234813f07ae32544fe8af701c624e44a189012652159421a8c8918de14dc943810b191a01d4228850b08f915960a983d7192a563cac185b726f2073c09f846915ee038c49c894326521a9c49b8909126a24342138c8b0bf61594644938901324da464695590956132c08581010a7a0334aa98c928acb563cac183d702a6322c64a85b726f2073c09f835906e22bdc071893912864ca43539289126a3d7c48688cf10f617fc233851118de159408f816500ea11bc48f85d70216040429580cd09de32322b2d24f06e2054c43d89fd08d210841ac939d190a4cdc64b883b0aca0ce41128287011e020c970456593fa0eecac240e386e2054c43d958f2b0611a42b280e3191649ec2fd926d2711038e4fe8421088210d40d78c8901c647fa2b2c37102a621ec4fe84212b1e560c23481370aca49ec21a8c89255a038e04180e2a4f7322c2fd86130a221454aac8c8924f6324a481c6cd29b1037e0cc890301bd0f5e9bc92d8839f4de40a981cf25b22bda0e7c46907ae15b49bc837706e2073c96c8159010601a408045898bf6184a0e7c37108d2054c9bc93af027e0f5c8e487a90ada04dc08f958f2b0616dc1ac85890f82475c4c491c50012059403a81cf13fe27f495680e31912559464e8c8b19263d362fd85150c2516265368a6b192a037e06f92ac87af4de40a983d725b232521ebc37108d2054c9bc8593275e1704ac795830b6e17fc1ac858915ee2cf48e7819907ca0f5c20581b116962ce408f93371e9a26622c4c7c1027e11a42e0859326f2563cac185b702a617fc1ac9389039e27fc4fe9577255a06cc041819f190a038c49a89391ebe250c99b91d72652325c3d48c6f0ae620ec08f8f4c81c717fc080810b019a038c2818c8d0c2611442e785d10b113d363e0813f12864a24994816508ea11bc7a68920a75f4b6464153898b824b646445379881e10240a981d72a9a2bda990c79709ea1e3a4a6c94d0d7549f61028203050d472e024857290f732543e08c828bb70124026856c86db4bcc5fe415390f6472c2ed927d2b1e560c0a9836d23964bcc6f0958f2b06054c1b692f314de29c43e085b508d20d6430c94e70a0637549c0850b1bfa37ac5a581eb250d4bce0a287c10b6a0f3ca7692d0a3970db40a281530f82472cac795830b6a0ddc1ac8bfd079e4bcca768614a4fb0db4ac7958302a616d41bb85fb24fa4b445fe52f38f8224d449c8f5f12864cdc3ef949d17d54b46a5a8614a4fb563cac185fb02a616d42ed8614a4f71b3404c94d88bb7563cac1846906da05140a987c10b6a17fc2ac8359126a24e491288cf2512503c19b959102ce047c2ed83cf291636da43dc36d2396563cac181530b6a49ec2fd92d10c2a49f449c45db80624d3c0e085db032a064c0298921024e107c43d52d78e8a49ac3c952d1ab1e560c2fd836d2396054c2da837713a6))) (q (ReplayFast.packedGroup 6 0x5ab628a8509172901fe2a685fd124901f603e800100fd1f763ee85790fc923c628986af11e15aae5388a6f12615aa63de92c58e6e206c9629538ab370954496959b274d5a9e0a68095271b0dd40c64a0387ea1f340a68375271928065008a0300555a960a58089030d4b8609981b69f7f023404092e0925b04cc92f43998f7a16bc3ef87ab066e0ce41cc83348e670fb4aae441fa67616447df43998f7a180c2a685af0bfa23ec3f187df083e1a2c02f86610fda180c358822b115224a43808733095a24b41cc8924aaaf18fcaab53bd8a4a4ef2b51c755240d5a863de87ed0e6e4fda90fc7ef1056557c2c8921ea8171714290862291fb1144255854d0bfa10a423d88fd121a249c27687e728155a7e2c7862289ff03a43b084fead2f5a5c5b483c516995a763018f5f123e17649df569b8a52188c2c7859309f617cc0e456998bfa5412b4bc3bd07822d625e3c6b10d5e2f1a64fc3bd0782327ab4ac1b30e464d22b49c0992aa1577612f95dca46b0b3c91a569183ca25e2adac2532b6953663e094d8a99720f4a6541a383aa068aa36c5bd28d94ace2d992b291e316b4478456b8b5a15aa9aac5b326a91f862de87e099430f14650568f855e56b2753ce9d1d4d3a7e2878e9ead1b19d4939539b8bf24e6aa90cc4b2a414ca62de9328a77316f49dc56298d0258a2a76c69529d9072e0aa81ca842307ec108484d807621329d6c5ab0bf24eb2b45c5bf0ad95a260f495c2a8e3171ca38493d8b8224f2b43c7ed07824efab42c8830c723d7c4c592cba596206aac0c4ff09fa1184ac042238aa2088ab41c50b08a213b227bc5f7016e13dab40c1ed241959fe033848908c9241e25589068fc31f041b187e0acfb12ac55b522b880248aaa8cc1d5033254620efc19903bd4c06980967b87c652d2980c1eb2c1a59d40d981910bae27fc4eb8a6d148a4c04538567981d21502b33c4210846192c32185c12ccd59de5468ad327ce29fab3ac1eb2cbd58360f595070842095432a86430f7207acb0681b6ace716441a9567183d61062b2fc3d50821597632586430daa593c36856458842109429b84dcac1b1944012960d05520a9c32180170552494c9d1560d83ce1944012965d2ce20a9cb0681e7084a1954211864b28f61cb439181b30bd217d440588412c8a104417382e50a02041c08080970a8159760f3842104aa005c3219253253658341bb809508321044085810107c20f8c281878b01d21cb4420854125ca04ec0d983bb0322298cb2e965f29922b22b2eca0f2cba2852b38c2d51455583600b864305b20b7494d8377012a58342085351884210949a8566f8b7e4722b36c425084614a4b35c0e909f559a621084230c96190c2e2853b2ccf127424f80990da1595e4b7877893bb27dc4ee87ed2cad5996210842509c1598e304963eacc3108421285030a2a136c4de51aba3561dac8d651d98c861954328864b23b1597e1dd8a5d2cbb16d42fc8a71148a596e3de8e1cacb314c426e564582fa5912b2bc9f313d627bc4ee89e713ee16d42fd85150f7a0f344c956558bea2032b29c9f30d5e278aa7fc5fb29fd446688c8aceaca317e44c9564f8a7a58da4a9d47912a643cc12e8f98a1ef108421185c909450af687b82bcac9b0f3440b964b8b0e06f2b24c5f503d606c2b23c20b056e0b3487d43a1874217dab22c55308460dcc0b787d10b4d590e1ed8416ac83182c2a984232c671f34b19563f884a154cb1ec19f0fea17daa63c421084a531a12ac5c304a958ee3f7860b2c7310942a981990bed546e2fd85070956546ca5056378842108c04b85c9093d58d621084250e421382b19c14d0b4d5326a6481bcac632afc5598429159558be1b4959081bb037425c84faac5b14a40f68626ac5708c41f38354ac5315a422556278b8e48e2b12c6090c0e2cbc596850b1651588e7cb81bea543174c2f092a09e2719d436a4f0d9e1a0afc1638f12a903020ca4047498e9e1d2432d562189b2493ab0fc8451015587611883faac371a9432d56198412081c1d755b380b256ca4a4c1fd1291585e305860710895856032809cac270ec49744f3f840e0a9c328802a9e1b3cfc1618f0cac2317ec463560f878e0efc60f560d85ca0402175c2eb05053ba6b068ef1057e3ba2b06c2c1058a3c32b05c197269d582628595a0ac0f19e413f9605808a087aafdc2792bf556ee43388a29e23191c3974ee5855e56ea768ced11dca09747884ed184be3b42121c69f0485580e24d80a0ac0300e405595ed0e1957fe032806105ed526614c9498ab9b202cae6880eabfb2c2c78bc3bf16d13c261e68e009e0b3c24782825b1e2d3c2612782471e1157ee34d8065048557e62fc897c9da309ac7684ed39da6091c1288ed09da73b4c12e8f04abef1b7438455f58086028278dd5f51e0a097c78d55f584a6091c78855f3a4665712980c13d26014f9e3e293e6abe31db418355ef88ce15029ccc38f273132661e383c507823262af6ce27018157ae4388228abd321c406055e78bf2231a692c3cd1a4932861e783cb1941579602a95ce9c8b0f2472255e386622202af0c89d117e0c22058c0b10529577e3738294abbb19943b6868912e21a42aedc76d0d121aeaaecc0592b9d575e02c8226abab0f1c68c55d380b208aaad8c0072b615746917822aab9f1a3c115525981624962ae6c7231089) (q (ReplayFast.packedGroup 6 0xd3ab9ec359298320fca60571dae3a4bb46cf573b879a37e2b9cc68325355c6e09e971aae6f0f6cb9ac83f2a995cb6004931a92fb5cb44be973516a9314e91f8c52a91f224ca47573586564ce4b518b44ae670ce467d82251cd95cb64be8c9112fa2fdc4be8b551b3e0f7ca45971d827a36c4b8dd37d1bf159263de96eea957182422c8222a80f0a5c17a4ae38f7a4d4a4becb5512fa2b8c195972d15ed2b8e4be832b16aa52acb9696490b6a17eca038ae30c25592619585b50bf659240f5971b28aa5c72b96d3392d455c6e3d4923f2e355c7629e8987177e026408556498b6a17ec30a8ae3926a4894a078ae317d552ae2da8c091272250c8eb8935244a503c2fd92d10f5251f4b8c8db6a80f144457452278bf61852571d4a725e62bc24bec97d16aa489c57b81eb190616d42fd8c890a2220fc976939d082e325ca038c8492fb2d54571897c813f027c145497d8bf62fa41ef8bfd12fa522c5f554078776596a571cb55244e2b8cb2481eb181224d491285fb273a0f7ca0396a308fe0dc4a5593fb19dd5926b8e8b54aa932ce49be8b4aa80f04f46d4937d1ba94d762888b3c95c7302449a922515c62cdcaa4813d147a28ec6c9960b26fa0eeca038da4974b2e946d24ae3ae362b8a913d22719064d7457b81eb07721084a6889fd107e5a8c0d892ad082e17a40ab845d0686088a9aec5b515ee4bb40f58c97107e5924b9696a30f7a105c4058c8506b20eec3d4935cab0b52244055227ab0a07ac913972f907e590a155c2ab2139489eac2853d17d207ac2da81b10322489ab8dd3792d4707ac96d5585ab0a5c6c91f87a929165cbcb9987bd0b6a17ec30a893912865a8c3ef5733a5da2bc2b98c8c717d55cbe6048935244a5c9ab8dd5852e3a5cb42fd972ead470f6cb8d45238a465a8ab97cbeb25da25f45fe572d87a6067c41f97190fea20341d5871b2e570c743dc571d981224d491295852e3a5c9eb9393fb16715c9e9768b4aa9575c9cb0583bb25da340441f94aaae4f4bb46db571d87a65c9c3de971d2e531ea4b8c571d981224e44a185b52e395c9e5a5972590760852ac2cbe90bf616d430a8935244a522c6c993fb2c160eeca5a8da495c72b8c9bc85fb0b6a185449a8f5f244a2e94ac292f99b264be4b054ba58f7a4be45d25585a95e3692913c13d181224d449c922525124d3c0dd83bb019a10440848359244d501e41d95848e271c4c32d409fa80e027a97cc3bb25f15c8e1e693c0ae430f6c208400dab2e0032a4cc2fb29320be2a5cc0cd05f50f7e1ef883b29714b3e1ac92ceae3f2354406571d8fbe5c6e1ac92f8ae3320fc9414b5596aa175c6e157178a0e3a22b8ac57708f55c4e0f294d726252d565aa8dc2ae2304ccad540dd88b203728e0c7bd23815c3e03280a0a3f7144421491fb0c255c261d3833d05e91bde2fb86f72e115c3630587fb18ca0eb2b85c1eb036d5c263b084bcae0f0d8c98d4c53a49e15ca5aacc5316a947062888992970714445c14c5398a6324c97691c11bea17ec6d988c71bf947060f3950698a7314c649492d8b8624b2629cdf50bf616d430a8935244a4704b83967b18a55c1ea578dfcae070f6c71b56fbab2a5be640794898bea06d28e0d2f31b4139b62de81670fc601d435382889c6f07ac2084991901e17044c84e0d840e08c415282a30d9652225aacb551925314e736940f1c6d2e96950881696ab5be45aa8bf92df651eca5a87a907762e946fa8c098bf651fa5d2c935127248944a1960b23ae38325aad6f9295e2d52327d1c110921904327872f101d2d56b818c091bea16f42fd947f12724a2498d811f2a922e949798b549813314c62d92f318115c0e5fc83631b415be6b8192ed2df15c161e68e1cae075bdca835701a51651fab7fc6ff2dfb1ea440756f9adf25bee09e8db326fa37f2b7ccc5318b6306c2fd897cadef07ac5a3562b8b22164cb1556f582665b04b79d1c3030d5bc61b48beeaddf04f497f56ed8d5e512a708c6af0d622c4a64fc3c3077e384264ccc99193e32bab75c1ed2a0d5ba6181830119d15b7e9128f5f2dbd53a60cf87f529d138b61e3889f0bc225724bbc13f02c638b444185e11ebe25dab73c3b10d795b96b6e90caa887174ca2156e3825e04dc01556e1833e0f9c8fa56df878e1c0e9df85e1269d1c06381870112515b768ca861f23095b6e1df813d2c16479419956d9a44a3d7c0df85e1277d5b5e2de83690fc54e0e41a9382adab12ac22896a0ada71b143649270ada31d4c1fa82faad9f0fbc3fd9156ad9b1f043de8e16ad9708c40a896c985320bca8abc19f23e5452e0ce81b2a26f44dc8a59157071a45ca89bd6c922860e1c89b56c987260e248a956c78846154c2d356c5833a02eca9481af2d8717dc2a892dea98b00842ab94c4a4fb191432686cf24f94dd62fd8610825b170c09693748cdf19bc3398f10ad8309542e193a712594dde2c99376ad7f11842a056bd81c208f4b5b45cd8b2216943e685cca93f052c0394c0d8c8a1934606949ea627172404b9313287d527e368949ead7714ac9d944b988521ad48d440bd833a12e405e56b9841208141a95673829a59cc0c653118b1e4c42b5bc45d00e559761e383c1190943de04b965d21ed327e1df8c9ead6b129424f867725295ace5318a5f12615ac62e481870312026c1bd56af8b9209540998491030d) (ReplayFast.packedGroup 6 0x2b9431384172c5a0d6423484090a060eec36b8d3f15e215342fe8ae91a521ac46ea93c51b5134a63028d0d1a525b146974af18eca1b5c2de8af11d5a39246958d118d624f12578c13d0d5e3d446888af09a7f4bb49bc4d11827a16f430287bd278a5384a2e4af18d5e16f469f8ec100ee4f441ed950295d31abc98f4ae5888e012c0db4851888e111492780470cee0a2a1f1c1ef097e0f8c688821d1082530420b85910b5217141ac846908120eeca6e8ae5189a214461b4ae58c4e53bc57287ef101a1dfc4144ae59d562bc457294ed15d13aae3028bcd17862f2c5e9854d0bfa5b12688c4bf256e5a046268c3710825304a6e846910a32f3c36b84b887c707bc25f94c108d23ac410e88410812171420b80a529ba0eec1f1846906b2590c42894ef1d5521463de85bd0c0a2144688854d0bfa3f545ae8b7d2d8b065c3f684ab0bc64efa688cb6129da2dfa428c13d1a2215343028b13162e2c3c2558451032e1fb403f88509a2304f497f8d10ac872c845cd8b871fab10a403b8fc89fa31ad403b8fd49d635304234835903de12fc95b968110821024a6e8fd11d623aae36b85bd19fa3aac25c8dd09d57398c75594ed8d6a4f12758c6d71a8e3ac425c8ec8a9bb554c22254c183de51de4208418a78b1ef43f683cd26790d3e004834f278a10260cf87f52a0e103c2049476a923250ca478e0aa90b012494d4399879a1fb49df899911a2250c4ce8997028a0e621a7c34f17ed5206a4883cf06694f563ef897f244a3d7c9ea934e869f0d3c5a253c5acf644229d9c49b0dad479629293b2a33b07fc100839ca2bb5b14153434f80120ff40dc83d903d6106441b8411077604f4b3a9703174a37e46cf8ded1b624cdc4cb8999133a250c4688398853b01244bb4009a2360d3c3d4915d23d645740cf83fd03720f640048765069e1ea425f81b5025e1fd4941840f081a0eb41d5829d29d6193a14ed1750dea081c09b829d0e5e19f415191c92dc605442c891e4853b0c7437a8729053a13428bac4212c7e16348e4517182320ca28aec34f0f5251ec884cdb11bf259245fb4d2d8f5254a4407400980122d125f0c7cf0f924772004d50722ba4ce4abb915d06b20d3c3d4947b07fa06e41ec84bf06e200249e28811101e086c20587e71b625cec8848be11b1a33a42de88598f7a21649df400986e255dc1ac947b0dfe4a74b85811f22e254ac39482d50816081c53192ad047a038417d810702021cc42818075010a112469691c90ef216a44b9896d0012250c0b287e30f7a315a8b8d5770eca298c32992ad00320f6c11e80e105f60bcc37782a68ca71914329872ea2bb10441ea915c813f027c045828aa2bb0d3c3d4947b2e4236c46fc93e71b3d1fce3f982a690b31ac442c434fa2360d3a8a7c19d054d44ee2df925f274e5a2a88dc1ef2b1919be24891c308910d3eb98812f0cde446c1a788498fea067ca83840f08124a0c42483aa869f44ec33794af22360d64b98811f07fa06e41ec8371069e2bb289dc66f033e07ac0d9434f8b7a04f41a781630f7a18e46a2898b28d9446e3379675168919beb3d866ea1cb0e3489d41658b7a04f40b24d6388ba088a337c66f168928ce32094dc8cdf28cc99c8a332e6204dc1fe81b907b212fc1b8866f278a086c6d8973b1aaa1c14884840b232a0afc892466f86e207ac0978137253a19bc16a820707b6105c4038a63255a03840809499010a53b469690e48cdf0dc40f587650cde358c0f596429ac704dc94e840b100e358c88d8d8d079a35ba88dc137253a06cc9d1819d220b1bd41534d63a23645d48ce82bf290928ceb9883fd03720f648a79703174a04dc51993c5043636c48828d6294674c040f5812f026e53045d28a3322ba45c41638d54946704dc9779481146554760f58e06a78b07ac0d982dd0bea5ce440751058e0a456c15f910494674ab410393a31465453e0f58419100e5c0c5d28fd322ba453c6d88df917ee367c1c893c489a3082418d8240899b13342e884d09ac72f846c6951d1ac55d06ba083cd079238caba0ce6b079e382ab9fc2350cb55cf68eb9457281d5cc6b858b44ae5b1abc8d752d5a5aa4ad295fc765257d5ca611e8356ae4f1ac43f1972d13115c963398456ae330f3459354c185ba452c10195730055529e0248138a8fb1ef409e9352869f04f41a752f980c2027295fc6b12a612e965d28bf6a3cb08f41aa5169a2d21db48b74ea984620bca5d2c3631b3d25f62d785b91d511e8e22e84a487bf01d408443d996aa25f41ef83d90f4522ae283858887b322ac08f883b06560f641b648ab823e20ec2da85fb257d20ee0a28c0906c64a2cac847a397ee2d544be83df028a1f0408f83632e5222aa1ecc83b07b21e8a455c3df06c616f44be811f23ca22ac5d251e586c605143e0947d069d2e961b181451cd6503c8f2959092ef19fc92948ab879e25da1efc97d16aa529c5d28be916aa25f4a538ba50b6a17ec1ef92f90f7a53041ac88ab2e314be6b928bfc87bf2e942fd973107be2ff25d2c5b5023e302449a89391ebe4a2498d835925f25c9ca578ba4ae4f16d408f8c0912724a24b9e931aa5f316d408f8c0912724a2498d8359126a489497c85b5023e302449c928926360d6449a92252d465c9ab8ed37d1b25529e5fb8b552e3a529c5aa897d2e3a37e46cf87bd027a047cb9e9729ae52))))) (q (q (q (ReplayFast.packedGroup 6 0x59ae44281ed2a0e2b9c2898bf317d65b545fe562d84620a1aa87c7a90fb5221e442888715c1303e08f9504910f5bac443496d88522fd2443c88515ce07b429486230b1e58b441a88872d0225b41df8c0f21a2547c2f99746981f303c4b6c4bf1822305c357851312d951469e28bfc981f065c3028513186630ec2a685fd0bc612a4b354ae7ad8a2fe248ac009174a221425f8ae72d0207b4b628c2118521abc2898915184a221c294896d184d2456b408c212d8a30a428986af03da12ac2288c0f185a1fbc41a92392e3e1644a878914981f5a0461085132daa5bac60753918b8a148431051e98f7a5a1c97f89990af6514279cc7fb2e1a0eb437ec6fd0979262e213847a92db10a48f4488783da5aca442c98b12da221441a92830ff6203433d819f2c32181cb1f939106d21fec303837d1e72221aba4c6af265152961f794a4ad0b16fc92f498b910a25b44c59685033e5cc609e96df11065cc2086c42302195a16b408b4a93175d24442896d06d2067c09e85bd13161ef41e396852e63520cb17498bae9225b409e8885033e06d408f962f0c72262cb759730ae9325b41b48885033e04f42de974927aa5b7c3d492c9250607b441e8b46ae932d2cb628dfcae8f07b40d9548fa63e523aba2c46f12415cce1b18d94ac871fd41d691f5054a1cba755c5fd0d5e54142b586c10b06260495a48878bee1bcc969888692db2214b758b3a910b25b4b2188852d022ce2724d34b1d552216b998369027a5d1441a87ef101620343d488851671255e9e78e02910b1bfc0f689570d2e189c2c8850310521cc453086af29de392408f8884ae8b5ccc1b48db70f7a0f1c3818da92e8725fc95a5741a1864f3c1be573396725b146d9564392da590cb999681027a4df45a588350fde4f3c405973b966e1ea4b9e5733827a0da447f88932512564408f894326fa53bcb98cb3d16961abc9e79329166d590e4b68369027a23fc44992892b22047c9be96e729de2d2c5918f51168d542e3de968103da5b1471d86231c8614a495a8e3f12fe2434905496d92da0d8c6ca93cf2c8525b6b21896d16754db6912936c92db1fbc41a85bd2d0207b4a85962d12ae189c2c8850310521cc46e1971f1b7a12ac4b686af1b715c7e37f880cae23213c43156fba78a371ab62c83d257553be0f681b6a9531f341fa88308fcb1f341fa94a880e31f940388332a7ab0da42de87bd078e4f528f4d0d723d2436a30dc8390ea2149ca77861b0c4115f62be8924920b241424056b38a5218c2b3bc7cd07ea20bab21c13d2aa3369c9be8dc6aa1720e495d55038f820d7c3ef54e18ce61b3aa0cc7c90e9101fe255807ea63f0da44a1928911a24ca48eb962f06660cd419c879d02264c7a9e8c94900aa0c52713ce2704194c7e18c924512914c3e3f788332e3e3e728d4c5f303692e965fb8009174a37048d493172d9e4aa46fa45658fea20cc2b29282a5530c046aa51a9974a00246e08369027a16f40cf8df9078e46a293ec7f5250620343db872ea3531c0c441948302c51c0e9128f5f0e0546763de87f50e62206c4cc89430fbe1ea4941877d101d3f5641982149a7f1edc38d880e974b36c45fb8d3f174a00241be813d1b82367c1df96e70f823554884940f1ea2224c6fa894325122344181973291ab1fbc7ce883311aa202269fcd3f1b613f4629292069a7f34fc00484bf032e37045fb83690b7a04f4b7381bd22125b6c6aa8893112a1fbc3e6807512864a244898163023e3d446fa830319f60fd411888310e621d846f284ab0a1213b4a9c8583019a1f8c3ef82f30d4e1ea4b7d82869ea31fbc41995328bc71fb42f196869d63043c4074eab901a202c3da91dc9cd706742fb4e418132129269fc0091b8234ae1df8db092db1de448a896d0b06542a574c7b51f4129863ee93070ef1261e4c38e41078e39aa4c3c3bf079a3a5a02dc1511ac50026004947100b523ee321864b0da1212632586550fa25b1a355c6430c961b3a256c6990d9d0e6601285f70f4e12ec3654311833a17bc0a696b92d8e3e94498405b8012079ca83800915d204cc424839903ce59ec30294fb2e8237e420c835906ee36c467d81970fda4efc4cb8999133a23644a188d1112e467469584671bda29846cf854d0b5e01fc0a28335130e1f8c25584ad11f6070c18887ad0d56016a695d4fb12fa1f8c35a8dce90930e6400481e706e64aa21ccc00903ce0e641b98d2b273a04ac4244d2b906e00241cc837706b20ff441f8b5519f61ac457481331bf236c49e285af1bd90e6600481e708220f54004883f07fa2d54b888d3f1a5620dc1cc4d3f95d200240f381b3033a34fc04396b29a7f002457481e70366067475591fd1a7d3aae0a596b29a7f00240f381b3033a20dc2088d2b2a0e2ba41dd813102560ff441f8b5524fa59dc8ff957300564ddc119818d0b1e527c06680f32d5a37e4b548de49a5700240f3972096ff452c4984ae9ab5600221cccded1bf233ec6cf8db106c20e621f1c355069a1f24194434f812e5542004c009069e0f8c574884103de08742e2876516fe2f1c9874b7f88d25302574c3e303de12fc574821d10821714a6e94c106b211a420480a52cf61d9436b85bd1c2246a45bf8b61278a10a45ae4b7f96423f445c34b6196fe2d84694c6af27892bc6026941895d35a042de83e30eca07bc25f88412982) (q (ReplayFast.packedGroup 6 0x16cb7148d38f82051419a88d3238a225cbac575daa0625fc4c49225238a5d668ea97298baa1852a80c5b52a015bae3e69728a7bf15ec9ef550b8ec252a2a08c7c106be0f0c0a283390fc656d40e053a1827a06ea97fcf8104ba4272908c44f28213efe1af8d9c9e130d7c5b0c36917d12c663e083c3263d221e1bd92e48bc7141c9d0446f8b6a0d7c4c64009910e11bc0f492e10afe178c0048dbe8aff178c443846f0b8e07a431185032ebe589c78492e10afe14a46f78df31b9a51846f1457f897e221c23785c703d2188c2f1857f16323c2497096272ebe3efc6e685b916c237ba784c88708de07a42e3920d1e12095409994d1084206c4b5289af23fd3c26443846f03d248342f18b4296330d641af8d9d04aa04cc58c8b9897370efc1e18d9297330954b608133008e061258cc491030915febaf85e3110e11bc2e381e90c46140c25f8605029a2c64b7a96271be637bc6e687bd0b72541c6d7968725fe26642bf85852dd92d865b08b9a9633221c0a6975f0bc611bc2e381e90c464834a6b96af16320c0c5cc4deb86ce33e2688c3cf1e11178e2f1975d110e11bc2e381e90c460024688975f1bd6370c6e38d951b720f3c9fe8dbd0a522cea6f5c88708de07a49068dea9a23178c443846f0b8e07a43118009029a34441ac8189031a047c03a8deb0a7614fc6dc88f11b8537ae2f18009167534462f185af110e11bc2e381e90c46140c0048deb1a2214ecb53853f2422047c9ce950b2dd6370a688cdeb110e05342f185af08de171c0f486230a065a24004883d1a22484408f939d03120dd46e18da72dd74f1435886af1a3548462d78dc31d5636e2688c00908de221c0f496890bc637ac41e85af29ae3efc6e18b111a222d6a7dfc88708de07a4a834deb8bc65d740048dc68bc75d74443846f0b8e07a431185030bc60d9c1af8deb1f7e48446cb96eb0a5214fc6cd94611b415bae2f1835f166e4846443846f03d2171c311975d0bc60d9c1af8deb1f7e140c90885292d4e14fc67b8cfd28c233ca908c88708de07a42f183590b8e05340c68075031204c408f836706be37acb44883d168e23c45278a5119e6021c9564fbf8b8e34046d296a7169537ae237888703d2483458694d7166d303e68094d71b49178e2d7888708de171c0f486230a064844bb0853b0a5214fc6f58c0f0bc651843578eab278a047c9ce8dac8bc7221c23781e90b8e188cbb0853b0a5237ac2fe854d1b9612ac2f196eb1b51303e1e387bd0bfa16bc2a68dd11b42379c0a284ab08a2178cb4e8db3122e303c9ce4deb910e11bcbae85c703d2188cbb0853f0a5214ec90885af0a9a18146fe8dd50d5e3efc6d28deb02761f04bac57618b5e221c23785c703d2188c28196892ec25d9441e9767168d5d96bae8b4aaec35d742fe854d110e11bc0f4940b16962d0425585e32a0e2ce2908d75d0b5e221c23785c703d2188c281814d2ec214ec29496a70a7e484495f8fbf0f7a0f1c9e287e312fe3d7c40d87372a0e36b27dfc5c703d2188c29d85af0a0637545378a711f7d48462d78dd11bfa379c67e84290f7a114435a847b24221f8abb0d75d0b5e221c23785c703d2188c281976116965d94bb3cb3d0d5e3aac9e2811f273a2ce2bb2d4d706062c32bb1d5071b515d865a3975f910e11bc41e9688aebb11bc443975b906a5a22bacc45128b93efe755811f1f7e061ababcd0d0d62392aba9d7531b3d5d562d785fd0ab95d4e5018cfaaea30334398974f87ce4e3a481c09b12054dae3e7936aae9b04cc0da57478c9219544ba571f821e4a0ab59c133291555d62e196c129db470c0c54fc98f9a0faca27446f88de2d12573c67d088925b60a68375031511bea768887001207942378ae721ee3f240988a5f12da0dec972814b255925b6443800908de2b9c7e485c90262297c09581e50c1605343e6896c9f9307949894ded83ca04cc9894ae7910e0794ba381312ae915ae2e481e502665344b52856a92db06cc8a585ef021a169a2b5c25508422b9a237c96d0fde221cb8f811f026625f46e78ded085217f42af86c1130211bc67d83670d6a1f8c2c196b30ad511be443971f026637b42fe897d023e373c214855f0d82260448b854d097e04c4223896d0c0a02545018d9f0f820d7c0a287e3256a247c6fa846f10663f22b8fd747110d5ace28985051bea3794419932ea9db25b45a28887097e0794b5994ed0b92025cba381311bf237b42a685fd2e96379425585e32e3d5d2e22c85252d695d1e0f281b6a9db221cb5981e512fa37e4a76811f1bda373c2fe9505122e3d7cb43971faa0e36c2a76c88703ca53b41ac8367284233eaa76c88703ca4e74b598df912fa37b46e78db129da15342fe93c50bc6025435784ab1bea5aec6f254ed9b9e36c4a768cfaad670794970566b87ce455a9f7c14d01360dd4900498383ca4c4c3668982974b0dd4a104ae7a3fe5a424b6c0091b8124562dc85fd085215743ec847a910f00245d288871229241e917886e910f2214443890715c1178e30281970bc5241e442968103da5b1457387ef106a48e434b86270b2216a428188290e622fbc48386af17e612ac22884ed122224044b6847a920f311c62684ab08a217f421484ed120e243c37f86c127de2022573d681110a2b9cb358c3b18621ef41e385090e6e206c4cd891324ba16149be96eb1821) (ReplayFast.packedGroup 6 0x4bc49a98071217a1efc3c08787218242fc17e86dd0cce1cf4383894512c95a4ea9a838301b6430c4199692ad7b0efcb55c3f521a550be28f942ead27119c36b9535070642f435786b519f954d61b38369177d50fe60483bf02133e5cb0540db8212036c90695a90c1e00246e45401880a433298cc84521854b1e41992c691cf16d44735313828a0f0c0e051e58b9204d421e48e791ce23ac720cf5f238a54d26f6c209040a0d5a06dd50701b537360048dda981f1d842a049838202042c066850309dd221e29e8f9d0b4a390444342ab83661cb4a1b40db81b600240848dcd012e55946ed40db82123734155898301b60d641af836725ca303c09d937c81b7260c1df81b901b60fec86a90b9108a0dec29e979681b7260c6f6971329ae036cba085f9118e34041818dfc81b70efc0cb809726325af406680db037e22644cf96872d5536761fd90d5193f0f1c64f4983a626260cb2780972632036c0708a4112610aae08482ab06b20d7c972943f027605340998fbf1b2650048e842ab82125a4c15597c11bda0efc0cb85b5012e4794bb48d9d1bde378ca0797c38a1e4c92a00d40112695f066f683bf032e025ca6b97412ed3474449a92252ebf4b9c0df574199f20c0c6f74ded8b6a37b42b5892d29ae1ea4bae8a3aad2704241559313ad2636bc6d985f923a224d4912931329ae364c8ea94d9832206ca989ca451482025c9898cef026253646c996bd25595a4e520856aa8631fbc41992c30e4214dc98585f309c61a04a1881aeabbb20cc3a987210a6e1e4a6e6c1092bba0d7c1b38dcf1b52365c679976914063732aeec1092bba36a46e78dcd125a1ea48f48dd49b9b3754af38dccab37170c099959b035e17cc96155dd82120aac6d48dcf0b6a3744181975f1b2e5d74a0787a9244a24b449a91d11b990aae0ad876528064ae441987531f3a430c87485cd06f605e41228f8100fa218443392771186579418490a305be09bc15590aea3cf0afcaee4957907a14fc313410992ae04249068bee985f002461749578212541c90689570c1e00246e48535020e042c066807523cd4e0e41a9740a6e748e42c8938292af0efc1e183c712ae393a695c6cd108930d63da941c8213541c0844acd84a25792084c109186a2fdc884800906d2376c29897bf070642ec86196931a5642e441390c10a621dbcab281b3159e2b340429372af7f0264ab257bb8b6a239c4758f5f238a18542e985fb277e310a084d50702110db61b68be8add7055cb7557b5aeea24d409d9401a44a23fa543d6e3247d042661a8a870b6a5eec0cb83bf28025ef430c97b5037e0334bdf8503108a04241c190c306ce2efabdfc53d020d5ed644c899f2f695ef649a8f5f2f6b5a1c5fe5401877e50041ac835f2f6a2fa2a00d4010b6a5ef406697bf0c32140cbe083830213026408457c1877e430c85c882717f21dbc86057bfa8025ef406683bf032e24d491291d517d25ed41c1809902015ef61df8197037e489449a91d117ea2fe44eb89d329a20c0c9569573177d50063f7969328020d7c5f457bb950e2faabdcd0e1104e4342bdbc2372d6d5ed61fa97b3a4564312bd8c7ef28022fa227fc45909fd5ebe04296bd82ae5af2543cc352a0e2a1abd6c50f0bf216d409e89392512059c98d8935121a504ca9c858300ae033c93691d2af53082410383a6950f0da42da8a871cb7065c1df959d1c412a1ebb98a871b6d382616e8b1980925ce2543c3692d2616d4bd486190a0651fc2ea91d118120da46d9850f150e475458c8892950f1fbc09e8e05150e047c98d8883244a06ec0668dab23ee36b2702ce092a16396a543c7ef127a48fcabe96670f6a38145439776af571ed4bbb57a986d216d4bd4893895d324f4574923ead2720cc861969307055e9e0dd80cd1d5130d65f796f1186a541cbd388932f534a24ace931aaf4f04f447f8da8af4b20cc3f7930a986b16d42de8c34a84b03a4a12520fa41e24eabd1c075023e0612bd0c3590fc55e7e3ed87bd1b8d5e7639282dc8a3b1824259851d0e3a129c2fb94a300b95e6e0a696f4a65736e4678932b1b295e660048e80a8bb16f41b187c128b939062d085910d9a3902725c0091b75348635786b51a41391e72385170a163972723ce470a1e392abcbc09502154dce2f9937323fd4b062f992c0af2b17cc0d95793aad60402bc8d27509c15e3e2f991ff2f1b110426e578b8b265dd2bc4c43509b921b6036886caf0f04f4bc2ce3d26fa3a12755c5131d554cae2dc932aaf0716f4b6f92c8aa6b54d49df542da85a1372b68c5350c61131e3d884c70d75491611896d086330c64922822aaef714dcbbd4b19827a2c62bc0ce092afa380cbbfc51725795df608f94f882d305a4b748b1caef706bcab4810a80e30da403b86b500e15de606681be809f1104027443d887a013e8e185db009d50d62829434aeef3e84a54577584621f341fa8354aee716d41e387bd027a5b7c9509729926a5ca41d45691886a0952a22d6910b8604cc12a819d0336110401592dd28895dc621a85c1021a021424f576fa45e573a750c4352afa4eec02d4d279a4e3a8435a8d349a4f1ac43578d26aedb0fbca69576b86d23882b4fc3690d794e9628d969f27495da66798b3d2de2170cb5357678b8e188abb2c19f0bed5d8614090daaebf280c679575999ea280c5f8405ba9a2))) (q (ReplayFast.packedGroup 6 0x2a4e06d85b91526396c6db4c13926a4894546c8ff1b6d2a2e2dc8c43182634a461f473f8afe1cfa50fc5170b724af239fd5070e7d193e08c864e8e7f01c406d873f06b20d7c1b48bf917d62fa450f800917ee2a545f84a1f8a2e5ed4ad0473f8e7e287c9c18bf6943f1cfc0048a1f06fa430c68190b9106a209c6ed8df521820c043b590bf0e5a355250fc73f00e2036c2dc8009279e376cab98df50602396c5458a8d1ade06cc0db872d0be647fc02584e08e7f01c406d8cfd0e7e2fe49c087c117d11cfe3f785b908ce52a439887611a0e287c60d8e470d5e1cfcad04a1f8b72065c5fc86af0a2e287a687cc1b06022f62683c467077e100460d8c151c8e1abc180921b17b2304c39690b7219209f416e4cfd81b616e467e837d1a0656744fa4d03880242da67ec7ef0b7252a43b0959d08ce27d498d83bf2512391c49c95a0952b20d4a7e45cd8a2e18622bfc0710b9a0d6467e9421023e255c06d8a95026615fc68186c9078e0254bcb81010a060334ad096d91269340e419940099fb255c2e6835f06d25ec41ac80db0b722fdc5f48bfd078e33f45f583e72f6533f65fe87bd2f7a258c30c80cd0a06041a67bc53725ae4c2a54ac5372f2d1736a8385cc930b1f7c3a5c97f1c822622364cde1286637ca2e6c0710e9602544ab80db0b7206e42e68985130e1b24a7d83fb1efa37e454a847921a214dc2bf4a95a78a52443f149858b9a255caee857e8b9b01c43a580db037217344c283fb193e02547be8467036e04cc0988a9508ea11e486790d10a6e111a54ad0d521a61e34bcb49858e9601c4364cba506ea0254098812b046259cc144828323f21b24b4a92528b9b01c404a80db08ce18143f788331e023e047ce85910f7617344c290d9009658a4a298808930b16e4239847508d65684a2589388e97541c3a5436daee60db23a5c9850e9606e464f83fb06fa42e2549c13d0e160644bc14985aa0e26124face2126361754b8049858e96255c88480db0e9601c454989852ee6239c2038beb23d20ec45ea87a92d2926166db898519ee356c5378a71152926160cb84070d7a26144fa89f72f7617e4961977b18a255cc25b96e295270eec1df83c72c1e04f41188a930a0614dc29595a11cb2398449a921b08a2489448687312972177a549c13d0b72119c085807506664a2449c86191812142c5494a95836606dc8a593a92ae6066c9524a93877e0f1c5498a951cc24a1c72c4cf7876236da510c30924ca089a4a2c8e511611d2e41990c30e8b500c1be457f8afe376a0c1c3bf2ba905ce2b693a724bd01c6a83894500e228844a2874b01b605cc3a284670dae060cad089351ebe33bc1df96871a0233f435796aa8e9705cc4a2807101b61d2c510ccfb2b52002467a4a1f9a8256823a5c1832b4233f43a583bf19dd1d2e2dc86af0e7f53646a041838a2e33f20b9d50700e225140c1874501b6119c0b9873e8e8b0d7c676473f92ae287c5108d131a0e00249f38d331a8a5114a1841738306036c4a281732b4224d47af873f258e340239fd2f32d0e340a0b9c183258e060c06d8071128a3c4c4ab81b907f61cfc3a290b908f205cc7be4183aa0e01c40a68957128a036c0c18d0119f61d2cad089351ebe5a1c677474b88ce142c288874b258612cc67b47458a06255c789873f0d4e16e4233850b0a221d143de874b0e421e44398881b1332250c3ef87a9101e17c4961474b9a1e566c46385f91a611d1669e87451a711cfe2dc874b1a8e1cfc68c95a1032e35023a5cd13278a351239fc5b91a8e142c39f8d3d0e8b12cc961473f8b72351c2888d38830701c40a68957128a036c30587ef10661f3499788290e621d2c39f90e703060d643ec96b921d61d14870853719ee33d467d921b88a2568449a890d28251d16419846708f211c47c090d9011a108434087450895060e0a690c3030643843bf880c9e07002469941839e0611e42388f8121b2060cb3f85a68e7f119c39f4f1387760efc1e39507257234626a0c935127248944a1932303792516a8380db08ce350436b894500e2036c35a85b921ce211430795a900120d9c78993c506063952789c3031d793506a83894501b601c42dc86b506ce0bf46a04d478f7a34543f185d328a935066a08d4b278a356a6a0c1b72d2a1c8c16e81312e7134563de933c979f0efc1e38db69797012410d4bc9836606dc39685f30262203cb1484e08e7f20cc3f7873e928b541c1b380db0d6a119c4a286d7217a0decb5e80db0d6a119c4a283031b6525961dd946a928b1fbc41990e70e7f22cc36a871b0cea2022038c0db00e25a4c4a2873f17a61ef42338957179e2f1c36b860f00122f2494c85350b1e541c86d8bc30a1a258c90d8bca8e7f036c233807112ae1b5c1b3873e928b251403889572d26036ca838369027a34043de96df26fa25fc95a8d14928b0da406d846700e2255c36b873f8d6a0e0c85e470b86d204f42dc86050f7a5b7c1e383a912fe220c9a785d90fc60cccba2889280e35a4c06d846700e2211436b90e70d5e1ad46a38d412ee62f3a038d5352a0e036cb498071070616e45df86b5128a430c3b285b908ce1ad417e90bd0f1a1e043c390bb218242fc28585110dba1c2c4ac892f0e821cfc9e2868717b23c4cb4a494598ae4f1460c4071ad26036c1c180711a025dcc67d4071a18604f43b285b90d6a) (q (ReplayFast.packedGroup 6 0x36ec6df8d950a2217ec2a69433028a1f04309811f126a24e448f894308a24cac6de809528420d6495a96bb1b85120e4c1860f0732092c03885b51b7636fc28885fb286610a4309811f12722e944a1890119e21ad423d8e8d0905260e0388dbb1306092c307839908ce16d403885110bf6184c49c8943131e5b34606498f8b6a17ec30783990a22184c1258071130624e423385b50c1e263c5cc81330b4a0d647ce977f1a4d30365cc92cf1259260e12585c30c1e0e64233979a873301c4683839900e2221c6dd85fb0496260c74c8f7d00e25b342da8d270a2a30346e34f7d812e14f4bcb85c906f64c540c685a32d6a012c24f4e9980e236ec4c1824b012e17240a6818702625d2c2fd85b500e2371c6de87bd0a0e3036a8397051b4d260e038824b149215aa443c0711b710e660388d0700e2092c1cc80971b710e660388dbb049601c44438983181a3df46dc824b0b9217ec2da87ef0c1601c43028d270a2a184c49a893712721b044a181b7023e36540a287c11b7e54bc7cb8a49149a1ea43539507026204ac3f1832306b23a640c6859902964ddc8ff83989f2f15342af9211123d3df6038824b110e260c6068db9049604cc12585c300e2508492f83590f52349ca7f87c114ea15aa606d4d71b71260e443824b00e2260c1bd8f7d1b724b940a58185181a43dc5bf4f7d8496260c1bd81330309260e443824b00e205347be8db925ca0d640388d270b6a17ec28a86131272250c49a890d0496172498a807119e21ac409887e32e96160c4c18dbc9efb092c2e181332629260e25589829ef71454b8b4887849601c4a0188871b713c4e3f68d149d331644a0b4e8d80ea160cbd081849cc31454b824e4b93be278425f8c212b3e1d143d48d410fbd287e50f937f06b25e2c6a04e3faa1e202a6b7c7ef10663b7a69cce8d26fa38fa54ac615126a243454a8c250eaa03a4ba74a95acfa5d44a1a47458a62026492b84350f6a128436393db0d951766289920b0e6e12ac228891127ee1764490424b849635ba155ce7926fa38ea125c24b0e8a34e454a807117da34e4bdf85bd00e21fbc69c82ab2a0e04f43f7860b1b8236e46d381970b9a24d4912960b281e06ec1dd8d95019a52a43ac915d1d5134e60388d390c1e392a69cc07117da01c468385b5027a398404c8d390a06186449a92252a0e369c0cb92e7037534e6a8380711b762a2c7cb8d389cc301c468387651d3215047304e998b6a01c467b8619126a48943f78e990b6a01c467b861912724a244a18935244a1fbc98d811f273a36e44b287bb256939862da80711cc13a66b9987cd2a0e25966d389652c15398667b8619126a4894a838d39827a369c0cb81bb019a041a67bc5170a2a39c23a2c24b1a721d14bdf80711cc2292472c8dc30fde20cc67b4e61a862370a72cd645154939162858e888e8b01c46938bed00e220cc3a290c328065cca721c67d2529349e5aa8e8092ab067cb0c424b92aa01c46a083830eca092c30796810012349c41a8dbb2532541c2d48cf10d623504b7d8da69a4f1b5ca7e8d2722d9092e0388d4107061d9498c80711a820e0c125807119e237043b286b1217a1b5c29890bb0a1e13fc6de424b80e2341c0388d4107062fb40388cf10b6a1d9403886b1217a092cace8d9c84971b5c3f794d1127a4a6c36890910f961a5434d8831213e0eec12589f51ef6047cacc83b89a3b3a147388d1d28fa308a720cc2d25e630026ced31b251224e454591d11cf934466888e451c2d25564aa8d6f80e22fb4a83813d00e255426a2cc291d3259247214d4197da0dac6784d0fad02343a4aac0711a8225541c090c31066370a4aac955178a0d8c6824d4180e23502683c0091cfd0aae683853105553506a018dc29a7301c43078957106a53f4bcc4d33a13a091c8514d3188522ae268cd4012185344e2949392979349dc1154987878e2ff2404c8b30e7f53848f088088aff0d7c1b48c0681b71f34a134071aa0e01c439f8d1306be2f240048d332b52036c2338359284204cc098942f1bca02542bf8245037234c43578d19108a37e44c390e721aa1cdcb0e90e90d2a484a699cddb1b32171cb534d19ac4e5d4a5e4c60f0e7e01c4689857f01b62f24422940097930d7c0ad824508ce1fbc68c8d331a722f2450183011a9134e6bac8d989a6716e42e689370d820d64a108133023e17eca828a031f7d34665018da09a27541c68c80091a2601c439f857f01b606e46988d332b5221144c390c321aa0dd41fd4d338d5e16e46d593c51bc134c60048df52b52377268ccd1300e21cfc2bf81b90c1e211486183752a0e3672689c73f0afe036c23387ef2c4e344c6fa80091bb62f249544d138e7e01c406d85b91a264e042e685870f8224d491288ff2a0e280c6c94d138e7e01c42bf8d192a0e37745348a651a265114694d1d11bdd346639f80710afe036c2dc85110bf6568449b86c11a324e74b59811f2a0a37ba68cc5112b42344e49a9225012a36cc0cb83bf2ebd343e29a81b30be650b2683c1b3036e1cb42f9880f1a07138467ec04b2c512a4e11b80728e7f541c39f4a8b9812002239fc73f0afe036c2dc8a8b06d22fac5fc97bd0b9a00248848bf1060214d41558bd495171cfc2bf80db0b722a4c5fc86af19fa00245459451183214d41558d0e99fb1abcb0785b91a8e173460fd7bd183d) (ReplayFast.packedGroup 6 0x183c46988451a36369c68fc19f0fea4a0c6bc96192e8e1ee268dd289128616d47258d1b023e4c6c6a08a49149a1d146dc4d1baafa522c71d48d3926e1b042da85370e424b0c27185f1084e234c40787a90aba36fa469c5370e42138c3b2843511a630165ff948a9807022490040578b6a17e402b85609517204c3de88451c7d29ee074851f124312cc27e446f832e24e49448935244a309c749813d03760334922810508de347a470c4b329465e3a469c939251224d49128e771c76308429b819727f604f40dd8e79019a49140828d1b08df01d41b5816688db29ec237831988da0c62345c72d101d11be53d83d3098e079434591d11b7e11bc2da83d314f6131c0f2868b0c32143c2e692f30aa2173c0d5888f09a236f2447ce791ce6182c3f792f68d1716d449a8939244a4a24a078da72916047cb838bec8b9f55f46dc44c787a62cea237ca8b07a6370a236c35f0b6a0f0c23787c106060c0423686150c3217543bb888f23a911b63e08145126a24e491288cf1286503c0e083390fc60edc02c868d2ba2238218cc5b52eba0d7c1e188d30f3a05143e08605063218548e886190baa173c8ea88931286234449087e3067211b4330868b04a6131a18cc35f07861f040a28935127248944678943281e47540e0941106721f8c0c9805905fa1a3418c4bd78d96128253dca8b07a62cdc0f28bd7023e36546d08a7b180a24e49448d5f17d12ffe27184df0ad24ffa53dcb3703ca2fa41e98a8b166e07945eb811f1b2a36845b085b52ee63e5c6af89f525120eec49c86190a06143c6cb84d12cce4d0c7148a7b243d2f5e1e98b3703ca2a2c2da8d9516c22f5c6d08bff180a24dc49c872d0d82250c0da8e8d1d0217cc3d4842709be4d542ae85311c312ffe5b085b52afa1cb40da85f309be140c30c89392efe365a5ebcd951b422ffc6028bd72916364a5ffc5b52afa2ffc2e6948b18052ffe2ac893917ae522c5ff4c058b6a474430c85cd180a140c2878e192ee6389427f8e2e9abf04f4b174c039c06300c6af90c186d25b9a5ebc935244a0efc180960b17ad2ffe2da8bff06d25e0285fc87f11ed15762fc855c9f7f08cca4f4a8b87a616d430781b90e422a2c7df92f32eba1ea46b7880f0be21fd496181f9125a37cca4b8db69f7f2a2c59b81e51f7e5dcc5f44fbf9ade3692545c3d315164bcc6b78dc695170f4c6ca43d98e4a4b021e9c60f03720ff40f383d30eca0f645458fbf03ce2fc276fc5c109392a2e0f583d30c1e079c1fe81b90eca0f6459f81eb15160f4c41f8edf0fea04f49be8b38a17b1b3424e50a3896652ca84fd25f0ae616442c9844106aa08f492150918c124bda7dfc3d3107e1c8476f8f7d9a0e20420e7c1cf1c9d2a2e0f5967b16950f4e1e996f68a3359ec6fe44d189661464bc443d387a6079c0f58ae087a707acb3d83d30811115e32781b488132d2c9798b3687a759ec20481eb1efa3efc3de83d3033e04f42da89af13661fd41d683ab063a0c6cb7082a50546134459f927d1516103c49c894304822cf435793530fb62c343d48456848324f4a68824089a30c6c18e89b3135e16d48488b3d0d5e173428b93531f2e24e4586835912862404b1587db26fe1ea409b91c9087e1342848c93d29a23e741ac82409f7f07ac5a54f9daafa495c08f95369f2f16d435785cd0a2e24e4bbe92bc9c1b047ca454457901e1fd41d695952e4a590a204cf9d07a6067cb3d81eb0fea10241d683ab063a0c6c22b8b430b6a47445a589b312721ef44a187db28da1abc5868e0d1679115e1e987f503ce1024b3d81eb0f52203c5a1819f0fea0eb41d5961923a22d2c49c87bd25125b845918f972b2a590c339845705fe2c327cbc9b3063a04f42da91df047e522c08f8f9704962c327ced67b03d63df27cbc11f26ca4b7c08c8161005601d402482829efb04f4aa44e999d0206d2746c72d2df13a062f984e08fab047ca2d93ac88d7168403940578f5a153409e85b50c0a4c6c0b093ad06d61f5401a891f08d6015cad7842e9cfb08fc17d4e458dfe1de2495d40f0a2a508a429c36b24d91efe06880cf0f561eb42a69289027a181427584af12421efc3ea892b2636048409188529a071cac16e868509c113be259872d101a204426f85191a050f5e44a9225122624d41eb84ee9a4352fc3c74d078be2137c2978d038bea17c468181b4981b2034405871b0f712e962ae8561084e047c322d1a909b90e6629e85c10d86116c24e810f2915092e2da836b2e4d0236125807107320234ad48dc0811b30341258ba501020234241839900e2341c32280951a42119c04680750b7250bc5cc8dbf1b7a5284907931c8c8b119c29b87212586531c27184b7089619144984d0784962e94040808d00e206bc5248a4d23fd2e960db824b00e204c40958a49174930361cc824b00e209542108a4928892e9652697929733145c72249838b723a3c74386af08a211ec21389950e621cdc74988878fde52a2241c399110e092c04b95648733092c03886050906260c1cc85b9173239fc73e85c72c4e255c311854d1d0a3a0428185290f7a39ec22887372dda4f621ccc48300e20e6490680091ce1260e241824b00e2260a5ccc4830011263e22f85a69307170c6e08dbb2c4e255c90686311b8e370c6dc85030a5251846de44838906260c307839908ce16d412580710c0a)))) (q (q (ReplayFast.packedGroup 6 0x73c0f2805708da2d2c49687b504aa109c21086810f525a4409985c3029a16d43de83c7087e185430c85d50ba6140c40b899d112e06fc06684530a162d044d784b30e3a1d1c8514453ad222cf221fc3c70f7a16d449a8939244a3d7cb6c894312024efc40d80cd0fbe17843988359037a428c0c5858500ea2cf423e850b1681073e02b83d30b6a183c0dc81f908a621140e7843f0aea31448e889370d821efc60f45758b6a15d43a291d10b9a31323a2c3c70f7a24d449b89391ebe1b044a193bf2d0e206c3f387310e8a306c39b8a7b18291d162da860f0f7e2a2c3578c4c8aeb0f1c3de85b50aea18548e886190baa174c6268c330a1e205c622899d09664ef444b97788aeb0f1c3de85b5126a24dc7af96d90d825a1c40d80cd0e8a1efc6088c1b23ee15d23dfd48b2506047c3d495228e8b3134619873723ee311221fc0570372183c1e981f908a6073c2da97730e8a10fc8e885cd1d9110fe1e980570c1e114c0e7843e8e8b5dcc2da874523a218647648ead0a1e4a8c76047458c1e10fe422843f2ee604f4609443faee60da4a459283023e1ea471a8df2839f0f4c3078453108a10fc0e78bfc89a314c42e084352afa495c3a293bb26ae0214b7141cf88a60f4c3078845087e015c1b481cf1f2e37f20e7c46d00ae06e430783d303f2114c42287bf06d204f421f85b5039e18642818dd509a25e24b338f9d1bfa17943dd850f15863a820e7c13d126a24e4912928911fe073c6af47bf8b6a522c08f87bf1abe140c996443f8aa206e430783d303f2015c23685b52ee61ef41e3888f0c2a18642ea85d30a06205c4ce8897037e03344c585cd0a1627bc4f68c470c12495425994a3087e110427d91ff08be4f8a4c5c0570b6a0f4c23681b90c1e07e444786192ee6262c2688bf90a1e2fca4c5cc370a1e0c0461884ef17b5223e1e397730b6a183c49a8939244a3d7c4a193bf2d0e17843f381bd111e260e54586af17f1223e5f592830f7e1ea429896f127bd173e7cb8e4e88a706e430783d303f2015c23685b50a6e114c8e885cf25861c842f585e50be217cc25984e3111e314476083692c123ab421b89831cce0efca4192789307522c08f880f13ea0eecb9583aa911f14dc27185b50c2a174c2ea91d12c8a5dcc3de83c713d231141d493bf2c1204ec4ce8c33112e10dc0df80cd29aa1254ad284890f2250642d344538372183c1e981f90a6e015c49a8937127248947af86c112864a242e792c30e4217c44478453183e238609e8a8c911f3d7c2da948b023e203c6af87a92a4631443de83c710361f6c39886a70f21173e0dc860f07a607e429b84c7a5861c842f982aa88a75dccb438bea85572ffc0da405787a616d402b91d10c32114c155860b0b6a015c30c850323a211b41e9860f037207e42e784c7153a2a7c74787ef0b9a143c73a8e8724aa12cca519447087210dc8ff92b10ead131e30588130c32140c2a887ef111e131c2e68b991cb22a8c92a84b329461104469d1ff0bed223e3f787cd26864f2a263c5510a062a6454b8e770a1e39cc470888e855716d402b861923a20f4c155845383ca131c39084532d222dc2263c50309c6137c25984c716e210d45b542ab80ae0f4c30781b903f2173c15585b50c32474474785cd0a1e39d49518e8685570f4c02b85cf0c1e21142da86190a0611b43df82ab0b9a35123dfc19f11a50aae2e785b500ae18641e982ab09a21efc2878d4491a706d409b812f17fe15443fa92832c321ed42b4856709ba4eec2f28425005605448ef87cf08c6169a2e7c1b90c1e0f4c0fc85b500ae18648e885ce8f7f309409e8d388557308409e82aa8b9f140c39092c30be606d45ff8dbe88a7114c5b544eb8d5e1de2263c50b16dd11be32186550f71114e28b8b7480af015c0f284c6824724d47af8122872f1c8429784da845f15543dc41239b8e5c8c6d3405788da0f4c30781b903f2234c091822f08de015c6d38bed0fde0e5a02bc46f0fde182c49d896f12724a2448089370d8224d448684bf033e522c1f5963f2c32534c08f92df26ca0c6c015804b24aa2e644c1805717d908be46983d308da06e430781f902461fbc3058935121a1544aee822f1b4e0e5c6148453035617dc25484b3184a4cc4b4144538a2e1abc49c8901128616d450f43978f9a24d4912960b077620c4398893b12de24e44808935121a48942da8dc312ca36f4357851708a2262c4ca422f8aa2182c0cf80db0bee1cc425484b32d0636f2091c8d30c1606e430783d303f224e4944846d0b6a1fbc2e78bed027a048c0cf948b07d6036cb1f9619075a534c08f86fb063a0c6c6dc931b02c204e42988d4100ea012c5eb412391a60f4c49c92890fde11b43e685cf1b4e24d4912960b077620c43988197027a06ec0dc860f03f211bc49b86c1121a0cac25f85b50c0a292c5238db91b7e370c4b285310a9a17e46de850f019e034402b812302420ed40d6886b1152030c11784ed0f7e2e92117c45309d608bc4939013072e0b8c80d446f902624dc36085b50a6e1c84bd28fd509c61ea46d384270aba11ba2e7c8d307a61fbc23687cd0c1615442e781ab0bee109425b8db91492016a469c3d31b8e06e430783d303f224e44a189351ebe11b42da972311a6119c6d3948b0fea346c29b872109c633f44074d1b95161abc6e148d3926a3d7cb9187bd1272) (q (ReplayFast.packedGroup 6 0x16d42fd86151272250c49a819f0fea5864bb987bd078e4674b6c87df019a1ea44eb880f130f1c6c4c1c3e71cfa25d24b3c5b506d25bc44f48bf5130e2fc428887bd0bf2474421491fb132624e43ec85e112025c52273c60f07a61fd408885b512ce17ec30a893912864a24273884525061ea44c187dd0fbe1ef4a45811f1abe30ec3578c5a93070da4b78898313d1139e088896713a6139c2da8a8d8bf6185449c928917fa287e7068d5e93d30da45fe44e78fea34fc2da85fb0c2a24e44a189351ebe06e430783d303f2067cb0c80570f7a0f1cb6c881b019a1cc44ed87df0f524a0c4079175036a1c443c58137020a11248e4858f0b2230d4273865b00ca08e487c49dbae9e54d24e9c11106320db46d2496780ae0444428cde108db5dcc5f84453908a4a0c406867b2d660c6e3dc87a129d228ca120c5c9033e1fd4b0c83e707560eb418d831d05463034a45817502620434b5a878d0f163ac4251411187a60444091c1e51675044602b83d30b6a044422985fb02461852088c60f07a6015c088884504820eec23683e71c8111b61e989d284834a0c3fa880d0cf6067cb21411187a62fb41e989d308da06e430783d303f214f402b85b510a235041c189ed0fea067c1dd83ab02220c6c1d6813d2c3216d41208c091272250c9448167263601d408f89e9247e1a9c3d4979e84831fd40cf83bb07560c7418d83ad2c322a6c15182a5048104462da8111181224e4944896690a3067c3fa83bb075a0eac23681b90c1e0f4c0fc853d2c32015c2da8c9d01321b34428831b063a27a44ed89ed9c1a36724edc35913b61a1414549e98aa253442e084a50b363194086446d87a6015c23684530bf6369c4638dc688db0f4c02b87f508da16d43078d2719ee186449c89431b721abc5458dc688db0f4c2368bed13a7371c46fd2a1027a16d43de87032e5121462da8111181224e494489d288db0f4c02b85b508da350468e85fb0c2a24e4944896717d911b60dc860f07a607e402b85b508da308c7208c210bf62a52236c3d30fea015c2da88df181224dc49c89092512274c4f489670b6a0d644288db908da36fa4f4c7f5033e0eec1d5831d2c3234fc4b389db87760d64526897504621d243e786c527d6168c1aa49d3ae66259e706931a91bf015c1e98dba8fab0c0c09e836926360ccc0e084070062014c180807b076e237c43147478a4a13fa39dcb930e3b2e2c2fc88c716bd033e067873b27291a76baa96ff0995139e4078d3f0e221df43c3961a899b1a743e844a98776590a06ec52501b911b62fd860f0a2247ec21487a91016203c42286ff0e461e2c2668d4d058a45e2229d78718451106214938a87c724b49679574839f15dc48a41119d0a4bcc70940578e8e079423681cf0f9a182c02b83d30b6a0fd4220811f03561fbcaee94a910561cc43b08453032e0efcbb5811107c6474438e43e387a611b402b81cf0c161f343a381e507ea11040d5811f0fde577441594a90e621d8422981110b6a065c1df976b0eba24d42689225095206fc2fb8bf313ae2fd44e9855509ce477c3ea41118b6a065c08f83bf2ed60e142a8812f026e17dc2548425096e134430c850305561cb40888807246247242c98ded07c65b8a268c935244a243447f858517e62fe428784ec88a71fbca5487610eba0fd43e6882b2bba182c19585b509a2474430c850313b64b7c9b284530fde0fd4305963f0756259cb0c831b0056010c08249db8a06154415593430bee1c9c72384252c3225d2268c731023e16d449a89371272243436092891abe134496f936517d6047cb1f83ab075a0c74b0c897506360b8c8ef802b101e010c02487a90cea254ca918287179913462a885f7095210943a289db182a1344b418c108e8b0eac18e961912ea477c4f4471d8e8a18621f1d56b047a3aa41c183e2888327b40e7846d07a6015c3a381e50fde52a43b087590eba0fd43e6882b2bba16d4220871d23a2262c30c471d8e8e06d402b83bf03ca16d449a8937244a1b04b058bf917ea0c042fc871d17a911060da85f30b6a287c30c850309be137439688070842497c22085931bd9287eabe83bf126a24e491289432c1623fc5fc8bef13a6161c4eb86af08821f6c3d48e8c93db073c23687470fde52a43b08759291657742da81b50be606744f691d10c32140c72384df09ba10d421c872d12ee0a9c9d18d6c93db1d1c0da819d0be606440e7846d00ae07943f794a90eb2522caee83f513da287c3968e8d1d02137c34082dd0a6201342254a1f854e24d49128db317d60c0c09e97a719dd27b6a45957d1329110622091df0cb627a63db880e888355f40da86410f6a1e9c367909f0ae6203c1c1833d088225dcab48286932b36cc5f58da906d23e5a4c5cde30a1e37ba3a3c0570e8e11b40dc860f07a607e40e7888f94062c341818b468e8f073ca01846c8e8b31142878c4c8e3b1cb474693b51d01114e731850f1c0910fe2a994ac839f10fc0e781e5169510fe21f81cf03ca11b41e9860f08a6211468f8b430bf211f64638b3888a7015c21f81cf03ca114c23e457582ea0a2223ec575126a11f22bacf5f2d0e2ce2229c1cf03ca10fc229847da3a22d0a229c7210fea203c3d485b5126e1b04a45811f2a462d0a21fc1cf03ca10fc12a8427125a1ea42da845308fa17345a3447d92722d1c28b9440887f) (ReplayFast.packedGroup 6 0x4241e38dfe88db520c236447d8cf209cc957446d8b6e0d741e189f488af06e4307811107fa07e429b81090fea1c84a458c05101e047c6f884538f522332204c5b706ba263218dc8832512489449c831a87d7471444b831ba8fe17549a7411182220c6a1d4c5b7027a0f3c3e292d1254217541d4431b82122d220e7c7c50751044608481eb1b89042602b81e5039e044406d9403111d036e18c8b3680af036c08481cf02221fbc02b94a928061cc43b085b5063617ec30a8935127248949448409027a0da41f588ff1b6636bc5218a3f1b5a145490d97ac881316d42fd861517d62fcc25584d087d704f46af88ff023e29045228ae913290c6e6d58ddd17e2375c1df97c32c15036e084819f02221fbc1f583ad01b60b8c3e6860b00ae1d8437d82a3097a17dc2cc835506b25b3c39884091faa073c2da831b0bf6185449c928908a6287c1808bd488a716d42fd861512724a2449b86c1121224d44868bf91bde379c6af85070956497434e85830ab6540218dcddd06023542084c1cf0632015c18d8d931b322fa45cd810918110c6e088805706350f8e3e683f51bda5dda0e7c3d30246073a18dc19f0fde5b3c1f7931708ae534a0e7c11100ae0f4c30781b903f2073c18d83e308ce369c0cb87ef0c16183c6dd8a4b148e2fb46df813d181224d4912960b281e06ec1dd8d95019a1d1ca5492b91b7a1cc43ac8d272f5a53141ac8d41013208c47548283069a56548fc880e87c7369c0cb87ef0b6a183c3028dbb149229345f68dbf1b7217ec604813d23f6144449a87a9299248941dd83c911aa365469387cd0d5e259447e8dbc8637073c1e981110fde182c02b8da71b7629245268bed032e04f46048935244a2434a07960b037636541dd80cd29521d843e694030e621d647bd8dbd243649746dc844f127a53441118fa102a21ed43d3899106925b220e7c31b07a6015c08881cf0b6a27b45f6431b87a6015c08881b90c1e07e40e7819f0fde5864305963f0b6a1594693831b0bf6185449c840907c617045f68d95027a4d32204c60b033e1fbc2a885f707d6036c3b08f3887c70f4c02b81110c1e073c305963f033e1fbcb0c85651a4e2fb47cb8db88637182c3f785510bee58646118f971ce224f418d8e1307d61f3406d8f39186a1d5a18dcf971ce2170409e85b5269a24e430c85030a1e13fc73d41cf8fde16d430783591a8236ec2fd8615127625bc1208fd501b6073c69387312916047c6df851527361ea43ec8e45101d0906b998bec839f15440cf87ef2c32182cb1f83eb0f9a498cb868143adc6522a088c11103ca073c5a54111839e050c08880570b6a37842fd8615126a307c91288e0839f050c0888057048207941f180570222050c12087bd0b6a0f1c1b681cf03ca0c6c3ef87a9125a1cea18dc31b07c717ec23e431ba5e60c6c6d58133118e0e662fc8dd8839f04441e3836d0f7a050c02b83d30b6a183c0e787df0f5209040f2892d0e3a17ec30a89351ebe4efc3f389d32c3d0906bb9824117e1073e08883c706da1ef40a180570b6a0e640f2840907c61c742fd935d0c2a231c4c98937127236a46d785e10d8224040e743e382660f8a204d2f302760534b8e4399aee61b24120d61117d5050e02b83d30c1e1fd40a1845302220c6402b81430732139cb5982411b490e660a181e509ce1fd408885b50f7a0f1c1b683991a8e1f7c35387a9101e1c8c204846d06ea026c145829d27dd11b658682fd16450e662da80570222050c0f284e72d662cfc2fd8615126a48941e38f5f277e17840de813b126e1b043fa835906ce2c3404d86cd2402047c20489670f7e548c2af87a9084e203c3c584a086db16d43a5431b86ce36649f78cf482871fd402b83d30c1e050c18d81110372183c1e981f90632139c02b85b50a7a0db45468de086db067c3fa96190b6a5dcc3de83c708da17ec30a89351ebe5b6440d80cd0e6224546a3836d0d4e275c4c387908287044430783d309ce119c3fa819f00ae16d449e8399108a4a0c40687a90dfe050c6f085fb0c2a24d449c8941244a4a24476838517fa37f425487d4828716d43de83c7130a0f1c3de97730b6a183c36489d113aa2fe42fd85150c2a264c49a8937127217842ee87e90fd648947af96d91212250c0de84cb099e206c54581430282198c01d80ab0e6a4e521ccc4e7127a04440dc860f07a607e418c80570b6a21442fd861512724a244c18da5127a067c3fa961917fa29c46af811f247e0e644ba49838b6a17ec30a8939128624d47af8319033e1fd4b0c87bd078e5b6440d80cd0e6224541b687df0f5245d44c1491593b62d82364c36917e1139e0cf87f50222015c1e9860f09ce0794ba686c906372114941880d0cf60c6a364c19f2e9a1fd459f89150d92274e2da85fb0c2a25044768939128624dc48489351ebe1ef41e393bf0fbe101c3d4880f0dfe1c8c9ae9443058a2c8a48ac5b50bf6185449c8901126e1b0449a8f5f06ce4d7436487bd078e5b649df881b019a178439885770812259c48a974f19e5259e1e38f5f0f7a206c39896d9019a5d3c6f544e78fea067c088805707a616d430784e712ce274c4229283101a1ea433d87b90f420eaca4583bb023e27d44f485fb0c2a24dc49c86c112861efc3ef87bd18a127a62368c4293a7015c08884e712ce21444e989e90d93375470686c893d3))) (q (ReplayFast.packedGroup 6 0x372c6f38dbd0d5e4fc41f68d9b1b5a0d7c78940f18b8e074c31280ed2ece140c0a49209019a4c341dd80f11336244c5358c1f0e6e13cc2288dc92b522cf2535c5c703a618940a492090332299453484f181d603bc4988f7e81e31ef41dd93bf10361fb439b83ed1b6503b60e997670a06171c0a49209019a4c341dd86251bf603b445a940b1bbe37a42558737186213c43e289131b46266c4b588190fda36d2076c5c703a618946fd8a6b14da5d9c28181492412033498683bb1ba6036428d8de90e6e114427989131336206440d87ed0f8a36d44b58da281b3074cbb385c701b218940a492090a8a03c40768931203541f60e9814901ea482280dc1d32a9d276e39689daa027245c4869434a00b0da49ef962e8f7f54943df4ffd9082189a0f1c1e304393fe63db925e9fab04240464f9d82923b6c098812b28553dee084939c9ebb03943994f39a6ee06320d7c199034606ba2b5cb610ad65b02784c72d28513bfebca84e0869b0824102834c92eb198c4ba4efd834a1fec1f883ac993f1a3c3738c9e9db7074c9044ec9a0fa41cc23a8f709d831ef440d4eb18f7a3012756c0351eb93a8608480089d270fe407a88310be217d428085a303a13a3e04d91fc81e3052c0784e87a68e1852464d2310dea23241534e7d8a8e495c2a44e7b991210a464741cb8332072a73cc149188d39de03295f49ceb37146dd8009190d39ce41382f69ce304c40db4e67a5ba5e4a5bac1691a9a2c4417f8b749cc72bf40048b6c9cb348f40644e4b8c1658ca723c6b3170939163598dd29c83081410382f68def182c41086f69c7f171c0f996a69c7746643ec918e830306040b885a69c6b160c40a4e2f8a2a185a714c3e1082d389642194e29c330f840eb84109c0b06941f691f4929f1fb44a74e0387f24c326f9c987126937b62da93b12d0d37ae1f4930c988b0fcc6224dd1829602248fe494f86ba253a4aec7bd06d225724b2c9650eae24d26cec16b022a04e26cbc1d9083d35e6a4d88309adb0da49744d45a38605ca4e8c5070b12274449a4d39af6648ac20190b687ab0f5415340b18dc602c2693c2a90e5d21563ce811310a9347e68e90c5070e0e4c8534d1d870e0e348544d1b8e4a138a687c68f048e56ca67bc2d32c0d0aee00c801101390ade15b90fb05a20aec7fc47698ed657da219c7692bed02fe0bc817f036100362ad81fb0cda107467b870d001a02fc219812699ef156cacb88a08933126436b4c0d806a303403d4cef916222ec64fc22b000e0a5264cc5f503a131961ae950898b719dc36a4c518a625344abe8435277604bcbb896e2989b14d462681b3036e17cc02584dc989b5b446874b718d822dc2623c1d5241131160aa80f5186f06640e841f583ea570a619c7c5290130c628492c4886742fc21948d383ce234a614cfbd08ea4602612c45b094530863b687732379307e28496a898371cdc4c34c158bf63012609d5c900f93036add8210980b16d493d4bf5a4ea4a6c33c84a297e70a4492d888097b70094011801903d61f52453d29d05b2086a3edc7bd29c918462da86af0c22229c3ed4bd7947a28eca154bcda57e54c435a8dd0974b1dbc3b691ae97374d7459f4b9989b20b625c5c5c3026a5bca5b8cedb0b592dbe0f6869696c30794a224ae98fde20cc1074ac380a62a8e017807a91e7198c4a4842f11e622a251fc17f013915ee2bd82e505a915ee024929d05ca0b622b2ca3f0ac912062bd8585090110f62e0843c953b093caf148d3830a063409885990b3e052c4694a999dfa3bfc2fb4a978c1a58e254ac1312b552a365458f6f2d0d2a2e2da8618930f24347af898694f716f41b487de9497079c1b992ea9493011494f4a4784be56e2051c06504e2028a521d10304a643b20e6c199039928fe16182bf058240ca2b2ca3f058e159251fd005058a444250fc28f28bd27b63f78835101527a61fe8f092399276e3fa880c93ab06640ea81b293a7522440649d18c0217eca1e499587fa02324c8d33906f926363e68830930f13cc278858327ad238607388e08393168c0e44985926a3d7cb4389390f7a04fc1e2931e930707bc99d497d83b2473a4bac475085d259e1698976837f065c1df81be83830f1c0e04965832e1fb499a861883833d7c91281c0927b4c94b054915a6f20df220fc835083d23f664f8c9891c30784b4d455d8b56157246ac7c92839223e2da897c8b5b16b4b4c48518b925a9240ec7812d191fae1b1934c8fab55dc95647bfa80a20ba0b0c43529a255f42e093bb023e04bc08694f702c11d7e2c1881c8eaf065c7af92250fda5932088c109022207945a4474b878e1cdc38e41cf828a073a27fd3d309fd1d1e39284e0838306fc0e085e10b011d163c6878709c5177e3af850087af24d41eb890d0bbd1cee94886188e6b0fbca27471da44a3d7c40c881b0bc2592a34ec2d9253a0b522b2c2c91ff913fe49a861689cf00a400b813889a30464a5344a98cf204a211ac235051111b6945816088af4bbc14e880e822312a422b81b90c1e04441fe81f902122fec268819f021211b46fd8da309ce143c6f444e78ff652a43ae83ef033e182c21f8a6b29161d144ba811f1be21c9cb7e939a89a31d8453d44a982122fec0848dff0952115c307811107fa04241d488451b464a0ca4583e72dc24bbc81d91771ab20b2c88e44a98222) (q (ReplayFast.packedGroup 6 0xf7c63f8c7518fa03dc2dc87c10e7e31e44048c810bb221046a6835f12524ad45d588f512fd176630180d92b86189c5d58529027e176463d4809906a2024873473f92ae31f463f80d929fa56a44208835175635344948c8087bf036439f8d65028a26a45f285bb07be53f442088351a9a36441ae93e727a64b240cf8d7087bf03642338d8307be353442086971b1210a457290d887bf360c06c89a917ca16ec6b2814512ae363c1e1835d14ce36449e993fd1106361c0b3852901d20f7a533c8350d2e28aa4d4c9571b1e35944d480d88e7f18144ab80d90c1e16e4046884128e23dfc34b862729fa299c0a287c115ea2f8c5ef8bdd0d5e1764873873f17cd2bd63e0836326a6430c2348ce894cf00246b049a9a8e2589c2e395a91a9a36443118d83135214a49fe8d86925304fc3e0835f256a25fc7af890d0b720f144d281892d3a1cc463d844f1a2523d67af890d12ae31f463f80d92c4e171c6408623031214a463d453382d214cc2e3862528e23534b1380d916662bd45928b352a1a2cc41af89288a6705a406c860f16662bd456f88f5164a16e41b185330c4e210441e88351a9a2cc459a870b13521abc5334533827a181459983630f820364299851b16622cb435792b508a225fca2e93d31e0220d459a4a2b922a27a486149a987860f1c6b3416982d226a2404c7ef101126a69e78d5a8313114428687372b164f1a0b4c16917aa06244d38a2b1a9a26a44ca8d58935306245158d4d078e269c4d480d90b762ccc59886af0e160da4533c5e11a2928ae51589a7031221041ed94fd2a0e5c6486a4a2b8c1e28ac0c449a983721d9441e96c5135128ae6ac80091aa1269e0f68b22831306240ec8c7283134fc4639416983d24fc4639818903d2171c31294711a9a269c52f8168934f3534b748d8e86870d0c2d341898b8e07a40a68375031a021c0c481311c7e299c51589a723fd299e0f481b29353183c57a88f529c62cc24d2c7bd06d24b54760498783da0232494d3d32e85206e1fc95188ddb1c7453346a98b8e210c4c140d98d521bb44948d4d2a0e502cb4095a3116a0364595975b0c1e00246c7860f103524a6b4088b50c1e23d44b48af491eb2cac0048b3281b30364639481b96562c9c59a8b33165a00241e08c1f15ea0334380c1491db515f6b50857d132d1bb635486ed28e23532376c6a90dda036463b46ed87fa35ec0388b288d5b03d439946a99a9e2f5485b88b50b8a42b430796812816188c2819239039b2cac5968b33166a00243de873715ea1aa47af8987103603341dd81cc8d532cd43de8d4d06d225fcb6b8a7b0d521fb4a838b268d531ab43548d4d166a1cdc1818af50f7a12ac4d489a5278e4fdc4cc899b0b0a115446889132a72033490481cd02aa0eec5928339066a1e743768701115208aa376c7370956574c45488af125221e447a86eca17f0da46ac50b7a7e6355a4a6c7ad0f562532856cd4f0b8a0872854c5db1c1d1cfe3f788b32676537c2c892a70f061cfa07bcc7d18fe1abc63b401d803a008c07b8e40943f4a3450f50a79656144459447c783e24b6a192c7c7064925d601a8974a14707c4a0f509f84be44a2847c077268941f60cb8e20a027010c09c4fc788523f1a7f5d26b250220427cec0752db53dfe0fb95169aef11a40f786969ae735cc285933e9ae735dc2838d729e27034c43c88ae9be717dc3f792049bcf170c8e44a6f8dfe29ba6f1c2a90df108b602a868d04b208b26e4c2a91b5b011410d4d9b80a208aa0c1c18318bd0ae60239462856b0ad484782cb214d0ad615c82b5212530c62618b7a97af19fc0948c52956f2adc16282af214d2ade7f682ad1fd529be53782c9055e42b2537cff105623faa535c7c1263d297e0f9808c94bb04fc3f540f18b2603c238ec3c70e39296e7e784752349111eb60844694af07a4bb34581932e22443f6858111fd294e2e080a4949f404c2d64a41809a472a4d7c83f2a6517760f28070835f074c0a4920901b2406c098812b035e298c52f942a835f380c0d7901b025604c40e98149241229c4537942a8ba337cca5041af8ba2177428181af135e2904b1b89b2935f074c0a4920901ca26ba520cf9d2035177680d8133025604c40e981492412177480d812b0262074c0a49209261a528449a8f5f07764fc41f68bd714824cdc5224a418bf216ac4098a4f28561fb452045d1a03604ac098907d03a6052490485d114b2295ca1545d18a16406c099812b0262074c0a492090ba252842eeca5d14b650aa2e8d30d03a60524904901b026204ac70180cd126a243455b85d10bba142c2d983bb27e2293c5eb951314e1293e9f8942b17ae544c53741af94a2293c0e981af1679264e2da87bd0bba17444c944f18292074c078c0e5241103b62fc8dec81b30364bad81d314e229bc0a49209033213c206cc1d32ece294c07680d914d6146c0788de294d7074c0cc897881b303b452985c70292074cb7a8a5d14b60362076ca5301da074cbb381492412033498683bb27e622d4a0596af1bde376460f8de294a7074c53588b51862294c6d64c3183a605242e3975b14d6502c61893f328e203b490480cd261a0eec6cd8a65183e295a6d6c1d3029251c42e3975b1862366e0e9814924124fc407580ef12625ac2618c60d27e22122535d07d01da16bc0e985c7261a0eeca38862501e2) (ReplayFast.packedGroup 6 0x1c4072836715a22ac42d9873f13e6173449a92251ebe3f344d38a152c762b621b3c0710e7e293426787dd00e20d9c26786ab0fba4464592963b164e136e508800915710d9e52c80e50b6a143c30c8a5901ca24d449c92251ebe250cb4384db13c627dc399813b0b0e4acc1ac835f06ce2764bba89ca8e6723fcb1d89c889b70da47e68f970667136c50540e5955e2b5456785b90a161cfc4f78a8d0c322b5c49a92251f9a58ec5094071899e29a43ee84cf00e22b042a08a4d14a2223c35580e50fde0ccc3988733155a1facb1d8a0a8e67108435791a3143626ec7a684291272250ca54873314f926ee00b8029004a007c55a94a1295224e453c89430e671f041af92b2866726ec5608541111e1aac52c842106661abc8d191ad104e208c8cd83bf077a286c5548a0d14f21ccc2e58a0306062872554cf4d282a50d250dcd3115890cce4dd8ac10a821aac52c8aad15562aa4a5085f9126a2434a0995390b0a160c0668333235a3014413840323350cce5568aab294224e494483030666286a4ddcac10a821aac52c91af22321abc3588aab1552286ca508935127224349448ba5282654e42c280cd066726ec0828075012a0cccb2940e59582150452c84210ca2192c3b18845236a469c39b963080e3293426787dd14a21aac52c86510c9603945558ac70d5e01c43b18845157a2b2a038ca4d0fba133c52880e52c762b1450780711685039652684cf0fba294452c80e5155a2abc2878ab30fd6282a559d4a1126a3d7cb4384dbac762aca072c7dd149a133c528888f14b22c9c2fc850b0c2624d449d8f5f12de5a1c26d8b3301ca2cd6b1d8ad681cb3d7cb438a590a160e1435796650ca2009437f872d0ef20a9c180873101ca28e2599c6ab0a9258ec422972d15ad136e52684cf0fba29445938421084a2ccc2a484db0e5a270418089aa966701c450996650e5a0c044fd4071821201c2593c7dd099e1aac5269119164a58ec50889bf2cca177439689eb218228d2592c6510c962b3c52c8ad30ec6211455ec7372375294652c8ad115aa2b2428794a1126a48947af89a715b258ec50a89c51f9a503c0df89f3150203340f29641020205ec0db499b827e51723eec7dd12272a5c0ec95288fbb1f7430784cf149a244c5098ad515ae5a1c004899d1576225c9fd89ef2b522702489c7dd149a29645288ab115b228544d3899b133a244c44b920b27f62af44f995a91389294632884cf0c961f743b186ab14b229445058a190a1a1abc39b96d5235a283429a89a294a3293432884cf0c961f743b186ab14a216e43578987164a0da49e289c6964b29644d086af03d2438c39b89c694a3183c0048ab315525a1c4ce889727f6278cad489ba8fbb294452684cf0fba07b441a8b6f08de54aa3eed63b2eb6296430384250aa61fbc2fb81911342114421085bb13460efc7e68893128624044e289c106d25dac357850d023e11ec3ee968b0ab62d0a267c4cf2d8a26ca537d64513cd133e2678a508fd7042403889ba899f298c5928a590b6622ac49a890d2cfa03347af92250bf6293459384cf0fd62a041de933715b258eca068a148fd71fac50a8155188d1fae463940315b1133e2d988ab126a3d7cb43890d2cfa033449c8937099e07546238e790b2604ec0aa81992c762dc45658a830fd627da267c5b3115624d47af9687121a50d4398894111da24dc48484ab0a1617ec1c28651004a2ccc0388a1910663d4415389fb14de42bc15784ce966707947508a1913920da43f788331ea220b44fd83bb0762101a598c7ef10662032593ca63164a296425f8a4d0a862c9c4e24b2982aa30da593c5b3115624d47af850b2d0e271cb1d8833134604248704b25ac6a295257ad14905624652072c3f901ca0be2535c5371a35299e04e849e94935a2c977966e890704242414747884210943a34a2b8842108c2e28539217926a68628d1d2165225621084252cb11d7e49a88aa871b4334857838d21690adeb2382b689e722644cf889512261cdc1e6875f09e5269e1e0897c934b536c873497d8fda1cdc40c492986ca5b9a47ac1971c7110fe303819f087d1d0e3fa874291c307540d847c5833e0fea3a1c60d034a10fa3a0c27f14911cfe21082548e6718340aa96c68e271d0431787428d5b1c7c38945d18f9a211220fc6e32d1d0f8609f83632b224a2c0a941e38fda4efc7b7815283c31cdc8744169a8ea4a6a07bc0d91aa903c628787370ba1036607b873f02d24b8c6ab80d903c203c494c40d983c2107c3e280d911c24b8c35688411a9a0f840f183c51b210f861af8f5d2a320eec1f08d5a8d5b0784078933a883f078420f43e18b724ad4357897f1a2a24347af87ed031235aa0f1cd911b1e361c9fe8d82839b1abc68a416981ee1cfc0b481d9035e03644208d4d106a20f40e68adf16662cd459883c5134a1cc439b93a5165907364208d4d1252036441a883d0c1e07345f28be717c62f742dc83c50d5e4ff468a8bdf0fda03d43998bd8839b353449485bb16662cd45988b2b078a1abc2898d15039a1fb43568b2682d305a407b88f51a9a078c2c983e112f923d60ec88f492530d741af8be491eb1a5c0ee8a2a8f8b1f143e08d9090131a345f9473f82d2352207bc9a701ed0f7e3e083c3028a0f7a2ecc83523d914ce53588e887bf4f9ca4740f782d20364233853312ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c6a3eec7c918691efea9a8d408ebf022cbdb47478ffa2352106c665007a25c4106474384fa5ce239fc66b237d1cce881825921d917662ec873304d2099c7cc47338bb23e5413591288bb3093c12882531f4d15e62bc8247049e290a2bcc57904b6427a2bcd0ed04d243ca29cc507172d14b693f821b0c7e004415344cfa1ba132486b44b18cd656fa257c5990bed10e626f854908721382232d1bf0c52574a22ac46708c910fe3209308882b476c2d29268871f0fe43b080f50f7e3a4c40f8d7880e301c43fa843f071e01c422a91d9082a01c422a91d908370424a834415802e190cb1f800915721d1c3908a3524a63c321c7c38f2a0e01c21e9c591254d0e3e0388415083601c43fa838f087e2b3a1c7c6510c961d8c20d83d300e229641c7873715a6181cb1f438f871e585cb1f441b88aa04248ec43d388aa47641e984af0ca2192c03894af0ec612c420d81ef15a512c60f78ace883701c420d8a58895f11548ec884107a607ac4df44838b8a260a0c4c9111332062222ac9ff0e8601c220dc737071d1056305963e87730ddc85143978a0e17ec2bc85830c26505492e438f9ea658fa1c6c5b3286a24343af407180e229121b8c53f14ad01c603891d8867317242108423093a127c04d88fa813b1fb49ee407186720dc404e8071107e00241c681ef1c4a4aec4de438d94c60ce61b88339013a01c452c883f021216d40cb8f01071e04f49be838d135e1d1c7a887e713a22afa1c6c3850ca219540148025054e0ca41c6438f907e3c0486683850ca200941c782a7139e0ab4857438f935e1d1c3f389d113cd0dc65348a59071e143c04e8371151624d43ab8071106e29c21c7c38f14c50dc61c78339013a01c452c839707720dc44f5813d26fa2b4ca3d92ed0f525cf453f437182120dc4873824511f50ee64f7813d26fa2b5ca3d92ed0f523684a0794570fc10e5e20d838f067202740388a5907721ac41b88009072d0dc60cb81090a1e2a2c49a92250eae503c1b883bb269e276497689f686e352d420a8a2306e22a0a20dc38f067202740388a59223204241dc850f2ca643845458549126a4db4aa643b993de04f49be967b15ad0e3e038911b08de07bc420952a867301c4b06842104aa0274038838f28e20ce44e3438f88420954237947a867326fcafc8b42866f09f4a4241e1907e072e0eb8e28813b27fc2eb8071866e072c04e91d900e2293452c86510c960ce41c783b9142226fc90181d50ec62b4c42281e0877359a495589a2871f10842118009072e1714b3489bd116a14b40f4849f1f3a268219bc1cb013a4764038833700120e5cb3489b527ce0e3a1cbc9bf112a2ae21c7d669137a17644e3433780e202740e58337142259a44d14339938259a4567433793aa26ca0e5c09d23b201c45268a590b6a072c19c8397066e17241c78619126a268c912940f13690cde1cb85b50c3224d491283371f9a503c4ec43378b6a0cdc30c4339839647642da8a4d013a01c42338a590906225419c8337151622ac2878aba866f119c210893512723d7c4a192892d0e0cdc25785c10772472408f87a913d24f7cb1787dc866f24d47af96870836005c0148025003e1f7419b8a012c762a0a19bc3690bf2153449c9289128624d446785b50c021f041de9329027e4ee4632891f1ef20cdc19a826b08aa4e6425891d2895f283cb1d8aca867306bc4ff41cb813a47640388a4d14b2072c2e49641095e079419c44af872e2a344e341cb839626848ec85b5149a296404e83970c3224d49128a8d1f9a14e21cbc50f13810e4659a8a1283974764526809d00e2119c52c84830722072c0ea89fe83972964526807123b222542578467090616d404e81cb0a1e186449a8939121a4a241cb9203141a1fbc25594a90e6213b42c2959d2c5d0e5e9f88a188397284c0e58ad6872327bc3ee850f15190ce62e496a721ed02768ec8071149a29642a98423013a0ce41c883970b92392c2108255168603b44e3439794b2293403891d9013a0ce41c889a114b2293403891d9013a0ce41c884cf084210945748397095e271a267ca4d23b20ce452c8071013a0e4426783692ee65b9c4e38f511355133e19c8a4d23b22964038809d13460e46b22964f095e500cb2285b5072237844558935244a3f347e58a18895f2a342838a54872329bc4fb850715190ce60388339072201c204ec071013a0ce41c8d5a32c9e26fa1c7c60d02924c341fc88488673298cb4084ce813b47640388a4d14b21ccc51e876508ce1084212873f013a091419c8507072e26f219cc3bd06be1f042da86010836186454689351272250491288cf12864a24476940f2a061f8c20386610fba04fc9dc8c65066e0ce419a80310d1a0e441c78855129a15342fc84af124d1f764e4963b13ed1aae2e091c8813b1cfc21080170846007c04e86ab0b82127c25185030f122a345988a708e7f0d7c3e085b50842005c0148423004a007cb22853d0e7e23a44758943238a1f8c8e888ab0d4e3b7c55a473f8a7a59142da873f1156295239fc3bd06be101c1d887c1084224d449c8f5f12864a24b4387e30d4e128403a93b9139e3d444fb4733a3b201c4526842104aa593c4da86ab968617e40728ded0a73271cb1d89a2899f108400b8423003e1714515853914cd0d9e21084252a8503961de88f480e3293452c84cf0fba) (q (ReplayFast.packedGroup 6 0x20fc0f58e07107e105c569871107aa02e40d94ad3907e1c8ca8e4acf8f261a543cb4acb8fe21ed44054ac59ae636146be85111ae92b06110832c957f0db4a4647498eaa01c43a4407f8c0201fa55ecabd206e0abc8a34abd858a0ab48114abb820a0ba43c949cb855e0ab481c47c98f923c941628eec8f930abc1568ef085630ac43e482af13951f261589143058a407a158c2c705920ac480b46579a022efc67d8c5f11be33fa18fc6570f9200ac18f87a6957301144bb4ab58b862ac2559c5b50c252ac637c90a923912abe34c86d4955b4ccc1534aab84e64922554d557054d2a0e0cf83ac94ff19e4368475d8eba1f2c39a43d387a64cea3fbc7f70f3e20c253ec6972d1204e253cc5f52a89211e1d38847075929be2f9979094372c7428a8b14935326a468f8a1b07124292534c14b1805299e133825d220511fe2fd847e947f140c5454441af4611021adca3f17820d941ad8c0a94b313dc0e84a518e4e1382523d66f24525a123b3c7672bed290e334803b085d28fe51f8bc517822f4251fca3f1a0a0d8c6914a3f86ba2f04684431380f20c4caf249ef93de218a51ec66504ca46fa51dc63d1e2128d612c8a2b805e4f42511c50f21c1133e2678fee8ec701c4ab087628b63548462585ab0b62315250ed21721c10e4e7d78f9b07263e7a3fcc7f70ff23e84ab64a1b9a3e42c2500d17714024552501c205040e0bd2500c3932291060622d818093ef004c05049f38a52323247cc2ef2265236e46d894091e7598c03848e58a364d82469c491276d22ee942830890fb0b7c14447d385923cf2387c76b0dba132438447078e0e097c12e8ee28e0f3b3c1358f0e8c67094cae541fd80b207f493b83b50c66574a372c253120e572a36fc2850af233a22ccc5510b2a162c7218ae7008e12921dcc6890cc209a43ec887c865b1a3c44043298dce577c3b686891176239439e427784d257c201fce59007d084e022827b147d07ee47c88730195048e0fd8f070bde17b42aa855704260eb41d78327067609dc09183178bde15442ab8045027205d40d94213842615542ab83291e4607ec78385ef0aa209dc02481390366079c0bb832d1e41084e2aa8557065207ec78385ef04260cac18b8f21067e3c541dc804903690ee677581fb1e0e229c197827b1e5a3b5401786de862f07ec78385970b320d641a983171daa011413888a68427084c775432f84fa4a7a109c5550aae0ca478f81fb1e0e084c76a8045114e09c413d8f151e420cbc0fd8f07008a229c12285ef13e606d2109c1fb1e0e084c78a831704de09dc024869d17950c5e03a81239e4607ec78385ef1e4210140da82030bda17ac2a985510aae16642c58049027206344698122842700bc79182c50aaa155c1948f1f07720cbc790825100ea07ec78385510b2a162c109831715e2492c37c8b9909490c5e796868d04a20154794847500f62f24430421383f63c1c2a886790dca09f418b94851e5233e41098f32877309440fd8f070dbe3cb467683b904fa3c82372c1fb1e0e080c2aa85530aa22bc492586f924ea1b2c38c82d88dbf094402a81fb1e0e15449bd88af10ce01ec233847524963ca21dcc1fb1e0e15442ab85990b1610146a48b371b2a085c1dc813917d2057477c46b9963206d232ec0471c8518ee332824d0d1a1aea0fdc20b05aa07ea23bc76f06110ffe33987890da50e1e0bc901286a311d447943178aaa15444b242778bde06d2109c55b1df107ee79182bf0aa20d4479082131e5a097c67484691a9a10047938f350bda07ec798882704ee203c06c877d108909de79182bf1e6a15441a88f2104263cb412f8ce908d235342008f2703f63cc441386650d22229449988570f523cc42a88f2119d211a479a880701b23cbc42287730e0e1c3c3c2862f0dbe3cac35d86b908ee14441308d8c83f7084c796825f0cca3c8c15f855106a23c8467484691a9a100434888a51266215c44d81fb0eda1a248f386b90b721a2479a85ed0aa2354c5148d5704ee3ccc3d587d301b218ec40788330e4235543728d5b1aa21444b284277900e0c5c79742139e460afc79a83511e4215542a882771e2a091c674828108d23b546a6803308023c9c1c38f31159a22a444e91bf042619743dc8f32870f1e0441380d9108909de79182bf06a23c842f785ed04ee33a412e8ed52bf60cfc19e8f27075a3c7c1c38d4a86a33bec79182bf080a082c16a9486865b3c9c1ff83590b2e166478f8351070e0cb470049f580a601ea4f9c0430aa615442ab8a3b027233b40ba808716fd27be42780c293d7016427489e7abb2278e457887901a9276623984c3162a1b345bd49cb855a40ca4ddd24f163247224dac36519fd26ae2a885f6934f3a8473f49838b92026c48c497199223a846fb49658cea1ee21d1c46728c50e861d183a0929b047ca19403d88ea10c2006c03d001923ce01a88f28883144c220491f877e2592488c5b51a8d242e0438fbe91ff0b045234895912a3142011c025004502c615880b091f701d475640a3808a028a3eec7fd0fb91d7e0ab875e91eb0fd4b7548ebacda01c237ec0bb0df91ce69a88070819f1ce406745af9c825262188c5e9062111062d7844091d316bc755409f801e027a46ac3e72e1122ae0ea810690ab16dc4fa481f828a30ca3f5c5fd1215008e01194728b9b16cc2e647e18b6e) (ReplayFast.packedGroup 6 0x38b261acc23027a37145dbc0092f092ebe6438bb703da18de584863706d2325c9748afa8c6f2ebc5de83c12d0e18dc6c34bb7a6761a5ca6f8bb70b5253748c08e0718f631d41b48d6d198e30d466b4c75999231d466c4c7b98f632a26b6c3c10fda34543578c8899434454ae29038985732ec1fd8c9b194245da30ecd911b1a2ee430e8c2b1ada43340f68b491b5b5a7c7508b5e9adb36446c68c2b1772187486689ed0f524f3c6b691cd1c4935b67508e3d2e7a384a615cbb90c3a43340f68aea9847308c0048c2a95d72bbc0048aea8c3b27b43d48d6d219a07b46d693cf16122bec57c8369077a1f0430e4dad99724f3c64d83631c4935b65db81ed15b52ede34b94df29ba2eda5dcce29177243346d68df697732ee465b8cab19c235b466f4e299c5213b48668d8b134e37da61ec9a71d2a38c41ae86bc934f5a7c4d344ed89da30f2714c7ef279a32dc5dc8cdf06d238961be915e9b1b265c6c64e079996336c2148cc29c0300245c94d8dacf636448668c911b5a3b3473493e7079a36326d6cea11d76394cb248c3c9b235a2486681e5160a2e7c7508b8c9b1b45dc1ed8e309b17394c0048e68976f46045da8bb708522eca6c4ce7f00123a526c3c40716120da456d4d8583da43326bfc3c115f535f61e38f16932f07bc866497d85ca45da4b8c0e9114657ac836490fa4a2577a39bd0cd12e2376a301cc3d177213b60048c54895712ac39b850909d901fe3f6807f132e25f2276c603124a243c4cb8e3509d935e615491eb101e1fcc15b4d758582424a64cd0cb1932424a6b9cdad043601240c24441888216b20e7c3cf039d0276284809c9a9f129c6a74d6b85360b6a6b3c2c121fd35960a894aa9ac71edcbd54a598c1a2962299c13f06d214cc2034d618e4647aa4a2c68f0456251439e4d57a8c60b726aac5511ac65afc2d3457582ee15d2612c71723ba1b2c6124d51907a20d46fe47398b7e108403887392392201ca4a4d4f853e0eb230ec4070c3a29ea683c7251a0d0c460bc83109a8f13e4ac04d4587fa1b524adc20312b513f607a84fc9a3720fc20b47678cbe1d9a1adc3fd06b500f6331803c997f108c65f43d3906a0f4a51ec0331479290e2648a4291ff199447f40238032008a068c5c31a35033e06880ce89e71fb4279488582b62212188c17b062116061e685808bbb0ff42ee4d4186d22eb2699c10d0949292637c8a488def0fe43fc418f831e25f210ac2150dee3f221cdc7ed07363b9440c498f8c121f3c4c74cbf8c86195465f4d31884610945ee47f98ff2557a68fc157046e0d4a68ec5b30c2915c62a88fa50ae123f61fd88fd22ed346e09a804e9a2730dc39a4d098a0e54eca0a86169a0b143c6eb4d0180e255aa300c601287933b62fa95cc99830b948b949038b92240a65fc749084a52f40384c99859e3fb2640c6bf2a7e01f20c6c14b0102063263dcca30852329263cce7b191506960d283ed23e531d62148cc098b738c41de8e6898a345dc201915e98971fbc9f44c478fde20c2417d2a70e2e4b4a416c82f105a169464c4c378ec201c47d04453823e114a61ac429197d02763f68603013930ce2e480972e9513aeac984ea983f052c0c64c038ee6436a5f1c5f10be60eaa5efc84128c92dc65b8857894d729ac93a979c97bb14040384bd18e320a6c16c4bc18f820d8c7364ba583a64332598c3fd130d2b2e1268f9493771bf41d0497d879a25f24dac6fd0bed15f62ed89bb2e72314a04ec09d095615f24adc20727460b5451347c78af21764022929c8f7f1444ad040e783aa039a27ec3ed0eaa55fa0e4c5b71d0d039e3aa80e70a5613f44ad85f303911b563df8bfb136a3712140cb310e462e9414087c706ee51c4565835906e61b546748d591aaa35446a78d490a2217ec35a87c118092e96598872305021f1c1bb883f24d644325cccb99057e0b0481b4b99a2260b148044ad58b8605e46a24acf99f633cc2888cf48fa31e7c3e846d585021f1c1bb8acb107e14dca1c8721159e1b52569c1f106ee508236ac6d518b619d4aad4acb850207c41a7428195a60a024e7c9771c1e204238dc0550d1a5502388c2212b950a06b9a83bb2d460d64b85811f15aa2e649d180d9107e0a04a1c8bc10e2221546bf80091b151c460f597372d4620fc0d9891515960dfc0cd96550e221c6c0ce973515aa2e649d18281139a273c5d24bc183d65cdcb51883f03662454565837f03365954388871b033a175cb9a8ad517324e8c14089f913f62e96ab38ba5050d2e6656a83fd17320ac4a438281107e2e645e0878f0d06494c022841705e204025cccbc10d06494c02280171732080c140883f0e2207ac20c810b08d209bc3bf8acb1562196c5e4c58f0b221a925d2cba52e7d2f0637c883f10220a745e04bc58fea0eba5e0cb990ae611a4b514ba588461094038852b2a3d2e6641f8fea835306a41864b35855e0b148a04b3388ea28d24e5c9cb22920b14812428196660a040f5960702150a0656a9737107e4e8c1408ce903d62cd2140d6a316660a04ab14b978e920bd25b8cb9716e257ec12d8247225d2e5e8838267049e3e4cafd90f496e3097412d8fac96df21e44614b359a6657ec97f44f98846109427c807096671e24598c1eb107e381a593cb27058a0b1c8144b27a04e0b248ad4b2588461094038852b27f12ba63f9880c95ab))) (q (ReplayFast.packedGroup 6 0x1c24a5086e1126a2434b418dd68a87465433482c9007600743078543105a41b4114887310ae1c3c3aa9196905b0114030932104fe028238fc61d231240e41cd82dd0e3e1e3e07f90cc8e3f465426482c916551bde30e9189207246542648669059200ec1cd801d0c1e152c07d80cb20da21bc43588732466491c42b80b10e1e45248cb86f70b42463c3b995b505c644ca2d0c6950b411bde81c919505921c3488a461da07246542648669059200ec1cd801d0c1e1dd421980cb232e21bc91d8a4308e2463c34a861d0e8240e48ca82c905ba1d54562461d9b020b742d0c27f11150e6e81c8fbd005e168430e91890e3e46049279115221a09743c78ae728c655dc07e906d07361bda3c7cfbd0e3e4604927911504ba4434210861d2312168481c802f232a12c445188710452030483680ad01fa45240db8ae5040e012c097956a8e3f18748c48fbd20721c7c8ca878f0eca1ff63c4877f231e1ab48cb478fa0723ef430e871f232a46242d0802f003a183c2a084e50f1e56548a489cb015a0304435924710ea577c8cb84f520da1f9602980d48f1f40e47de802f222a443412e867112e246fa39bd039005e4454886825d0ce221ec065471fa31200bc00e860f059219a426480cb10de21ac439923b10ea215c4ba870f231e465c3c1854109ca13d483680530156035230ec5a120723ef4017801d0a06042c0ea81e50c3a46049279115221a097437b88a310e2219c06580c10a22001c55146f7ab8a445230ec473098632f402b8ea28b4340e47de801d0c1e168430e91890a961e243bf8765231e465c13586ad2302493c88a910d0d73578447f46ad84d63b948a4802f08ea198caed871b12a244cc4338ac305c241b230ed0390c3a46049279115221a09742938765061257cc46045278a4e14545c1461d88e630c22d0d0391f7a00748ca82c90c3a1d942d091890d5a4604927911504ba578425846ad803a3ef430e82c9005e109c264866916f6032c6148873231e215c3c1870f232d168681c9195059213148538b7b05ba11cc2d0469382fe05e40db463b88e218ea219c0cb248210ca31dc4c30cc6570230ec60f0a9646242628527971e145c5bd43e5898a130c8ca82b923010a4e26284c923120a46248918083430ba483640eb8662575a00ec1a11b0a0684b44801d033e03ac1f292cd014a3ef414882930a4e5a240528fbd052633a40da829d22190a4e12e82928a4f46542938ce8852744545e581b485235a2496680a51f7a067c1c2829722920b6438f829104ba4454a4281b485230aa43b28291117a0c22148d277248e53c4148829320da001c31786e7045623e48cb43e587ca265c5ba43e5852e067c94186b905a90b5e1f38da083971a6c44540eb8342007407581cb05ae0f946a6819f036a443497792828a4f0b2481c42d7803a068407581cb033e0b5c29387f50759149e16b8c51033e3d147a4852704fa52ec3fa89b48a4f443406c42d7833e3d147a483e705ae149c94192611789149e15980d885af0b9417389bb0a4e533a0e5c765048a0e1415482972292072c18388bd248e24fc81c41cb852e0e140e597a918a2455c16b87fd232a1c7c5cb826f05a9072eb4483e703951686927918081d700740cf80eb23ea067c1f39283296253a216bd14905521bfc47782d7116e09bc13e827b245e44cc8c789491f7915fe167903889db350464a43e583de35dc20c439b815657b213ac8911765072e1fe837d13d2457a0d0c7370c3a068439b801d039637ac1ee8b730736569c1f4832b0eca0914118913304ea0f9423386cd231e1a3444088b1126618ec35d91150cc61be48c043e58a8623648c44275af5232fc0d28297280e1ff43a787490d5a09d21cdcd450706457a0e5c1a10e6e00740e58dc107da45dca528d9f078a37e20d0c737003a06844b581d52b4e13b20d0c01d0e6e4d7c07584ed033e0fb407a82970342211a02fc69300be08aa1c7c099193a1b34aa540eb9e8a3d249f0401d803a226400e861d01d50d6eada913281d70074075835b07e645dc0e58b731bf20f046d8435b81d600741ad838f16c62d4c5d0894f15d90e3e86681d71b810d6e5d2801c81d70e6c3f280ea84eb086416b40eb803a06641cd8fc50ea6380c1fc9327071e16442d285a122ee20b403883e501d637041ad8c5b0afe280c8af86f72da61e3c3ca871f0cfa150c3f984a304ea0bd246ccb8d172a14145c0439b803a0e6c44cc1d9219918de74f8ea50a263aca1cdc39b09da187400e439b8736007230ec1d52199186e2898b8c87370e6c2c08dc101ea1c04622861b0c3a39a4718894f1d9918762bf8e248c37306462a8c570afe4ba22c0c199071d13b65ce854723125ab45c6439b83ae433200ec61d1b1a4334276801d0c3618dc95d96890eca35f45758dad16ce2e9cb0581970d7a160444c836511b2267c1cd4891985e30e231bd2bb2d12308c09e8bb716ed186e95d8afd25765a2431b453391fa2ebc615401d89da186c0388753257600749874379878614ca1adc35b06f113b68668cc703ca1d946488d8b1b1213b40cb89a7187a0efc35e8fcd06ca224444c88d9133e1f94766839b873640e2663cc35192131ee7818d4298eb3aec0048ecc986b2e7c5dcc00917192ebe1fd8d1122ed18766c88d8d177218745d78c35219a07b45a480091bc21ef4575813d06d2) (q (ReplayFast.packedGroup 6 0xffe81c8fbd232e2b34899870f232e462416982e120da041449084e91659064e00e84bf09b2460481c8035019621bc4358871245e48ec4329247118625d48c783ff226601541288acd232e064c8a495ad0c5e08aa1ffd03909b2460425f869b04e60ffc233842f0c5656b4ac49148896310c47de919520720b24017801d097e032c439885710d621bc917886510e2230c923841f229212fc16484b1232e064e43a802f05d241b402980ab05c644cc128822703fa01e418280d3027e064c1ae83c3113d12c63b48acd0ece19a43339133231e46048cc8273009a5ce223bcc5108263532218cfbd003a12fc88a803304ba10c481c910d0e6e460406584d910de21ac4389189246648bc92388c32b7e18a43158477232e1c2417482e320da574c89944319f7a445412e8033003a12fc8ca82c30e7e228c43880cb2071107601995ed14790f963b686ac8737123c92743958f0616821a3c7770e210ace8a482b324b10ca63a88b8683f71dfca04406b868e169a028c539171d007681c839b08ce07ec8c0806b003a124402395992312463c0288967229202b43bb843113960c2446088bd034e491c14a862b0c5e1aea028d115221a07ec8c0801d2b32463c81c839b0922462412f87770d7100760fd918100d60e540268967139640e41cd806b03f646041ca804d12ce45240568fbd0862080c017842108ce00748c4848f231e030443788650dc201ec33080512332043c921401d80d63ef41ca81fb23020134578843120720e6c2e08203005e1084233801d0a060ca420e88c312a2463c25283e50eee117443786bf248621940878aa31c764a7402a915f04de44ca218c245253910767de903903f646041ca804d005e01ac1cd8467003a0ca446183e510de21945518055253a09cc89943e5819614541844395a0723ef4017839b08ce4454886825d072a3282194c02f06510b3e017829384525c444fa406b83f646041cd9039232a01ac2489599052646248c78771059e1e5c5c7809924e90b3e8c7919523121dc481c9115059e0b743cb8d8080d746540fd918108420e6c23390391f7a00bc1f28203009a2bc4164841d20da10c48c4848f231e09ac3b9865f0e3644cc03592432dc602d416c86f888633ef481c839b03f646048ca83e5059210748368685009a2bc4101802f0842119c26280cb10de219494d86f9048a0b6455180b500a25b8c921441d83f64604342804d207200bc1cd8467045221bc4328ac3048a4a6a1f2cfbd005e119c88a82cf04ba12c41cac8a3065321c443380c103ff001c03d41fb873640e41f281fb008a13248ca874d07360f9423381fb207213248ca84c30936463c33185030076107400e860f0c7645240ff80ad0a8617ec1ca906d01f61bac8cb876d0dce1a24aef8329116e069c91d89472bb61adc21887c304d21eaca8043958cc602b42a184c10bf600ec7a18f47045221bc435922f2476491c3198431052a577ca78913329421ba48cb893505da249c1ca91768c7701144b344c3a072462426182a91396581caca918f0f2a18ec17480ab20d9130e261803b0ac2032c315866310d6463c9238cf70e1356b48a444c988ce1322338c0ab0c7506868cb81a1229107ee1f2903900760e6c233801d0c1e445433881fb232a44342b091890936463c47f825f1146229443889330452576c836919701f61bae3bf953c8ac300ec261946f0195150e01d8e59085d07ee88a803b08ce0a4c52182cf03f50f96213839b08ce40e47de83e5099246542b089cb2b2a1d943fe85430941158681c839b08ce3ef401d8561231e09ac33186e110de08a4060906d000e02b403d914910d20ba449995db232d1b8613581a710ca576c03d89f5232e187602a88f920d9158681c839b08ce3ef41f2861d0a0613248ca867f040600ec00e8f451e863d1c7a486a70f1256548a480ad018221bc435923b248e56b4aef862b0dd21bac8cb842f08621a542fd85ab294224d449b893b124e1b044b781910ef206d408f85610f52202c2f8934b1be614944e0461d88ce13248ca803b084e462425084c3019621bc435923b248e10bc31595ad229256542a1c6cd2b11132601d82c9099207ec52143e5a07200ec88a910d04ba084460688a3000e57a21cdd03907360f948c0924f276e011cacc9115221a5b048c7803911fe228c43882290dc241b48c480fb27c90f961cd90390a861874384804507ca1d3615489768e3f02ac319805913c50f96022876507ca46243c4877f231e465c38f886b10e2491c461874d20da01843c7882d81f602823c7c24506111d3633f884b22920c241698245043d1c7e3448045007608a4836806101f60284122827122660304ad8830887cb00ec1f286e110de21ac91d92470e3e463c3318471085d1c7e3bd8cf7232e1c3e8a480ad2bbd1c2630e87650a8640e401d839b222a443437b88a3113a21c445f86e123121e248c7825f06111bde88a867100761c3230ec54320720e6c00e860f0c3a56548a489cb0dee46243c7854a8def02b401d86e10c7621ac8c792470b42577c8cb461da07200ec00e860f222a443430e88a310e208a483686e10e9a4622370c3e50195187610888ff048a091c8c791330ce64aba2a1d03900760e6c00e9195059219a4264861d23121bdc3b2871f0a8603ec29580cb20da21bc43980ab2476215cae0884d0e1e) (ReplayFast.packedGroup 6 0x7d223bcea71d5e3adc2828ec288d75d944644465a3063ecc23a917888674d2c3d391dc88633a7431b442f808a4a6a20fc2af205d0ffe0cc87c48027004c19143e58366541c8a743a19e160b04777430b861606da1cacfe5205a156c81b435b856a3fb2196c729105d0c2e0da819903f10be624d935885db09cc24d80452e1d0b0e36e894485671694235422184422b3214ac7ef2a890a460318edc84f30114b9c424780aa2a8a121c679252502c632a8425186e02c2102c20522f611e47d8420588e211cc7da41f585ce1fe20eec2030961064e0a781d0819711d44fa40c7808a585202fc0ab00bd000e063800301950496b4484830149035e0e381f8819303247c3826b221d032612f825d1f6902c62118bdc8143119c224405f805e032200ec05f016202848c480d7024a011433f8193231e1ddc00e82a9043e0914138827b2266272c174906d0c6649dc45e830d05ce314200ec0a12312064c8c78777024a035c058805f003a12fc81c81dd229202b4063886b10e2491c461893f0612091412982692266457c032824305da0cf450041dd8cfe011416982e9043e41b4138835a8327107c092d10d222a04948c7801d097e0b0a092d115221a007402f80b101ae04948998247097e064c8a490390072032c437886b2466491c8df862b2d1d04963bd86950ce61bbc1028279024a0bbc217419381ae007425f90390072032c4379233245e0ba483682e32266091c23240d78162017c06b82a91572443206bd197003a12fc0c980d7016218ec02f4193a2921b9c81c95ad015a0cb445c40d7803a12fc88a83e5222a02848c491970ede064c83680d71a1e44ca06bc0a1231244540c9906d232e1dbc02f95fb01ae0acc17c825b067e457a06bd19720da02848c484e90ede007425f82df22ee40e405580c710d621c443a892f1186035c38983c70615064e0509189232e1dbc00e84bf032644cc1239039007222ec0654193a32e007425f82e1229240e401c81a08193576448380c28143017c0c980b1008a1d3405881930cfe017c0228203003a40e426c9181007612fc14891970efe1bbc1ca918f0cc60e848a480ad0192150c437886b08ce48bc9238295127e18bc1c280a12266094c319888120da0cac07d84f527ca01c42a481dd03ea14cc17887f881430114101806504e21a7c05082ed0a3e1d8a1d0c05f03260a448cb8395231e02c433f8045003a40e426c918100760b4c174821f20da09c411486e522650a4605881930cfe017c022801d207213648c0803b09aa12fc7a28f490342452437a8cf705a6463c10f876d048a09ec23b83a1054e02a406241a1815a243c06441938162007481c84d9230244340c9886f24661bda0c9c193232e02c400e910d207213648c0803b097e08a4064906d015a0a420c9c0b1003a443488a903909b2460401d84bf0dee226c451927710e208a4064906d000e02b48a482e12266091cae740b1803a12fc8ca8431231e1dcc32f8193231240e416483ff232e02c40d043ff8cbe1d9c219895f00060cb643880c685230ba48a440b1a32a0bbc83682e322922bd40584193a32a10c48c7865f0ee6064c02f801d097e40e41648291065a465c1ff81a1a266094c34681a122920ba4ada906c87ff01140328271014214dc67582e305b10cb68ca801d00be064c218903905220b248c78773097e1b74344876712b2257c42b9277248e24bc43888c507fe44cc1298633193e0cb439e830720da45241e2897c87ff011400e84bf04e20ffc83680ab018d0a4602f84c9052112c634187488863064c20fc74100bd0ffe030882c872b126c1ca43e5a31e0b0e81c803923c623fa0d0c6e3299a33ba058c6e3245a02c20c9d195222a007425f903905ba064c89981a1231e1dcc12f92350dba1b8c8cb82e32291064e01c82c30cd6007425f82470e7e226c45188a5248e21c442b841f0325068602f911500720b0c335801d097e57ec13c8ce904b6457c19f833d22ee4554386889b11462294923887110ae217c0c9c2290ed2068206cc17921f1017e00e84bf1f7a10c425880d90326462481c89cb00be463c1358479045641b41708a2b226508ae01780ab13de2b0a02fcfbd003a10c425880d90552064c8c49039005e272c25f8f431e8e1a9c555913300aa094411591970ef60ba483681050156030c437886b245e219443a805f044e2a8c03c80d5133614345d1422b84a2015400e9039005e12fc3b78acd115222bc93b884f10ce22f40618aa3061a02ac239906d23020b9491b827d18a1064e154867f0406007425f84d9230240e44e580350dea064c8cb877f05d241b402980ab018621bc435923b10ea25d48c7869501aa139417387628327007481c84d9230200d425f83e5231e1e24555913300aa094456688a9115e213c43380c300f601e40548467220a1fd440592ef211205748af827d0dad036625884311f7a007425f8193231240e401780cb10de21ac9178865248e0ffc06c918f04d611e455182cf0c39036600e843109623ef40c99039005e12fc065886f245e21ac92383ff01b24524ad6862f098644cc02a82510455130e3bd86950dde19fc10182ef04e60494217d1f705da1d8a06cc4b1003a10c47de8193207200bc25f9189019621bc917886b248e0ffc43a82d305d241b408282e300a602ac89980d904a22cbc167850b01a9)))) (q (q (ReplayFast.packedGroup 6 0x1f6c0d9819b0bd25c2c08f958f22960a044ea869d06b24d24394948505aa098404e87c70ef6180c07887ed06fe01fcabb80d917c255ac02d81010b5e15c403a87310b5237dc3de88151332250c94487e302ca216a03fc1390b62010c080810b019a03a4170850328f204ec66f8ec71d8a3b2c03f8eb882771ef43f193c512fe337460d8cce81e331d4670409d824a5c2c0f5914b2b1e06cc2f4819b106e1a749a48729290a0b54130884108161f6c0c8811f050227541ac83fd06fe04ec2db81c32aee010c080810b019a03a417085030732184c49c92890fc2027466c8ce701e2338a04ec399047a1dc46308c6718e20274634423da8f23ac464b41c38dfe06cc0cd85e9023e27541ac813901b22f84ab5805b0202041c2d780750a061cc411e81c30ee2092c3de828d10b63054633428d9c563e5c686424b9f2e34ba11ec5b7047a092c715885b1992338c3bc95930b11092e6568e570bf611b211ecebf19ce17ec39f40d9803e108403886ab01d2036408041c38b6e1bfc0d9819b0bd2047c4ea8be12ad6016c08385af0a061cc40e187bd049608f43f6885b0f2d070e0e1823d1986339466584eb26e908f63f0846511121ac4b2b41c38b9e1eb209dc1b30bde17a49a482d5051a1bfcac7914b13aa12645f0823d2aee010c080810b019a03a41708bbf0a82140c2d8947912a6122c09d839d177631742a18c59183a070c624439d97d651443c7423d8932066c2f4819102a204e48ff956b00b608f408081070b5e15c41ab80750a061cc42d4830f073a1d9c1e58438873b31742a18c41183a1fb41ce88db0b110f2e3b383cb0d62160c3de8779187624144b9424b8f5a1cdc1258c050bf6329224cc9dd139110e65e38bd317864f145d443cb8ece1ac43c1877884c307ac1b98a9502fa05bc4248e66824b038c09283dd06fe25a4092c0e3024a0f2c24c843919220f2c0928499087226bc41f872310223d441ac8c950f522b6c2db87e716161ef43ef826113121cc48e28a3f0f25126641f81ef0d2e5cbc48a4439824a26bc41f87231022341c61a8125087220fc39188112e5e26bc6838f510d3a04244238b66873317ec1cc443987960dfa092c0e3087204942bd81ef2b1a08747fe88410b8a1264a6e8af316122c045a184b915fd15ee09284392cf60d642bd478f976a2ef42fd8eb08af72c145858af316122c1c58087bd293911963b38b552c923af221cc7db03de10e2092d67b07961a741ac878f0c1e07bcac6821d1ffa21043ed85a90b8a126409294dd0f861eac232857b00122e3a2bdc7ab0af6212a3d5cb2115ba592458f4465974611943d5484ba78a1d423e1cb6700122d7a3c7d67b07961a741ac83fd0872331c59c88470f1e1f0c590964915b9211e5d3961117211f0e2da86b10f851e3e5aa8b8e88731cb43ed840f2a8a13bc3c785f108711f6e39681b3108e06da1e5c1e7079620fc39189af1a36595440882d90fe225e41738d210f710f2eb3d947106e60ddc34e835907fa212c42b83cb0f8b32446e68df687972d2459b87db0b6a1f1442e8c970796317a42ec3c9168e2cfc5a5882f8a2a20ba42ccbb91609215e3e38c851b6e36d49798d929097079c1bb81b30e5a56ac423ce09269120be2fd8e1c905b5c2c0f5817908ed1ffe0848b1e8ffb0f346f046e38dc63b3231bc637169105a609994d102d11f1e7348cab0012394a3e2cb551bb91f0e9e28b4a8f5b2d5472a47ab96862e445c2857b1f8d05a642891fe8027004c0b44737848a1cda3cbd5870fc51e5621f89648cdf012c337478f90225ce416e4783a60e1f8a31dc63b18b91dfe26c82dc8ef731ec635469d852e038ca45869d00920b523b8cb551a691da6b8087e08ecf2d5461f476395f200245a847519c022c2a38dc19f0e351d265e68cff1c8a37ea39fc5b7027a2174a3f446d8b6e04f4236947e8e7b01c407480b08e6f1ad4bab471b8fea53aa389c01b13ed03c60788cd28163190c058470f81e61c3a388cb1904f20612215c42b0f5a1572387c461121515ee7088e4688ef15ec08042258b42089423b466fa49e355a2d0c13f1781105620a85a11df914ce5b3933716ad132629984c883430abc0d045398cde234a23bc3630a7109064f48240886310c423b470d805e08a2384c1571525110e3db8442818f09c406345af9a6216ba12cc2590e3519562fd8d08863f195418f46f9848a1f1a37bc7ff28cd1bae9d191050ac91ba69c78231270a0bca221c4430ae51b9e0cc88e08dc74f9c71846e18e921e4236eccbb02123a6a35dc1911c7119a633486b700e11ae61fb8b288d6f1d84b3b46ad8c7a4dba335c3c715ed19a61fa87f88ccf00246e2465f9bc2325c0048dfe8b7316e497d407f832e01fa31dcbbd0012310a31bcb3f00122bda120c241239918be691808d18c512c62588e9a8c5718fcabc462998c63494685461d9cc62dda279c4c916f1070e0cb84f3038513262648afc8a87150c5dd43cb8fda0f2c42c45a185d255720e6c5b90399037606e8d64831f063c9fd454398ba0f3460e45398f8225821f9c3f31b4114ce1e38d7e8a0b3a8459f437986d21af41bc44f583da042a264c3cd16b513163d48a7a898705349c644b199760024742448398462ec2232cb8500ee2bba1a2caeb15b50816102846480d70d14035405180a22e7201ec035007907d63b08071040e) (q (ReplayFast.packedGroup 6 0x354c0998bd506a607ac6a68355078e047c07b90bf10a90d4e14f8d5302662f541aa835301ee237c6ac4355867e31ca1a9c33f18e60eec1a98355053e354c09983c7079a0f3c6a6950717b2357409e8a2f053e354c5ed87d506b65ebc6748d7115c635a21a9c33f0412081c4fc8353079a0eec1cf4355867e0dcc1dd83550412081c4fc83cd073f0e9c5164373853e354c097813706a60dfa1aac29f1aa604dc097837e86a70a7c6a98133067e03dc4e689f911be28da19fc9d516450cee2da965a853f0ceca8380f70b5617e430a89351ebe0a7c6a68d4b2d0e356219dc33b03aa2c8a19dc0f718e604246ac429f87fa521c14f80f70bf2231ca838d4a853f0a7c1ee8c72853f352407b85ab0bf24b442eb8c72851f1c0c4418d5e84c30e64463423f83d24b820eec3f10829070e228850b0b6604f41eb95a0819303240784173840e0a7a09ac3ad06762f1205fcbff286e06d205cc7cf0c92191c0a685c30aa202e455a80bf047e0d541a981350d321b7c9d1839f155904d63e7814d0aa2170c11f8355131e181c3058f051dd233a436f82830d8a1b1c04a96250a923d3c1ed8844817f08fc1ba80b9156a170c09a80bf02e6070c7698f1b02f2125c2b641c381722ad41ba81c3026905ce55a817303873ba467441739da63c6c56a87210dad02fe2f48f0d19d202fc769413586ea02e455a87cf0c9a192c00a814d0b86154434c85a708c604d42b28ce912a605e49214135802a02e41ba85510b86053434c87cf0b4e118c4968807156a1934325924302f2254c8868ce881731f3c324863d029a170c2a880b9026a47ac2b7880f22e2179c147835306ea521416e4135826a01fc05c85e7101a585c2cd864927520c8436281dd27d504d62e18551029a1f3c00a85a708c619343258133248503c68d5876f0eea46da064c76d0eee46c205cc5c30aa205344c787cf0d0e0054391872d01720c84aca8375047203241a9880701e24dac34c8173051215d404a8545143903c612282a9065617a477a8f371e3a02b45f98385111a06d2068c7cf26b502e639682d501720326396872300fe05342e185510ade379c337936b0bce585c40540b9802a20141e585c30aa205344c786fd0f9e1934325936b0b4e17dc0b9846301724bd200ac14d0b8604d406891e501e2176c2b7837501920cfc00a93a904c2201c31081c2802b032409a856f0f6a005c00a85c306e6477413043738aa2170c0a685db01922e2c8f280d1131e4ea42a081f30a890cfe2a885c3029a005400b80f10bb604d422183750ade1ed41e580c9067e479455791c312a50cfe147865b23ba35aa064c135088647942a8814d0b8603c41ba83cb155e0dcc2ed91c30822353467480c912a60cfc21c84650802097c7c4446588023f0221cc26b04ba100488b4411826a170ca4585db00221baa205ccb102123a0a1e5c5e92e990e761568fe30ab640621adc07f0dd10bae15f82c721310ad67f682bf1fd103c62e180f0851b19e491041c38dae1d2456791ae824b0ad49d7835a81e304d4a76407f824a0a040e180f1024a01fc0f589d508220a343e241c3824a01fc0fb947681e303c4092807f2e0503c609289d5073a070c40980f10751070e078840b1bfd03c6092807f2e06183cb3d839d05d6049403f930103d65c2c4ea8e372aee2f6c097958f07960eec1bf96e3020e0404ab98503010a1d2432b80f10385102e092807f106e59c2175c39d024a01fc98081eb2e1638dc8a581b32b1e4d940cd802b0086012408082eb08ed0f2e092807f1b4a2ff40f5970b13aa38dc146811f192e20ec6f043a99bfe32546d183a917f50ece4fe89ff00550e7609281eb0366066cac7914b00fe4c0454a8e6686ff03a4680436188424954038434d8a4a599a0b2c5271702186c5ce41618e5a551453c81b527da20443f895530765049603f812517be05940eb83611bee0d8464a807f024a0f6c1a6816503ce1c6ca5b836125da2bbc1bf813d0b6e2d9c5d188c70eae211c2fc8883126a2d0c2e68619170a140c0b0437f824a4bb46ff40938d960a2c04f809286c3059409292ed03ce1c6c1b0816506d7042457b436197422bb4582964916c50c862e192750bb65ce46f342618bb60b72092c165024a075c57b412584c2059419083610e3659ec0f781b91c1638cc0929649180d0d86190967b0e3605940f78b6327ce2e82190c16502122d5c0b28261021259ec57783a9174d09860f38164839f174c0e741c38f7a16d460285d31a290596130807f03860594a608b048387070c130807f25b65c840b2965f08220a3457c8b09160e2c2c57d83bb16021f042da882e838720dc0e1426180fe5c84130807f25b62d1cb3d807f06422e9c5cf8b57138627141d48aef2cbe1044299828d133a2e448e2851526ea52845c2816916850c86b3d81b900fe5434b2f8411051a331c2da832125e62da44958b9286432d645a68b510bf63982146c72d036654a40db880f286e3bfc16e82d919fa1244247887d1631098642081c2849756742d6423d8ea22e9a0b4c16912f1070e03f8418824b0494734413b827606d20b2c07f1c3104ee3929436824b1b8c66f40f186d60d845f440d981161e8a04ec4a700ba00ac1d583211a9d021e0438c1e80ff038c09281eb00fe105c41683db06fd01fe092970b00fe201c704407f906e2104205812503d6) (ReplayFast.packedGroup 6 0x37d40f7802517f2541c6d9821b1bfa59246fd421b968e077c6fa821b1bf6077c6fa967b130d0a7e0ef8df503e207a45fc829f1aa237ecb248db307be0b5a0f8c1df1bea21040ef81f11be90a7e1fe81df1bea0a7c16c81f1866607c46fd8bf914be2d1a199c1df1aa237d216cc1df1bea5a245fc937303e237f215bc35d103d0a7e0ef8df503da2d1a141d15701ed086e0a28c9283bf077c6fe821b04ab324c4ea8b4683bf2d1c6fd81df1faa206c64941df968e077c649821b0a3100960128b46843709546d9821b1b86231c2fd85f91bba37bc1418bf92ee637ea141c01714ca2d845a3421b8436368412a8db3079a37ec9e088df133a2fe48e28a4b1a51095620d8dfa84374bcc6fd41f19bf65924a838db28347005c10394c281cf49ac158402580fe03dc0f88a95229600941bb821b2a0e1baa014c88d22e21e94407402581ce07c48a58029004a59c2014c0172cea0d6c0f8807f01ee00a46b982b7155235e2014c01700fe2b4c04a8931046600a2012d675100e0092073c07f01ee080c10393a28163375c6f48009191901c600b81b3036e04c48ff4029851212a4141402583ce01fc07b81b32b5617bc2f485f52692232422b93a2803f16dc09e83c306ba0c6c0b340178c86005c073807f24a6007c01488f3004a3cfc07b82b701621084321801701ce01fc929801f005223cc0128f3f01ee01c430484250346201c4018573135606ac09241a3802e039c03f864324a603b688680f681cf29340738a6d016203b45318739067227fa076c0e71226298a073c0b1084209544eb83fd14da01c400b8029004a007c4d98fd501da039c1d940ed94da0da40d183fd06c23f54076829f1bda17ec52a429f816229b41998f970721068e1fe88f314da26dc7ea89d5140903b6058834d00e102c616c80b1138e068c076860f06ce23cc038829f154e2a143de80092dde2a6c4f0851b14ad0a7e16c88f3136e068c07682d9053d0ce60048a54853f183c03889c52e4600244ce89bd112e146c7e68a571341068e1aa80170052009400f83b281db0d9c47983550162068c50a8a07141e281450c80ed1421068e0588a7106ce23cc0d18a9f150a579c55041a383460d9c16c835501620f1c14f89bf11e6247c522429f80e21094211850309f2547c3aa884521aa0a7c0fc80f706721cb40b241a386ce0b641aa80b100e259941b981a32cc2140c27c87310eaa2a945098ad70dda2b1a0d1d66506aa0dcc058837f14e20e641b388f3118e2a1454481a30dda24d4398835303810dfe1b388f306aa02c45038a0514320f041aa80b1142a283c5028a19142217e419d436791e6009400b807f01ee190c92986ea85b3005c328864306c20d9c03f828126021cbc234821f05b10d9e1b088f306aa02c41b381ed03ca0dcc2d883990c2a24d41bf8a911faa28121bfcf5f06fe2854503968714310dfe7ea875715b10d9e1b088f306aa02c4038801706ce30cc1bf95c306e60e641da8fd51522231c56c43b587320d540588a15140e281450c8a0d1416223c3f683c123810dfe59288eb10890d9e27381b686ab2a5c96c948903a6139a0a2c19903b206ca058c6590e7a1fbc03886090aa610942fb81912c7623cc1aa967b06fe02c41b383728163268c03886590ec202c427c94a9019a140c1da8935244a06ec1db814514ed0ede0df91d514e50ed654594a115910dfeb3d837f10660a7c07b439f900e0ac21bfc07111e6005c0148025003e0dfc27780f71e7e272a1bfc6590e7a0d54b1d837311e659ec1bf807115922a4450a8aa701ca1adc540437fac76268c1aa963b06e616d41cc87ef00e218242a984250bee064432c8761016213e49cb80cd0a060eecb11861286e7136c568435588de27b21a9c0cd1a610cfe17482b085b75b3c07b42d98aca03da158c2b105b203da14fc9c1060226e20d1c3990c2d058e16d82b701ed04861bf810081ef0a7c07b812106a6068c5f38adf295e058c5d58fd517c9068e59181a306a603dc591829f1ab20cfc7ea435396460a7c6ad80f706aa0e7c6a991d1126a48941b980f71a96503c6a492ed06a50dce090829f03460dcc5f341a3876a068c0d789f8876b0a7c51c963b13f5068e63981a30dcd0eb6213959d0abd0e7e12a8421144e0d6a1b9c81b17550d6e0f295770ad50d560908bd483bb067c08881b2824304840ee8d4d25da0d520eec12106aa07746399203164507761fe80f706a62c8a0cac37d0511048659181211a91058e0ea81dc824303dc1ad8d4d02c616dc8e889392512319408f86e718e603dc2db8d4d23a224e49448c6502420d7409f9363006224d4912840901ca475498983b7032a014c1d688dc82c70d6c6a6835d027e0d5407b85b71aa60dcc1cf819903aa06c408f8163251224e430a85fb2c7628c406f439f98e60e7c6a943ad944a28a41da439f81ee0d6c6a6835d0786215408f8fd506e6360c6048935244a51a48ea437386aa0d6c6a680f70b6e0dcc632811f2afa06d40db819103320e7c08491d5244a24d46b78d7b0b9a363a1cfd57d06b635341ae835501ee31dc6b78c7f1f2e31f21b9c0f711064a2491289390c2a17546b791d513aa03dc4fc8c7d112a173463b435b853e356c6a48d590eb60d8c0ad88371322430a1aac29f1ab50cfea578d5a853f2c8c19f8c7301ee0d4c14f970a86a73f546ac429f853e))) (q (ReplayFast.packedGroup 6 0x275423f83b10cae351435e465785fa317a23fc9d508fe196cb6287c488ff196c40a815b0ff227543f383fd0c1e11fc1df813d06363f5432b83651ba511fe62f8c8b191211fc64a4815ad021fe44ea87e7102a324464b8c5f05fa196c64585fb105b37b464a4815ad02256c7e69225126a205432d8895125233ec8e88cf8902b3f34912893507fa20547ea8c091bbd2056b4089d50f890d961b2908e8ff30ff44ea8c850fce36dc1a28db11faa36d23f9c2e105611fc637a8d268fcf256c1e64225932208923edc5fb1c5d0e6631f8398826b1fd409a434784a60d1a3eac8a7075509663b78ee4806b00d412c46f781c255ba371c1e900e1037e0ea80de8acb256c1bb435b840e0d6a1eac3d500fd0eae9d182d4869b0f9cbd4834d07561bdc18e824a8a0b0d4c2fb441b89ce106a253c07f0dc510563f78414868b20f496692bb167a20f41a292cd25760514a6585051686129c52387a916924f5457b4505907a4aeca65850508522cfa282c83d25764b34a65855929ba159486c85051691159641e8564868b4aec0a296892996183c1a24565a576051457b42dd8aca0b7231ac34d0c6a092a3e3c0490e9a138a3e1c2b1053a4e8a3d6c4ef09c51eae0f68c4c8f4b13bc16e456b8a6615ac2714713a40e1c4c6a347a3842e0b723cbcb0b110a2e9a3c7d62d06fa0a2a15ac2b5058a35d2362c6c527d51e0e32882d28eff0b1c821455d8cfe15723b8c4b909c50c5602a831515991d9e02e83ae86b71a541ad475b80b2279a165d0c71fde0b2c84b47558eaa1dbc3ba91bc8eab46cc3b591b48ea3448423a8f908e932d0c5b5842916d91cfe1bd837d02f20a1a254c60d095105b687c816d1db91cf623886630ac11ce6af691be86c30d842fb403f807600fa0c3c58d0b3e061a39bc0fd03f11cd63e683568e5f59e42a5472d84d6299a395c3670e690bae1758dd88e53025409047259bc61382391c5b712791c6e08e802a8bc737fc6f895e71b69113e22785e28e33140cbcb466b969619ac59d46eb8fea2a0a323c6fb054d03c62318708819303243b980f08733191c25a839883270b9c0c9455d8cf21e4212cc66308ea0962295c4271196157210ec52b09665e3410e418d831a0cca212c98523a10aa6154842481cf0aa4073442185521baa07bc42101ed05ce0b980f68e2f0aa4558416182c203da337c66f01ed027604e80f6827704ec07b47038efe03da23bc47701ed01fe03f80f687b30f6407b441b883603da235c2a908d51ba6154960487cb0aa41f24295852a03da316c2a90c590e3e154838e83f70aa40fd46e785522922371cced01ed104620880f68dbf358407b41a5834a03da196c32d01ed1b2eaa280f68d3b0aa44e7468b97a203da32dca6b01ed19661548a3a8ca70aa4464465185524412327c2a91795192e15492488c870aa45eb46218552502230dcf0901ed184e4ed80f68baf0aa494043d585520f522e9c2a90fe5115e15484568b9f0aa470745b3aa8e03da2d7c2a90c9d15fe74680f68af7340c07b429d85520a722bac2a9146515ce154865287970f2c07b4571a9d203da1d9c3b301ed15be15496068ad70aa4935455385524bba2a1d3a901ed04a615481288a670aa491b452d855248c2293d1f501ed0ce619c80f68a3b1c6407b451b8e2e03da10bc21701ed1466154925285a70b4c07b429b853603da14cc29901ed0a8615080f689f30aa493f421f8552087a277c72501ed0a9e15482a685bb0b7407b44eb8e5603da273c72901ed086610c80f685ab0b5407b44db8d1603da25cc72d01ed12a60aa936a894f554c3db966e89335b8407b4497acd603da245ce0501ed11be163904688db33ec67f810918bd11a603f81eb07c9119603f81ef07c9108e03f92810845114634d8a7e88870b1c7f84433886610e616282ad1eb110ce16282ad202a05747f14425a20a2ba2211c07f24d6108c29682b0884701fc93591ea873b108c16282c7207a412c2ad8fe6872b2af41ce8395055e420c2ad913c873b0b141ce4423872a0b24843917d0ab6464a1adc6fb0495005e00b835a8287005c0a140df802e037a0b4c01702d1024e00b80928843005c7244173802e05ca04ec0170139037600b80dc8837005c2194193802e064a20ac0171ac5104600b8c24865b005c1964409802e1fe21f8c01726810f8e00b8f38829f005c0a743df802e2a1a1eec0172eed0f5e00b83e2879f005cab4405b802e016a1e6c017261d0f2e00b8be0876f005c9bb43b5802e5b8a1d9c0172d95054600b81508733005c9f14117802e045a02ec01700b90e4600b87d486ff005c3654377802e4d2a1b9c01712610d9e00b92d286c3005c9384355802e490a1a9c01723fd0d3600b84a68673005c8ee424b802e196a015c0170055087600b85370aa214720fbc6c1049504960fb8c4d256e181c03f80f7043a21042c593e1036e06cc2fa92972caa4bbc46481248667005c5bf42eb99aa002476340ed80fe03b214bc29701ed0b36166911520160b4489242cd859a15fc8ca42cd859a0b2c82642d985d6326216bc2e10201014602896ad05ae143c5c642d7ad5a2e2214fc72301ed09562da83c7157d086e3fd895483e329e407b41df8fea2552012c25503be37d40128bf92d1207a40f84025804a370c10d8dfd053e37ec9ea87a92c924a0c6d9429f804a0a7c6e1402583be) (q (ReplayFast.packedGroup 6 0x1fc774842107560f640ce84b707ca079c07688032d85024e3298803221900861ea80e3004256f420981410022259a010c07f221a038c03f83d50dea03bc69383e50ce619ec1a685751dd20f640d581e708d2081c401840d00420a9ca96811905fe0a2c04f809327850bfe03f802505fe33fa05dc34f074100860088021017626ac09c40ef907e03b2071c0e3084601fc886807f084603ba1ecd489291606d42f7865287ab0f5403f880713950f5603f87c300fe0eac3218af1072a06dc0f58b42878b0abc162913c87530ab480c4371a03a0ab4818435186a20ab4818876d20690d46810876d20390d3e15f8ee6869b01fc5cc90fd0fb24434207831d863a0b146b3431da04e0afc7fd431b857e3ffa155c41f227d0a160718422850314246ed425594362c6a0f0c1e10a1a145c6f241e19b9e143c6e541c9a1ae42841a890da838301240db41bd8b1e164c039415f836e06cc021835282a7014454c41438cfe012410f41418dea0f52077c40f056903464b3829d0022522c32840cf81ce0eaa02bc0ef01a2033c02b8dc5011a2754643405781de034406781ed03aa07946e08c8700ae371209dc50726cd03be14080d181a22bdc06781e1167503460678b3b2cf6033c59d883f01a22cfc3908f7d2aa903465a580d1168a17ec0678b3b107e2d2446381092a222ce2068c0cf1676210c35481ef0832105c1ed8990819f057c06887e7169626b44d883fd01de06bc57b866b169216d43de810902762cfc2fd8153118e24d449b8b39244a3d7c0e0871d0d82067c9ce8817019a1cc44bc811f0bc21fa45a1855f286606f4215842d167a050498280cf168104ee0af80d101de06bc57b81c9169204243f38b4b0e4204ec1ac92eb168617e44638b39273a114c8f5413b821234b412a40ef81a21f9c5a5815f15c22d241b482ab167e1c840778b391bda2a3497485f90a060ec45a18bff027503be06882ab167e1c845708b4906d21f9c5a587bd050a057c2db81c912b60fa497e86eb23d602d43d487df131247148e88b4301de050a155c0d115c20aac5a483690fce2d2c3de82850332057c2db81c912b617ec0a98ded126a24e459c890d12860fa497e86eb2a5a29ec3f180cd063a1ea435391eb0f161df417083f109fa1f3c352844f16810aae0688ae102be1f9c5a58b490f7a0da41558b3f0bf6054c6f689391672250c2629282855703445a487e716963b840b0961316710a160688ae102be1f9c5a58af72ee62d2210ecc9703c704246ff41dd805206d20e4c1c90fce057c0688b4b166e2d241e2836d063216d41af88e72a062bdc20387a9035e0afc1d8899115c22ce421287f507da47ac5a193030c8644020e4c7e702be03440f181dd03c607243f3815f01a2256c2818b4b16920f1418c85b506be0db44888af72a061a9c8f8829f0f521e445a0880f0e9e141c2f883770af62cfa0f1c0d1166d072610e81e3039108760af80d10a062e6c09d87ad09de1e945ff924a83c703440af87e703bb2d2c5a483191516261457b81af15c107260af87e71b4a368c5468d930dbe122c2b88c8329ea3dea0afc15f01a22d120afc7e729960d140a2865e826b1bf4abd816281a3078ca4587e701a237fc4ea8c95068a37dc1558bfb03c607746ef8c09126a070406683c725420fac4ce88190e620ea418d811f0fc25d3c6a240d18556078c0cf87e701a204d45988bf72e6237e209ac9d50fce195a068c2ab03c6067c4ea87e707fa256c2da8fd5192e2eb427687bd01a2323c2a88135191214f444a85c129a2322c2fd8615127226144a18c8314f61f8c3d486a7247e1aac3a3811f025e10ec0e48075094a34cc2cd845b0c6904d64ea83fd1faa0aac27680d1191e2eb43f38c9703c6057c4c281351905057e4ad8a8b0f7e142c645821d191904d64ea83fd1faa034464787e7192e1ef41558bad0b6a078c4ad87dd026a057c53d87e30f521a9c35a928323d6317c3be93eb07e1057e4ea83fd1faa26248e28a8b284a142c646413593aa0ff47ea80d1191e078c3ee87f51a7e15441558bad0fce325c2da819f12b6163c2d1859b02be58f462f813523d61ea4a468989238a2a2c1a685030d321b8209ac59b0b46163c3ee855112b61c8414f83f10e2e1a6422f86a3050a1bf409a40d1855627541fe8fd5175a1f9c64b87bd0b6a078c4ad85590bf2474421289371272320c484894314f61f8c3d486a70fea4a0c8f5874726061df437f83f1191603442ca859b08b6117cb1e8c792ab24fd219dc1b70c9e0ad2155c1e3033e07940d941e393aa1f9c4ad81e306e2005c1558c950bc637da155c9d50fce078c4ad834f06e20aacb2e81e5002e1fe44ca8c91191e17e438c833a8557325c2ee8dfe83c727543f381e3055637e4a65865e8557078c3f389d5192e0ff47ea8dfe83c727541a287f903c62fdc64896491bed078e3fc89d52cba11fc5d681e3191e17e441641e393aa1fb464a81e312ba2a342fd83b10a06322c27783d9055511fe3fc83fd1faa231c48f85fb0a0611fc2638dde88ff1f9c2f1434f93aa0ff423f865b069e2eb47ea8bfa869f196c3f383fd12b6005c0f2834f011a178a32dc47f0cb627545fb8c910bba37da32dc7e7068a0dc45fe434f88fe27543f3895b192e317c5d68345002e324464782fd0cb60d3c0db8c8b129a322232bcc97068a324223fc15b0ff2) (ReplayFast.packedGroup 6 0x9f48ad855f82ba04a4843455589fe40cc07f8fb7005e0944062906b05620b741a380570aaa27d4233824304fa456c2af93868aab218c427870c89ff0d1c062855502090d1e1a382b0885714441844347a196462c27f8fb7018a41ac3199277117a094c07f918520660b741a38777061219c48be86850856456c2afc40305ce45ca27fc0c520d618cc45788671152213c129903305ba00bc0558ac31666119c8be924f018712fc06140c58abe0312189c25100aa0c4a062d0cb01f23edc819802f05624614062917d08e6162a062d0cb01f23edc819802f05620314233858a818b0ac42be90cb05620b7492784bf206603e47db918509fe1dbc01782511bc603122c5c2e105d244c48c88251062915f617491908af71a5442291e11042203a2afc0fd2195155e07f90ca8aab1d0416e40c5818a0c24003976f11811516122827d04de462c8988449048d14b6177906a8a23462c01a8de322f911262338475089245f2286c25109fd142e1278331158114264729437240913fe170913089fb0b8c89844f385ba1e1c88644cf899e4e22277c553100e4432267c2bf058a4002264c95b0495131e6518e4d1c9e5dcc60843c5878a2c52207c77702ed0ede20783f086af1544a1d9311030e170c1db85a684af0d9c2d3424984ae0922132c72d06ad0926124826515963e12132c2650e65131628383972a0110be13d842e81df0d9c07744bb815611fa257cc2123761dac8dc447f80721ce20e8c60d033212bc0e840df8a5a1c92058d3cf25560ff404384bf0c1e197c0588009175a13b431b85bd0f7a05dc02b84bf2d0207b46378c8901be1f8c2898ae51cf6250c86b818913e502c60bb83fd097e183c955865f010e2fec64a83c70c6e5a040f68dd301be144c6f88ae50852433c86b83e70a5236d40c780b088d31b246ef4461860205da11fc499047d114e2c8944c889f0b7437381ed089d114621d8086889f10ec04381c10887549c0db443b83de0fc2216c2c5209110ae13d86e8884b210c01244238f6a1edc125441f858a3d8220bc78d0a910ffe8c5876d23210dc659a837086a30d44157876d058a45121e6c23307990fc603f8ab700fe0fc415a81b32a0e06743c143f187e2432c1628ff087e30fc4168844287e30b247f643e395e222d492543cdabfe0a22088c3ab05ba01fc1e68841004206cc0f581d7013e2d140888af683c307840bb43cd8bea17a42f783a50ca50e1e022874c86fb0a641da42638b6e1cea12bc24904c6095a1abcfa704be3e120e7c4ff0baa073a192c2e9032508be2a8822e863f180c6208109176901b605b806d063d0b661b3883083eb20c44c68324839300bc03c417984e611420bbc057004905be0b7904d058e40e20b7c2c9058a4652064c791019200920b1c27d0c9504360ce84bb135503be0fa882880e7054439a40058fde001458c838306f605bc0bb93cd29520fd4403816305c61cd444682d905b5001608688070562043440387ef06ae001417282e929521fdc1be81330f72545433a873e800b0434403800504fa0b72002c95b021a201c1ab8833106a00141be841505ba0fd44ad8553009248740778734800b0d5c4ad817902de05dc099812b02620a1c2a9914b2f2a1ca41b980730e1e5adca16866f0862001426781c886af0d5c16e42f385ee4934179417d85ca0ba4623410d92b61fbc9e6837d02ee05f40b7860b29ce04cc0958131079a19ecaab87b908120d9c2aa83bb254e169c0fa87610f8612e48a58373021a55cc1f892172f710d5e1378b18868705441ab423f8ae253d4a4541e98d9612e49f6418d800e3032043c1e9010e06340d994ef03361a4c4ad8131024106360f481b3031a07a42fa819f033a06dc22b8420831b021c2e381e90c4a295cbad86072296063411f8417026204ac0b7895b00560fc40d985ef06860ffa11fc8b5036612e477f81b726920b742b4924a831b07a41c3823f031a22d425c924b1dfd0e1e16e84b9031b4c34307863680e7256c098812b070e0dcc03996b707e233f477f408792b65a240c6880703d2171c37182dd010e1c420c6c18d0dc50cee1808b3a831b105c09885c703d200641f18075031a37440438e7714ae18949d9811f047e00940d9833b269212e437c8cff19e633e44788cf4883347ac014441783d206da208c203040e058a1f8c01b08c204342a2416da3de20ac3778366824b203c40583f11089037e34b85bf0aa2256c30381252da2483411f957701be0e4489d8019106a1044a8383fb082e108400d82dd2ae604841e5816c882f55cc2be441192b60e4400d8125082255dc11f8d390706020c0904413900e0b72208c411028a321a208c5bf082236ec94c8b3a8823183c333440b906a539a1e2cb130a222c6a1d4c3c5075103be077815087db18fc15343eb899257f427943e98fea174a1edc1452996183c570861d068a1e5c6f043d5881639fa1a7c3ff03690a9610382a50e5509b68f585532915095e12b826d1f050d3636e8e96862f0e147e942ff95c204f409f8af8817702ec16283a0851715442ab94a681db0a2c2a880ed0d0a08ba156c2df05610a2e0768de30aa22bc42f684da8283050477782c71de5050616287d281df0a6415840ed8bde06d410185ed0aaa15442ca858b00920c5c2518bf50cf214643dc8411101d038e09182af055a3bba04fc0210e2a))))) (q (q (q (ReplayFast.packedGroup 6 0xd45888b1b162a17ec2db861512724a24632822d09f900d63538fb70002464410c84490a8a2b0c2968288802700048c88079097e004c23380532066000c4379233245e21940618035222203ac0fc815d1f6e08ac123906b05de44c20aec079018e44c43468d9b00f2084c8ad95d3153a41ac0e3917281d7080c233815b00fa3edc0ba804501120d52061c05300f2030c0fc80d784d609a40bf8fb6818701e40e980a385ba09ac1298fb7018e44c2029c053000246448ca918b002612fc03c9033000621bc91780a31a56209c4109173101e030c0da82b1000a0b8c174915b226203ac83540c3a86e123c74040a38f022c7458d881d24ae2d0c8e8893b12de1de4281850f26c22c5a029c001232246548c58245103a1e0493986770c3500d601c939e805b00e471380028027465400091910026462c3c0857a802700b4009906a805b12fc000919120660ac4001886f245e18cc27e401380020cfc8c8400180a600b40008035230a004c16e873100f21e443c9856f04e63edc29990330e8a27648be4053806a46143b7802d00260b7403c8b1d04e209bc13982311f6e456c0b1918a805b000401a918500260b74898876f005a014c7db8221014645cc201915b04fa1442051c0a3226200d48c2801320d627ac055903280a744c40168035230a1dbc00082dd008a15bc13d918b22b6014c8b980a3044e41aa051c2e50561014e201850a805b0b74000853322fa00d48c2876f00261cc403c8b1d0f2215742b7821f1f6e00b42398314800300040299130800340cc01a918500261dbc18488c1117e48bc42795cf0002001c06040538fe640cc01a918500260b74398807920d602ac274875b2262014c7db876f06122dbc3f240538406011413880a2806b05748ad801300a601e406b8b11080645cc158803505be44c201ac15d22b6004c029807901ae2c448ca81a7163a1e348c580c31f6e40cc01782dd00aa00d4189917d06ba14cc51041a781863edc819802f056205748ad801300a601e406b8b11080645cc18082df05ca44c48358acd120e08a206bc05300f22cec0ae915b2196014c0618fb70a06004c16e873108065b948b981a707fe0c041399131159a015445488af109e219c81980790e1a0724835815b01ad069e0ae915b080645cc28190cb2dca465402980c31f6e004c16e8079034e1e341399131159a01544578867206607240ad835d07e607e20d3c15d22b6100c8b980c3055a0a220aec0c31f6e004c16e873102ba09f413783ff22622b3493b88bd0855057686585032dba004c03c805316220d64865850305ba1cc458d815d03f22b840cc85b70c322504476840707760e049b881a705ea06b458782970bae47aa0d6c3c118962c820d3c33d05c2235489b8b0e82bb004c03c90cb03a603563ff8af280a7432c06a805307fa030c7db801304421fcc89840d5a32a0edc8ad81ad00fe030c7db82dd0e6201e41ff86790abe2b82029c1ef232a10341db915b035a01fc1fe80c31f6e004c16e873100f241ac570815d210e01242a991932066014c18683ff0cf2087c13982fa80a702ac0618fb700a646540098079118222f40d3886510ea0ee456180d52316119c2728416835b079c1f840c38562004c16e81ad20660b3c898868f04ce080483595d3015622a442780c2840301e40308200859f0b7402280130e6201e4138970f05da119c248918b07fe45f433195db126623141844267835a40cc13388a9109e0b3c83580ab01850b3e16e81ad04ce49dc45e915b008a004c398807900c20b948b98403060e0ffc13f960284cf1a3c8ad8013153a57648b982e520d506b616e80450ade462c34481ad04f609c48ad9131044e41ac13391930772252c93b8a9d1981099e16e80450b9d089e16e8633116224cc1dc85cf232506b66e482dc81870b740608003007612fcadb917c80270b740098fb7035a456c13480c2835b0b740098fb7085e0b74113906b00263edc0d6873100f219e48c583ff2b6a44c403282018426432a0d6c2451b91004e113906b20660ac412282dd00a6099c1358251005e456c8c591310cf21a6c16f833709f2421c122822720d640cc05582dd04061cc403f82970536092c0d6833d002506b68b980791362454c1008113035a21dc06981b907d61fdc9374227844e3edc28682b0848719e402b86d0844f0b7415882e12262094c061417f82fe456a0e5c38523f106a60f790ca818b119c67e40a38e262c5a03cc2dd014644c403c825104a63edc061c741231501e6062906b00b201e48c895d9115222bc427886710f205dc3b791850aae3edc8c280c520d6015c8198101015600bc56196dd01aa119c27280c30a81028e05181772066031483580792322015c3b783ff230a09cc0e5846709363edc32582ce814701e402b80a302f20ffa051c24500ae06a40e5918b04d609a47db915b0d26028a0d4c2b105be45cc03c80c500ae3f440d485571f6e09ac0bc918a83530ac403c9191018a41ac02b9185020e13a40f58e8905fa0a5c4558e5d077e33420b1cda108f2058c1af836318260c320b1cc810d7e0d740d4407980f244c417182b080f3432c1a380c520d6016427f80ff05ba0ac47db82510aaa01e44309277044e0b9c8b9833102c6456a03cc555068e13fc16e8679206603fc7db802f04a20314835805900ae27d403c84670486) (q (ReplayFast.packedGroup 6 0x8453a42cd804236ea161c0211cfd0aee0108e8a856f00846de42ad804232ca154c021184d0a3e0108e90850b008467842758042318a139c021180109c60108c2c84cf00846d3425d80420e0a12cc021167509560108dbe84a700845f6425180423712127c0211089091e0108cb8845b008465b422b8042326a113c021196908860108cba843b0084643421b80422ec2109c02107f508060108e9a83eb00846e341ef804238520f5c0211d290656010806300de052c0ca41e79bc60b720f1cde30755075e21c8f5b1f3609647dc41d597921b6a0e4c55101da492a0e3c19b033e47e204bc097010d026e04d8086835327b420588350cf610220d3c29b0845064ea23808682c70c3c15b4087810e2cf2046c16d0269021e0468c891036021a046c08d0352058c5a781931b9e2cc470d4193804202340b18b4f1faa386a0b1c1a902c60c646e94163810e373cbad81b90326058c6e980210352373c043898700120de45bd8b5d076206b20b1c1631b9d064e0e38dce82c7021c10d8162811b0234043c0871ba903d61df8722811b4f3c59e8021011a373c6448fd51ba502369018b3c810f064c6d48021034e373c59e87ab010e06a407a89571ba61ef404696871332250c0ea827514125b5c353885b0366066c1e7812103821e3a0d3c1a90c1e069a0c9c1a9034e008404380f5273a047c0d481d50392374c0c98c8883ab03d496c41c98c1e071e13a87ab15c103d60d48dd301ea07b459e41ad906a0a520d4c0211b71058e1f78835081627b433d8162834f374c07ac1a701ea17742788c8881eb008407a881302ee1d944228dcf19120424a9583c706da16d43d49401291903d60d381770042074c38088130eca211407a87651b9e372c2a48a22834f00840d388131b9e06a40d681f92a0e131a0d6c1a9034e05dc5ae8301091506a60108dcf1faa069c64481d52ec5069e5f78dcf2d0e2a344cc89430f7a103cb6b4193878e0a3a0c1c0211fa905fe23a903082db0a641d5416b86a61c6a0a6c2e3051104460108dc081d700846ca40df829a051c19340d781d6035c00040c7878e37e45e783c703c6541a052c0a508264432052c0210d06154c4ad80a5018e1c5c2c685910222201c42287b51a26037a088c3d902dd031e2a980a50b9e0044063948b0551031e6f180a50d06201c27080df0f7200843d0884507de2f8a052c39f1395027e0b581b480ff15042f9872f0a01008605280210222031c1f881ef013e067ca96402182da008403f80a50e2a11941d5407f813e01fc0cf81b509de4a0a0b6c07f059a029621d80a482c71fec0b640a5813e01fc0cf80a504d9057616282c90001029603f829d0369027e04f83f103ce057400e80a502c62fda0aec07f014a0a141f881e717ee058c34e8011009205720b1c3f103ae029441b8df71b625c6c648415d8d3a0aa40228432814b029403f89cb014a01fc15480110d3a443204fc09f05b902961f881d703d6079c41b80a4823b00043b980d281d703ac164902e81d70b443bf40d7858a410a06ac80f0aa606d2069c2c92061031e20683f0818712dc7354079986e01e2060c1830c51029610e8ae115ee2ce4051d649169101f641a862680f30d9c62340738cca093422640598b86294a029c3f500e500be02c82c2802700ac1a981f5023900060098001005e004c02983fd010e000403c83da80a700043b2801300f22cec2129194800300048c8805305ce0ac2029c013081645cc0098079004a014c86581d907d6067c19d852680a706a4009402f90724652009c2b100f2004c8ca83f1081a45cc1db915b00fe0ff400091910df60ba4171906b2262016412783312bae22b445788e310f22d1401780d307a202a41c282a6805f00048c8801305d241ac8ca83f1081a45cc1fe83b722b60b8c898824f0662575c45688d702120dba009d0cb00f22cec009800123220c040178753004900be8ca80571089004e02981d3005e09148ca807d002600048c880a3231620740528fb704a209748988179222102968c9807905f20294acc918508ce45f433685612065028e03c80a280fb00048c880790f02462c135825304be035c7db9131018e4442029c02f232a00048c8807903f2014c3c080d72315014e03c802f16760c0c012402f80264654000919100f200bc02991850f0a151c03e8b1116362bcc58a8b1d0fb624d438e8761164101f603c8001232246540098053230a00d48358785005e07e42a5846702b6026c7db807d10c6213c386903280a701e401781f90026465400091910a06014c0b2825500a2260c3b08d2a80a701e401781f90026465400091910f02462c02983c50f46111cb60917d16861d24238873d15fe2dec5c0951b0dda0ca45be4053800246448ca878123161d9403c81f902b6119c02980c11636216404d8c811f6d0306233815b00f2571c04d8fb71902042458185071601014e0fc890301aa2c6a017c1d3005d00d63c2953c805f01e4017819905ba031c89880450562104481981b90002464401a827f2316014c174906a80a702ac02c8f130c6500d697c82bb032500be16e8079061640cc7db802f0002464401a886f0e1a030483580ad05d2450a01ac01310ca012408f8fb7206601e4570919500024644158803523161e0494f82732262091c233854b02ca461201ac865245e3edc000919100f2) (ReplayFast.packedGroup 6 0x194426b821f03920e82068c0d1003a08541d08ee909aa0936401846a842b015c00e824d2b2a200c1d08ee90ca6093c1f782a32916067ca6982150b5d093637a861f07c908f611e8ed71db23d6c1608f87003a200c0618652847b19cc37a8035047a021c1268105016a0ba432882a504ae007412784f50069095e11e8087006a1bd41268105016a1944074825709e61b342b54257834a1bf47a2821e849b19cc3c485311a4d08f633986f5006a119c11e81050f12349c25f801d1006093436c86cf048a1a5434d875d0c16194c77b8eef1e82017c78c424d8dea1e243398d270a6a093a124c4d7043d08f601a823d021602d4328867305d20a940f6834e847b00d437a80fd07c9087eb1e80c31dd1083eb1e82a683bf14bc04341d5a722021a0bec76b0ee646320bdc2c91eb5050e082833d0cfa16643be80b50ca203a41f488070dfa050c914948a8287041419e80b50ca21bd44ad845303aa092c3d3838f09f20e9477485f6820f3a6492582dc8203041c01a407f85ca0eaa033d571006901660db8059038206cc2fa8b19253a203a032c95b024200d202cc1b302860b7427383ab0dea150c0ef92d912b606dc02c820500c2018c01a80e107220ccc253824f04ba1e5411e406386ce05f2030c101006901660d9814305ba139c1d586f506f6150c2f785e903be256c0db804306a60184031806700ca0d9c148817b0886088c02c8107181e01fa032c1b312b606dc021835300ca050c16e854303be17a42f784a7049e083c1e582910622159c221420f85ea2dc468c828483bf06cc0a181df05ba083c273821e847b15e468c8312843f06cc0db804305ba066c228844314fa16fc31884b9082614e48e4420f8366050c0ef83ab08a205140db8205041e00d408596810a7e097436b8d3904920c4a107c4770069081616b803483bf06dc0e08b192536070422886852cde110a0a1c19f033a06dc21081c10286087c1f682b083a31a341268798835f093c0d4c7ef101d06963c386730fe105963ba876b230d052e7dc917f08ea4632091c4a1040a021a06dc53d010d014631883e2806b00d4a8380511691030e3fa84572915014601a87f5033e01442288ae104b216f406180db0c2612e40da84db0c3e138c08f8bff0f52109c5a18563123a1b0431c89812009036e061805108a22b8401a81df035209641b485bd0c1e015c01281d90fea08f43de8283093215c41dd82ff0ec60c3c19a88cf11a225fc4cc92ca8187015c1bc405180a20daa051c3632505014612c80350fea05dc18081a4806b00d457080c32036028c0288295169209641b58af7168a05dc59f92e106061f6c5a180db161a24dc49c83751d1e1b044808441010d030e051803515c20a545a4811f02662d0c0618259035e2bdc5a28177167e50cc181808701b6535c58640c3806a2b8414a80c31691028e01a8ae1052a2d2405180c383a60daa051c0a3006a2b84028895b00e21fbc30592e1018606cc25c84db0bde17cc77f81b709be555c67e8437090a123412b40c38032003c04f83ab0e9a173c407409f8ca202361539557101d0146046803515c2256c7388050811b00d45708149052a0dac5a4405182960d4c04f81b2806b074414a80a3041e20cc1b680c3006a1604028403581460db414a820f1066030c01a85810a8d00d601a8b4902b609641b4808d13224562046c03506da2d240ad80a304b20da459c899122720e241fc9160806b0234061836d0332028c14a820f10662ce43f783f702aa1ae49f48a5905d200d4076816502450236051860b0fde0db40cc8b3903a20fe414a820f1066030c2c080510a8e048c2fb808d0a8e014415e412382463d2c1c48f3a83a3030c1b6819901461fbc305858107f21bf40e885f70b2e05f2061c38106f6028c3f7838109b60db40cc81b512b6182c0248683045e030c1cc836707060c941fc8c4687070e0425c82b08703028c14a820f10660de6012830104b10db65a4815b052a028c107883304b20da42de8b390fde07e41b680251cb62c1418081b30972136c0db8eff286e1ea408f85690a060de21b6cb49052a028c107883304b22ce442c836d160e50fc5c7436d967e0a545a4885904b22ce428a80f515ed0a561b680a2841f2d240ad825906d2028c3f7880b0f52539c59c895b041e0ec45a28177052a0cb459f87310bf6145426280f51682160457b420fa2be264410781f92199028e5a48b3904b211841c08b4b014609641c1836302c10e0e6f685fb167d0e065a280a381462d2a1bdc4b905b9028e1bd8b3908a2028c570437b86f6076457b437b86f64aac57b437b88a22b8412c8b4906d25a5c96c8213132242e21bcd39b16850dbe22c808686d70dac5a2436d92b606a21a7c057069d0d8e02b824e86bf1ac40bb434f849e00720d4c34f03510d662e28086869f09641f78d9715ee2d241ac83f5069d0d6602b860f16ca0c0400481ad16bd0d3e2288ae12e7627b21a6c2e907550d1e55d82b0867f171424e433d867e1e42010c021069d0bce01082f2800b008400241258042049219dc0211ce90cde01083d4865300841a6432780421b5218ac0210e6d0c4e010862e81830084060424180420902186c02109610c2e01084828613008418542fd8042174217dc0212c2d0be6010888485eb00841bd41f9804207e2176c02113bd0b460108e16859f))) (q (ReplayFast.packedGroup 6 0x1c842918134807b349c26b864502325db41274037804619fc01b81d7006e008c01e89cb013e14c429e9594807b00dc01e853d038900f601188070002023401b80ed0cfe048404f85310a4a565469387c906e210e455e92670322378c0f183a913aa06ac1ca803d11ee4a3c6ec86610f661ec475087d70a9e1e6c17589d11999027e01b84a1084e027a046c1ed024100de0118037070e008c01f83712b2a0004046878b085900de011803f010e082c05a847108ea030c06a8037087256543c582c51ec903561c380228187008c1c38000816b008c1c3809f804600fc6f1800107525654046878b058a4102046c0230dea041405a80c3054d008e090808d010e008c16e815d1bc605f40bd4023811a021c09081ed05ba0ac4136816f0046378c2b7817f01ae03f43c68541035e18aca2492230239023609081ed05ba0ac4136816f03c6023429e824f0fde03540ce809e811b0b740f181e70ade09b41588105016a0fa404641e7824207b40f281e705620b74136816f049e1fbc06a819d0c8e221c4c88241164d079e16e853d067a041404c8dc882fb11c423a80d701fe05f400041e38b821c5a090c95b056a01640d981c103360f3c09041d781321ba2092c0e90a4a04920e2cde30941060e0c1817701a20a020d0cc47049d060e0688de4824b15cc32c857508b2481c27d86210c5a1d842f8867d0cf60cfc092415d82ba11bc818417f800205ec239817d858e107a0bdc15d207a0b1c81641658a42021a0a5c29b0755050622e875f293e2642083d0031fb218cc7fb40d38ef6319c0848d3681a305dc28a8d04814b17240434079934a3e02029d0e10eee439a022c26504d2299c12d8f8e804f17e448d4023804600fc06987ab004e14dc93a8e99163206ba01fc02709b219fc0b280fd01a614dc298804504061eac029819d033e06ac3c1807908fa03440528087097e00047ad8f9b1f623dac7bb851d049e000c01d81a1015a21ac0a592470d3e209c01f94f104963eec3d0839281a3034400084b881a303441d484b881a3021c23e847506e212e2052c439097101e6029819f033a1e0c0b2802701fa034c3d5853705e5014e01180d10369008e01385370f56008c0528045000205940f280d30a62021c6f1814109aa1d3414e8a41036a17bc2f4819f049a10e41d4839508ea0dc413e802f88660aa41d88c168047009c0b280fd03ca034c3d585370a62021c022820313aa086410b802f036a008ca4583550322066c1278233037a1a2c029817d05a6041c92f87b500f20eec0bd802482fb39cc37b417b82f632446418bad0b9a24e44a19749192905ee0bd8bf7269e224c4a18d9f2e9237da029c05323f212e49a4417b8b9a060c49a9225269e2fea017c4b9004e059407e81e501a614dc28f8531008a1eac2d9824f05620a64345828b042e086410184bf06ce00a4017802b076a045430585cb035e12b450f8005051100be409824526ca08cc2ac88f5035e2644120921319fa0a2434a805f02f23f74806902b0ed600ba0bcc00310de48bc91d884d1f46449c566916480bf44ac8b790671f52017c8144165808a080c0d981c103360482094cf7520ea11d483f40d381a60582091c4af02ed039e007863d08c64a6c384823b13220a22069c7ab004e14dc0b780a5053a5612068c67f2909009e0138771004e1f1c322402780ae1eac068897b286e06d426f84b501a606cc02281e5009a1a1408282b1035e33f42b4813905d20b9407382fd0f3e114c01385fe81cf20c412740d3808a041406882b105d20d1c3aa802481a312e4026874c808b080c02280d1079e4a7410180d1079e29ba068c045040606cc0da80ff01a2259c27184df24ea12dc04c8083076a492a068c2b1036a0a7425c40118946021a000c0d1000205ec0738011010e048c0b780d305921e340bf902c81a700440918129006a0344073816f02821504043800102f60b741588165036e03f4b7c80d32892488c315826d023b3e3415340d38002034c23a811c82cb04a4068816f05ba154c0d74141814a06ba094c0d1089e00d2091c011010e039c068800102f6035c239811d859240b2008c0d105ba039c00881230cf2047436684f8823b034401a8011020a0ac400082e902ca0092008c0350a7a009406882dd0022192c08e401181a20b74008827d0239004606880010e0a00d429e801d0a620ac429286fd01ce00440a6817c8023050416e82b10cf204a428c82fb002210f46ec839d2aae083a073c1e701a303441d580e703ae58840eb808701a205e41b8823d08ea07120ebc0d102f20dc407383ab0cfe00d429881fb06a205da0bcc0e701a200d40f180e70f1200d40eb853b003a03441d5817905e5075e07380d1006a075c0f1c0fd156d075e06880e70f120eac23e828d05ed039e06883ab1bc6039c06883ab053a1912073c21501a20eac33f895b03c6039c0eb86f106ee021c3618d2683af0aac11e8473038b3d6c1578f9a81cf085431680d10556078c0738087038a09140eb8473047b40b4157913c838b039c10a80d1075619fc02b86590da5039e06883ab01ce08f40f182150c5a00d408580d1055604141d5867f01c61f244ad8c9d1a4e1bcca2385f7003a0714403850500920e5462981ed13160baa11ec03501c2041210ac12303c7078c068c0350dea08f402b80d10246041433e80b51a4e) (q (ReplayFast.packedGroup 6 0x3641bb85050dfa0ac2037c8112caa043c0da4069a49e121401e8051002600fc4c8804d15e2080c03482fd035e088c087815706a901a6927848500a2004c01f89910d0a49d4101853d0f0a1b141bb880f021e0c2201ec04d00262bc4197803f249e1704017859b0bce17a4252880f101a043c17d81b10a7a00f2028d24f2d0200d200cc60f1bc218ec65782f91cdd004e5788019249e004c93a86850406000436387b504960ce414d82b08033004c1cd8685249e2bc4101802f0002314c93a86cd0d8e03dc1bb82fb101e146c02e801906ce093c0288069035626aa034c0010a3602dc25e80f3016e0f7a00cc04d24ea493c366868515e2080c00086c701ee0bec1bb8c530b82072424980a7022a00ac05b850480271a1457882030002004c07b802f046a49d2009c02f003249d4403828900260ac4170805c802700bc00c927505122bc408782030d0a0134927803f090a004c101808b00d2182c111806f06a9022e30f81b680d3093c29e83088027004c1444053a2d21dac3b9916a80271a84211859d0b4a200408680130fa208dc1a5816a8027167408686a10b4a0004411882504660274009401984061a14026924f005e00642298053101e0ddc35082892535014e10180010a360a7c1b3824f008f14ec01a401995e201343428c530406493c017800100a60a7c40182fb00d2121411181150032187c0238060803300bc0268af1249e1a1462980531006000414f82fb003201a600085c104061b6c252841b08ba0464015819d135602dc02ec10500690066000829f15e201346298203249e121411181150032011e034804700550066578924f090a088c00082d3053e0134101803f005e018402e802f15e2493c2e0936918a600fc1018001035626ac93a957b0512006404683490472106a02ece7d03f202f40a7405398a6080c40785e70fde0ddc22d8223022a116c11185c10db60d8c30f806100d2017201fc02f009a0724578924f0d0a00fc0298c530f6a0c842e082030116062c534859f028e00ac158800118da0a84400856506fe0a2434f8122811700fc04585e90369022e0178203009a0724578924f064200fc629805301161d0c137809305621ed42e0896d01661bec266809e816700bc101804d03922bc49278321007e314c029808b0e8609bc04980c90246187c1b1409385620004a7380930c161bec411809f8302108a049c1a708b61f2c352408b95e2493c101816880bb0ac40d1806080a7314c3da83210406000428d880506720dfc22d8053030e2144096943b030a0184015826f016613dc352405398a61ed4101800106721704190851b06fe116c402880705a60a7c4b6846700a609bc0b880910116522c02e40918c161f2c2d3408b83b600d202ec21312463f0c8cf903b146a44d2029c96d031629a4144814901be1d9c75a869f0426248c012919f0eda4682023c117016e00da01fc13315e100de40582fb135500be0178047088e022401b81750256256c8a5802a806f00bc02384470112256c1aa402f806e00bc16e40378572122424880470002197428d802f2b32256c02e8807021e108c02980370482022a01bd3c912b617042a88001053e0f2c254803701320374193818322cd00de9e4895b0aa200fc0fc803680a7201c9e480010a36256c211868708ce17042a8825d1322091404c84a903f242748408053041a439a02ec05d0122026412e409192b600044c883cb053e00fc111816d02a1017602e80350b820904042800124be256c2a8829f076a022c40182fb18da0b52046d25f13aa0562045d16d081e459a02ec00109ce170492f895b0aa20f2c02e809901ba0c9cb40808b01ee459c25480d10f89022e4ad8001010a02642a8829f10060bec1da8c6d0fa901764ad8001079617042a8829f007e0a44111815502a201749e4880318da0eaa017c02f006901760fc8390807f181c2f285e70bd2182401e8152805f000401782d3249e011c04c87d4807b183430381f8806f0a441c8402f8562493c57880470406000493a808b06fa0d52000c0010069008e02b81ae8003015c00080cf004600bc05d8ee90126008c01780370ce6000401e910d0da21d74127403d824207cc12e8327063900be01180370ce61bd401f8d26800300dc011812103da000405d8ee9075644341ec81a5100606ac8489215099e00bc04c81e0805f008c00080bb1dd200dc09081ed221a0eac0d2880307b206ac90a86f512b619cc0828063049d000609081e5004600dc339856f04fa00fc0008de32b2a349c3e489cb01c61bcc9338807043e06ac3218395005d00de0118121006e0eac87e86f5007a021c886808d01fe1e2c048805d08ea027a048c67d09b2349a046c023006e0eac77480bb011a44344018653007a021c87e84cf08e20174048810505c203a412481430861027e00082bf058a3d5a048c03721fa00f404384cf08e2017401183ab1dd202ec88688030ca6092415c405d80ba0b1418d405da05a0b04885403d806e02ec01183ab1dd244344018653007a14c41518525026a58f201ec03d006e0eac0118ee90176443440186530546128408280e9049204d410f403d806e0eac0118ee90176443440186530546256c09080ff01f20244042805d0bee027c0f6803d0e4e049409a403d92b60eac77480bb0ca60a8c015805d0bee443437a803c813f) (ReplayFast.packedGroup 6 0x1e8406c800112b63a640d99459111a0464a7a80ff01fa0b74158868300922c640b980f10055038e07181dc809f0364027401b81b2006c027c4190219006e06c895b020216fc085802923f2013c00d83548217038c30f950682031e8408086810f7104063d087b90242294430f979481ef22ccac1405181ee01441f394f481db0b6c00a40ad81da005203bc00105a500d601a810b075500d6000805900ee042c85590c7021e3fbc0808035015a0bc4177827f04f6434485090db21760e241988808821f437c0008059021642ac8638fef006a02b413f827b2bbe436c85d9247080a22f413b410b80fe042c0bb407f8596425c7f790c700ee040401a807f00b20d3417090d12b8a437c8508401113622743479277117e2a7418390bb0eda5d82085c00105a600d486e805904fe1dd460140c786b2188a03bc24500b1016e4d483a7002900660a7805a802b0054133801900ae04fa00ccd931b6a006408b8019279e00643f782670eca00541b485bd00ee05246d880c7194a489c2fd8515126a24341fa88872a161cc465383030caa050ca09839718c203343d48585180a3aa440791c70d4e565403a962c818f00541338db106d2042400a813d1b6200643f780772a1606dc08f876904c617ec2878e5080ef006403b803f1b6101de0a48077018e005413383690b6e140c0ae80b5275600943578f97270224e4a7c85831286240408f935508f606dc2ad818080ef099c00a814900322a3c65680010fce00dc06c8025018e02d40ab80771cbe345c0e187a3019a048c1fa8415046248741d98734818f006401b87a9021e02fc08e97950a56060200cc01904cd02e60a786268033006405c8db1000236d40a781b72f2a042c08f81b30322016c0a48345004a00541b487bd0e164ad4652894311d206246548ca702aa18c200cc0b91b6200540ad814502b2006205cc015017239bc0638149195d031e1b4860f0212031cace8854817300540a48db52ee63212044c0bf025a0574127407780ee173428b86b312722404944848106c9016e1ac8166802b2fac00a84511b61009e3b0805a802b2fac00a817f12b605f408f8175004e452c6d583732866022200acbeb0c1e099c0b58d9302da005405c81b7023e009c6d540b9802a099c25f895b229606dc0b78372802b00548a5895b1b5e55dc0a3401583a6060449681330b863fe400a80b912da256c94d84230002052a0c0ce65021232a20bfc16d25c236ba0bec1b702db074c0b6417b813201820acc14f02b25e5408741718a2e05da038c95b02a605c4040807082e3054c0db813112b606cc1a9815300cd05be0d984511b6206dc08f88cd0f5205ac2f78d931b5650cc052808d1c9604aa0b5c16b12b605246d88153002e32141e183191cca1aec0d941178fce0092013c8cd004e1ea4213811682d72fac0b58db082db36d40848c8482d7015c00f41618f9a0fd41ee82310f420d0a09fc35d027e0f0c0b0814f2b3a053c0b494d91c4105a62d485bb02cf011c3114161803e36c2085c1590c62188c26f84dd06b213ac02580c2803f007c1ae810b027e0f0c18c8855023e06d40c88e391cc904fe0a48c84821700940a4801f06ba042c09f8ca5017e02d47cb8cac827f16dc7a68939195a1f049c0809314b9042e012801f0b6e0d741e1831910aa047c0da819123aa489449a8f4d0b9a024c2b680b71cad007e2db802506ba04fc085801f02ce0c0c9448939275617340a481610132317a0b0c14902d1042e03a8025021605240b081698a06143c02e80e9191905861de832b02b64eac49a89390606233c4a1928918be089464a410b877a0d7493c80f5023e140c02e80e9036a17cc08780d0806b042c01a4103820600d205ac0b5006902ce059803481b7036c01a4099813200d2042c0850069025e04b803482bb14dc01a41598a6a00d20abc51f00690556294803481fb03f401a40fb81f600d207fc0ff0069023e047803481d303a401a415383ca00d20a7c1ed0069020e041803481c3038401a4081810200d207cc0f9006905264ea8034828f04cc1ab41438bf613120a0c157032904ee23482cc817f036405f40278b56009a09ac5fb027504b6000816082570004253412580020cb2091c00106f5048600081e8823b00043b841178002186a087c0d909bd0436000857e820b00042b840f78002149a079c001067103b6000848a81c7000430940df800207c206ec0010a35036600084b881af000427340d588ce172a067c4670889030e233844a810f127c04340bd891e021a05dc491010d02de21a8086816b14c404340b38a4a021a053c487010d027e242808681330264043409d891a021a04ac495010d021604280868113022404340938b82021a046c45d010d022e22d8086802f005c01a406f88be177a036c35d0786383442a40698002126202dc001065a539a028c297075d011e0238086807f00040d6403d812a00d201bc001097206a2009c013007e2644578804d0d0a49d4137832f249e0724101802f00a200f40348485006e043c1848355036e03f40a0403780020b4c14f89910406314c02d85e50bce17a401b405b80020f2c111805b068205548a583151d5101a6000851b0b82080c36d84a501b201741bb83390846166c0368504807b004c578804d0d0a49d4197924f0b820724101802f007a01bc03486db1232)))) (q (q (ReplayFast.packedGroup 6 0x3447f88a110fe199412f847f001600e4207867d013a033c025855900ba049c845400d881e01748224003806e01dc2078207005e00ec0418099011e01fc05b825f0cca000437f8fdf20f641c447f847f100e228445180a9000e002c0579079251e21c4015800d0006413c3f581190f5e1e74832403b805e00dc12f86650202000437f840f00b203e483b8fdf20f641c447f847f100e228445188a5000e002c0579079251e21c4499800d000600ec05b87eb0f6500ee0a480f9081e0b8c8318c5f1d4201ca01bc037005e04040008077081e03f48919001223e0b8c878810700764172083c40f00ee03f401b807f81f201fa07ec037020201dc07f909b006e03fc0178077212a0b8c01b80ff000201dc07e908d00763fa207ec077006e03fc07d9050806f040400080770d4e041c0ac80250ea200dc1718061029e001427280fd08ea3d9c7ab871f1f0503f68778fff0e3e416a01bc0fd05de00da0acc10100ee103c0ac4107820201dc207810702b301748914107800201dc353802502b205741719479020e3d9c7c58f571f0600ee01d86e50451041e35388fb020e3f6482c8b3320b5041e4fa886110c649dc4278229020d057608091211f22417c803803b04d60a4a0acc0fd00ee0b8401b403f81fa00fa052c1ff08fd026e0a780628113029404440938126108c8e440898136130a02fc08900bd048e00080ec80db0f0409180f08037006c0bb400582ee0014036401f803e05da067c005019d034600280d082af0014130414d800a0c7a09dc0050275052e002833a828f1f6c0bb4143895605da0a0c5b902ed04fe00287c48273001431d4135831e05da099c005061904be002830a825b07340bb4123800a1ff2037c177000a01ba090c85302ed0476ba48176822f18440bb41158e9605da089ca6102ed043e474817680a7014c0bb410d800a5312085d4ff02ed041695a817682031db40bb40f7800a388a078c0051995039e0028de081c7001475d40df800a0b3206dc0051bb103660028cc881ab001466240d3800a3102064c00517e1031600289e4818700146cc40c1800a387a05fc51302ed02f628a817681771de40bb40b78d5e05da05ac005188502ae0028bb4814f00146ed40a3800a377a050c0051915027e3b0950b0be2064a04ec0050745025e1168095800a0b0c00481ea8123091c0f5800503720cdcb088328811b03fc02c405d85d20172008c08d0021006e3b2801a80db1d94af7401580da005200fc3850eca007a028c0510029022e0518014811308fc00a4087892e0052014c385005101be3b28d5480d7041400a406980d20052031d5070029017e941801480af1fd400a404f833e0052026c3850645003e007860b25360d541a9823905160d82007c00f046e4a6a024c08302bd011e0528097010d0116a4580148063015c21f402f805e004c0914025804a00c4023403f840a00da012c025006202ec009803f040a0eaa01fc013006202ec05e8025006f0a1c02c402580260b7401880db016a00dc33e86ff01660eac06e895b017a02ec213824f004a0d9c0228149007d011617182df034100fe4a9828701a61dec3ed8937121204d463481091a7500de00982dd0cfa03744ad83ab006e1fbc0774037802600c404e80bb013e02f405a8049029200dc491962d0182011476889530e0e01aa01bc013006202ec05e80b301fa02d40a482dd0dfe0eac2818427006e0b7c4a98287007d0126b8f948a806300c4009870305ba0eac4ad867d0dea0284067804b036e06d407e85f300ae57bc037842324be04ac2c7941a807f1dec06985fb0c2e24dc4848135099634ec4c98d3c806f447481d906f233e3f0c055841c806300c433e84d90142033c0a7957680630b74009c0050025006e3f7883501ed001602b801b01b2256c09684df023a50dc25a93ff036a1a04062800506b20254127839f00c60172002c0d90036137c9ff80bf023a1a043dc879f2f2a50dc0da804b1b3a1ab406285eb025a0bec2d380a7000a00fc28480c8800b04b4127801b01b2137ca1b81b527fe001406c801b286e06d426f93ff023a03142f580bf0d021ee43cf812d05f65e540258d9d0b4e1ab49b0967f014e00c493a812280630364027814d0191006e05a808b0246012493a804d006e1a0c0278001003603644ad84bf018a030c0db81b52912274c1aa87b50c3e066418a815d01fe02240128233006209f44c8814107ad00c6159824505120d6c68f824100be1dac8428fab229a40ac834912d0062044c00180ab03fa21aa045c1230092013401b868312b602d400b80c28093036477f81530242036477f861f1d3200dc024856701aa02d2024c12301b23a6401b84e1096a12cc2f28eff28b2040402784bf016a057407f80fd004a1a0c0248115025e1ab404540499632091402486830002256c09c802b0ab2108c3da823b08c6039c384874306b6090402f876b02f240aa045c95b084613249b2879f08aa169a01bc0d910224d2401b861f036500de06c8811006e0d8a027c0d90561006e00d80df01b2038a00dc0f1009e036400d8093243a0b7200dc0d905ba03c402780d90036138405b921c80370404027868301e2077c3d0801b12b6134c25a84b70496022c127921d0122176c2b6815129e9040606c85eb03921382078c0f1038e013a078c04f01e203140da40f1809e) (q (ReplayFast.packedGroup 6 0xcc0848063006606e400b8027000a025c2058132800b00540138023017e00fc1288033000a182430785fb021234748a58935126e24e49128901036e54a440780470f52045c3dd85830f82050403a803d05da0aa41398567076a04dc0a8806f002100f60cb93a1019a0182013c01504a200cc0138ea1036d009e1288033000a1824013804102125e54a9481b30bde256c01680e900c100b604180430a09009e06e80d704a200cc0dc8017004e025c09989ed106a1fbc58c895b01de0eaa013c10900b1008e01180490c1e009c1b187ef04a200cc084803f000a542c01e827280470054024860f004e0d8c12880bd0066001401f8723077600b401180150f521fbc3b0950b10621eec120810a805b005401982510092042405e80050e460eec307802706c61fbc06b80dd0096016c104802c8097081c016c76105b1009e00a8251009202f42da8589126e00cc08485fb000200fc0cb8605002e009c1388723006a4334780838b004a00b44924027800a1adc00a87ef10161ea41288049017a16d42c48939128600cc084802723ae00f2013c005059e009a024c0330372001400b8097026620d40ea403f802a09440198ea125c2095400a8251006611440248095017a17ec55989370d8216d401f8004809300540198451012a02f412885fb156624dc750804725c20952023c1f7002901160a7804a808300cc0dc814a807f0dbc0a980b3075a011a019c21d000a16040204005800a0514002860f002e04cc01f937307a60bc44ad8032807f053c002c015002e00fc0a48097017a0014194822105a2018c1e48723007900160008149012e00fc0768005048e00e40f74005800203b40a48097007e0014075803d02a6042410d403d8292452c02c803d0072086a01ec1b712b60dcc01e8066800b00540a48097017a17ec5598935244a0004076803f008a08ac750813d032e016401a81bb000a03340bd4045802a056c0a48097017a17ec5598939128600044ad87ef0c1600fc08e932923ae1a9c3d4880f00060eac4c8804903665e5402c8045038217bc1e68504809300543e0815b017a17ec55989392512250c08483e100a2168408f821704660d5201fc111007e05240244051802a17ec10d8247024209d2024c04904a1010600b81f4807f005401f8017008202542fd80bd056e0144100827106c62acc0318f01219a24d40cb872307161802028c0150f9a0adc020809507ea311c398838d008b1d6430587ef021a016404c806100ca07041a6403f807e054c020d3f1043900fe00a8095017a054c01f808900b100e600a83c92926051a00bc039002e11440e980411026015200bd14b036606dc0cd80390262256c00b802a807300e41294041807202b4020860f08a204ba020c813009e015c000803b8116014402240398002010402f8813007200ec0a480558122025c024c109043901064098363007700e40ec803a807f001401a4039802a00e401f92d90366018c0db804903221fb408f854d0bfa050c02a8247057601042d68757122d015600a8039007e4b6402485fd0a9a06cc0c880630fda050c17c82ad008202fc025c1550069012600a828f05f2089a020c165018d00fe0888015102602f40ad80390b62162449b86c10bf64b640d98063036e04ac463811f0f5254bc113403b8c1e052a01cc95b229606dc1da80390106016201cd14b12b606dc03383b4802f0204033401581be052400b801501b100be20589ed00fa0f4c37f87a90a061cc40894015802e005406a845101560da40178019013603c403680378fda04b200bc015002e029c22880d308a2031401780b50f7a053c04d8963019a00ce0038060805f102c06b8835029e006405b801b21cd005e00a802f0136005400b802f0246038a017c0a7077e056c0a781690016047c09d907c802f04f400b937d0145005e00a809b00d201ac0b180c0802b028400b8001005e00cc0768033002a01a407b403381ea007c281817101a2039c04f80c2805f005c05097730145005e01780db002e0322017c559006600bc050815701cd00ce01980c301921f344ad8153229606cc0db831100ce0dca019c02f01420c6407280db01a6005e4ad8016805f013c30781b302a60532003c14f000d00b686c84c11fe900462a8839110da040a006c0850021002e0a781b6800f012402c4003800200dc332825f000612ec080840f000e40d48178025205a084444d92770c660b8c80740078002000c01b825f0cca103cb0086911136227493b88bf0c66001c00582e705c64042005c4010609001e000825f0cca1a4445188672c0204048228025207e010400380ff01963d8a003c1011fe5000e0038003006e097c0468099016e03fc07d866520ae023404c80ff01f6201c82a8001004a414c7eb802d0d21001e0008003004a00dc12f810100160034003802f08ea28f444d927705c62524830402f8006001c000800b004a1a9c0948807016e00dc12f86651eaa3db47b988ff005b2284016928f08521eca003c001020200dc12f8003004a002c006866505c600bc7aa8f69007211fc00381d0805f199451e80331146219c052807b00aa3f6a006c6a71ee241cc7648fe1031a1072005c0770d4e00fa001c03704be19940808001081e000c00688ff0072228c433800b014a01747e7400b8202103c005805d14b5002e01b81010002) (ReplayFast.packedGroup 4 0x1bc000807100261a9c0a48c95016e0d7c2368217013200ac00780e1037a0032019c023027d00b600487ef036a066c0e5880f0dfe221c39880bb12e647149d5813e803f048c0268317023606d2004c009029201c45d64015992e017464a4009801200540168001003e015c02780ed0075007e0088935244a01440668153003d00b60008055005a019400a8011126a243402180231892016c62e87ef01da00cc0cb80390aee302c998804a80ab00040168065002a01543f7950b01da00e4605405580aa00b40328c5c80ab00040168065002a008c02a81cf00ae021c605402d802a004449a922500c60144066801f836617a42f797952a5206dc4ad8059005a018200ac009037204fa004c60f08a2002400a8835081627c409287310032053c00580b90d2e047c0aa8c4f00be312200ac60f001211440dc8139002a01a40358c0b061e090440f4015802a11445f493e717f9001e4ad8006800b007c002406f81ea001200ac00501620052036c4ed00090196750801480bf293c00a405d951a001202dc1150009015648f800480a306fc002404ba8260052024c2f90029011e08780148013002400a40438bf60052020c405000900fe1b48004807b10040024033877e0012013c0bf0029008e05e8014802f0f040024011828e0052002c2510082))) (q (ReplayFast.packedGroup 3 0x3409181490fde256c001800f01ae037407983670f4e201c004803312b604fc03780050cd2320a007c0010246052416e82b10f46002430587ef101e1a0c1178c6d0066256c09f806f000a0584641400380e2003409181490fde0164001880f05ba0ac4193825d048609e402982e30bb211b2001c07112b61fbc06b80dd01e60d9c3d38031100e0c9c12e916d22be454400190e4801b052409f800900e20524091800d006600a406e811f041201bc008806d1272098c4a18587192a53e408280030756004c04984d0801b002400f8209024605243f781b5235206dc0ce819b2432072c320880f006600b400183ab027e) (q (ReplayFast.packedGroup 2 0x53c04d8c95007e02dc023802f000a285c66d8391000e019a002c017006d000e00181490065000e0a4800306c60074020803d00e200240018363000a264409f94f322c6098c08f8020800b052409f8009004601a403780150007052409f81490246000c32686490c7a0024002803300de1fbc1ee8c828007) (ReplayFast.packedGroup 1 0x52400180090136053c00c8027000a01240228007000237fc09a8de8800300040018027006a009441a840b00f2035c00d40058012000c00c800b023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39450 : (runProg 6 (evenMask 217) (s39450,get4 s39450 0) p39450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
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
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3185 126),(R Z6940 u70 70),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1627 24),Z4992,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5653,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3418,(R (R Z7187 u16 16) u64 64),Z172⟩,⟨Z1035,(R Z4504 u124 124),Z1035,Z1035⟩,⟨Z1862,Z5221,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z5764,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3654,Z7445,(R (R Z400 u70 70) u88 88)⟩,⟨(R u24 Z1216 24),(R Z4776 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2048,(R (R Z5351 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2737,(R (R Z6289 u16 16) u64 64),Z2737,Z2737⟩⟩,⟨⟨Z610,Z3859,(R (R Z7781 u64 64) u94 94),Z610⟩,⟨(R Z1464 u124 124),(R Z4871 u8 8),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2221 43),Z5484,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2871,(R (R Z6778 u16 16) u64 64),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3239,(R Z6968 u70 70),(R u65 Z28 65)⟩,⟨(R Z933 u90 90),Z4296,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u110 110),(R Z5684 u124 124),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z190,Z3493,(R Z7314 u16 16),Z190⟩,⟨Z1078,Z4572,Z1078,Z1078⟩,⟨Z1886,Z5258,Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z5792,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z463,Z3718,Z7471,Z463⟩,⟨Z1299,(R Z4798 u8 8),Z1299,Z1299⟩,⟨Z2080,Z5378,Z2080,Z2080⟩,⟨(R u126 Z2774 126),Z6410,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z3976 u8 8),(R Z7816 u64 64),(R u109 Z657 109)⟩,⟨Z1506,(R Z4897 u8 8),Z1506,Z1506⟩,⟨(R u107 Z2238 107),(R (R Z5594 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),Z6833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z3306 126),(R (R Z7021 u64 64) u70 70),(R u1 Z45 1)⟩,⟨Z982,(R (R Z4426 u26 26) u90 90),Z982,Z982⟩,⟨Z1775,(R Z5033 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z5712,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3547,(R Z7359 u16 16),(R (R Z268 u8 8) u14 14)⟩,⟨(R u24 Z1107 24),Z4656,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1950,(R Z5282 u124 124),Z1950,Z1950⟩,⟨Z2654,Z5842,Z2654,Z2654⟩⟩,⟨⟨(R u43 Z525 43),Z3764,(R Z7600 u94 94),(R u43 Z525 43)⟩,⟨Z1392,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1392,Z1392⟩,⟨Z2096,Z5408,Z2096,Z2096⟩,⟨(R Z2811 u23 23),(R Z6590 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4036 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,Z4940,Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R (R Z5612 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),Z6858,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,Z7088,(R u65 Z115 65)⟩,⟨Z1003,(R (R Z4451 u26 26) u90 90),Z1003,Z1003⟩,⟨(R u107 Z1828 107),Z5197,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z5737,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3601,(R (R Z7387 u16 16) u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1186 87),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5306,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u49 Z2687 49),Z6008,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3817,Z7742,(R Z587 u16 16)⟩,⟨Z1422,(R Z4853 u8 8),Z1422,Z1422⟩,⟨Z2178,Z5446,Z2178,Z2178⟩,⟨(R u87 Z2833 87),(R Z6727 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z812,Z4084,Z812,Z812⟩,⟨(R u87 Z1606 87),Z4961,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2311 45),(R (R Z5631 u26 26) u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3076,(R Z6898 u70 70),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 (R Z3205 u110 110) 126),(R Z6944 u70 70),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4218,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1657,Z4998,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5657,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z176,Z3436,(R (R Z7264 u64 64) u94 94),Z176⟩,⟨(R Z1040 u88 88),Z4532,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1867,(R (R Z5238 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z5770,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3672,(R Z7453 u94 94),(R Z404 u88 88)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),(R (R Z4781 u8 8) u124 124),(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,⟨Z2052,(R Z5360 u124 124),Z2052,Z2052⟩,⟨Z2757,Z6312,Z2757,Z2757⟩⟩,⟨⟨Z614,Z3863,(R (R Z7786 u64 64) u94 94),Z614⟩,⟨Z1468,(R Z4876 u8 8),Z1468,Z1468⟩,⟨(R u43 Z2225 43),(R Z5496 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2878,Z6785,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3258,(R Z6997 u70 70),(R u65 Z32 65)⟩,⟨(R Z958 u23 23),(R (R Z4319 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1742,Z5017,Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z5692,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3500,(R Z7324 u16 16),Z194⟩,⟨Z1095,Z4592,Z1095,Z1095⟩,⟨Z1890,Z5262,Z1890,Z1890⟩,⟨Z2633,Z5802,Z2633,Z2633⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3724,Z7526,(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1305 u90 90),(R Z4804 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2084,Z5383,Z2084,Z2084⟩,⟨(R u126 Z2778 126),Z6422,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z3991 u8 8),(R Z7826 u64 64),(R u109 Z664 109)⟩,⟨(R Z1514 u94 94),Z4921,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,(R (R Z5599 u26 26) u90 90),Z2242,Z2242⟩,⟨Z2946,Z6844,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,(R (R Z7030 u64 64) u70 70),(R u65 Z69 65)⟩,⟨Z991,(R (R Z4430 u26 26) u90 90),Z991,Z991⟩,⟨Z1780,(R Z5039 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z5719,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3555,(R (R Z7365 u16 16) u94 94),(R Z272 u14 14)⟩,⟨(R u24 Z1111 24),(R Z4684 u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,(R Z5289 u124 124),Z1962,Z1962⟩,⟨Z2667,Z5859,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z545 107),Z3773,(R (R Z7604 u64 64) u94 94),(R u107 Z545 107)⟩,⟨Z1400,(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),Z1400,Z1400⟩,⟨Z2100,(R (R Z5431 u26 26) u90 90),Z2100,Z2100⟩,⟨(R u87 Z2817 87),(R (R Z6600 u64 64) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z772,Z4056,Z772,Z772⟩,⟨Z1584,Z4944,Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R (R Z5617 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),(R Z6868 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,Z7134,(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),(R (R Z4456 u26 26) u90 90),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1840,Z5201,Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R Z5744 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3616,(R (R Z7396 u16 16) u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1190 87),(R Z4742 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,(R (R Z5314 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u49 Z2699 49),(R Z6044 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3825,Z7759,(R Z591 u16 16)⟩,⟨Z1432,(R Z4858 u8 8),Z1432,Z1432⟩,⟨Z2201,Z5455,Z2201,Z2201⟩,⟨Z2843,Z6734,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z816 78),Z4098,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1610,(R (R Z4979 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u109 Z2321 109),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3117 45),(R (R Z6917 u16 16) u70 70),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6951 u70 70),(R u65 Z20 65)⟩,⟨Z906,Z4236,Z906,Z906⟩,⟨(R (R Z1672 u88 88) u94 94),Z5003,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R Z2456 u64 64),Z5662,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z180,Z3462,(R Z7297 u16 16),Z180⟩,⟨(R Z1063 u23 23),(R Z4544 u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,(R (R Z5242 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u49 Z2590 49),(R Z5776 u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3683,(R Z7457 u94 94),(R u1 Z411 1)⟩,⟨Z1267,(R Z4789 u8 8),Z1267,Z1267⟩,⟨Z2060,Z5367,Z2060,Z2060⟩,⟨(R u126 Z2762 126),Z6332,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z618,Z3875,(R Z7791 u94 94),Z618⟩,⟨Z1473,(R (R Z4880 u8 8) u124 124),Z1473,Z1473⟩,⟨(R u107 Z2229 107),(R Z5507 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2889 u88 88),Z6790,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R (R Z7004 u70 70) u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z967 87),Z4338,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1755,Z5022,Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z5699 u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3506,(R (R Z7344 u16 16) u94 94),(R u1 Z206 1)⟩,⟨(R u24 Z1099 24),(R Z4612 u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1905 45),Z5269,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2646,Z5813,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z496 78),Z3741,(R Z7535 u94 94),(R u78 Z496 78)⟩,⟨Z1365,(R Z4809 u8 8),Z1365,Z1365⟩,⟨Z2088,Z5391,Z2088,Z2088⟩,⟨Z2787,Z6438,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R Z3999 u8 8) u26 26) u90 90),Z7837,(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1521,Z4927,Z1521,Z1521⟩,⟨(R u43 Z2246 43),(R (R Z5603 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6849 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R Z7053 u16 16),Z88⟩,⟨(R u24 Z995 24),(R (R Z4436 u26 26) u90 90),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u43 Z1789 43),Z5046,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z5725,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z318,Z3575,(R Z7371 u16 16),Z318⟩,⟨Z1115,(R Z4700 u124 124),Z1115,Z1115⟩,⟨Z1969,Z5294,Z1969,Z1969⟩,⟨(R Z2676 u124 124),Z5972,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3799,(R Z7696 u64 64),(R u107 Z554 107)⟩,⟨Z1409,(R Z4841 u8 8),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5435 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2821,(R Z6685 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z776,(R (R Z4069 u26 26) u90 90),Z776,Z776⟩,⟨(R Z1593 u23 23),(R Z4949 u124 124),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2299 45),(R (R Z5621 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z6872,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,Z7152,(R u65 Z130 65)⟩,⟨Z1018,(R (R Z4468 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1849,Z5207,Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z5753,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z344,Z3632,Z7405,Z344⟩,⟨(R u87 Z1194 87),(R Z4750 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,(R (R Z5342 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R (R Z6068 u70 70) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z597,Z3830,Z7764,Z597⟩,⟨Z1444,(R Z4862 u8 8),Z1444,Z1444⟩,⟨Z2205,(R Z5461 u124 124),Z2205,Z2205⟩,⟨Z2852,Z6745,Z2852,Z2852⟩⟩,⟨⟨Z820,(R Z4110 u124 124),Z820,Z820⟩,⟨Z1614,(R (R Z4983 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2325 109),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z6928 u16 16) u70 70),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),(R Z6964 u70 70),(R u65 Z24 65)⟩,⟨Z922,Z4252,Z922,Z922⟩,⟨(R (R Z1677 u88 88) u94 94),Z5007,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5674,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3467,(R Z7303 u16 16),Z186⟩,⟨(R u87 Z1071 87),Z4556,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1880,Z5247,Z1880,Z1880⟩,⟨(R u113 Z2604 113),Z5785,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3708,Z7464,(R u65 Z440 65)⟩,⟨(R Z1279 u26 26),(R Z4793 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2076,Z5372,Z2076,Z2076⟩,⟨Z2770,(R Z6366 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3883,(R (R Z7796 u64 64) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1483,(R Z4890 u8 8),Z1483,Z1483⟩,⟨(R u107 Z2234 107),(R (R Z5590 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,Z6801,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3298,(R (R (R Z7008 u64 64) u70 70) u94 94),(R u1 Z41 1)⟩,⟨Z971,Z4368,Z971,Z971⟩,⟨Z1770,(R Z5026 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2502 49),(R Z5706 u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3524,(R Z7354 u16 16),(R u65 Z237 65)⟩,⟨Z1103,Z4632,Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R Z5274 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R Z5829 u124 124),Z2650,Z2650⟩⟩,⟨⟨(R Z509 u90 90),Z3760,Z7591,(R Z509 u90 90)⟩,⟨Z1385,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1385,Z1385⟩,⟨Z2092,Z5396,Z2092,Z2092⟩,⟨Z2801,(R Z6566 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z724,(R Z4012 u8 8),(R Z7845 u64 64),Z724⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z4932,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2250 43),(R (R Z5608 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6853 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3335,Z7068,(R u1 Z100 1)⟩,⟨Z999,(R (R Z4444 u26 26) u90 90),Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z5051 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),Z5731,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z328,Z3591,(R (R Z7382 u16 16) u64 64),Z328⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z4728 u124 124),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1981,(R Z5300 u124 124),Z1981,Z1981⟩,⟨(R Z2680 u124 124),(R Z5996 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z559,Z3810,(R Z7735 u94 94),Z559⟩,⟨Z1413,(R Z4848 u8 8),Z1413,Z1413⟩,⟨Z2155,(R (R (R Z5440 u26 26) u90 90) u124 124),Z2155,Z2155⟩,⟨(R u87 Z2828 87),(R Z6718 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z807 78),Z4076,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1602,Z4955,Z1602,Z1602⟩,⟨(R u45 Z2307 45),(R (R Z5626 u26 26) u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,(R Z6886 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3388,Z7161,(R Z162 u8 8)⟩,⟨Z1025,Z4484,Z1025,Z1025⟩,⟨Z1856,Z5214,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z5760,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z384,Z3641,Z7417,Z384⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4772 u8 8),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2043,(R (R Z5346 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u113 Z2719 113),Z6182,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,Z3847,(R Z7776 u94 94),Z605⟩,⟨(R Z1460 u90 90),(R Z4867 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2213 43),Z5477,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2861 u64 64),Z6758,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z828,Z4194,Z828,Z828⟩,⟨(R u87 Z1618 87),(R (R Z4987 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),(R (R Z5646 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3145 109),(R Z6933 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3186 126),(R Z6941 u70 70),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u24 Z1630 24),Z4993,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5654,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z173,Z3432,(R Z7218 u94 94),Z173⟩,⟨(R Z1036 u88 88),Z4512,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1863,(R (R Z5235 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z5765 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3656,Z7448,(R Z401 u70 70)⟩,⟨(R u24 Z1219 24),(R Z4777 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2049,Z5352,Z2049,Z2049⟩,⟨Z2746,(R (R Z6290 u16 16) u64 64),Z2746,Z2746⟩⟩,⟨⟨Z611,Z3860,(R Z7782 u94 94),Z611⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z4872 u8 8),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z5485 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,Z6779,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3242,(R Z6969 u70 70),(R u65 Z29 65)⟩,⟨(R Z934 u90 90),Z4312,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5013,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2483 u110 110),Z5686,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z191,Z3495,(R (R Z7319 u16 16) u64 64),Z191⟩,⟨(R u87 Z1082 87),Z4574,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1887,Z5259,Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z5793 u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z474,Z3719,Z7476,Z474⟩,⟨(R Z1301 u90 90),(R (R (R Z4800 u8 8) u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2081,(R Z5379 u124 124),Z2081,Z2081⟩,⟨(R u126 Z2775 126),(R Z6414 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z3984 u8 8),Z7818,(R u109 Z659 109)⟩,⟨Z1507,(R (R Z4898 u8 8) u124 124),Z1507,Z1507⟩,⟨(R u107 Z2239 107),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),Z6841,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3310,(R Z7023 u70 70),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4427 u26 26) u90 90),Z986,Z986⟩,⟨Z1777,Z5035,Z1777,Z1777⟩,⟨(R u113 Z2509 113),Z5713,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3550,(R (R Z7361 u16 16) u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R u24 Z1108 24),Z4670,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,Z5284,Z1956,Z1956⟩,⟨Z2660,Z5843,Z2660,Z2660⟩⟩,⟨⟨(R u43 Z530 43),Z3765,(R Z7601 u94 94),(R u43 Z530 43)⟩,⟨Z1393,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1393,Z1393⟩,⟨Z2097,(R Z5409 u124 124),Z2097,Z2097⟩,⟨(R Z2812 u23 23),(R (R Z6597 u64 64) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z750,(R (R Z4038 u8 8) u124 124),Z750,Z750⟩,⟨Z1578,Z4941,Z1578,Z1578⟩,⟨(R u107 Z2272 107),(R (R Z5613 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3011 43),(R Z6862 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,Z7089,(R u65 Z116 65)⟩,⟨Z1004,(R (R Z4452 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u107 Z1830 107),Z5198,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),Z5739,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z333,Z3610,(R Z7389 u16 16),Z333⟩,⟨(R u87 Z1187 87),(R Z4739 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5307 u124 124),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u49 Z2688 49),Z6010,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3818,(R Z7747 u64 64),(R Z588 u16 16)⟩,⟨Z1423,(R Z4854 u8 8),Z1423,Z1423⟩,⟨Z2179,Z5449,Z2179,Z2179⟩,⟨Z2834,(R Z6728 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z813,Z4088,Z813,Z813⟩,⟨(R u87 Z1607 87),Z4962,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2312 45),(R (R Z5632 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),(R Z6904 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z6945 u64 64) u70 70),(R u1 Z12 1)⟩,⟨Z883,Z4220,Z883,Z883⟩,⟨Z1658,(R Z4999 u124 124),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5658,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z177,Z3437,Z7280,Z177⟩,⟨(R Z1041 u88 88),Z4534,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1869,(R (R Z5239 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u49 Z2578 49),(R Z5771 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3675,(R Z7454 u94 94),(R (R Z405 u70 70) u88 88)⟩,⟨(R u24 (R (R Z1225 u8 8) u23 23) 24),(R Z4783 u8 8),(R u24 (R (R Z1225 u8 8) u23 23) 24),(R u24 (R (R Z1225 u8 8) u23 23) 24)⟩,⟨Z2054,Z5363,Z2054,Z2054⟩,⟨(R Z2758 u62 62),(R Z6314 u94 94),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z615,Z3864,(R Z7787 u94 94),Z615⟩,⟨Z1470,(R Z4877 u8 8),Z1470,Z1470⟩,⟨(R u107 Z2226 107),(R Z5500 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,Z6786,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3260,(R Z6998 u70 70),(R u65 Z34 65)⟩,⟨(R Z959 u23 23),(R (R Z4320 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1748,(R Z5018 u124 124),Z1748,Z1748⟩,⟨(R u49 Z2491 49),Z5694,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3501,(R Z7326 u16 16),(R u1 Z195 1)⟩,⟨(R u24 Z1096 24),Z4600,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1892 45),Z5263,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2637,Z5803,Z2637,Z2637⟩⟩,⟨⟨(R u78 Z486 78),Z3733,Z7527,(R u78 Z486 78)⟩,⟨Z1360,(R Z4805 u8 8),Z1360,Z1360⟩,⟨Z2085,Z5384,Z2085,Z2085⟩,⟨Z2779,Z6426,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z698 78),(R Z3992 u8 8),Z7833,(R u78 Z698 78)⟩,⟨(R Z1515 u94 94),Z4922,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z5600 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,Z6845,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,(R Z7032 u70 70),(R u65 Z70 65)⟩,⟨Z992,(R (R Z4431 u26 26) u90 90),Z992,Z992⟩,⟨Z1781,Z5042,Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z5721,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3557,(R (R Z7366 u16 16) u94 94),(R (R Z273 u8 8) u14 14)⟩,⟨Z1112,Z4692,Z1112,Z1112⟩,⟨Z1964,Z5291,Z1964,Z1964⟩,⟨Z2670,(R Z5863 u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z547 107),Z3793,Z7608,(R u107 Z547 107)⟩,⟨Z1401,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1401,Z1401⟩,⟨Z2101,(R (R Z5432 u26 26) u90 90),Z2101,Z2101⟩,⟨Z2818,Z6606,Z2818,Z2818⟩⟩,⟨⟨Z773,Z4060,Z773,Z773⟩,⟨Z1585,Z4945,Z1585,Z1585⟩,⟨(R Z2294 u124 124),(R (R Z5618 u26 26) u90 90),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u107 Z3042 107),Z6869,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R Z7141 u94 94),(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1841,Z5203,Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z5746,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3618,(R (R Z7397 u16 16) u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1191 87),(R Z4743 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2009,(R Z5324 u124 124),Z2009,Z2009⟩,⟨(R u49 Z2700 49),(R Z6050 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z592,Z3826,Z7760,Z592⟩,⟨Z1433,(R Z4859 u8 8),Z1433,Z1433⟩,⟨(R Z2202 u110 110),Z5457,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u24 Z2844 24),(R Z6739 u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u78 Z817 78),Z4104,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1611,(R (R Z4980 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 Z2322 109),(R (R Z5637 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3119 45),(R (R Z6919 u16 16) u70 70),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R Z6953 u70 70),(R u65 Z21 65)⟩,⟨(R Z907 u26 26),Z4240,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5004,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R Z2457 u16 16),Z5664,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z183,Z3463,(R (R Z7298 u16 16) u94 94),Z183⟩,⟨(R Z1064 u23 23),Z4550,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1877,(R (R Z5243 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u49 Z2591 49),Z5778,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3684,(R Z7459 u94 94),(R u1 Z414 1)⟩,⟨(R Z1275 u26 26),(R Z4790 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2061,Z5368,Z2061,Z2061⟩,⟨Z2764,Z6336,Z2764,Z2764⟩⟩,⟨⟨(R u45 Z631 45),Z3880,(R Z7792 u94 94),(R u45 Z631 45)⟩,⟨Z1477,(R Z4882 u8 8),Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R (R Z5587 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2890 u88 88),(R Z6792 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z3292 126),(R (R Z7005 u70 70) u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z968 87),Z4350,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1756,Z5023,Z1756,Z1756⟩,⟨(R u49 Z2497 49),Z5701,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3517,(R Z7345 u16 16),(R u65 Z231 65)⟩,⟨Z1100,Z4620,Z1100,Z1100⟩,⟨(R u109 Z1918 109),Z5270,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,Z5818,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z498 78),Z3756,(R (R Z7538 u64 64) u94 94),(R u78 Z498 78)⟩,⟨Z1371,(R (R Z4810 u8 8) u124 124),Z1371,Z1371⟩,⟨Z2089,Z5392,Z2089,Z2089⟩,⟨Z2789,Z6442,Z2789,Z2789⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R Z4000 u8 8) u26 26) u90 90),(R Z7839 u64 64),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4928,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),(R (R Z5604 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6850 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,(R Z7061 u16 16),(R u1 Z89 1)⟩,⟨(R u24 Z996 24),(R (R Z4438 u26 26) u90 90),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u43 Z1801 43),Z5047,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),Z5727,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3578,(R Z7372 u16 16),(R (R Z321 u8 8) u23 23)⟩,⟨Z1128,Z4708,Z1128,Z1128⟩,⟨Z1970,(R Z5295 u124 124),Z1970,Z1970⟩,⟨Z2677,Z5976,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z556 107),Z3800,(R Z7701 u94 94),(R u107 Z556 107)⟩,⟨Z1410,(R Z4844 u8 8),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5437 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2822 87),(R Z6708 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4070 u26 26) u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1599,Z4951,Z1599,Z1599⟩,⟨(R u45 Z2300 45),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3054,(R Z6873 u64 64),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z139,Z3380,Z7155,Z139⟩,⟨Z1019,Z4472,Z1019,Z1019⟩,⟨Z1850,(R (R Z5209 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z5754,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3633,Z7406,(R u87 Z345 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4768 u8 8),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2021,(R (R Z5343 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z6086 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z599,Z3831,(R Z7772 u94 94),Z599⟩,⟨Z1445,(R Z4863 u8 8),Z1445,Z1445⟩,⟨(R Z2206 u110 110),Z5473,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u24 Z2853 24),Z6746,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z821,(R Z4112 u124 124),Z821,Z821⟩,⟨(R u87 Z1615 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),(R (R Z5642 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z6929 u16 16) u70 70),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3236 u64 64),(R Z6965 u70 70),(R u65 Z25 65)⟩,⟨(R Z930 u90 90),Z4280,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1678,Z5008,Z1678,Z1678⟩,⟨Z2479,(R Z5677 u124 124),Z2479,Z2479⟩⟩,⟨⟨Z187,Z3488,(R Z7304 u16 16),Z187⟩,⟨(R u87 Z1072 87),Z4560,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1882,Z5248,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R Z5787 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3712,Z7466,(R u65 Z449 65)⟩,⟨Z1292,(R Z4794 u8 8),Z1292,Z1292⟩,⟨Z2077,Z5373,Z2077,Z2077⟩,⟨(R u126 Z2771 126),Z6384,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3884,Z7803,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1490,(R Z4893 u8 8),Z1490,Z1490⟩,⟨(R u107 Z2235 107),(R (R Z5591 u26 26) u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2898 49),(R Z6809 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3299,(R (R Z7015 u64 64) u70 70),(R u1 Z42 1)⟩,⟨Z972,(R (R Z4422 u26 26) u90 90),Z972,Z972⟩,⟨Z1771,Z5028,Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z5708,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3525,(R Z7356 u16 16),(R u65 Z239 65)⟩,⟨Z1104,Z4636,Z1104,Z1104⟩,⟨(R u109 Z1936 109),Z5276,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,Z5831,Z2651,Z2651⟩⟩,⟨⟨Z512,Z3761,(R Z7596 u64 64),Z512⟩,⟨Z1387,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1387,Z1387⟩,⟨Z2093,(R Z5400 u124 124),Z2093,Z2093⟩,⟨Z2804,(R Z6578 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z746 u16 16),(R Z4016 u8 8),(R Z7847 u64 64),(R Z746 u16 16)⟩,⟨Z1572,(R Z4934 u124 124),Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R (R Z5609 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,(R Z6854 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,Z7075,(R u1 Z101 1)⟩,⟨(R u24 Z1000 24),(R (R Z4446 u26 26) u90 90),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1818 107),Z5053,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z5732,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3596,(R Z7383 u16 16),(R u87 Z329 87)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4734 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1990 u110 110),Z5302,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2681,Z6005,Z2681,Z2681⟩⟩,⟨⟨Z565,Z3811,(R Z7737 u94 94),Z565⟩,⟨Z1418,(R Z4849 u8 8),Z1418,Z1418⟩,⟨Z2175,(R (R Z5442 u26 26) u90 90),Z2175,Z2175⟩,⟨Z2830,(R (R Z6722 u70 70) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z808,Z4078,Z808,Z808⟩,⟨(R u87 Z1603 87),Z4957,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2308 45),(R (R Z5627 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3073 u64 64),(R Z6887 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3412,(R Z7162 u64 64),(R Z164 u8 8)⟩,⟨Z1029,Z4486,Z1029,Z1029⟩,⟨Z1858,Z5215,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z5761,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z3644,Z7419,Z386⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4773 u8 8),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2044,(R (R Z5347 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u113 Z2720 113),(R Z6242 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z606,Z3848,(R Z7777 u94 94),Z606⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z4868 u8 8),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2214 43),(R Z5478 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z6769 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4196,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1621,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1621,Z1621⟩,⟨(R u45 Z2331 45),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3147 109),(R Z6936 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3189 126),(R Z6942 u70 70),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 Z1636 24),Z4996,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5655,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z174,Z3433,Z7254,Z174⟩,⟨(R Z1037 u88 88),Z4516,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1864,(R (R Z5236 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z5767,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3658,Z7449,(R (R Z402 u70 70) u88 88)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),(R Z4779 u8 8),(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,⟨Z2050,Z5353,Z2050,Z2050⟩,⟨Z2750,Z6296,Z2750,Z2750⟩⟩,⟨⟨Z612,Z3861,(R Z7783 u94 94),Z612⟩,⟨Z1466,(R (R Z4873 u8 8) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2223 43),Z5489,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2874,Z6783,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3244,(R (R Z6970 u64 64) u70 70),(R u65 Z30 65)⟩,⟨Z936,(R (R Z4317 u26 26) u90 90),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u110 110),Z5687,(R Z2484 u110 110),(R Z2484 u110 110)⟩⟩,⟨⟨Z192,Z3496,(R Z7321 u16 16),Z192⟩,⟨(R u87 Z1083 87),Z4576,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1888,Z5260,Z1888,Z1888⟩,⟨Z2626,Z5797,Z2626,Z2626⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3721,(R Z7485 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1302 u90 90),(R Z4801 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2082,Z5381,Z2082,Z2082⟩,⟨Z2776,(R Z6416 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u109 Z660 109),(R Z3989 u8 8),Z7820,(R u109 Z660 109)⟩,⟨Z1509,(R Z4900 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2240 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),Z6842,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3315 u124 124),(R Z7024 u70 70),(R u65 Z64 65)⟩,⟨Z989,(R (R Z4428 u26 26) u90 90),Z989,Z989⟩,⟨Z1778,Z5036,Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z5716,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3551,(R (R Z7362 u16 16) u94 94),(R Z270 u8 8)⟩,⟨(R u24 Z1109 24),Z4676,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1959,Z5287,Z1959,Z1959⟩,⟨Z2661,(R Z5844 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u43 Z531 43),Z3767,(R Z7602 u94 94),(R u43 Z531 43)⟩,⟨Z1394,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1394,Z1394⟩,⟨Z2098,Z5411,Z2098,Z2098⟩,⟨Z2815,(R (R Z6598 u64 64) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z752,(R (R Z4040 u8 8) u124 124),Z752,Z752⟩,⟨Z1579,Z4942,Z1579,Z1579⟩,⟨(R u107 Z2273 107),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),Z6863,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7122,(R u65 Z117 65)⟩,⟨Z1005,(R (R Z4454 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1833,Z5199,Z1833,Z1833⟩,⟨(R u49 Z2526 49),(R Z5740 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3613,(R Z7390 u16 16),(R u87 Z334 87)⟩,⟨(R u87 Z1188 87),(R Z4740 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z5309,Z1996,Z1996⟩,⟨(R u49 Z2692 49),Z6012,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z589,Z3820,Z7751,Z589⟩,⟨Z1430,(R Z4855 u8 8),Z1430,Z1430⟩,⟨Z2196,(R Z5451 u124 124),Z2196,Z2196⟩,⟨Z2840,(R (R Z6730 u64 64) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z814 78),Z4090,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1608,(R Z4963 u124 124),Z1608,Z1608⟩,⟨(R u109 Z2319 109),(R (R Z5633 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3078 u64 64),(R (R Z6908 u70 70) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z6949 u70 70),(R u1 Z18 1)⟩,⟨(R Z904 u26 26),Z4224,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1661,Z5001,Z1661,Z1661⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5659,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z178,Z3439,(R Z7293 u16 16),Z178⟩,⟨Z1042,Z4536,Z1042,Z1042⟩,⟨Z1874,(R (R Z5240 u26 26) u90 90),Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z5773,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3680,(R Z7455 u94 94),Z406⟩,⟨(R u24 (R (R Z1226 u8 8) u23 23) 24),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u24 (R (R Z1226 u8 8) u23 23) 24),(R u24 (R (R Z1226 u8 8) u23 23) 24)⟩,⟨Z2055,Z5364,Z2055,Z2055⟩,⟨(R Z2759 u62 62),(R Z6316 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z616,Z3866,(R Z7788 u94 94),Z616⟩,⟨Z1471,(R Z4878 u8 8),Z1471,Z1471⟩,⟨(R u107 Z2227 107),Z5502,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,Z6787,Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z35,Z3261,(R (R Z7002 u70 70) u94 94),Z35⟩,⟨Z960,Z4326,Z960,Z960⟩,⟨Z1749,Z5020,Z1749,Z1749⟩,⟨(R u49 Z2492 49),(R Z5695 u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3503,(R Z7328 u16 16),(R u1 Z200 1)⟩,⟨(R u24 Z1097 24),Z4604,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u45 Z1898 45),(R Z5265 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2639,Z5806,Z2639,Z2639⟩⟩,⟨⟨Z489,Z3735,Z7528,Z489⟩,⟨Z1361,(R Z4806 u8 8),Z1361,Z1361⟩,⟨Z2086,Z5385,Z2086,Z2086⟩,⟨(R u126 Z2780 126),Z6430,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R (R Z3997 u8 8) u26 26) u90 90),Z7834,(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R Z1516 u94 94),(R (R Z4924 u26 26) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R (R Z5601 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R Z6847 u64 64),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,(R (R Z7033 u64 64) u70 70),(R u65 Z71 65)⟩,⟨Z993,(R (R Z4432 u26 26) u90 90),Z993,Z993⟩,⟨Z1782,Z5043,Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z5722 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3559,(R (R (R Z7369 u16 16) u64 64) u94 94),Z300⟩,⟨Z1113,Z4694,Z1113,Z1113⟩,⟨Z1966,Z5292,Z1966,Z1966⟩,⟨Z2673,(R Z5867 u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z548 107),Z3794,Z7694,(R u107 Z548 107)⟩,⟨Z1407,(R Z4838 u8 8),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5433 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2819,(R Z6649 u64 64),Z2819,Z2819⟩⟩,⟨⟨Z774,Z4062,Z774,Z774⟩,⟨Z1588,Z4946,Z1588,Z1588⟩,⟨(R u45 Z2297 45),(R (R Z5619 u26 26) u90 90),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3044 107),Z6870,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R (R Z7144 u64 64) u94 94),(R u65 Z127 65)⟩,⟨Z1009,(R (R (R Z4460 u26 26) u90 90) u124 124),Z1009,Z1009⟩,⟨Z1843,Z5204,Z1843,Z1843⟩,⟨(R u49 Z2530 49),Z5749,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z341,Z3619,Z7401,Z341⟩,⟨(R u87 Z1192 87),(R Z4746 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,(R (R Z5340 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2705,(R Z6052 u70 70),Z2705,Z2705⟩⟩,⟨⟨Z593,Z3828,(R Z7762 u64 64),Z593⟩,⟨(R Z1434 u26 26),(R Z4860 u8 8),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R Z2203 u110 110),Z5458,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u24 Z2847 24),Z6741,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z818 78),Z4106,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u87 Z1612 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2323 109),(R (R Z5638 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R Z6961 u70 70),(R u65 Z22 65)⟩,⟨(R Z908 u26 26),(R Z4244 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1674 u94 94),Z5005,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5669 u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z184,Z3464,(R Z7300 u16 16),Z184⟩,⟨(R Z1065 u23 23),Z4552,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1878,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R Z5780 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3686,(R (R Z7460 u64 64) u94 94),(R u65 Z434 65)⟩,⟨(R Z1276 u26 26),(R Z4791 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2063,Z5369,Z2063,Z2063⟩,⟨(R u126 Z2768 126),Z6350,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u45 Z633 45),Z3881,(R (R Z7793 u64 64) u94 94),(R u45 Z633 45)⟩,⟨Z1480,(R Z4884 u8 8),Z1480,Z1480⟩,⟨(R u107 Z2232 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2891 u88 88),Z6796,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3293 126),(R (R Z7006 u70 70) u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z969 87),Z4352,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1768,Z5024,Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R Z5702 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R (R Z7352 u16 16) u64 64),(R u65 Z232 65)⟩,⟨Z1101,Z4626,Z1101,Z1101⟩,⟨(R u109 Z1924 109),Z5271,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,Z5819,Z2648,Z2648⟩⟩,⟨⟨Z500,Z3758,(R Z7545 u64 64),Z500⟩,⟨Z1383,(R Z4812 u8 8),Z1383,Z1383⟩,⟨Z2090,Z5393,Z2090,Z2090⟩,⟨Z2792,(R Z6446 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z4004 u8 8),(R Z7841 u64 64),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1541 u26 26) u62 62),Z4929,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u43 Z2248 43),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z2978 126),(R Z6851 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R Z7066 u16 16),(R u1 Z91 1)⟩,⟨Z997,(R (R Z4440 u26 26) u90 90),Z997,Z997⟩,⟨(R u43 Z1802 43),(R Z5048 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),Z5728,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3581,(R (R Z7376 u16 16) u64 64),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z4712 u124 124),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1972,Z5298,Z1972,Z1972⟩,⟨(R Z2678 u124 124),Z5978,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3803,(R (R Z7704 u64 64) u94 94),(R u107 Z557 107)⟩,⟨Z1411,(R Z4845 u8 8),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5438 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2823 87),(R Z6713 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4071 u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1600 87),(R (R Z4953 u26 26) u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2301 45),(R (R Z5624 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3056,(R Z6877 u64 64),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z141,Z3382,(R Z7157 u64 64),Z141⟩,⟨Z1023,Z4474,Z1023,Z1023⟩,⟨Z1853,Z5210,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z5755,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3635,(R Z7410 u64 64),(R u87 Z346 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4769 u8 8),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2032,(R (R Z5344 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z602,Z3843,(R Z7774 u94 94),Z602⟩,⟨Z1447,(R Z4864 u8 8),Z1447,Z1447⟩,⟨(R u43 Z2211 43),Z5474,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u24 Z2856 24),(R Z6747 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z822,Z4118,Z822,Z822⟩,⟨(R u87 Z1616 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2327 109),(R (R Z5643 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,(R Z6966 u70 70),(R u65 Z26 65)⟩,⟨(R Z931 u90 90),Z4284,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5009 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,Z5679,Z2480,Z2480⟩⟩,⟨⟨Z188,Z3489,(R (R Z7306 u16 16) u64 64),Z188⟩,⟨Z1076,Z4566,Z1076,Z1076⟩,⟨Z1884,(R Z5255 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2612 113),Z5789,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3715,(R Z7467 u64 64),Z455⟩,⟨Z1293,(R Z4795 u8 8),Z1293,Z1293⟩,⟨Z2078,Z5374,Z2078,Z2078⟩,⟨Z2772,(R Z6400 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3885,Z7810,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1492,(R Z4894 u8 8),Z1492,Z1492⟩,⟨(R u107 Z2236 107),(R (R Z5592 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),Z6812,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z3304 126),(R Z7018 u70 70),(R u1 Z43 1)⟩,⟨(R u87 Z979 87),(R (R Z4424 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1772,Z5031,Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z5709,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3545,(R Z7357 u16 16),(R Z244 u70 70)⟩,⟨Z1105,(R Z4640 u124 124),Z1105,Z1105⟩,⟨Z1939,Z5277,Z1939,Z1939⟩,⟨Z2652,Z5834,Z2652,Z2652⟩⟩,⟨⟨(R u43 Z519 43),Z3762,(R Z7598 u94 94),(R u43 Z519 43)⟩,⟨Z1388,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1388,Z1388⟩,⟨Z2094,Z5402,Z2094,Z2094⟩,⟨(R Z2809 u23 23),(R Z6586 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4020 u8 8),(R Z7850 u64 64),(R Z747 u16 16)⟩,⟨Z1573,Z4936,Z1573,Z1573⟩,⟨(R u43 Z2252 43),(R (R Z5610 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3005 43),(R (R Z6855 u64 64) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,Z7076,(R u1 Z102 1)⟩,⟨(R u24 Z1001 24),(R (R Z4448 u26 26) u90 90),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1819 107),(R Z5055 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z5734,Z2522,Z2522⟩⟩,⟨⟨Z330,Z3598,(R Z7384 u16 16),Z330⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4735 u8 8),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5303,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u49 Z2682 49),Z6006,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z579,Z3813,(R Z7739 u94 94),Z579⟩,⟨Z1419,(R Z4850 u8 8),Z1419,Z1419⟩,⟨Z2176,Z5443,Z2176,Z2176⟩,⟨(R u87 Z2831 87),(R Z6724 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z810,Z4080,Z810,Z810⟩,⟨Z1604,Z4958,Z1604,Z1604⟩,⟨(R u45 Z2309 45),(R (R Z5628 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3074 u64 64),(R Z6891 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3415,Z7164,(R Z166 u8 8)⟩,⟨Z1030,Z4492,Z1030,Z1030⟩,⟨Z1859,Z5218,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z5762,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z388,Z3652,(R Z7422 u64 64),Z388⟩,⟨(R u24 Z1212 24),(R Z4774 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2046,(R (R Z5348 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z6270 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z607,Z3854,(R Z7778 u94 94),Z607⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z4869 u8 8),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2216 43),Z5481,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2868,(R Z6771 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4202 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R (R Z4990 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R (R Z5649 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3150 109),(R (R Z6937 u70 70) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3195 126),(R Z6943 u70 70),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4216,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z4997,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5656,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z175,Z3434,(R Z7261 u94 94),Z175⟩,⟨(R Z1038 u88 88),Z4522,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,(R (R Z5237 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2575,Z5768,Z2575,Z2575⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3671,(R Z7452 u64 64),(R (R Z403 u70 70) u88 88)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R Z4780 u8 8),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2051,Z5358,Z2051,Z2051⟩,⟨(R Z2756 u62 62),Z6298,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z613,Z3862,(R Z7784 u94 94),Z613⟩,⟨Z1467,(R Z4875 u8 8),Z1467,Z1467⟩,⟨(R u43 Z2224 43),(R Z5491 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2877,(R Z6784 u94 94),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,(R (R Z6992 u70 70) u94 94),(R u65 Z31 65)⟩,⟨(R Z957 u23 23),(R (R Z4318 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1731,Z5015,Z1731,Z1731⟩,⟨(R Z2485 u110 110),(R Z5690 u124 124),(R Z2485 u110 110),(R Z2485 u110 110)⟩⟩,⟨⟨Z193,Z3498,(R (R Z7323 u16 16) u94 94),Z193⟩,⟨Z1093,(R Z4580 u124 124),Z1093,Z1093⟩,⟨Z1889,Z5261,Z1889,Z1889⟩,⟨Z2628,Z5798,Z2628,Z2628⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3722,Z7524,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1304 u90 90),(R Z4802 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2083,Z5382,Z2083,Z2083⟩,⟨(R u126 Z2777 126),Z6418,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z3990 u8 8),(R Z7822 u64 64),(R u109 Z663 109)⟩,⟨(R Z1513 u94 94),(R (R Z4902 u8 8) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z5598 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,Z6843,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z7027 u70 70),(R u65 Z65 65)⟩,⟨(R u24 Z990 24),(R (R Z4429 u26 26) u90 90),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1779,Z5038,Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z5718,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3553,(R (R Z7364 u16 16) u94 94),(R (R Z271 u8 8) u14 14)⟩,⟨(R u24 Z1110 24),Z4680,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1961,Z5288,Z1961,Z1961⟩,⟨Z2664,(R Z5854 u124 124),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z542 107),Z3769,(R Z7603 u94 94),(R u107 Z542 107)⟩,⟨Z1395,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1395,Z1395⟩,⟨Z2099,Z5414,Z2099,Z2099⟩,⟨Z2816,(R (R Z6599 u64 64) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z758,(R Z4048 u8 8),Z758,Z758⟩,⟨Z1582,Z4943,Z1582,Z1582⟩,⟨(R u107 Z2275 107),(R (R Z5616 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3037 107),Z6864,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z7133,(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),(R (R Z4455 u26 26) u90 90),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,Z5200,Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z5742,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z335,Z3614,(R (R Z7391 u16 16) u64 64),Z335⟩,⟨(R u87 Z1189 87),(R Z4741 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2000,(R Z5311 u124 124),Z2000,Z2000⟩,⟨(R u49 Z2694 49),(R Z6042 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3823,(R Z7758 u64 64),(R Z590 u16 16)⟩,⟨Z1431,(R (R Z4856 u8 8) u124 124),Z1431,Z1431⟩,⟨Z2197,Z5453,Z2197,Z2197⟩,⟨Z2841,Z6733,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z815 78),Z4092,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1609 87),Z4965,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2320 109),(R (R Z5634 u26 26) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,(R Z6913 u70 70),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z6950 u70 70) u94 94),(R u65 Z19 65)⟩,⟨(R Z905 u26 26),Z4232,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1670,Z5002,Z1670,Z1670⟩,⟨Z2435,(R Z5660 u124 124),Z2435,Z2435⟩⟩,⟨⟨Z179,Z3460,(R Z7294 u16 16),Z179⟩,⟨Z1062,(R Z4542 u124 124),Z1062,Z1062⟩,⟨Z1875,(R (R Z5241 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z5775,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3682,(R Z7456 u94 94),(R u1 Z408 1)⟩,⟨Z1254,(R Z4788 u8 8),Z1254,Z1254⟩,⟨Z2057,Z5365,Z2057,Z2057⟩,⟨(R Z2760 u62 62),Z6330,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z617,Z3868,(R (R Z7790 u64 64) u94 94),Z617⟩,⟨Z1472,(R Z4879 u8 8),Z1472,Z1472⟩,⟨(R u107 Z2228 107),(R Z5503 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2888 u88 88),Z6788,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3262,(R (R Z7003 u70 70) u94 94),(R u1 Z36 1)⟩,⟨(R Z962 u23 23),Z4328,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1754,Z5021,Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z5697,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3505,(R (R Z7331 u16 16) u64 64),(R u1 Z201 1)⟩,⟨(R u24 Z1098 24),Z4608,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1904 45),Z5267,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2645,Z5807,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z492 78),Z3739,(R Z7530 u64 64),(R u78 Z492 78)⟩,⟨Z1362,(R Z4808 u8 8),Z1362,Z1362⟩,⟨Z2087,Z5389,Z2087,Z2087⟩,⟨Z2783,Z6434,Z2783,Z2783⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R (R Z3998 u8 8) u26 26) u90 90),(R Z7836 u64 64),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R Z1517 u94 94),Z4926,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z5602 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2970 u26 26),(R Z6848 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3322,Z7047,(R Z87 u70 70)⟩,⟨(R u24 Z994 24),(R (R Z4434 u26 26) u90 90),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1784,(R Z5044 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z5724,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z315,Z3572,(R Z7370 u16 16),Z315⟩,⟨Z1114,Z4696,Z1114,Z1114⟩,⟨Z1967,Z5293,Z1967,Z1967⟩,⟨(R Z2675 u124 124),Z5970,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3795,Z7695,(R u107 Z551 107)⟩,⟨Z1408,(R Z4840 u8 8),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5434 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2820 87),(R Z6672 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z775,Z4064,Z775,Z775⟩,⟨Z1591,Z4948,Z1591,Z1591⟩,⟨(R u45 Z2298 45),(R (R Z5620 u26 26) u90 90),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3045 107),Z6871,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R Z7151 u64 64),(R u65 Z128 65)⟩,⟨Z1017,(R (R Z4466 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1847,(R Z5205 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2531 49),(R Z5751 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3620,Z7404,(R u87 Z343 87)⟩,⟨(R u87 Z1193 87),(R (R Z4748 u8 8) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,(R (R Z5341 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z594,Z3829,Z7763,Z594⟩,⟨(R Z1435 u26 26),(R Z4861 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2204 u110 110),Z5459,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u24 Z2850 24),Z6742,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z819 78),Z4108,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1613 87),(R (R Z4982 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2324 109),(R (R Z5639 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z6926 u16 16) u70 70),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u64 64),(R (R Z6962 u70 70) u94 94),(R u65 Z23 65)⟩,⟨Z921,Z4250,Z921,Z921⟩,⟨(R (R Z1675 u88 88) u94 94),Z5006,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5671,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3465,(R Z7301 u16 16),Z185⟩,⟨(R u87 Z1070 87),Z4554,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1879,(R (R Z5246 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z5782,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3707,Z7463,(R u65 Z437 65)⟩,⟨(R Z1278 u26 26),(R Z4792 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2066,(R Z5370 u124 124),Z2066,Z2066⟩,⟨(R u126 Z2769 126),Z6364,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u45 Z634 45),Z3882,(R (R Z7795 u64 64) u94 94),(R u45 Z634 45)⟩,⟨Z1481,(R Z4885 u8 8),Z1481,Z1481⟩,⟨(R u107 Z2233 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2892 u88 88),Z6800,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3294 126),(R (R Z7007 u70 70) u94 94),(R u1 Z40 1)⟩,⟨Z970,(R Z4358 u124 124),Z970,Z970⟩,⟨Z1769,Z5025,Z1769,Z1769⟩,⟨(R u49 Z2500 49),Z5704,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,(R (R Z7353 u16 16) u94 94),(R u65 Z233 65)⟩,⟨Z1102,Z4628,Z1102,Z1102⟩,⟨(R u109 Z1925 109),Z5272,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2649,Z5828,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z503 78),Z3759,Z7584,(R u78 Z503 78)⟩,⟨Z1384,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1384,Z1384⟩,⟨Z2091,(R Z5394 u124 124),Z2091,Z2091⟩,⟨Z2795,(R Z6448 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z4008 u8 8),Z7843,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z4931,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2249 43),(R (R Z5607 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z2989 126),(R Z6852 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R (R Z7067 u16 16) u64 64),(R u1 Z92 1)⟩,⟨Z998,(R (R Z4442 u26 26) u90 90),Z998,Z998⟩,⟨Z1807,Z5050,Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z5729 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3585,(R Z7377 u16 16),(R (R Z324 u8 8) u23 23)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4720,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1975,Z5299,Z1975,Z1975⟩,⟨(R Z2679 u124 124),(R Z5994 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3806,Z7708,(R u107 Z558 107)⟩,⟨Z1412,(R (R Z4846 u8 8) u124 124),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5439 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R Z6716 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4072 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1601,Z4954,Z1601,Z1601⟩,⟨(R u45 Z2306 45),(R (R Z5625 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3066,(R (R Z6885 u16 16) u70 70),Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z161,Z3384,Z7160,Z161⟩,⟨Z1024,Z4476,Z1024,Z1024⟩,⟨Z1854,Z5213,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z5757,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z3637,(R Z7414 u94 94),Z348⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z4771 u8 8) u26 26) u90 90),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2038,(R (R Z5345 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2718 113),(R Z6134 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z603,Z3845,(R (R Z7775 u64 64) u94 94),Z603⟩,⟨Z1456,(R (R Z4865 u8 8) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2212 43),Z5476,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u24 Z2859 24),(R Z6755 u94 94),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z823,Z4120,Z823,Z823⟩,⟨Z1617,(R (R Z4986 u26 26) u90 90),Z1617,Z1617⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z5644 u26 26) u90 90) u124 124),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3143 109),(R Z6932 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3238,(R Z6967 u70 70),(R u65 Z27 65)⟩,⟨Z932,Z4294,Z932,Z932⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5011,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2481,Z5682,Z2481,Z2481⟩⟩,⟨⟨Z189,Z3491,(R Z7310 u16 16),Z189⟩,⟨Z1077,Z4568,Z1077,Z1077⟩,⟨Z1885,Z5257,Z1885,Z1885⟩,⟨(R u113 Z2614 113),Z5791,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3716,Z7468,Z459⟩,⟨Z1296,(R (R Z4796 u8 8) u124 124),Z1296,Z1296⟩,⟨Z2079,Z5376,Z2079,Z2079⟩,⟨Z2773,Z6406,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3886,(R Z7811 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(R (R Z4895 u8 8) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2237 107),(R (R Z5593 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),(R Z6830 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z3305 126),(R Z7019 u70 70),(R u1 Z44 1)⟩,⟨(R u87 Z980 87),(R (R Z4425 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1774,Z5032,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z5710,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z257,Z3546,(R Z7358 u16 16),Z257⟩,⟨(R u24 Z1106 24),Z4648,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1943,Z5281,Z1943,Z1943⟩,⟨Z2653,(R Z5836 u124 124),Z2653,Z2653⟩⟩,⟨⟨(R u43 Z522 43),Z3763,(R Z7599 u94 94),(R u43 Z522 43)⟩,⟨Z1391,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1391,Z1391⟩,⟨Z2095,Z5407,Z2095,Z2095⟩,⟨(R Z2810 u23 23),(R Z6588 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4032 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(R (R Z4939 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R (R Z5611 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3007 43),Z6857,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,Z7079,(R u1 Z104 1)⟩,⟨(R u24 Z1002 24),(R (R Z4450 u26 26) u90 90),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1827 107),(R (R Z5195 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z5735 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z3599,(R Z7385 u16 16),Z331⟩,⟨(R u87 Z1185 87),(R Z4736 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5304 u124 124),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u49 Z2686 49),Z6007,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3816,(R (R Z7740 u64 64) u94 94),(R Z586 u16 16)⟩,⟨Z1420,(R Z4851 u8 8),Z1420,Z1420⟩,⟨Z2177,Z5445,Z2177,Z2177⟩,⟨(R u87 Z2832 87),(R Z6725 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z811,Z4082,Z811,Z811⟩,⟨Z1605,Z4959,Z1605,Z1605⟩,⟨(R u45 Z2310 45),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3075 u64 64),(R Z6895 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3417,(R Z7166 u64 64),(R Z167 u8 8)⟩,⟨Z1031,Z4496,Z1031,Z1031⟩,⟨Z1861,(R Z5219 u124 124),Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z5763,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z397,Z3653,(R Z7444 u94 94),Z397⟩,⟨(R u24 Z1214 24),(R Z4775 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2047,(R (R (R Z5349 u26 26) u90 90) u124 124),Z2047,Z2047⟩,⟨Z2734,(R Z6272 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z608,Z3858,(R Z7779 u94 94),Z608⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z4870 u8 8),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2218 43),Z5483,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2869,(R Z6773 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4204 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1626,Z4991,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3151 109),(R Z6939 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39450 ok39450)
