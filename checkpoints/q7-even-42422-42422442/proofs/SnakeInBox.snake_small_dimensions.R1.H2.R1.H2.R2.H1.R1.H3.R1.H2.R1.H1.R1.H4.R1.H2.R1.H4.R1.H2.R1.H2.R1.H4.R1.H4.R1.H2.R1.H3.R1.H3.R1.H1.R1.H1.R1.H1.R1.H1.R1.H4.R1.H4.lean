import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 113260301500446) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 7010510420318724866056) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1062977062656868408) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458746023) (lf 116561923440716) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 738668407972724750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1153052362329145452) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 9298276001523035996206) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 8781713109969049321492) (lf 119311307415701) (lf 119311307415701)) (lf 16712130743)) (node (node (lf 10671546503) (lf 105562780467216) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 116010422566962) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810643) (lf 1062942977796014122) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 16912842876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107668971721) (lf 140746615619592) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 8560172059089269456956) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3359091) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 17046683744) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 8781587005880947834894) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712428351662)) (node (node (lf 139279) (lf 1135014319085289502) (lf 139279) (lf 139279)) (node (lf 8120639513) (lf 927847082797678656) (lf 8120639513) (lf 8120639513)) (node (lf 974919) (lf 8707664933691781955620) (lf 974919) (lf 974919)) (lf 136905775554793)) (node (node (lf 118757524668552) (lf 9371765723749927010320) (lf 118757524668552) (lf 118757524668552)) (node (lf 4362575929) (lf 17181597752) (lf 4362575929) (lf 4362575929)) (node (lf 6510321749) (lf 1044932977064607794) (lf 6510321749) (lf 6510321749)) (lf 140204310388927))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 112162400469046) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1153055654153191432) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 1153052359107919932) (lf 1925227) (lf 1925227))) (node (node (lf 1207006482449645572) (lf 3506557) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3422855189) (lf 9297978755151535980574) (lf 3422855189) (lf 3422855189)) (node (lf 5436465169) (lf 1153014973027663892) (lf 5436465169) (lf 5436465169)) (lf 16846348531)) (node (node (lf 114358941237388) (lf 1135014320695902262) (lf 114358941237388) (lf 114358941237388)) (node (lf 8389107771) (lf 122604673761288) (lf 8389107771) (lf 8389107771)) (node (lf 1630359) (lf 1153024869706203172) (lf 1630359) (lf 1630359)) (lf 17114833147)) (node (node (lf 999903581552459918) (lf 95667712540696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681079912863791333380) (lf 140752455188542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 9002947954557074407474) (lf 1826975) (lf 1826975)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 936825693676175372) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742797) (lf 8560226106682844512324) (lf 7315742797) (lf 7315742797))) (node (node (lf 25840603766799) (lf 878288798956634136) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 114912656949392) (lf 7674692292762348781588) (lf 114912656949392) (lf 114912656949392)) (lf 139104933028053)) (node (node (lf 83572884127876) (lf 116561319559252) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956063) (lf 140751649538068) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 8781451911086266007590) (lf 14564368537) (lf 14564368537)) (lf 139105067245805)) (node (node (lf 352291) (lf 783709904489005080) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 639585917635510280) (lf 5302198343) (lf 5302198343)) (node (lf 1089999768121016514) (lf 1098981670956531768) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 138549069316126) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485861384) (lf 7674611221371986198536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 1071986461069115448) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268844169) (lf 3342691) (lf 10268844169) (lf 10268844169)) (node (lf 1071961176664260774) (lf 139651667968076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465414) (lf 8781397854696597929998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438094895)) (node (node (lf 113810124955783) (lf 14228676692) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974220161174) (lf 1135007169977466934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007206549) (lf 1153055654958497812) (lf 134705007206549) (lf 134705007206549)) (lf 17114783927)) (node (node (lf 1253401) (lf 116557896908816) (lf 1253401) (lf 1253401)) (node (lf 140200551768223) (lf 1062965522482430002) (lf 140200551768223) (lf 140200551768223)) (node (lf 1827027) (lf 7674692304856976687146) (lf 1827027) (lf 1827027)) (lf 14093884496544902398014))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498123) (lf 105564793733166) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560226109437932765320) (lf 8707709954294892953608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 8560226102284798001212) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 12215279762) (lf 94568603664414) (lf 12215279762) (lf 12215279762)) (node (lf 8781650092566125297806) (lf 6567779561946705330196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 909417)) (node (node (lf 139277) (lf 878301994572759086) (lf 139277) (lf 139277)) (node (lf 33539064422427) (lf 9298276011418640646208) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777875) (lf 846766893926121508) (lf 1777875) (lf 1777875)) (lf 136905641238745)) (node (node (lf 3959644171) (lf 9298023783451228373008) (lf 3959644171) (lf 3959644171)) (node (lf 141300197744829) (lf 1062965523153518652) (lf 141300197744829) (lf 141300197744829)) (node (lf 8389369941) (lf 140749434191922) (lf 8389369941) (lf 8389369941)) (lf 9445881518900173848766))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 136351656640566) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1152999579327774732) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 8560226103384309628990) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094107669) (lf 7600923336363444011038) (lf 4094107669) (lf 4094107669)) (node (lf 5436448785) (lf 8707664924895688933396) (lf 5436448785) (lf 5436448785)) (lf 2007157)) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 16913006781) (lf 950340894631034892) (lf 16913006781) (lf 16913006781)) (node (lf 6510288981) (lf 9002893903664964468772) (lf 6510288981) (lf 6510288981)) (lf 17114816747)) (node (node (lf 4362330137) (lf 109961363914776) (lf 4362330137) (lf 4362330137)) (node (lf 125907840344261) (lf 1098994321514725456) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 1153049059901898802) (lf 876647) (lf 876647)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 12885688384) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 1098955282677432332) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 8707908152260916215888) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370651179753903570950) (lf 107212585041944) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424767508519) (lf 1144009971319914542) (lf 65424767508519) (lf 65424767508519)) (node (lf 1745107) (lf 1153024868632461332) (lf 1745107) (lf 1745107)) (lf 1135043461982863588)) (node (node (lf 116558232961156) (lf 1135043458626453624) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576082975) (lf 116009483042852) (lf 34638576082975) (lf 34638576082975)) (node (lf 1117012018828214424) (lf 1098969576328593446) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 141304224719069)) (node (node (lf 11611185285) (lf 9150449835259330035736) (lf 11611185285) (lf 11611185285)) (node (lf 15503794375) (lf 666607515399782408) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1062953972912341048) (lf 7852630117) (lf 7852630117)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 11141415048) (lf 1409082) (lf 11141415048) (lf 11141415048)) (node (lf 128107132035271) (lf 846751500763332616) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 140753461166136) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362461201) (lf 138552290541646) (lf 4362461201) (lf 4362461201)) (node (lf 100949364644899552838074382) (lf 9002812826777043746830) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203773452495)) (node (node (lf 7600770206283894702214) (lf 16644595832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362543159) (lf 1135007169977778230) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406036) (lf 9002776810074652622884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306077753)) (node (node (lf 3825410057) (lf 139647641436176) (lf 3825410057) (lf 3825410057)) (node (lf 1144019871287591070) (lf 116011093688376) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1728715) (lf 1153035865225297962) (lf 1728715) (lf 1728715)) (lf 141304358985975))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 128654538793098) (lf 116559910174766) (lf 128654538793098) (lf 128654538793098)) (node (lf 1663051) (lf 8707718961494147710984) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1153035866433257532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 133053122240658) (lf 7084333437505344225310) (lf 133053122240658) (lf 133053122240658)) (node (lf 44535523156041) (lf 7674584206371291693076) (lf 44535523156041) (lf 44535523156041)) (lf 893009)) (node (node (lf 663569) (lf 954870335063883822) (lf 663569) (lf 663569)) (node (lf 94905178124558541550665770) (lf 927851480844189768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777815) (lf 1044925280483213348) (lf 1777815) (lf 1777815)) (lf 1153058410315284696)) (node (node (lf 1302559) (lf 7600977371862391160848) (lf 1302559) (lf 1302559)) (node (lf 17181450430) (lf 140751649865788) (lf 17181450430) (lf 17181450430)) (node (lf 16980353229) (lf 8781496953679609561138) (lf 16980353229) (lf 16980353229)) (lf 141304358969537))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 13422362682) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947140) (lf 6567779557548658819084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 8781695118660283990078) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852204053) (lf 1134993975838244894) (lf 7852204053) (lf 7852204053)) (node (lf 6510223377) (lf 855765297222058004) (lf 6510223377) (lf 6510223377)) (lf 8389599349)) (node (node (lf 12013723795) (lf 1117002671837872200) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244527) (lf 140751649472524) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288969) (lf 1153049058962374692) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 6510092319) (lf 10201333784) (lf 6510092319) (lf 6510092319)) (node (lf 125908377247941) (lf 140753864646772) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 9003083062545895768114) (lf 1990885) (lf 1990885)) (lf 3178765))) (node (node (node (lf 9740205143287027277828) (lf 3359067) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 91277957943849737030778894) (lf 112163608428616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 1153024868095590412) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1153051260938453072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387275) (lf 10603749406) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 900815589428756526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 9002893894868871446548) (lf 1744981) (lf 1744981)) (lf 1135043461982748884)) (node (node (lf 3691192343) (lf 6420151563962208682000) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672815) (lf 1098994318561935396) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007709) (lf 1153035864956862502) (lf 1007709) (lf 1007709)) (lf 141304224522429)) (node (node (lf 10846928735012479320070) (lf 1134990677303361560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777927) (lf 1153002877594271752) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1044942872669356088) (lf 7852564517) (lf 7852564517)) (lf 3244321)))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 15570600072) (lf 13825835086) (lf 15570600072) (lf 15570600072)) (node (lf 114912455598217) (lf 1044909887320424456) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8707718990081450033212) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 167130062766096) (lf 138552693194836) (lf 167130062766096) (lf 167130062766096)) (node (lf 114912858267791) (lf 140747018272782) (lf 114912858267791) (lf 114912858267791)) (lf 1144045712696983758)) (node (node (lf 9346855575561) (lf 878307491057238046) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 7527172407557188288576) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 7010564478907416199204) (lf 974937) (lf 974937)) (lf 113643491687329514818043960)) (node (node (lf 972861642219094152) (lf 94567664451600) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592317) (lf 116012436029496) (lf 4362592317) (lf 4362592317)) (node (lf 1663131) (lf 846774590507515954) (lf 1663131) (lf 1663131)) (lf 141304358953151))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 139649654702126) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772262603) (lf 8707800026287440527368) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 8781713131959281877052) (lf 16712016101) (lf 16712016101))) (node (node (lf 1206973497100812292) (lf 3391869) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852204083) (lf 7084369466302363254814) (lf 7852204083) (lf 7852204083)) (node (lf 5436465225) (lf 1153012774004375572) (lf 5436465225) (lf 5436465225)) (lf 111830139851395719213236274)) (node (node (lf 114908697043081) (lf 900827140072210486) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124557991190806554) (lf 1135043453861691488) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827015) (lf 7010609514903689986084) (lf 1827015) (lf 1827015)) (lf 2056315)) (node (node (lf 105014032031887) (lf 1134986279256850448) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 950373883335802942) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 8707718984583891894322) (lf 1040479) (lf 1040479)) (lf 141304291885248))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 3154468879) (lf 786490) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939109294114897932) (lf 801717703244398604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 9003074061943710777406) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891648401546) (lf 878307490117713936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852040213) (lf 7084369475098456277038) (lf 7852040213) (lf 7852040213)) (node (lf 114912724066449) (lf 1062930883168108564) (lf 114912724066449) (lf 114912724066449)) (lf 139104933028083)) (node (node (lf 46730922074131) (lf 112163273048140) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356211743) (lf 950362885400789012) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973286937) (lf 1153055656032239652) (lf 5973286937) (lf 5973286937)) (lf 14020088509751603462204)) (node (node (lf 6510092305) (lf 7084261376612771282968) (lf 6510092305) (lf 6510092305)) (node (lf 8412634141899923931268) (lf 6936606350433440595976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 936852081955274808) (lf 1892547) (lf 1892547)) (lf 3326221))) (node (node (node (lf 10268778631) (lf 3375457) (lf 10268778631) (lf 10268778631)) (node (lf 105015105904783) (lf 136352864600136) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 1153051256375050252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 9003074085033454960744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 113809185431687) (lf 13087719478) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730988573316399126) (lf 9150512897748741242926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 8707908119275567382548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800631)) (node (node (lf 10268893319) (lf 11543904272) (lf 10268893319) (lf 10268893319)) (node (lf 106115691372703) (lf 950357389318963242) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 8781451913285289263146) (lf 614427) (lf 614427)) (lf 9445872513900345131228)) (node (node (lf 11745419399) (lf 10603675678) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874309) (lf 9002749773083725561864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1062963868517138488) (lf 15638241477) (lf 15638241477)) (lf 3227941))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 116558836432926) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 7674593206973476683784) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1071984262045827128) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (node (lf 131403384938639) (lf 13690994764) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 9002749776382260445198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 1153055660864077932) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 13423370312) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322663) (lf 9372062977818008420398) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771093) (lf 9003074038853966594068) (lf 134704738771093) (lf 134704738771093)) (lf 17114783987)) (node (node (lf 12282224791) (lf 109960827043856) (lf 12282224791) (lf 12282224791)) (node (lf 105015642808479) (lf 122607492333618) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810635) (lf 1071950177184972842) (lf 1810635) (lf 1810635)) (lf 9445872510601273245884))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 17047060606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 7231970428395444469768) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 8707746011679214305340) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 138555109113976) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532684431) (lf 1153035863346249742) (lf 131405532684431) (lf 131405532684431)) (lf 9372022478413690945710)) (node (node (lf 5435957263) (lf 107214062059566) (lf 5435957263) (lf 5435957263)) (node (lf 66524816023577) (lf 954868680561950784) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 8781451909986754379812) (lf 581655) (lf 581655)) (lf 141303956300009)) (node (node (lf 1269787) (lf 1143993478645497872) (lf 1269787) (lf 1269787)) (node (lf 4362575929) (lf 17181696056) (lf 4362575929) (lf 4362575929)) (node (lf 6510321741) (lf 1062947375842525234) (lf 6510321741) (lf 6510321741)) (lf 9445881521099734106334))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 113261912113206) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 639588116658765836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 1153055657642852412) (lf 8255283307) (lf 8255283307))) (node (node (lf 1207006482650996740) (lf 3539325) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7852154917) (lf 9371765731446508404766) (lf 7852154917) (lf 7852154917)) (node (lf 53331750395977) (lf 801722101290909716) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 114358941237384) (lf 1144021519950659638) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389140541) (lf 950362884595482632) (lf 8389140541) (lf 8389140541)) (node (lf 2023575) (lf 8560145024297365651492) (lf 2023575) (lf 2023575)) (lf 16980599027)) (node (node (lf 999903581552427150) (lf 100065759117336) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115941660810297348) (lf 1098994320709419076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 8707908135768241799218) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 4228243471) (lf 112163071557696) (lf 4228243471) (lf 4228243471)) (node (lf 112713566560397) (lf 1044912086343680012) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1153035866970128452) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863553039) (lf 878301993096364056) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 864786790262194222) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 8707709960891962720276) (lf 696403) (lf 696403)) (lf 136905641205973)) (node (node (lf 954846693886673028) (lf 1144030866671910996) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148527) (lf 950352990869733412) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 9002812839971183280166) (lf 16711885001) (lf 16711885001)) (lf 139105067245757)) (node (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 6912860231) (lf 7010402333927667777544) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 140750105313336) (lf 1876069) (lf 1876069)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 15637733541) (lf 139648580960286) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614661) (lf 801715504221143048) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1099008059235991608) (lf 1892455) (lf 1892455))) (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071952929991475342) (lf 116562057658446) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100948774286038799349235726) (lf 6936741461720796839950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485263)) (node (node (lf 113811198697607) (lf 786467) (lf 113811198697607) (lf 113811198697607)) (node (lf 1107986125593821334) (lf 1144014369366425654) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 6567788577942053109796) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 1677893641) (lf 9664462864) (lf 1677893641) (lf 1677893641)) (node (lf 864796144030826654) (lf 1098994319501459506) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1827019) (lf 8707709972986590625834) (lf 1827019) (lf 1827019)) (lf 14093884496544365527102))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 109962840309806) (lf 95669055742090) (lf 95669055742090)) (node (lf 8560262138234951729288) (lf 1153024867827154952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032807) (lf 8707800054874742849596) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 16241836211) (lf 1144008873956327454) (lf 16241836211) (lf 16241836211)) (node (lf 8781650092566125265038) (lf 738671706507608084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 909393)) (node (node (lf 5435957261) (lf 900827139535339566) (lf 5435957261) (lf 5435957261)) (node (lf 67624059232299) (lf 7600977402648716738632) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827033) (lf 855774093315080228) (lf 1827033) (lf 1827033)) (lf 141303956185305)) (node (node (lf 10671579283) (lf 9371810759746200797200) (lf 10671579283) (lf 10671579283)) (node (lf 12953567420) (lf 1062972120223285308) (lf 12953567420) (lf 12953567420)) (node (lf 8389369933) (lf 7010609522600271380530) (lf 8389369933) (lf 8389369933)) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 138550679928886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 6567707499954620760076) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 8781587032269226901566) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852236857) (lf 864777996316704798) (lf 7852236857) (lf 7852236857)) (node (lf 6510223433) (lf 9002812830075578630164) (lf 6510223433) (lf 6510223433)) (lf 8121131123)) (node (node (lf 10403094675) (lf 927851487487967304) (lf 10403094675) (lf 10403094675)) (node (lf 16912982188) (lf 950357387305697292) (lf 16912982188) (lf 16912982188)) (node (lf 5973385289) (lf 1153029267752779812) (lf 5973385289) (lf 5973385289)) (lf 1144052860663513322)) (node (node (lf 6509813785) (lf 112160387203096) (lf 6509813785) (lf 6509813785)) (node (lf 112713432342661) (lf 140751650029648) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 8781713126461723738162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 136352327729216) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 140746884055052) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 8781695128555888640080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81605370723237347941498886) (lf 1135014318682636312) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638307680295) (lf 9371810776238875213870) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 8560145015501272629268) (lf 1728707) (lf 1728707)) (lf 1135043461982863572)) (node (node (lf 116558434312324) (lf 1144052856904466556) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705583) (lf 122606552809508) (lf 69823216705583) (lf 69823216705583)) (node (lf 778333) (lf 140748628885542) (lf 778333) (lf 778333)) (lf 141304224719037)) (node (node (lf 15369347237) (lf 954846690329395224) (lf 15369347237) (lf 15369347237)) (node (lf 13490512007) (lf 6936642379230459625480) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1071961172301299768) (lf 7315693637) (lf 7315693637)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 15570616484) (lf 12886310976) (lf 15570616484) (lf 15570616484)) (node (lf 114912455614601) (lf 855758700152291336) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 140753863868472) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 532527) (lf 139651802185806) (lf 532527) (lf 532527)) (node (lf 114912858300615) (lf 936826793187803150) (lf 114912858300615) (lf 114912858300615)) (lf 140203773452463)) (node (node (lf 7600842263877932630150) (lf 16913031292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655833) (lf 1135012667535654970) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 1153014974101405732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543863466164312)) (node (node (lf 84122774184073) (lf 711647912404434960) (lf 84122774184073) (lf 84122774184073)) (node (lf 9371810785588483047582) (lf 122608163455032) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2056403) (lf 1153049059365027882) (lf 2056403) (lf 2056403)) (lf 141304358985967))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 11677728814) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 8781505937789120135176) (lf 5302231115) (lf 5302231115)) (node (lf 16712016103) (lf 8707908141265799938108) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 4094107699) (lf 783713203023888414) (lf 4094107699) (lf 4094107699)) (node (lf 53331750412365) (lf 9002749779680795328532) (lf 53331750412365) (lf 53331750412365)) (lf 860241)) (node (node (lf 79724190736521) (lf 107214061436974) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 954873078608461896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 1062939679261130788) (lf 1728711) (lf 1728711)) (lf 1121531563521933528)) (node (node (lf 4228112399) (lf 918813495263854608) (lf 4228112399) (lf 4228112399)) (node (lf 17181450428) (lf 140750105600060) (lf 17181450428) (lf 17181450428)) (node (lf 138553297895628) (lf 9002857882564526833714) (lf 138553297895628) (lf 138553297895628)) (lf 141304224751809))) (node (node (node (lf 4765048839) (lf 3457357) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 13690830906) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 738667308461096972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 9003056047545201262654) (lf 16846282987) (lf 16846282987))) (node (node (lf 774698310208405636) (lf 9664225296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4093943829) (lf 95669055127598) (lf 4093943829) (lf 4093943829)) (node (lf 114912858317001) (lf 882786895388934164) (lf 114912858317001) (lf 114912858317001)) (lf 8121131093)) (node (node (lf 12013756563) (lf 1144024269602144328) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244511) (lf 1062965520066510862) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120967257) (lf 9003074047650059616292) (lf 8120967257) (lf 8120967257)) (lf 14020088513050675347516)) (node (node (lf 4362280977) (lf 136349643374616) (lf 4362280977) (lf 4362280977)) (node (lf 117111747289221) (lf 140753864745076) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1153052358436831282) (lf 1876163) (lf 1876163)) (lf 3195149))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105904807) (lf 113263120072776) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629957) (lf 1153029266142167052) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1153052360450097232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855638) (lf 9150485876150976970798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 1153029266679037972) (lf 51132995510293) (lf 51132995510293)) (lf 2023543)) (node (node (lf 3691241495) (lf 7084234350616960499728) (lf 3691241495) (lf 3691241495)) (node (lf 69823216672799) (lf 1099000915631702052) (lf 69823216672799) (lf 69823216672799)) (node (lf 761883) (lf 1153049059096592422) (lf 761883) (lf 761883)) (lf 139104664527037)) (node (node (lf 10847144912193109418018) (lf 11544018974) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486430125394151096454) (lf 6567779555349635563528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1098986069003108408) (lf 6778560549) (lf 6778560549)) (lf 3277089)))) (node (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 14228488276) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1062924286098341896) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 9002866895261339729980) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 8707709957593427836942) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983726)) (node (node (lf 1140973581) (lf 918841536971112478) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 7822320312737077985344) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 7231925407792333471780) (lf 729111) (lf 729111)) (lf 13872496543862660726840)) (node (node (lf 118757524684948) (lf 7379481334988652527632) (lf 118757524684948) (lf 118757524684948)) (node (lf 4362592317) (lf 127557509644344) (lf 4362592317) (lf 4362592317)) (node (lf 2056347) (lf 855781789896474674) (lf 2056347) (lf 2056347)) (lf 141304358887615))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884139) (lf 12214288438) (lf 130304812884139) (lf 130304812884139)) (node (lf 13758980235) (lf 8781587002582412951560) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 9003074060844199149628) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094058533) (lf 7527091324072197799966) (lf 4094058533) (lf 4094058533)) (node (lf 44535523123217) (lf 6567806583544469602324) (lf 44535523123217) (lf 44535523123217)) (lf 16577896691)) (node (node (lf 79724123619464) (lf 918841538581725238) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548349) (lf 74772361183240) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 7674692301558441803812) (lf 2023647) (lf 2023647)) (lf 8523849851)) (node (node (lf 105014031999119) (lf 9298275985030361579536) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 1004417078864248894) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 8781505960878864318514) (lf 778271) (lf 778271)) (lf 141304291852480))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 7449468971) (lf 16643981370) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 7010564465713276665868) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 1153051259730493502) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 900827137522073616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363464596172407341076) (lf 7379517380278345973806) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 114912791199944) (lf 1098959680723943444) (lf 114912791199944) (lf 114912791199944)) (lf 136905641320661)) (node (node (lf 5704458261) (lf 1117004870861127756) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 950367283447365652) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901657) (lf 6936741474914936373286) (lf 8120901657) (lf 8120901657)) (lf 141304224768245)) (node (node (lf 1297071879068254224) (lf 711652310450946072) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 8412670170696942895236) (lf 7010393326728413020168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1044938474622779448) (lf 1990891) (lf 1990891)) (lf 3162383))) (node (node (node (lf 13490004103) (lf 3408225) (lf 13490004103) (lf 13490004103)) (node (lf 131404458746027) (lf 138551887888456) (lf 131404458746027) (lf 131404458746027)) (node (lf 8117504253868195217548) (lf 1153052355886694412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 1153051262549065832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938927759) (lf 1597498) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015642841255) (lf 954858784957300782) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 8781695095570539806740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130803)) (node (node (lf 12282175639) (lf 95667175669776) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117047) (lf 116009885696042) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 9002812842170206535722) (lf 1007643) (lf 1007643)) (lf 9445872513900345131196)) (node (node (lf 15503581351) (lf 105563719991326) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 1153011673687425032) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1071971067906097208) (lf 15638241445) (lf 15638241445)) (lf 3309861))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 10603986974) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 765686707202113544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1099005860212703288) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458745999) (lf 136353133035596) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1153011674090078222) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1153055660998295662) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198697611) (lf 13691805772) (lf 113811198697611) (lf 113811198697611)) (node (lf 855784546461073558) (lf 864791188308705334) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007206597) (lf 1153051256911921172) (lf 134705007206597) (lf 134705007206597)) (lf 16577880247)) (node (node (lf 12282159239) (lf 112159850332176) (lf 12282159239) (lf 12282159239)) (node (lf 140200551833775) (lf 950367285460631602) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056413) (lf 1098971775351849002) (lf 2056413) (lf 2056413)) (lf 2089087))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1409359877) (lf 1409359877)) (node (lf 96218878664843) (lf 100067235512366) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769540) (lf 7674692286165279014920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 8781532987974186729532) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 139654620758136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297862) (lf 1153049057485979662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449976937)) (node (node (lf 1140957193) (lf 136352529481848) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399019) (lf 9150539929242110165056) (lf 34638710399019) (lf 34638710399019)) (node (lf 974871) (lf 9002812838871671652388) (lf 974871) (lf 974871)) (lf 141303956283625)) (node (node (lf 3959676955) (lf 7379562399781945344016) (lf 3959676955) (lf 3959676955)) (node (lf 532541) (lf 950367286131720252) (lf 532541) (lf 532541)) (node (lf 8389402717) (lf 1071954575231483954) (lf 8389402717) (lf 8389402717)) (lf 9445881521099733975230))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 116560447045686) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 7010402336126691033100) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 8707746012778725933118) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852154901) (lf 864777994169171998) (lf 7852154901) (lf 7852154901)) (node (lf 5436448841) (lf 6936777493816350752788) (lf 5436448841) (lf 5436448841)) (lf 16846315699)) (node (node (lf 114358941221000) (lf 13087014970) (lf 114358941221000) (lf 114358941221000)) (node (lf 139101174472877) (lf 1062965519663857672) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076798002143725928598) (lf 9002866882067200196644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599019)) (node (node (lf 8191210140077751713934) (lf 10201022488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 140751649931332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 8781695112063214223410) (lf 843877) (lf 843877)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 113262583201856) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871693) (lf 1062926485121597452) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 1153049061109858372) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863667727) (lf 900827138058944536) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930791) (lf 95663954542638) (lf 34638441930791) (lf 34638441930791)) (node (lf 942163) (lf 8781496937186935144468) (lf 942163) (lf 942163)) (lf 139104664461525)) (node (node (lf 116558434312338) (lf 136352529055840) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576148511) (lf 950357388916310052) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 936839987327336486) (lf 14564270233) (lf 14564270233)) (lf 139105067180221)) (node (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 7674485120582419595272) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 936853181466918968) (lf 7047258181) (lf 7047258181)) (lf 3358995)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 15637733513) (lf 11678351406) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 7674647250169005228040) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 140753326932024) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 3244397) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664260750) (lf 13825212494) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465358) (lf 801718802756026382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485231)) (node (node (lf 113811198828687) (lf 786499) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 9150449851752004452406) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406084) (lf 6567806592340562624548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372063017957968363702)) (node (node (lf 3825410069) (lf 136349106503696) (lf 3825410069) (lf 3825410069)) (node (lf 1144019871287656622) (lf 1099000916571226162) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2056415) (lf 8781496949281563050026) (lf 2056415) (lf 2056415)) (lf 14093884494345342271550))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 112161863598126) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262142083443769480) (lf 7674701293364533772296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032805) (lf 8781587031169715273788) (lf 8121032805) (lf 8121032805))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 133053122240658) (lf 6715398556030482104350) (lf 133053122240658) (lf 133053122240658)) (node (lf 8781650092016033906830) (lf 6936714443421567451156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7315726417)) (node (node (lf 139273) (lf 918841538044854318) (lf 139273) (lf 139273)) (node (lf 34638576115755) (lf 918844281589432392) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 882795691481956388) (lf 1777863) (lf 1777863)) (lf 9445854497302812360920)) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 140750441922748) (lf 1098994320172548156) (lf 140750441922748) (lf 140750441922748)) (node (lf 14832804045) (lf 7674692309255023198258) (lf 14832804045) (lf 14832804045)) (lf 141304359002361))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 139650191573046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132458639373) (lf 666609714423037964) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 1153035866567475262) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825508373) (lf 9371810767442782191646) (lf 3825508373) (lf 3825508373)) (node (lf 53331750363153) (lf 1153019371074240532) (lf 53331750363153) (lf 53331750363153)) (lf 8389566579)) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 950362884863918092) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 9002947946860493013028) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 4362330129) (lf 113259898847256) (lf 4362330129) (lf 4362330129)) (node (lf 125908377215173) (lf 1099005866588143720) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 9003074055346641010738) (lf 1892581) (lf 1892581)) (lf 3227913))) (node (node (node (lf 9740205138888510980100) (lf 3473751) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 138551351017536) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960662733) (lf 7674692288364302270476) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1153049061915164752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81605370723245044590043142) (lf 1144021517937393688) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34638307581975) (lf 7600959373956556062766) (lf 34638307581975) (lf 34638307581975)) (node (lf 1990867) (lf 8781505944386189901844) (lf 1990867) (lf 1990867)) (lf 1117027414004498644)) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 950362886474530852) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 8707709970787567370278) (lf 761939) (lf 761939)) (lf 141304224653533)) (node (node (lf 125355869642884) (lf 9150539907251877609496) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503843527) (lf 7674512142180183867400) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1098982770468175928) (lf 7315693605) (lf 7315693605)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 127554490237064) (lf 13423181896) (lf 127554490237064) (lf 127554490237064)) (node (lf 119311039013061) (lf 882780298319167496) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 7674701321951836094524) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 385041) (lf 14227865684) (lf 385041) (lf 385041)) (node (lf 131405666967755) (lf 1071934784022183950) (lf 131405666967755) (lf 131405666967755)) (lf 131407143362735)) (node (node (lf 7600842271574514024582) (lf 17047249022) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639543) (lf 1144019866924613690) (lf 8120639543) (lf 8120639543)) (node (lf 729171) (lf 801730897383931940) (lf 729171) (lf 729171)) (lf 13872496543863466164280)) (node (node (lf 119307280490633) (lf 783720902826508304) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019320927797406) (lf 122608297689144) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1728667) (lf 1153051258388316202) (lf 1728667) (lf 1728667)) (lf 141304358985919))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 136351119769646) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 1153025967338799112) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 8781695117560772362300) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 9371729702649489375262) (lf 3825623077) (lf 3825623077)) (node (lf 5436465229) (lf 1153011674492731412) (lf 5436465229) (lf 5436465229)) (lf 1657385143260479568)) (node (node (lf 114908697059469) (lf 1144021519413788718) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124558541550600218) (lf 927853679867445324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 1098968476816965668) (lf 2023635) (lf 2023635)) (lf 1153058410315186392)) (node (node (lf 86441664369572064459407374) (lf 927820694518611984) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 140752455172156) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1153024870645727282) (lf 794719) (lf 794719)) (lf 141304291885304))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 3154468903) (lf 13825065018) (lf 3154468903) (lf 3154468903)) (node (lf 100344827885064449117683724) (lf 9002749775282748817420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 1153049060707205182) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 13087408144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852236837) (lf 139649520484410) (lf 7852236837) (lf 7852236837)) (node (lf 114912858316945) (lf 936830091722686484) (lf 114912858316945) (lf 114912858316945)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 950352989795991572) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288921) (lf 1153051257985663012) (lf 6510288921) (lf 6510288921)) (lf 14020088513050675216444)) (node (node (lf 6509764625) (lf 138548666662936) (lf 6509764625) (lf 6509764625)) (node (lf 8412670172896167502018) (lf 5239505895649074839560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1153055656971763762) (lf 1925351) (lf 1925351)) (lf 3244301))) (node (node (node (lf 9731907719) (lf 3440987) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 116561655005256) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1153035863212032012) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 1153055658985029712) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365063) (lf 1597612) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104703966975552176150) (lf 7822347324439237607470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 9002947938064399990804) (lf 64327135043605) (lf 64327135043605)) (lf 8523817079)) (node (node (lf 10268893331) (lf 684626314640162832) (lf 10268893331) (lf 10268893331)) (node (lf 69823216607263) (lf 140751649669156) (lf 69823216607263) (lf 69823216607263)) (node (lf 680011) (lf 1153051258119880742) (lf 680011) (lf 680011)) (lf 139104664395965)) (node (node (lf 10847144907794593103878) (lf 95668115193886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 738665109437841416) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 140750642249784) (lf 15906709733) (lf 15906709733)) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3227955) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 1409120) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119310502109321) (lf 1071931485487300616) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1153025970828460092) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 3959873587) (lf 16643981408) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717255) (lf 8781496933888400261134) (lf 131405532717255) (lf 131405532717255)) (lf 1076488969238724782)) (node (node (lf 44531361898509) (lf 107212987695134) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543129) (lf 900825485033406528) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 7674647265562168016932) (lf 680007) (lf 680007)) (lf 13872496542763149099064)) (node (node (lf 972861642219094152) (lf 783705506442493968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592313) (lf 134154579509304) (lf 4362592313) (lf 4362592313)) (node (lf 9224371956932425629850) (lf 882803388063350834) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578889919))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 9002947931467330224136) (lf 15772278987) (lf 15772278987)) (node (lf 16712016073) (lf 1153051259596275772) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094058517) (lf 7600878300367170224158) (lf 4094058517) (lf 4094058517)) (node (lf 6510223439) (lf 765693304271880212) (lf 6510223439) (lf 6510223439)) (lf 16846332147)) (node (node (lf 936828446616682632) (lf 954870335600754742) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575931) (lf 116007603994632) (lf 4362575931) (lf 4362575931)) (node (lf 1826967) (lf 8707709969688055742500) (lf 1826967) (lf 1826967)) (lf 8389615675)) (node (node (lf 999886538786652302) (lf 86871619387416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 1099000917376532542) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1153025970157371442) (lf 1827023) (lf 1827023)) (lf 141304157634752))) (node (node (node (lf 10134610055) (lf 3490127) (lf 10134610055) (lf 10134610055)) (node (lf 4228243495) (lf 16912449594) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323595) (lf 9002812825677532119052) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 1153052359242137662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401540) (lf 918841536031588368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716799950966112292) (lf 7600878309163263246382) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 114912791199888) (lf 140747420925972) (lf 114912791199888) (lf 114912791199888)) (lf 139104664576213)) (node (node (lf 117108257235091) (lf 1144026468625399884) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356146207) (lf 1062965520469164052) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368585) (lf 8781415882289246978086) (lf 14564368585) (lf 14564368585)) (lf 141304224768237)) (node (node (lf 303139) (lf 6715398552731947221016) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 7674476113383164837896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1062952873400696888) (lf 1925315) (lf 1925315)) (lf 3211535))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971407) (lf 139651399532616) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 1153055654421626892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1153052362060709992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 113810124972175) (lf 12885426211) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642841239) (lf 1116988373153349678) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 9003056024455457079316) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114800375)) (node (node (lf 10671546515) (lf 100065222246416) (lf 10671546515) (lf 10671546515)) (node (lf 106115691307167) (lf 950362886877184042) (lf 106115691307167) (lf 106115691307167)) (node (lf 104576584825608356753915930) (lf 855777391849963562) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345000124)) (node (node (lf 12282290311) (lf 109961766567966) (lf 12282290311) (lf 12282290311)) (node (lf 48933166948361) (lf 6272640657369000624136) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1098992666072973368) (lf 16443613413) (lf 16443613413)) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 136350046027806) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 7010528434717234380808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 140753058463800) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3195235) (lf 13490004101) (lf 13490004101)) (node (lf 855780147877691534) (lf 138552156323916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806735) (lf 6936723447322287325198) (lf 61028331806735) (lf 61028331806735)) (lf 7449731119)) (node (node (lf 96217938911367) (lf 13826023502) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974220161190) (lf 1116992771199549494) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330671253) (lf 1153052356423565332) (lf 121510330671253) (lf 121510330671253)) (lf 17114783975)) (node (node (lf 6715326495144419672198) (lf 113259361976336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833759) (lf 950373882530496562) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 140748897321002) (lf 1810587) (lf 1810587)) (lf 14093884496544902529118))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 11677417518) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 8560136001704948105224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1153029269363392572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 139654889193596) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 1153051256509267982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 909421)) (node (node (lf 44531361882121) (lf 139651064365182) (lf 44531361882121) (lf 44531361882121)) (node (lf 33539064487979) (lf 9298113881832055013440) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038938879508502) (lf 1153019372147982372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956283609)) (node (node (lf 3959644179) (lf 864770299735310352) (lf 3959644179) (lf 3959644179)) (node (lf 532537) (lf 950373883201585212) (lf 532537) (lf 532537)) (node (lf 6241820749) (lf 1098976173398360114) (lf 6241820749) (lf 6241820749)) (lf 9445881521099197104318))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 12214599734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 7674485122781442850828) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1153029269497610302) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094107685) (lf 1144001175226892318) (lf 4094107685) (lf 4094107685)) (node (lf 6510223437) (lf 7010564470111323176980) (lf 6510223437) (lf 6510223437)) (lf 9224480056519836713138)) (node (node (lf 82814444134824463330082835) (lf 107215269396544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12886450348) (lf 140751649439752) (lf 12886450348) (lf 12886450348)) (node (lf 1777753) (lf 1153025969217847332) (lf 1777753) (lf 1777753)) (lf 17114816755)) (node (node (lf 2080579601) (lf 105563317338136) (lf 2080579601) (lf 2080579601)) (node (lf 117111747322053) (lf 1071979320820219984) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 9003056040948131495986) (lf 876645) (lf 876645)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 116561118134336) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301381) (lf 1071933684510556172) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944845590604) (lf 1153051260133146692) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 81604190059559036492267526) (lf 954870333587488792) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 1116988373153038382) (lf 31339772698647) (lf 31339772698647)) (node (lf 679955) (lf 9002857866071852417044) (lf 679955) (lf 679955)) (lf 9298276040563618513108)) (node (node (lf 954846693886673028) (lf 138551552344160) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 1004400584444756004) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711884953) (lf 1062940778772758566) (lf 16711884953) (lf 16711884953)) (lf 141304224719085)) (node (node (lf 1315106069256880132) (lf 864774697781821464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893181639) (lf 6567707497755597504520) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 1044939574134423608) (lf 7047258149) (lf 7047258149)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 15637717129) (lf 12215222326) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 9002812823478508863496) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1099009158747635768) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490135177) (lf 3309933) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176664227982) (lf 136353267253326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929432590) (lf 8781451897892126474254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131407411798191)) (node (node (lf 6420178585566483398790) (lf 1597536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 765702100364902436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2039929)) (node (node (lf 31337759285257) (lf 138548129792016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 140752455090226) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826971) (lf 1153024870108856362) (lf 1826971) (lf 1826971)) (lf 115457101795695841518534718))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575370) (lf 113261375242286) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560262142083443753096) (lf 8560145008904202862600) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032777) (lf 9002947960054632546364) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 16241811602) (lf 783713200473751582) (lf 16241811602) (lf 16241811602)) (node (lf 1712209) (lf 7010501419716539875348) (lf 1712209) (lf 1712209)) (lf 893033)) (node (node (lf 5435957257) (lf 927848737299611694) (lf 5435957257) (lf 5435957257)) (node (lf 94902964506261946789871642) (lf 7822347338732888768584) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023641) (lf 936838887815708708) (lf 2023641) (lf 2023641)) (lf 1153058410315284712)) (node (node (lf 86871821664394) (lf 900799096754339856) (lf 86871821664394) (lf 86871821664394)) (node (lf 140750441922748) (lf 140750105501756) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353237) (lf 8707709977384637136946) (lf 16980353237) (lf 16980353237)) (lf 141304359002305))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 12885426234) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 9002677717688710758412) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8707908142365311565886) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852204069) (lf 927828391100006430) (lf 7852204069) (lf 7852204069)) (node (lf 5436416017) (lf 846758097833099284) (lf 5436416017) (lf 5436416017)) (lf 68727597867093)) (node (node (lf 10403111059) (lf 109964249792584) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 1098994316951322636) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 1153035864822644772) (lf 5973385241) (lf 5973385241)) (lf 68727329366077)) (node (node (lf 6509813777) (lf 116558433779736) (lf 6509813777) (lf 6509813777)) (node (lf 117111478853765) (lf 1099008065611399276) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 1153051258925187122) (lf 1925349) (lf 1925349)) (lf 3293449))) (node (node (node (lf 9740205143287027277830) (lf 3490135) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049777679) (lf 139650862661696) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301325) (lf 8707709956493916209164) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 8781713142954398154832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365067) (lf 10603487262) (lf 87420906365067) (lf 87420906365067)) (node (lf 93694038668630720082395158) (lf 7822320302841473335342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 1153025968144105492) (lf 1728659) (lf 1728659)) (lf 1135041812513980628)) (node (node (lf 2080579607) (lf 5829855753602429288464) (lf 2080579607) (lf 2080579607)) (node (lf 34638307647519) (lf 1004407181514620964) (lf 34638307647519) (lf 34638307647519)) (node (lf 761931) (lf 1153024869840420902) (lf 761931) (lf 761931)) (lf 141304224653501)) (node (node (lf 1368103) (lf 1116976278525444120) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 9002677715489687502856) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 140750239547448) (lf 7852564549) (lf 7852564549)) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 15570616456) (lf 13691617356) (lf 15570616456) (lf 15570616456)) (node (lf 128107132035269) (lf 936823494652919816) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8560145037491505184828) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 532497) (lf 136353669906516) (lf 532497) (lf 532497)) (node (lf 131405666967751) (lf 1098956382189060110) (lf 131405666967751) (lf 131405666967751)) (lf 140203773255855)) (node (node (lf 1187857) (lf 878301993499017246) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 138546787385402) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 6936777502612443775012) (lf 729159) (lf 729159)) (lf 13872496543863466033208)) (node (node (lf 84122707067016) (lf 927836090902626320) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 116011630624824) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1153052357899960362) (lf 2056395) (lf 2056395)) (lf 141304358953199))) (node (node (node (lf 9463472261) (lf 3440955) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 138550143057966) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 8560226073697495678984) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 1153049060572987452) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 3825623061) (lf 819741997492781086) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412361) (lf 747678905762365460) (lf 53331750412361) (lf 53331750412361)) (lf 1990771)) (node (node (lf 114908697059465) (lf 878307492667850806) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178115550791936065562) (lf 1117009263874277460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728663) (lf 140748494667812) (lf 1728663) (lf 1728663)) (lf 1153058410180968664)) (node (node (lf 105014032031895) (lf 9150539902853831098384) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 936853181668393022) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 8560145031993947045938) (lf 778319) (lf 778319)) (lf 1157564759124410560))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 4228243499) (lf 14227767354) (lf 4228243499) (lf 4228243499)) (node (lf 100344827939109294114947084) (lf 1153011673955860492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 8781713133058793504830) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 878301992559493136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852236821) (lf 819750793585803310) (lf 7852236821) (lf 7852236821)) (node (lf 114912858284177) (lf 1044916484390191124) (lf 114912858284177) (lf 114912858284177)) (lf 8389566549)) (node (node (lf 1220629) (lf 954875284275494988) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 116008409301012) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901705) (lf 9003083054849314373668) (lf 8120901705) (lf 8120901705)) (lf 14020088513050138345532)) (node (node (lf 6510092313) (lf 139648178307096) (lf 6510092313) (lf 6510092313)) (node (lf 7822338331541218279556) (lf 630578718380752904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 855787287454646328) (lf 1990887) (lf 1990887)) (lf 3293453))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971431) (lf 13422559304) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 1153049057351761932) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 8781713156148537688168) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96216999387271) (lf 13087653934) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407757334) (lf 927837187193028654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1153035863748902932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147447)) (node (node (lf 10671562903) (lf 86871082516496) (lf 10671562903) (lf 10671562903)) (node (lf 106115691372719) (lf 140752454975524) (lf 106115691372719) (lf 106115691372719)) (node (lf 1007691) (lf 801734195918815274) (lf 1007691) (lf 1007691)) (lf 139104127525053)) (node (node (lf 12282355879) (lf 100066161770526) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 7674584199774221926408) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1044949469739221048) (lf 16443580645) (lf 16443580645)) (lf 3195173)))) (node (node (node (node (lf 873778601320824964) (lf 3375413) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10994736881380318601250) (lf 16644407416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128106595131529) (lf 1098953083654176776) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 7674728343549600366652) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3506545) (lf 2885902347) (lf 2885902347)) (node (lf 7717969971) (lf 16912449632) (lf 7717969971) (lf 7717969971)) (node (lf 113813078204559) (lf 1153024868229808142) (lf 113813078204559) (lf 113813078204559)) (lf 1144045712696787118)) (node (node (lf 1140973577) (lf 1116999920575774750) (lf 1140973577) (lf 1140973577)) (node (lf 8120705081) (lf 918839883542921280) (lf 8120705081) (lf 8120705081)) (node (lf 974931) (lf 8560090981101837107236) (lf 974931) (lf 974931)) (lf 141303956300021)) (node (node (lf 118757524684936) (lf 9150404794865009737744) (lf 118757524684936) (lf 118757524684936)) (node (lf 532543) (lf 134155384815672) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 936846584397103154) (lf 1810525) (lf 1810525)) (lf 140204578824383))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 109963377180726) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 1153035862943596552) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425608) (lf 9003083068043453907004) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1207006482650996746) (lf 3473789) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 7852236851) (lf 9150404802561591132190) (lf 7852236851) (lf 7852236851)) (node (lf 53331750412305) (lf 9002776801278559600660) (lf 53331750412305) (lf 53331750412305)) (lf 16443662515)) (node (node (lf 936828446616682632) (lf 107214598307894) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723839311931) (lf 74773166489608) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023623) (lf 9002857874867945439268) (lf 2023623) (lf 2023623)) (lf 8523833403)) (node (node (lf 999903581552459926) (lf 11543969816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 140751649882174) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 9002893911361545863218) (lf 2089183) (lf 2089183)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 17046683706) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082829) (lf 855760899175546892) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1153055657777070142) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966112276) (lf 819750796135940142) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 114912791167120) (lf 7010609506107596963860) (lf 114912791167120) (lf 114912791167120)) (lf 139104933028069)) (node (node (lf 117108257235077) (lf 113262784675918) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956079) (lf 1098994317488193556) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711885013) (lf 801731996895559718) (lf 16711885013) (lf 16711885013)) (lf 141304224768189)) (node (node (lf 319523) (lf 7084333434206809341976) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1152998479547695112) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1071960072789655608) (lf 1990851) (lf 1990851)) (lf 3244303))) (node (node (node (lf 9731907717) (lf 3473761) (lf 9731907717) (lf 9731907717)) (node (lf 105015105872015) (lf 113263388508236) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 6567779558648170446862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 1153055660595642472) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113811198713999) (lf 12885450816) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418983) (lf 1135002771931267118) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 1153049057888632852) (lf 134704738771141) (lf 134704738771141)) (lf 16712130791)) (node (node (lf 12282159251) (lf 9664151568) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117039) (lf 1098994318964588586) (lf 140200686117039) (lf 140200686117039)) (node (lf 1827037) (lf 936842186350592042) (lf 1827037) (lf 1827037)) (lf 9445872513899808129212)) (node (node (lf 15503646887) (lf 112160789856286) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 747672308692598792) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 140751447654456) (lf 15906676933) (lf 15906676933)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p37043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14327bec43109013dee274850c9103220c4404f2d8c963cb27bcc14d05513dde34686930bc13dd639e833f0ea90ebe3d88381075d3dce14e8daa9ee3159c0cd4f6f8d0a1e2a7b6c31305e53dae2e083791ed3060c0df4f678ace3d127b2c1ad01de06f2418c83f10613d8e1a18f3a9ec319441164f5f90f23d7646388c49eb716e437c835b0f113d662dc86f906e61e227abc205061d3d561b18dbc9e9f1be41ad8f4e9ea70f9c2164861917622e242fc8610eaa22ac45e42df853a0b7a425c40910be22ec4254f51853a0cca7a4c5671e913d3e2dc873b1e761e247a6c8b91e9722ec4644f4982ee066a7a3c6150f453a8e75188b89e8b05ec0cd4f4389d21b8c75785e09e831b6436f85e08fdb220c3f64f3f9102220c4574f3d82f61c241844f3b8e761d5279cc55f0e613cde0d681be83cf00d40f34f358b5a0f1c2874f33814e19fe13b867e8fff1ffc45987c88c4b189431185449e63195c34d4eb38e121e92606c5db02a60aba5f6cbed1d663032797c6030a161bc2796c5f50cf53c9679282189e571944053823d045d3c9630d8f249e53188434d40dd8162167206cc0d9001a0372793c56703393c9602f82069e47150c0ce4bf78ace1bf43994bed982e001c5fb82cd059e2fb2790c6030dd13c7e325824e84db191c136809b04413c7602e85449e37185434d4f19813609a41104f178e023c462b1863d0e653c3e1da844f0789211643b88449e0f20743fa446588ca11dc2ce4f0387d210b2780c14d1dfb00fc0b04efb8c8a199a77cc6170bc13ba61f5801e9db717542ed8207002a0ac276cc0130032081c2eb82b09daf025408d80b89dab15742a24ec1808e142c0b44eb3800e2fdc15a8c169d2b011c75947378d7e0aaa397c72f0a5e1cda61ec62100be3a523e9c8b50fa530ee46388a49873176c34d4c3782360a623dfc6150f7d30b63ff88b3102a0a62604c6010cf1300e32c859c97cb228c44643dd876e11d41ee4bdd876a17bc27a83c4912711cc230859c8f07165c23f477b8ef616143c14891805604a405c480b876e0f723e1c0650a891efe3cd869a8d6f02b435041e390123b4a003c007182e3c5c6068ed7187a0b443e14007982e001c60681e31872090461b41e3800e30340f18c3d05a23ba20f1c007181a1adc61281eb0d7e3bf2003cc17057230f40f18891000e0a746048327184a08fc5ee8097048230e41968c2d03d63bec604864518063b04110880b0f7e200477c81f303e2175c2ed860f00a230ec5f282851e1d22461198c250d6e224c60647c58f8a224235bcf07029a1ada40ec8b30ffd078e0f081e31812303460b881d046630de61282c905962fb65f68edf187920760f18c0d1db61f0e5f68045029a3c4235bcf0317d90a962f483b5005e113c1e286d70ccd001e76c8c0d1daa305c15982b91e323c5c6128c3d181207ac1208f011872202c40687bf0f86200440e86af186e30fc1058ef718061adc17182a5000e07c2401c7c3100522262e587c511113c5e15b82b917da3c5c61e4ed59db230344498ec10416305c61b82b3056e0ae46128bed187a011430281ed04823b52449cf19182d1fce44987f29e330acc15b82b9184a2fb461e82331e2f011478ac60503d93c4e1dc80610946187c1f94f1183da1744157421f8c8a087a787c69b0f3630fa786c6771e171934327859c9db33b64774cbed029a0aa40228ee89e0f3b747834f098ffe22cc40a4f07987a0b2c60b4f05830a0c32781c2c9182d3bfe35f86e89db33b6477f8c169e03087410f8bdd0c8a090c61c4eff83d60b241688c25187a090435f8c391dfb3be477dc20b0d5e30da77cc217187e3bde3b587250dd13b6660b82d11db1087604b821c9deb2004779c8b510153bc640487d09ddf0edc024860707b13bb63cd87ba9dd70edc024860707b5202645988089dd305a40b0817b0ac2067a773c701061614c439944838a620c3223ec4830b0611f2772c43b08fd223e33380c1111e1f5e43b87d69dc71f54770c8a310851fe645187f89dbf053476ec6bf055d3b6e60b82b705a2303476ccc3d1daf181435f82af001e07b276ac6af18713b4e3e880c08cff195c116467d8cfa173c33f4ed183c2014413481f48fcf231c3f34ecf8c2a18fa766c5f90c7d301e2ff877893771afc37649b7936e1b5c4dd4c01809e18340fa4bfd98022ff412e8c069803095412b8c009d97085c10885fb0c7d3b26059859c9d8f02b4762c65104613b0e456884f913a213a760cc0304aa302274fc5bd1d3d3afe13b8eba9d7b106c20685449d77195c34e4eb98d661ac47004eb79d5e1a6275ace97038a10be0d6801e885310bc29684289d670edc285860307b93ac63cc87ba9d5f1954329859c9d5b15940ce4eab8aca067a754c87b1d4f22ec42f4ea5835a02d2751c8bb10f521762df85450f2216723cec5bf0a8a1e742ce47c78f8e2172750c5bd07ce10dc26984a69d3f0f9c2554e9d8d8a0aba350c65704611a7e35085d50d3d3a6e2b3819e9d331fb444188ce83431c2c2f04197834214c40cb4e9782fa06ac0e24e958506081a337c5f70c7d19a6334866f0bc13a4e33586710bc13a46188834f1d1f0a741794e8d853a0cf416f4b0d8ab60c6c38b49e9837e06ac0b049e593ca0c741898b0c93cb27a418889e481530294054859c9d1705341564e8983ba079a743c03f01a9) (ReplayFast.packedGroup 6 0x1d942ce507f811a158c31e9030a0fb07042a1859b0f55214e4298862a0f720a474750618b421b4c8305079891e3ebc3c5507787123f9283ac4f91d4e21ec2da507389121ad43e3889ea0e305f400f506f8dea41b639d8788a0d716642565069871a070a833c60307b141961f0848e8de31a1c24746eb8de2174437550638b421b3c830c5b51d5213ea82fc17d02a941763108206a0b71fe4744505981be122a826c3832099415e38487a4a0ab17e41ec50538c2a1eaa828c55d1f01413e340904d83ee0a3a825c1f706193c160fe8f04a08b411438950438cca1ad2820c86d2082410c1de86c90a25412632b822ea08f012430381eca08b148420150438c5e1c72820c84d10da18bc20185210e35407e3a087a2a03b10cc2444fff84160c2a7ccc733077a18a42014f979ef63d0e02383d89e3310dc2534f0f8d0a0dc43c64eb583ee0c1222ec45d0b393a36341848893d31cec7b748c78ff61f5c06148bb8e021cca45ac3e7084922ce3648750915700e401e850e91530614451c05b0a8922860bf801e913b16dc7ff48878db63d0a441c561203921de0c18f9690eb060c7cc48738b823ad2438c5c113d121be1888e8c907f0b5c80f41e78be6079a2e1c1df1e310f062f58f0e843b078410e421f83c2087a0f8c1df03e107d60ef81f483e7077c0f9422183c20882111c1e104450ed61da83c087870ed41e143c5876a0f1227ec4e309f9122e2db848a89f7138c27d44f789c613da2dac5b50b851e262dc8788836b16ec0da478b8b721e2a3c3c5b90f0d1e3e2dc878e892316dc248448f8b6e123a244c5b7091112362db848c907720fc41d4827907e209a3f2c8830fc9002645180088f9b228c3e645cb916a172a420c8b510811fde45a87f690a722744294869915621a2436c8ab1151208e455882290d722ec435485191762142410c8bb10411ae646386b8908f231c4364147918e051a419c8c7106520f641e88468fc721dc3f147cf90ee1f3a3edc8b30fb51ae645086b88b97221c2e5457d90ea15f2436c8710af921ae439857c8a4f21b4293486990d6149a3f2c86f0a4d1f064348526828f1f940a340098f8200227d2c5b51f493bde2fb8ef6a07f00641574f7f8aba16b47bf503d82ee06fa3c6c5b90f192c3637b8b0c8a1b16bc2864f478b7e3d1a801c5672005401e2b290069e6f170479b4bdd80662f72136c1e104d926ee30289ba9d7f188475f43d5876e0f521edc3b707b51b1e27686c682ab13bc0aa451389d2144a287c4e90a1d110e1dd844287af0edc1eb43d9876e0f62253c5bd094d0fce1dc83f2895316f425444a58b7a1292255c5bd095512b62de84ac8f5716fc3d547a38b7e1e8a3d3c5bf0f4d40ee0bd8e9a838717040e141bd8b8206f20dfc5c1037d1e962df87a48f5316fc3d44fe58e823f927d6c37b1f593e1e3818f869d2f170474b503982ea066281bc183070607162e081c4a06b0fa42a24405877e1012819c4c70cca39c2818c3e709ae10b2228c43308a140be21b847ea05b3d9400f41c18b820702815cfb50e2d40a61c3857ea01f169439d86f5201d409e0b882f68a1b13a4372850c9e8f1c1c7a350258a86066a811c5bd07ce1512810c0690e6618a4204501f85a20b64694501d8336067c0ae8fcc9ecb17047b24be5877a109a421cbe51085406e045901982ee3aaa80bc6290e6940560bd819ca02703bc07a801ea0231504216500f8aa622e43aa500d896e3fe2805c7450e861782804c5870b361e02426c8ab1099401e0bb808b0331401638d88a5118b231c2dc88c50f113d2e39f85b906ce1be43c448359e9620d2801c7010e6940060d5842e9fff1ad4244865f1ef93e162e083e709ae3e127fec6f70e353ace2e083871d653fee066801e89f3138c27c4ff987c2101a44cc8a9115622627cac55f1f293fde3d68ff58dfa1cc27f9c3bf0805144627485af0a213fc62a0819890cb220c4324855918e21527f7ceaf1fdb185434c4f9589d23e527bfc4e91efd3cd62748f349fd722ec41082da9137227444d4fe98a62150c3984fe78b621de2286c3cd0a193f962df87ad0dfa1e927cac6e11f293f8e41488789fc316c43bf4813913a204a45cc717060f0c1c45c4fdf9f9e1c5a7eec62f080d3f6e21b859c860f22ec4534305860a150c1834fd98e7a1b447ebc3410ea93e767ce87129f5b1c247d64fd582f615840cd4fad8b7e1ebc7d64fd389c61b3c27d4f698ac23e0a2bfc5870afe3da27e8c08b1d553f3e75388a69f9b01f4039801e9f970c7c7e4c6d30e2d3f1e0cf819b00723e627e2c1a51f813f0e2b2819a9f830bcc7dfc33310563ef645d88349f77138c1df84f69f731cec7ac4829918e20a27dbc68d1f6130ee61d88289f6b3d744524fb387c2219e46388670a4d3ec638187070bc114462b085109f5f233442dc89d10b53eb63a087a49f571b4438b4e8f8dee0c547474fa98aae3e9e317871a9edf16e41ba8f6e9f4b154426585c29f4703f47504fa18152007a7cfc7430ef93e7629084069f371c043984f998b820de47cb805503853e5e2e083791ed63cdc0d5801e9f2b16bc2884f9381fe3a823f7c83f0fdd3e462cd877c905b22ac4164f8f8dfe1bec2f04f8d917622e43ab4f8b8b7e0e043d2859b037d3e263a487470bc13e1e27687470d8d3e1607e84a69f0713a42d685109f0313a42884f7f878e)) (q (ReplayFast.packedGroup 6 0x1bd48f652418b5e16c4405523f87ea18fa91ec5ff0c061dea91dc00f01a9453e32b914ea4730fd41da52378aa6131c8b952358036004406d523392ca18bc4a75231835e1672917c95f0996131c4a4495f929e12e44af522d839e27ca824c0a7209132de1628cb6980f16bc3728c071ef545c68b8871aa457020c03c801ea453072c4e9522794920a7452d5225803205a2911c7af0761332e9118ccb1a4a0b446544ccb859e0b3466552239b4e330c16c8d14a44336a46ea87111b91487e8d080fd0d39487601f8168a437462c74452198f4e1ea43838f88a42f168c2da52158eb61672909c381202548462d184c70b69483e0848103003d4836021920b81460352904c6c91efd481e05380d4a40b01142895203808a012428752018bb2177434e51ff8b9e1a728fec2070e0e18843d551fb8aea12228fcc577091147c67bd91f11f0146560869194a3ef3a4c3bf51f585561b1436187a4a3e73e047bd814d23e3011c0b051ef83f6189a8f6c7171f6a1e1a8f5d00b223147a63128206a3cf3a5c8f381c510e616641f784a6a3cf15040c084a723cb10fc00f51e38b32071279ac55d1e6947862ea863ea3bf00fc021850ea027470480951dd83f20a1a809d013085f47040e181c1030210ba8edcfb10f51476607880f7003d475e03f8075003d45f6020917ca3ab1cf43aa4fb78f4a3edc3d351d3811a050a8e8c4bd02d5473e39f816aa39b165c23c51cb8a62150421551c989b210a28e3c3ef01f2129a8e2c1cf12d9470e2ed86eca2d73d2c418916aa38306ac0be81bea37f1be417951bd857e0bca8ddc83d0769417e0d5905ea37306941a0873d1f7d46de1b281731d1e069441787ed036946d62d891b38cea1dfa8d8c1ab0b3946be24d84dca35b00dc06a51ab896646a6219848ca34f165c3d35071830241c2746c4c508660f8474651a581f607027dfc29d06ca3efc74751a38dee1bd452651a186fa467e07d81c2a23f447c38d519d84a23b1c123519b87021e928ccc37d03853ece2db8fb2a32f1cf433287569d1f05cc7475195888616728c9c29d06ca0d046d55153a2a606d2747c3651d1d46462d288b8a2df1bdc8b7518f8e921eaa8c6c27d0455462e3fc87d4a2db45b416f48b98da222e28c4c5d70dd927ae2a989eaa30f03fc0a151858f1a460e7af85b493d715342ad89ea8843108420885448c2f186430b8544a30346042534b378b4213ea4f6c9ed0aaa2cda8c0c2850949455e2fb915683c307840f3517f8df205ae0b585b4a2fb180412181eca2f703f40de51798b423f7a8bbc1711d1d45d61df84f8a0571b4439d902b0f1145ce38b91719e7e16d27b0c23d1ec120c641888d0a2df153436785a91fbd22c67a58f5d103d209e41388b0a2db2194412516b86ce3a3a16fc34105bd45a65868fb51e95459e7ae8f4a917322e47ec51659de6205a8b1c08f118b05ec755416b918a21e20b2c16b001e05928b0d0df091d457e30d8206a09f037c827515d90c21d528adc6850f194566056801ea2af17d43bd51558936137a604c6511811454e3f5848ea2a307bc10b514f814e08b28a6c3bb0b39433636890cca2971b5c7eb514986fe1a5c3d451478a8607128a2c36b2151450e37a8716a28307dc109513f8c6a18ec2f0513d83f2084289dc37f0f4944e60fb82169feb1ec47fa4fd78e7a3f5a89bc2830d3944d639d86f50ea21c4c3528786a2673b8c1da51318c7a1cd241ec83d0ff944be348868b0bc144b67c08f7b0ef2057c895c5ff07b144a60d681030379449e1f98544a24b22dc3a8512389ee3f3c38951218e7a211a88ac16d2229447e3f288aea23b175c37448c3866620ec461511b8876120288cc6bd0dd1445e18a8716a22b01a40cf511387ce1292888c17b033d443e7b28882a21b19a48058778a21701e40bc8198a21321b44269044a20f09f475d510580f205e479351038df61b1a791c52f1e4544062cc847ea1ff0f8480e50fd8112086283ac5a10a92130c1df9074a1f705140a180c721f303e400f50f7838a04060808107003d43d685c8780a1e702240cb50f18f5a1d04877c6fd0f4543b67ce815700d2065a875c089033d43a608f848e9fe314b47f850e78df241b2872c6390bc13e76426886d1f39438e303880aa1c3150c0cf50df90b621fa86ec177033d436e259901ca1b31bec15550d7884e0ef427c468d8d261a347a050d58c9619ea869c3bd0d923dea868c53f0959433e1c381bea19b0c8438b50cb8b2e1e02864c85b119a1e32425c3bf0b4e212c27c4fdf9fbe13ea863c04307b143162dc81710df21f944678786a133426446650c389123ebc3c350c19156086285fc84d080d42f62d4815b0dae13ea85dc1830e120e1c18450b98b2e120285bc709070e1eaa85ac63d0c720f62859c0550121428e37a90a2a1630244857c01502c11fae42d87eaa15b402c2ce50ab8aaa056c83050a98d0a1e2a853c73b0f0d42962928716a1471a0c3c350a18872178284fc38320954276334843908f1426e2bb8786810f021c1e78426a133216c24650978e76425637a87868f83138c216842907be0ef43e08ea709ed424e00c8160a1231f1c460508f8e7e423637a8788a1173abc25084429ffb0c6c7fe508987ce129a650c0e31941421e21d847aa10b0f842454f9d8d9e18bc7ce48a18bfa19e20c2c1851141420e75484f6a103) (q (ReplayFast.packedGroup 6 0x3fc26b9088a67b1bd439f8683218510262d383bf081113e63a087a51f6e14bc60344098ab63ea431788a7115a3a9c42784f90316102299dc355069e2932996c1830706070a954c0ff0d2e12aa8bac5a722e92b0e1a783551585276e0e9897583ae262a4b7c96f039a07444ba496f93b607644b752479d72491a8cbc5ab232d3efe0d28fbe9f4f15447d350618aa64182425c54b10951c662ad8718a5130d6c954526f897a49ba787c6f91e1d3ff60be81bc93db0b4494446b993d627b2043c55d010d139e2ad8ffc828f139c0a344e589ca1ae2867c5bf265915ee2d0857a8663180c1984f5b8e763d6a180c0630601040e21f810281b7029c06d50bd8306433a0f3c54f217907760ee81e6878300bc1e053398d86176c2eb869d0d8a1eaa286c55d0a194cde39f835521194cd634191f90f15479625584a907de479276ac4e91da94cce25b83e10911422e2ce80af21154cc602d840f07e51c6637b831b0e314cbe0bb819f1eca3f32996c4eb0772159c995c6fd0a894ca639f9254a64f0cfc8cb53259c2a0e746ec5321876e0ee42ae93209c774c9471d82cb05aa34ca71dcddd1c760b3c69e53259c16354c1638e3a90bf1b5c42f84faa64723244308750a6430234213531f8d9e39fa98ec6fd0f624a2a98dc7b106fe0ec298cc4d926054c5e1db85df0ba615843748f7aa277176437e87b122754c562b38ff48327064c2a253138462091a734ce690d4e39aa987c6f5239d4c1e6658cdb056a32ca91ac69b095948c62cd877ea27744ec3d149358d0e1a0c49a41eda6124c140449309260a0edc00883bb09d6007400d81b121e607b41d981690b5e15847bd81af033e1d8c29e859c83db4c3c9189305261243cc983801b0bb2174c00b81b10c7e159498184d709b248d409d8115076e004400e85d303da05a410885af1ef609fc3b583aaa61f48c4982930921e64c1c2ec85d303624bf431f856525e64c3a91bc5a3246d4c3e008801d003606bc0b49215876e0eec27585af242a3dea918d305261243cc1db8011077613ac00e801b0362086498781690b5e15840cf8f7b0a7a1d6c91853118b4205aa987c0110ba64bf40f6530d876e0ee42b2842aa617472c755530783621ecc982930707654c2648781cf11a94c1e2b387b3076e49a4008801d003606bc983816903354c1e1dd84eb0a7a150c39887630eea1672982c90f0396237a97ec3450765255638492fc9297255425984c3129525564aa84b712914c0e1db83b90116159421353018abe143a97fc56709d60ee438092fd82f6151297dc18306194be61bd8f3ca5ef158c898496382ee15124aec95d12a60efc4b152f581e610fc25350e5a4da19dc32687a28af715242da43318a160f6a197c3310af60cba3acc63321c9194e30a86530bc11d4e3a985710eb1418e2a99062a5e714f4295808d033d4636056918ca5e316d4977cf5f0f154bb60e589be87bb010c2ff83dc92e7073c4b952eb872207dc1854aab86d22aaa8e2c1cb23893d860538f609803077c60052e983f2019a973c1d114394b963e6880ca5c716fc3dc52e18f9e1fea96fc7db01d54b760e489f2a5b7073c53452d98286035296bca4514ae0d9c54d52d58a7a14ac0cd52d386ee0eaa95cd2b925a329a40e589c697270e941d38b92a59f1eec3be52cd94de0db452752a5a54a2b32965c36d16094b263fa880904d94b1e3228220a58b28240e58a9e962b0dd458a4119823202e2961c119258301340354f099e1230da95fc3f509b54af60fb81f91d16177c00f52bb9d7e085295cc5c113f54ade95985c1256b28140ec8976a56707340e8898aa5630d841ad8355156d462e8c580b8a55f16fc3b387b8a55b16fc2e0838ea5571f5c05c52a986e60d9c56252a7809e4a52952c365162907ce17281f2a52309dc94852a3819e137a950c64704414a7e08b80d4a53b017c13f811484df01441379294a53716fc2e08390a533192c34c5297822e0a6294ac60f03e94a4e33685e0a52316f42df86570c421a8a088c05502214a3e04d825922cb459414c528d80be0452945c5670e694a2616482cd1a7d2aa61b583751551350e6a182cf1ca54a1e17d82aaa50b27cc178c9bf03962872177c2f10a4a0bba116c0ad04ea08b205dc02f076a3b8c05d5283804e3a2289bc64b0c42126c89b5281805a3a2293fc4191ddd45968b282208cff18841db867f2016003405880b32482167293ec09704aa0882661d27d19860b4c68a527d857a0aec65551a586fa469293dc6890f1549e61f084b7091549de3439275897a12324abc957003d0c062a187a30f4a18841408301040d49ce35f82aca2771774900913b0d3149c601b813324152cae2638b2aa4df12d425c8b2c965712f42658b2aa4db192c33b526b826e138267bccf71a9e0b346ff52698abe16bc3708f7a8207040c75250ad8b6242b2933c41f0bf200f41ed52658bea17f439652638aa212dc2da5261829602ac00f525f8aa249762d285b4a28b1cfc8a2525b80be47f292cc18306f2070a92bc5570c5e442292ac4bd0d06494c3c385190a4216d486f8488a4a72334467885b11021224928c5170b69493e3418e8d0df24322926c56100fa057c0cc524b8aa2132c0b55249807a17e420f83d8a48f37e43578df6a48b194430082370cf5036e11a804101b5490e3178902a4532a749148a06a3db) (ReplayFast.packedGroup 6 0x418c876887c8f83153436785a90b7613640458565118a28f40b986f70f8218a47e891230a822f9288cd41528b2299c387946122325054a2a85530b4a519c43e886d284a28f437b8a6128d30c547d3511989b24462a33c5b51f4a12bc53091199e6a057c2b085ad09d23cd41e3808b2232057421385391dd202a421d944aa8cb05ec7e8546382ae065aa2cd459282a271aa30d455282a154c2d28a630da2131c2da887b10c23f5c527545f9ca6007aa2ec6d1222d516e01f8162a2a712e41f080e522a551660e59454a8af156c18d86f7223d5156a0a8a689e33135478c4aeb86d22baa597c4cb097a2cbaa29c86d0e25514637b9172a89f16a442f544d9102498a8a9c3690d0e454a378c3e10de14fe62d493f8a89713641e3847aa8930cec1d54f1d80c23c72a23c8c111023e92a22c33f14b1510e31789c8a883007c81c80f1027550fe044819f043208440bc915ea87b02240a152eba5d60c229f9c709070a4fcaa1dc35d15ad50e621b84d508fd50de2a0819ea86b02a422143cfa3be0352025c3cf1156477c901804aa86702dc0a050ff896243faa18cf7727fd50be0fb8709070a0c327e9c5a91fa547261e3808b239150b68dc8a46a8571bac70944e38aae18bc1f084e3223d50a60e481d113a1509e0678144a84b15849a151198b2e16147bf83c7223217f423c54238b4a45ce2a99172a8431b4c38a541f892e1512a0ec69727fd505695981d10392505452c8a9f13a246e42b09343148d3c862878f211f01429628d90a4a837074454f54199e261512a0bc62f0aae21b438e85211f515056a0b870f0dd60e5c1a4831f0da25052a0bca990e1e1bac0e88a9f0d9e0e5c1a4831f282b0d0c6f04863898a218aa09c557282318bc82252cb86e64b2a431c5a7077e18bc43153c782f24f1aa07c70b2069503627687050a89218e2ab8862a81320a4a04540b82f63f0aa04c8a51f91501e7a3863e90d710c443551238a9a448a822c6f5034a0db439f93d3211a23244658fbd10da1c4c16582b906653fce2628ff290c713dc4318ea7109e229c8225405909a100a852c86d2149500e05c90d300d5500631784e69dd30ee477453eba0164faa869c7d30f951c76436884d0e3a434c20153ff8e120e143d553fd83ee08429fdc7090f454fe60ad885ea7ef1bdc18c8716a7eb17d431f53eda7da007a9f9c7bd0f494fc63728f80a7df1b943388780a7db06140fe807501f20fbc03347eb896a03940da87eb26cd4fae3bf877d0dba3a4a44cc71511321ad228ec43310aa211c28e901ca7d3051424d813aa7cf07dc118511d8b9a44729f2cde105a634d2661ccc31a5236641608cce9187230c7eb53e38b2212b29dac5cd27694f8668186af19f94f7e2ec85df0e1a4d7a9eec5d30bb218fa91ac6170c7d3c9679282109c0317641dc85dd077648d2631ce0118c6113c6f853db81c246da6a1cd431bcd4f662a68fdea7af028c02a810ea7ab0c341828705055d438e20c8417043221a602490e2909706340c8884a8afb21a42be43d5a47a0f529e9c6f50e7e0db4802518789ae461a9e8c08d042d3b1e13c8ec6a79f028c08753cd829a0aba9e5c70b0e0a3a4a9e4ce0b0d5e38126fdc6a71bf502ce0598230a78f0fac76a445980ea07f4108445588aa15bc22c53bf8e7e4efa9e2cf5d21194e2e3d7938aa78714bc298830aa7830864108861b0cdd4efe7da908ca77b3ed47d453bb87660eac1bd87b4a0ab105c82a4fd38a9a3f4a6fcce090d5637e29dcc5ff0c9e19da9b7c59d1d5e4dba9dbc6510ced4ed62ea8676a76714bc2988308a76320cc19953238e764c8a9d7c37b20ad4eb6121867ca7570c14186817f055d4ea670086a91c114e9e30193a58086202a892c7090f51448639e912122494e8e70886a91c0d4c8e991906ea74314ac2ce539f8d7e4de29cec5d10bb619da9cdc37b07554e6666e818b184144862dd9120966715342ab8b32a72f10cc259868924a61e329cac3eb08594e4e2599216a723029c06b50f981e643e29c7c1ff042d40ae37a902aa71b0fbc256538b8e821dfa9c4c5bd07ce3b529c3c10b003d4e162cc84a6a707154c2d186d321054dc69b888b6a7030dac0b544838a5e120a9bfc36d211d4df61c080fd03814dee39d816aa5eb0f9c97a51178dee445a841c4c3077e420c2da53798c0a1ba29bbc4a9095a0f9c27053758bfa4dce936918f0ced4dc67ae906ea6df1a5c22151c38b9e470a27dc6d309f54db61bf9222a6d70db48e752b191560662585c35906a62c2a561d2b115862b1a9b4c3430da21d529b3c6872351198e36886618cca1d4a2e5c6630cc2172a9b2c55b06461c6a9b1c43326c30f8499e4b278da21b4c593535f877213ac2a2535d91aa0764487535b8b463e929acc5bf09d216bc3a080a8a6af23cc0e8890ea0730314065801e9ca715840ae90389b6f4acc95a4ceb9b6e33ac1628e52a6ab14a429b819882ab05d40aa50258a5e40929a9c17900cd4d4607b83eb25d14d3e1d383a51bc54d361d3839f074a375a561c35315853f262a68fc8936b132426384b513694d2e4648fbd06654d2627185a710d54d1e484801e80e323e400f406f80de000403847158e2a146438e484b898a18bc4255345914a3d7499b5121834a44829a1c17b21d5412e1c2870902f6412a9a0c917003d4cfe3a083890f4910262628408a113)))) (q (q (ReplayFast.packedGroup 6 0x22660458e531132522c81c4acf8aa645c255ec6d10dee508a55dc5530b4a16d443e886d0da21c52559c0ad04612266a75808b028a135c257813b01be394c27490511d56065c80c816d0a7a05e40bd815f24c2007c8ec80af015a226419d8abb157a2acc37b94f1236e297418a8ac18da2508a559ca2515660da451d4abd957a2b84583836915652af65608ae716020d9455e4ac186de2a8c52d8abd8e7a0694a6b87e91f7a489c1994abb940e2aec50483150dee1b44a118a0495772aec55e8aad15822c2c848866291333de4a7680df07560ecc126834d0f2a1e6c32f93b50b3a081c2cf82170c5253bc44c89f71567290c5128a41147606943f548998dee22642a985b510fa21b418a871a913353c45678ab315a21a1c18a86d1113153c68db8a58a9df2a3c52d922715460d0451a86871b6153b63da8395076153ae045813b1ca60d142d7804b23b23aac80c83ab076605ec3d78394a9d30864109805980b2081aa73d4df037d3cfe2a9862f1f4a3cfc38954e5918222042bd54e382ee1ec437e8f8aa9c3159ca6fc19f0336015401c9260a9bb13bc2748168a1031ddc84053118e7e4c42a6dc6ab0d5239b2958c56102be4ac2a6cc1771eca06f40a181ab1f99535e0d2817306ca06d2600c5e518020ed442088009b6700340894d3f9a7e34946d982c71b4d34fea6b8d3f056a3782a6bc2b3057634d284dc8551eba426aa6ac55b06461c5a087c4a509520fbc08754d38ace1cc2a68c6ef26021ba2a67c05104be07d2655ccab058a34d2a66c625224d532e1cb831f13c922d626988b4a99316bc3a08778a98f342470982cd1ab153160a58160a98713a427686ee830303ec0e2813f1d2e060481c54c18e121eaa84dc48f091a148484d54bf82ee070a769c44f1da552f61ff83b4a8a70aa415580150bae081a9dcc117134a133c58e5367999e336c16a8caaa323154c8c8532383a2284a43ac17b1d56021443a506f8b4a154c37a906f02d64c8c46586ad28a54af631b86311f112c2e25a936695872c2c5614b378a922cda27bc54909ed2cce2a98b32a2eb11849dc4ffd8a9645d276dc1ab1ff902ce32d80b29db30bec1398ed91db608c2874c4c121d13e762a58f9ca25b16bc8964ed3805e3b4a948c14d257919fe948867ea2f315348bc51098aae4422993c5ab264d434686887a8a97707dc9d554b988721972a5bc6bf0ddd52d631883e9084952ce34a84aca963181437754af8dfe1cd242fc5a50a92217aa56c1fb042d52ae1dd83b7090152a63a882cb0ead529e39d8756988f049462354a589de13b415654878d2e521a99ac78d0a424cd2a51c3ed094d52862af8f8289f7154c27d49e386420c544f150ed89ae43b297ac4d725e9527e26b813ea93b037c8d54b0586d22c12a4dc5a51fb1526621d80b4a29b13ac8a654978b4a1d5a4d2c4cb09a22692a4ac61f0d39524e31786b4a923120423e843709bd523e0bd92ea9e77169479d548d89da1bb2a43c0ff28f71354a31c4370951514633a8780a70f1b4c88b44fb8b4213ea865c47d08fe142c865511f9d461d5a27bc5a109ed3eae18f8faa9fb716f47ed50fb87a6143a082c105270d1c76a3a808922461c745344b1b89aa51ea38ed46322461c74a4694868f83168436994508e3b523ca3187c1163616c4a3a91230ac2394c879815f0996240438e84d521f51c762ab85bb147a29940b986f70c5e0c541f0871d223e21f42b68fa4a91f518ca3a9123268643cc2b0948d82ae299c2659060a913476409d5479a8f22322a31d48f291251d4045948d2246518a86bcea721ad518e51e8a6714d23f7e36983150dee15342d094631fbd523ea3a817b1fa25222a46d47516361f04a449319109551a6369886296372c6c8918a689f4314dc0bc8fa0a7070fb42a24b1ba246298ca348b1b22464e0c5335469a246298c2a985a31636130c2da9123291a21f44368a3d0dee51a2a46d42528e9432634190c92039522e0bc8fd09d333a640da53978b464e5aa44d12314c12c6e8918a691636448c5315487a1e651d258dd12328ea2c6c2d18553224628f426385b510f220a47478a4e9637458c9a190f30ac2055c58c90611635521639f9004a90718a435a54818d06299284ec08d20a1212e2d884d9011a3dfc1e386dd085218d484e913e8813212c204547f9f02144c2ae8eeea8fb0ef4228547b886e471a58cc4cb098e2c62a3ccfbd066951de2ff880aa8eb448c96854738ac2442c28783d3003d51c60a6804502d125661df8958a7a712bc0a05123874e50a40e8912328e218bc2ab93d2a8e30c7ca388a470dee3ea445288291d1e2962a38d04b28df0a4c519546da07204eaa35ce8f28cf30ec7d44331808e0cc2820c4cb0aae16bc820543b86b250eaa30ca45077e2902a2cd15105ed438629790e0a8ab05ec1c754318a1e419c7c0540986a60d8452f53d395424f4c52c50058dea40129e2c5b1019e19d4a1c5351914a15c49e252a98276051426b8114809715940af804aa24750a488c81d114b206c49ab9465148e0c648918a950dee50247475123a8ca291c52c808b1ca646dc06f8293143a28cc09d903902f24d42585c361161544660e88a76a1db0f9c95450638dba50c2828c4d9284d3b0e2d7905097cb213c43f48c588063b0c7d447c1a82a29b4a309459223215342d4941528aa1f0453084cb1f4a) (ReplayFast.packedGroup 6 0x5dc47a8a0d071a1a140e1901301be03f49268a19143612f4a7a55c18d065462adfc4bd0d0653d2adec3cb142956ee1b38830ab730d9c50848318df220c47a547f18b460a747a588cf1102233442d88cb105a0d9c37c84b308664e4c929851b0a2e3a4417c848b03b609bc40187f0ab6f06f42cc8f84ab6b18bc80255b38d2e43c2ad8c16519b947e61f084b90d0647e484a5537892e1a7a9dec6f506464ef4a9b55af8b3211e2418c8311edb05c414e8f6ca2f31b4c37b831522f156b61c494bf81f652fa99acf5d10aa1a0c2609334ab5705dcad4c08f1d35569e0bb81bf037a03ec1c655a583061c0484f4f15a4063c52a66c7c32999568e27791b0ab43108c270559f88721202acec6bf1d15566e2c2865cab3305e40cf4ed18b5e13a493486e11f2a1cbc79c83b70bf2011c29d86ff0df653142f0900b1da1565e0ea8978ab2b0de41d855938bae1c2cac8c2af061142c601c90b0ab1f028c743558d839e25e2ac5d0f10db244baac4c703055552f601494bcab0f0e041d84187802e00740c3935ea2db1b5c0ad81e7062645b2ac2c55f0e69560e37e8563257a1cd2ac0c4d908fd542637e9508aaff075c4df512b88d244aa8a6c01b003a06bc8a6557d82b613ea7b9c34f1ee53f1614e8fc49da33c2c3bc46798bea19e2134c26900a23b44abdc0e70fc62012abcc46b20a955de2fc90c6aaeb1f2403555738ac23deaab8c5bf0f7555be01e912aaadb14fc396556b8da2263aab4c3f50121559e0448e9a89cb0404439429f8dee1b2c14f84e4a263158c3809130aacb17cc1e1883d907a0772ab1c3e120f148160249204aac34ce4157555fa17a166c85b555d81f64cb2aadd0710a895566384830caaaf022409d555587c212ec24750798d1241e2aa9c73f0f1553d6a7a857aaaa315242d0917ea4f315242d0873f22fd42362a984b72a9e49e442a885b10f223342da85712119553e2a986f50aee15bc0b551a781f6404c8ef88ab027543468d390d0aa9b16bc2ce519982ee4662aa5c567265d552601d8196a19305dc7b290c91f9954261bf85672a111a3634690f08dc71b6c3718f76aa8f0d7c9cb55458caa110aaa1c87b1d4e079aa7fc5a3096653faaa0c1751ee154fe1e58f35009653121e5c5990b0e13641e580cd08f554f61b586890e7e1e3a87ac5b10cea43d2a9dc46b241954e624d869ea97b1794a5e45c3903a202476885c90b8554de37a878caa6b16b41e38478aa670e2408687ab0b2e166c2568541038954c63dc8f38a82b1d34a0a552fa94a3a2c362859caa5b023c755552b820209e48e053d98da60c849ec5529853a0c4c1558d98a8771ecc1d95435856a3732852cef1044141ee0bb81bc964b1cf43688343063e0a7437b8b250ae64da445c88b70a3641ea592c6f706663f048528836933f0c7c188899e956f02bc0894aad964a50d455b8351155950d61a78357155d2ca677180c092ab16fc4aa4b2782f2228a592c35328752b66a1a859c936f26dc369898895af2c9c59486d71649104e209805b07e50bae5718ab106ca2b62133c32d04ce0bac56b54958a8a3abca4a552782f605dc1c54fa182ea3e829b7c5bf0f264dba7e4c6f51f91549607e9258a7cb023c80c5367835a06f2388ce430e2238da41fd367107e4f92a91c2d51a29548615f8d3e9a5334a415c82cf1a2d34a669482c31b31547e94585f7262954762b39130aa3717b494050998d12038c84c8786aa3321547ae901d0a421e1aa8bc701061154560bd8308aa273d9c81d803902d154463778732aa1f1bec745550d86fa0eaa751cea3242d542e1bc83aaa9c353840e155098f621ea47fa87a50e6a1a4c2fb8f88aa0f0ddc1d855058e7e0d9c9a5c29d26963d2a854c73b2151540e46488cb1f7a20b4a80c32f04aa0bbaa7fc6890866494c93d54fd9d6653ee2cd90bca9cf539ca5f54f98dee4642461c73d118553de39e829d0682230aa7ad09b10f153ce15a8de2a6a3154c37a862f1e7e4d443895147a28e1eaaa78c5f50e5d53be06480d1003d53b60c181bea90b0daca4254eb8dfa1ea2220c79b050a1a7a05ac4410cba166c05a548b8bf20f6a9d2c44707f60ed296dc5f9274936de04b82238c8a088a679ccf325664b6c4c04cf39b6e27ea018c035006233ca573c02915ce01b2403c807102207d40028220a76b060ca60859b0389493e1b9924ea5e70e0491152e190f248567ae9144a2e3098417750e38e7e0d543c550c9826e06ac0de5087821a4cb24f3c17913b303d40de404b811615942d683c71e6a1364025842702ba3ba4063908692e725cc16682c11b5125ce66e82b5199925be4b789d912e6279a848cc2b07fe389a583c43d09592c0600a801902252b8635486af1d012aee25a90c8928b0aa47bc81510331245e0a581ae913322640458eab032e05d448b80cb02d1245e04590511132065c755817902ea438480c813b028a438c8e5863b15762b844a2821104fe09d41d8891704952b860458ae09577022c09d8eab02f205d480c8197068a0eac55d8ae1a55200340b44abb84fe08444a2c1e902d124862d085a31501247e1a0885e922f4dcc3da48998116394c2b2889926064c3431492f3268640645708917128a24fc4b289672372247248bc4af122e23ec47c89112372244a48bc921122e247c18a8aba95cf4b840ee4ae180360d141d981af2429)) (q (ReplayFast.packedGroup 6 0x333c6f58163031a33b228ac8f9121e1be4a9e88cf11020dac39f83b707721554494926302d6240c25785630c7a1092247c515091e235246bcc8f192a0b8c644448f91b224dc46b8907121e538c48a83670e7e12fc2b385c102ee4d7c37989290d0640340b588cd0a2e216c24780df01c6466447b49378a2a4c2447949359a7e2464a918d28923334fc1658d2891b31fc448048d78a2a159c3f888d7128e236449b8afb039e246246bc5150ace241c2ee84eb077217644a988d712aa4bfc1bb86a3127e137c49a84bd12bd24fe047863d261924d649a8bc691af241c00885dd003a006c2ec8017127e235c25f81cf2682538c0bb837d10621a64a968113126a32824a9c8f90bbe00740bd87012b2124e63d894ea92533fa44874515920e24a443c890f097a14542bd90e88a2b24e44948879120e1fc448084bd0b6a3e942bd851512a6022c98c90191f6a245448288f3262a10cc33286c92241254e4b58952927324a443c8907121e12f42bd90e91f4a4ca47a78433127205ec7e88902927324e498c893aa1d316947da4f4f9e9612f42bd86831f4a494c2198909120a012c4814929921e241c3f88901097a24a47a74fe98b4a4c1a494cf5d0bbe007439f8f4b201a1a0c8a2834d06da426c3c380df0de624a40bd95909253004400e801b002e24a48cc93409e9f1fc4480891512d7159c27583b90036005c3d894e312aa44ec3a0808907620ecc1bf811522be0d2c11f813a9287069447949419fd23dc2475c59b0ef11fc648787f103a223ca3f8cdb321d236cc48388eb11be1cf42e0856702ee4d7c3f888791eba250c7a589148fe3169493187f10af612bc481930326b91fc62d292630b824bfc0d887f091db07644c447f18b4a0cfc008801d0036005c48a890900e2240c7a786c91efe24140ec87f091d717046d988ed12d623ac97f89411e96233c4409230a60f16847da5231920e12f42bd8fb491db36cc48383b724d248c447688e706aa4c1c2bd88791eba4032983c4bd120d48c648385c125fe004400e801b002e01c41db92690022007400d8017268e0d3c2a485a126ba245439f917f095e12dc9818902a1d3237c808c177219d328626f8ca0a01b1cfc341878a92871bcc380894306aa1e227dac3b70022007400d8017268e49a44894dcf853a0d3c6cd4db383ae243a667c55f0e024d7a581c29d1b4d2bf66659307056e0b0469a4afb8e022be62e0818326bd2bd62c9858d0a892bc62a8900c810303340408144845b19441164aed8b0e48c2572c5af1ef52b7e38087090f752b7675585652021267670682b31b9d266e30294b683431afc39b8edd275600740d049718c8a49f2497c46b01a924ae2d294e5229520c61be8a3306fa0e0451c837d125625ec418834d06fa0de4513873d0b4a289437c81d5249627049f28a2a906320c4495837906fa0e041a68add02ee28cc51385531472289439f8315200a18bca968a2a906320c41be8a3706fa28d493483b70dc21ecc2d78f390e5e3b4487086fb0dfe17e4886924890630df41c08a3910620df4495897b15da1cfc1be8379069a13445189551144920c6418837d15fe2bf43d9892f076520c61bc837d069a266c4b8899d15be20c4572499d925626744f0c1d51311267637a892b06fa0d342d08aed0e7e05ac268897a92e30df44b88a269337154c2a68afa92e30df4518834d0e7e1bd4495837d13c226744b885a1249605dca96899a93c30d3484788cf11020df44f0857b1465278626884cf13c24f945784af3a1d23fe2577c169001636ca576c37d144d2b765198adb938207544bd4ad38dae2cda499c1d5138124be1a28ad2925724ac1be89c107020df451c837d125e0d344188a26925f0de41be8a24925756f41be8a2706f20df4512892f06fa0e041a6893316061be439f8adb0b4215244954adb86fa2bf2495c92b02d524ce1be8381147224bc2a68f4b1f6a4e1a497c37d146205dc7b2837d11ee220a0efc1df0c1e2222495c93302ee3d941be8fd115da24ac257837929b224bc7e8892b110604cc0cb819f02ae159c5798add096e2b6c8bc8aee95bb2b748bc8af495db12bc0bb80fd037a16640d584a70a5a0ee49974933895e0df457680fd12665362576c1771fa20df457884b915ed24be257814106fa05dc07e8a331fa212f42658aec925724ac25b892e95e72bcc25b8af897d7572c667819117d5572e0c6818b1821457e108915f0431571e07e869eab7b05dcab3557f8b623f6a6b5cd6b28a636a293bd26307c2458258dca232afe284c50e8b1b2b724946ae3836b14212c6e47a8b1b04a603ec1be91a52342571c8cc842f1422161c29886f91e9626fc39f91a7119e155450d88812422168450b924b2b792c6e5068a110d0a451446688cf10b6220458d8a0f24b2549406f8a19097a49dc247856f24a12c6e8a288cb10da1be441889bf02ee2c6c7b89007143e285418a8fa89637451441889bf02ee3d944648ea711ea055c58d800f249a552c50d84fb143d2c6e41889bf0df245144678881119a216c39f868511ea41c458d8fd114292c6e47a84cb24964d6c2bd856f142e286c999815d14322c6c00f55c98e7e168c263855502d555feabf835b06be571e507955d141955fe50e957f2aba57161498a0cab873e9450a557faafe283c508839702ee570c07d81bd03461cfc19e934aab87) (q (ReplayFast.packedGroup 6 0x32ce41f89ed058e0b2c659426b8c8e09ac9538ef5044147463dd87b90e4a1e0277cc7051df146ee0a68162a30729a44edc9db13a207644b6515387f232aa84bc5a50aa6460c84b4515814604d424d805f0a290bae55682ea980300a4600506f8e7641ba655c0351955452e01192c299130a14644408189b2020289dc0352ac944b60bd9558a24317ac9d250fb8dfa547a874c31529f143462f68efa891f168c2474d618be63582604c237181119e63258678a19b04d4a9d50cb82664f5a854c27b0d41380670080d2a10716b4a39506ba68650fa80cc5af219514762db851ca01b12d49b14fe98ac244b27bac55b21993d3e2a693869cd716a48a54e618b5a512a6d9c361259535e602281609ac300d41e247878f0e3ebcaaa4d5da88e4752676c5cd0bae1bfc31995850ddd333e0f48218999705dc9269012995717cc8dd81dc9943159c3de4c958bda3a22647c25901364b1a644c79b2a71313e0a98edc989b30347574c4b931e075454f4bef8b5a43ea5e3c00d003602b42174b339b8233d415b8dfc95fb307c5f782b7181d2bee1b38af98df2492a579cc4d189e0ae4625496b8bda4a0a4b4c565010a06624b3c121053220643fc880312cb3a242e294ce8d6f09f435b496183064f524afc0fb051d25761fa83f292b7256ca1492d092b727ec4de81d7140925661af90a892af1a5ca99495382ae401a3c8c3890d2e043486895330f22451a4a8c69702ee0e240869533038a14fc835494f8ace43724a6c169003e05e4441494b8e3a33ca4a4c3a7073e37a24a3c859119647e249ec6f702e2219a49dc5a10da645ca49bc4b30b46146429085b521be4072498c08b1d5924b603486291ff1246e2d1843324a654643c388790a3216d2483c5a308661cec92a40d381a623ea0c6c5ad2601034e0c680d312212386440921081a7243c483818d01a6238448984bd0aa616942da88e990f62184a4d48e1897a154c48d88790b6a15ec2cf85710ade07b448488e111e624542e0868321464cf446683e110b6240c24688e90aba037c0bb81c306f24f7a48dcf5d12362454493d2f303da23ca470c5bf11c1246e39f90a291c34bcc47048e98aba16bc1db8011003a058428748e38dea21ba46dc177234121be2a9873f270108be1c0903c81a724dc0698901120e004400e801b002e176448784bd045e01c4437946511bd21be6d98900845f08bc18c86f7076e0ee42b2808b263210ac48286290b462b3a2ecd35d1201034e0c68911120223a406985af076e0d4c2b0850f1ef6055c36485d924860c7c38a45d98022007400d8017114a229c7ae8821266e2454275886f00e10d4e480890f045f075c46f40d381a648bc26d890111d224dc599818d27ba241c117874106a61a043438903076e18bc73088e311b648441df887d126221b49ff85d91279236e008801d0036005c4ab892d0af64ffc43e893b10da176637b83191f4d0d4e0c688db245e136c59993dd120e0edc2ec862f1cc239ac3cd92010f2e39241a9834f11c6248c48d893b15f2412c2b44923a422437c87f48e392b225822ecc18d11b648bc26d93dd120e253c4a689490af61684219887910aa436c8d4852101be17647358acf0f360e7472445d9929e25342bd887b10a216842ec48dba45e136c9ee89071cda48cc317894d129215ec2d0843310f221ec42a885129b646a406f85d9852e1abc46d943308ad08be91784db120e0edc2ee85d90d321eec7398e630d062572069c9091206240447489371666241c48785a1096e16d443c887f113624fc0698f5d266e241c25b85b1076e0eec317822f0902033c47a422f8bba006c32f86750d6a08bc14986811246238c49340d38b620edc00883bb0036137c069493fa6ae240249bc18d122123a60c689110bbe174c0c689010f7a23a437393dd126e48cc4b3931f12c124de4898907031a24043de88e9097a2ccc008801d0036005c2d285b510f621847ba89258d9e4d1a48ec183285d23a60c68907076e0eec474896512a225a425e925f0e7a0cfc2d2887b10c24c9c3ab895b0cbe24942d694ab254611e2474c18d27ba23a42d6890f2486252c26d8e6c91d336cc0c6931711bd239e0b8945691cb03ec83d48e3871203ec14644eb89d60ee42b0895491c31d048a648d9834a454a46bc3872769034e23d84790cea034a409c4c10aae18bc1f08af28a2b0a0c089448f8a92420a0c6c90f091e237c0ea818d122a236424788df121e1fc428a4187802200740b081868fe31ec4ac341878dfa1ec42df83b70abe143c2c287a523360dec0c346a395fa332c15c82c3195509c61c48230831b1fc448086a3121e09c40c6890711aa004400e801b002e23cc03885c12aba060c92c8ccf01be12f434194f512611a8e351890f06ce1be42aa873f120e24a48e846a3891e237a138c48f260906363c2848f120e17742ec82530d121a8c0c688e911c2170446b80df04e2060c57d8ccf0ac6239c47282e3896e53d2138c68906d6094c2ef801d0bb2005c15888e3040e1be4a9e88cd102609c412a829d1ac109c62ee801b04a608c413882e31af1235e2ee801b04a608c42ef801d0bb2005c92c82b111c6081c46b82591af23574171c2e31b052386247930511c106363c285d90bba094c3518907091e063428a9305123914560e588f2831b1a241b585150b82004400e818306f2) (ReplayFast.packedGroup 6 0xb7c3d8879106721ce41a0855527f2072c694855f0312061c2d2893d0d921d5446088811f4a16d490884bd1bd627f450089ff257a0f1c45a4deb8f621bf42df8381274a53aa694c7470b3628c450190bd07020aac5228b03853a3d5249ec7b10dfa3ce2455c1d512fd1e4698d82de8dd3157c34980d30dfa1d1c2cd85850b7e3ddc443930d1f010b7e16f83390e8e22ac54e8a590da20c8437494fb05562c0c52346e98dd20b7c4558a9d14b20ce42cd87390f2242f4523479186820c842ad8171053a1bdc1b188b90ae63f02374c7470e821ba42f1833905be22ac52c8341153a0c842ad86d1121624342cd873914661e4454685b729f6291c0b8829d0dee517445c88a5114e15cc2b6882910660a7c49e8861066e0bd41f187530c8a222440348ab91560b7c19c87470e822a745028a59064246e45238d290dd24de42fb85fd1bd60da48a08a329cb7071c4c54deb86f6396c6f38de90d4a37aa72dc7931caa1abc72d4d2991560b7c19c8a59153a28148dc8a4706f61c243a38a592372291c19086d11bda0da4a5d8a3291570b7c56a8a689047056c53342df83120ce456a859b05be29ac52790e9147a42f44ad42df9a5215540c483390e8e1d042cd85970b0a0b7c19081d50396208ca1f83811f7e06fc8e086e90c0617dc2fe85311e4205848ef88ab0902472c368944b1476294c37b9236a89743a4a4d8a41147e22f42639416a87f27dca1ad0e913f1208e19c86d10b4a1d243a0859b0b2e42f44fc89772936230445e888110da16d438a84af0c5e48444fe88a113fd0b7e0c4859b05be0c4c52490bd24510b7e16f859b217a062491442df8672296c1a08d290b4a1d1c3a0859b0e72161452481cb140e0e04a1a86c9037e14c4790815705be208c45e8754a86b06247dfc59b0b0a06fc8e0853123e134a60c483390e8e1d040b286eb1f7e0aaca1a8a49244e34a41898da6a86b1b44190941b1b4e4f7e522829d14ad3efe19c859b1f7e072c85e89f89f7f15542cd873906824fe40e590bd14050ce63a0833913aa4f7c7df543383962822a0dc32102b61b4c66d53df953e1d042cd81cb217a2822962c1d5131d3efe3a08a5d14960a7419c89d50e8e0aac7df8ad514da166c54f81cb14124b143c98c4b0382469407e8a3715220d8c3438dbaa58b1d047df8ad5076229b27dfc7410672275456a8a6d07024b1219cc7411226297456a8a6d0e8e1d242cd8739045e28247df834d06f60dfc5258a3706722a8c8dbc75926390ce614e81a5236e3a3c4158fbd04b20ce27dfcad50e8229b41d8874115aa29b4a248fbea17f0a7418a8d9a9f7f1d0456a8a6d153e1ec455185530b3608bc5048a5d0e8e1ce42c28fbf149605ec79e93cd26822a642d086d30336065c2b2806914f618bc2658f3f1f4a148485f887ca7af0c546d453b58bf217dc7bd483b90760cca9d2c59b0b0a157c79c87350c2a221a9b1c2cd1a314cf63c983b0a61b17342c9858523e23dec00a8149079a449a730c14915e9228673095351efe033c4504f73856e33a256ad33d261a0d0c3a0839706922b5418f93a51bad2b563a0839706924c347b993630e8e166c85e82ab14b62b5452453a58f2a378a9b1cf73261a0d0c3a0839706924d8c3ca93a503a2281c18f8de2a6c73dcc99e930d0e820e5c1a49363274b2a749d0d41514094d8e1a181d1140e0c7c6eb4f73a61a0d0c3a0839706921d1c9b1938112b64e8498c82ab1ee6291c0e889f6a7434d5c1cb895b261a0d0c3a083490e8e1e5480182ab274207446da829d13ed4e861a18a47270f0a746da538193f2074452c5363a6c629640eb81d9138a56f44bf53638e8e166c85e82ab261a0d0c3a0839706924d8c0eb81d927023dcc81e89c2a703166c85e87951b6a0a744e195bd12f94d8e3a3859b217a0aac9868741072e0d2456a8a46840b178410293aaa6bf056c4e8535d94220d4450653418ac23c8299ec34d0e820e5c1a4934ca63f30f46b753198e8e159c442c17b1e7a4f340cd483b90762212986c741260e0e5c1a4874714ba4c341558a4b06222aaa986d4fb0e82506c50450038e8e1d243ac9002a613060c07d81c4a60f0cf452e4ad586220cfc555c29d1b312aa65548aab15a94c1609280c2a5a316848b952a18fae04a40615233941e288c1b989f2972f1644274858110d23bac20b847e83e709740f94b7f825245925becb9d09ea2e5a5bdc293258d0c5e0f8831700d52de612d92a096c7096c32381e304412d569198b6316aa083c9198b6316fa4b445bf8b7b26060ae45bc52d189da13a429a85290c0a1bbc376876b0e692d565bd923316c64b449828b54a5a313a427785370a5201149685305a6060adc5bc530389da13bc1575301a4aa098461652cb8a6e14a40cf4b7d89da13bc1578b7925962df2968c19f02cd4b2e1598b7aa5871834a6752a38272092a92ac261254d48ce9198b7a98030ffc60052538c961a72921c04d023e01b2919c4ed059a0ad45aa93cd16f148c601f94dca45f11c4270496784be259a5a1cb59031e2d0a900c52927413eee40287e301d534fe167943499cf152c1a1944e9967152c7dd4b2d965a132426389ae965b26b42688b2c93db16f4299849f0b3920fe41f8cb313da32b41678ce69a532a8c36b8a96926b24d46948d3ea3f305ec1854935aa4224d278fc69b1e623c7a77ad49109c1))))) (q (q (q (ReplayFast.packedGroup 6 0x32de65b8d5e8583334469582c11b3533f67028dc7056e33f27b9c6f7159d25be4b78da91a4e0b3c6ea4ccd999a0acc7b94ccd9b6a0b2466655199ef24d8a4b7c96f1a6e0b0c70954fba5e64a126c6cd8d04ca322aa7cc3b90776129406954eb8a5a55b2659c29d1b51169e2d38cb2987730ec7b654e58b5e1d0c36e877c9ab7097c6ad54e189d25532a63c705298e007aa6cc9cf1406072c54a54c7854e1b1aa2bd457141551ce106830a83270654a6e8192a8bb00540058168a8af072c4eb545189962b3aa27c101085d512ea9280d320254f5601f80410d4540960bd8eb503ee4f54186814d204950fe9128916a85b3e3c3984455898a0efc22a53f98f660ec2823c0b103793c6e2a985b49bd304cc0de4cbf8b5e411c78a8ae4997b16bc2894cbb997632f46c282c51aed32ee65d8cbf056e35ea65dc2d1057232ea6dccdb91bd20ae472c49738c963c6a442c973110a32d29ebc29d27ad4fc6047863d04314e961ba8a26a44b00349124b6585722d929c3c03902c14de6a62859ca6334c0c98c5363a98e4d069a082cf05a232d29a0ccdd05b234da663c36b06da27d2657ccaf26c6331a657c2b5056e32ba580cb011f37159c7cd533d9b460b0c7055319989e167291dca9d148e28ccad28a04988f04bc08f8c46a25b0dec89651b3803248ea70dc0452a9136ae2cd8587236530e62eb8c389a7316c4a284cdf9bae34e46d582cf059a386c76f8cde9b57375c69c82b51b554c3637e87a4a57b1bf40c387a49ef716b42af8f7aa54f136433a847ca45719d42d89490a3b705dca70903ca3ab16b488d4e998aca40c23c7c4a5094e1a0406f8e990f1d2c0615587370d86534a577cb0115dd03362cc8587019a135407e847b007a04f2821c4c7208546de37a855322e615c48f651938e821eb43bf517fa456065a8b8c35b22fd4576418903c9b9f533418548438bd642bc42186669ab30cf452d4b058622373a4c9cde90d5e379a4b7c2b5057235620e3c96f13262c140ea81c715952c164b781d313252ab68918a0485d72ab41758b0506c60dbc5624b05960a2ae28a4d08b038945060ec8978a23f16bc9f8499392de26040eb81c91325424e13e8055093604dc84950af8bd600bc1da5093815a044a3ffc06b0ffe4a9a816c5e71d11400e25e89cc9fa7131c4e84fc193821a1c4e64fbf94c62a0c0eb89ca9f3b1b643634f558b6211fa790c55f07b527be2d68fda93d7157c2a246b9a4e230aa2a7c6b913d615242a789ee9d4709d409d4749a3e205923a3c7470e923ddc8ed4b038a9e4fe24a1c83f279a24d249cc00b215d2286067847e910b34dc15b8d269073131c75191968f230aac6da46e983fe0c3219cc00d21250b7e0bb89e72059061e19c818705be1ba44e28a590f22221441c8a3a910b2214374833905be061c4e28a590f22296c3a387410e7216141bd8f3d279a4d0437588a128162942450c6d10b4a18bc7d28e0519fa21ec164915c910b1ba419c82df030e271452c87910e8e20e451d837b225a3cf49e6820d032d20e652d86d10b4a1bdc18a8f3f22e629442688a11113225fa3c8c8fb0f211e560e7897e8dd3166c16f86e9045e1d1c3ca83390e921d042cb8739110a20e498a931d0f6224e4364834d1142243c3ac48a1868216948ea88c111023e9445094f711f2560c51f48a1834a250cac189fc90730d0458185a511420a748748a07034a0d940e78333131a20e44408fa514f2226450f48a1960616944fb8a49039e154ca4d897d118243cc440886502ae3e9490885b51fa628fc52084af11422912581ca9d285a281256ac1cf12f922163c9879f07620b7a374c7470f2a0aac19c82df030e27444e1829d21d2274c37e87b1110a1e7c58189c12292273437484bd1256273a442c7b111be1d1c3a48dd30d521d646e44795830e1e544e882df06f60ce42cb933d110922f6265892a910b169449c89d30aa6526c46088810b6a3e9425784bd1392444c4e6479585be0dec38483390e8e165c1d8817b0f2a4c643c983090a5a151c2b28561279a065c0348885153a2a5453b8e6b117a3e7425784b9094a2a32442c5a5110a24ac2da88e9152d221625784cb097a12945394837a23e16d23cac74706f622123c8c7470e9246da16fc18706722b542cd8a4f138e1e4453588370f2a3c8451e91b905bd3c8656a88371e421e540c38f3d138d3c8656a879114d61d1c2cd82ab217a37ae4a589fa906f2b5419c879114d61b445278341030e271c3a083490e8e161441b93cd268237aa41bc74115aa0ce41a48187138e293c1a08791106e29ac36885611bd71bac721483795aa061c4e38a4f0e820ce441b829d147a3cf41c3934319e520de5278341069236d23c8cad5030e271c4808791106e1d1c80182aa906f1e4456a8187138e0ce4527834112021d041a49003270e28f23c8cad5030e271c19c8a4f0e820d242cd87950f221d1c98c82aa8f233cf451e919305bf40f44fd418786722b540c38a4f06821d041a481890e8e166c4ad90bd2a5228f20c3c3390e8e1ce43c8818714b20d046f582ab05be1e7c1c0883695570c4c5554837869a28cc5238a0506260a740d28da5066620dc416917085bf37ac16f818714b21ec437e83390b7e53ac4878a47274a45b454a418785be1ec40c381cb2b0e27e26f5c2df1a530dec49ec7b1076122d60e589f6830f) (ReplayFast.packedGroup 6 0x373e0bb85670e023d9ca89901b09de05346e754d9870653b2a54c7e301cd51ee0ff8212a8e705dc7b281bd03563f3409d5449905220cca8052938ce64a4aa23ce1d073a378a97dc709070e4bea9d7c389272e4704069944ea72f0e244ab810d0a86070a9c5c76f0f79239e38483870f531ea447387aaa6fb407c3358fb0a6ef0e2414650478d421adc823536188be11bc2ce5127802a05d4893534b8842533293ac5d724e93dde34b80d31eed4b5e7c490eea51716540de52758bb61a727f3c6751fcd47ee07e947aa2cf002c0f4807f22bd458629881c29e3303f478c50e58e565332814c68726652cbe9f48114821344a4084801e93c3038caaa490981ea019a473c7410f7921be2db86f7063618bc25c8fa907c22294473885523f5147625a851d116d153e43789e11406153c48491db2b7a2624540c295106121be54b89e11406295c8b08a81165e2a649798a951536168c2a984c70e7e1bd40b5886f25ae572c5184b2f8a9e27845018a5722c22a042d5873d2052291437b8a95165e154c2638a9b25ae05aa814d161150216ac2a789e11406295c4848875152a29d4872833b2a153fd621e865c93c3295c4f08ff50f664bf450d49e19fea2a548b08a81098e168c54b85530b6a21e44148f5d13c23eb47478a449feb4a2c54c8a570e7a153c93a9161150216ac0d8934b148a0d947fa8a9b1f721be44648861232e0cec1d58395152a241c9258a8b22ce29d27fac54f0ace3fd454a86c920514d2e2a7955124eb49d4945c989039e2a5293aca5715322a5c93a91b9148949d654c927506764eea93ac54f28ca29d48b08a810b56439454a52658cca1d42903c1752439478e9038248a3234bfc8ed51878ba218fa8b3c08b230d4396a239196a14731240918c74a01f1bf493290e48fe34ddc26e454f952a273c2aa8a570a9e458454094d9201e291490887f110f2459c54d500fa9b22a544e7855514ae153c3f88a9b152a4584540921110f23d748a295a514613e2e0c393ae8a9f295c54a8f8b0a9e45845408a99152e484443c8f5d2322278454d8a030e7e1bd47a5908f228a428c84a8a45069a28c45458681201e060c8f15191a5e653627c5ca57139e3e2c54a854f0396280c8b08a810e9a1ed41c094491071403e8b08a812a4a55745458a3106d64e5a7c5ca95139e295c54b834106421b448749191201e536452286f31f162a6a92cc83123b53e2e0c18f8aa2c31114040c0811529278654d937f152d20de2d2873d068220da1e5c17b0ace40ec3808f670f664a2c3988edf28e502065408a5713c202041e58a6703b22624474c1d1140656b4ae843cb93c245844748a45079627844748a4501022cbc50193150d9240a48b0ca992716286a814c365034a1694a7b4b2fa5e6538c54c83cba1d22a5a040c9cf29b252a44748a4513c224249798381153216943f88a9706361bdc0ea89892426020456784cb097a29d454583cb26f90206484862f010229d2474c8e914ce55248148b2f11d22784aac94ab143540a64c488e903b2299a597d58511d327847d68a99205226245978d2928ca2a5c53a84cb11d2497a597cb2f29b140a6ac18b2f93c23eb454c8909030640a490990bd23424964a9283cb1462037c5458b2f14ea1a1c1f0916124bd40a60c189e106f61c24484898903aa273c81e955f205247040e18f370b3250bc782917f268e044c90e8047093611ea4f0ca9b269627844e79563148a1be47a588cb10da49d453381d9131256f454b83191f5229d484e8a1aa4eb2a6cab192d7269627844e7817724ea56f454b936101be03f4a969590a4eb2a6cab18a451e96233442d92d713c2273c9a5898909a25734484919906fa037c08691db15162a5caa79274aac7558c53395cf2ba30a4c51855cfa69627844e7956314ce0e0ca5f88ecaac74d2c4f089cf12120de4ab191db13125534ae595cd852a28c2ae5d2d3068a286a4f0c9e12b9652a4ab1d34b03062a6c39f890906f2468492c9525202606fc51880df15160f2c1b584bd2ac629d2ae5ca9b2b7629129a5ca9b14064d2ca6c81cf1312519453a855128ca29d4aa89411152d4d2e54d8a0306da1cfc52286f91e96233ca6c81cf03a21fb44c48a6729ae037c9b08a9726962a642d2924b143654cc53a53618112050c25784d909aa553c53a936115154d2e5018a9b148a0db40d2873f0f660ecc19d934aab2329d48468a8aab0b299c0eb89ceab07073c5015559870e05dcac181c301fa034aa55c6750e8242dc1c381770b62033c7b295ad295642f435090130b325562ac1c387202642f403e859b20761ef4759555989020f2caac556da38204040e155658b0a165c23d40cd8356033400f55599dd6092aaa8c56726854e2e2d883450cea4e2aaa6c7b5076155260e88a02aa7b020c108553b819e19cc1255535895a034aa99c4d90116509a84dc4bd213554a633682270499548e37e87aa9ff7031c7fd40818102404aa90c46b04a152a60eb8a66a4eb1a0c93a51e3821a478c9bb53f986f24fe2a26cf6f237b3d7c7d250c586da069439f834126953a660458e98a187022486e50c1a89a233a7acd20321811d4639d86f902e60dcc7ac88c91196218441687510eae52a48de4575a18615d48624ab780c214cc2ce89ed156d20f641e8d60a60f0d0c98348239046271aa8fcf410ef533460a180370281)) (q (ReplayFast.packedGroup 6 0x47c0268c8f04b2261440787e301d6121425984dd1c6125ae6158e3d1a82009c4b587fb0f9e4484b188117026a327c0269391ac1601aa890cc2b1c7a35044b587fb0f9e211401380d90492029c06a80431c4e448471886a71c8246bc2708c9f07ea490a91ec3f52492389c33ec4c71955035e6a080370cbe02dc25781392c764e4406b8d8f0126028cad08c9f1c82096486a84e10cfa48f41fa9638ac7704e4257865f016e08f46c795a11c8246bc2708c9f07ea106412c809b2c73389c0f0913b19561fd42d0857b101221ec11088510c92115aad0d5a125931aa471b4ae79a8230ac0268e2721222b9a33dcd410bea55e433d90d51c4e194472085f31b1e4b249415637804e1fec3e792430d52327c8d78e40886b3504abc8e270be613841fa84af004e197c05b9283227632ac3fa87fb0b4215ec40e88090f9e21ec9218851193e115c8d784351c822de492a8d8f1ade09d47b056339c7a58bc71e9633084658d63578e36ac6704e427049ad89a226b2b18ce3d2c5f1ac471850d3804604648699242ac571f3c05c800500d944ceb159132ac5b1aa4720562b805e589e76b87d510064b0c1048d6e823b0fd4b0a85eb215e0474594811b1c62025c64f96271b1d02ee04a80baac53179c3fd87d71dae44ce3548c9f1c8204dc8d7411d805e04ac2249133018502ee08e80ba965300bc59483b4ac4f108c8498e370d4a3902b12c7cd0d5201b49218e41009e327c89b8d6eac470fd46158125215e38f401783bd1c6210a422480c30faa1f447708809076a171cb1092451b1d588693e820b1add42be017844f215e3b8c06152ab98e204940178d4103ba2b9c3fd800525553eee04a92c300a23eeab0fcd8f012e2de2b0ec1dd1a8149ae638802f1a8207743fd87d71dae327cb0e926b1c615876095961d0185486e6388023024a35042f9921b0185452e7188023024a57e422780c30faa1f443e687db0d4e390426d84850936327c026809501d2072c8a549ad898e26b205dc3f90892179405d49ad899626b2863c5ff218d55de20083fb1c6e55dc713561d8896112471e956f1c4d586e4c183bf1311586677880b8ac2f02dc71e8251089e583ab0ac44b089e38c420c8e26ac23112cb0856139c82424c64f4119812a0462b08c1271309583e7778e26ac1b327c2e18d6e860f0c1c9b440538c26014c0fa51078936441ab05c1911bc55206a408a6ea677582c99d8a5f06b628eab05ca4f14de0d9c51e4357ac160d5c513834f1449582e5278a2906c628f2afdd5fb2c160d441af8a5eac17289c1aa8a38ac13424471b435786a20d5c51d5607ac0e28a414b897aac0f0a541498980abfb57f43418685145d49beadd89d08cb319645594b31a4de2cc42628b34ac0b13144d956038e3a29aab00c36914711ae60958123025e1ae2a21d44313a557fe503862f13f957f651c868715254c7e12a825904b64c7a06ec651016603741185409981a1672966d409259957ee5148a4f06d629baafcc3b3269e29a2afbc5ab294d1ae664f86b918e157d6342897aabe7270434289d6980702cc60155f1953e19945414e4589ea3912af7c6590e9553cea798db4abdb185410b55eb8e762c0a65cc255197136be69e82b51b5d32fe0a6921c96031ecc2b386e1197e2c044b74fc782ee3f1aaf4d1f323e205fca8b5405815e53824a5c1b112950f3e27483ce928f251c3179404abcf00e409d4575829247c22acc5590df21a0c1f08574abcb1cdc8f954df8f664bf23c8d4e50f21457624e8544929f094c7a4915d2332253c08681070072034c9305317a3823b728c8c3790b824642836c561262e537a28cc51920da22da374c70b0dd1578e0c29388a0c71b9483151498b82452298fce41263e327aaf0c6f706321c6aaefc079032d36c63b587671b621a9c6d7545f82ae3fc2700c0d301fa3802926d24d28bd5126a2488a4abbb133ca0b509b8d06426a210c4210c7d576e1548b04964f10c4593504f89720f84842904f091153e621b93832159246e259891a925f010c49751e5a9f24792953c0cf254d40b6013902ca15f113c8574f9d8df63e72984c383261144860149120a1f71ec487d45e78bce4a02aecc54f14cd2fbe2b08beeaaf3010cabc4fc586ca3f12a81c3632a053e8629e8fa0924715444914269813609a29ecc15b27b12c961a78b24abaf3ba421643cf81520f3aaead0230d39574e1c48746a76b4ed431f41af87e6004c0d7556d82f60e0cab649e18d1227829c1c5bd0e164e0aae7d1df2406092a7c6c4331f19443e0bb910e89f30e2427c4fb78e8216bc88f90631f011d1e3a38fb6ab9b040499655cb81f60e240e08587234d39565708e54ab2337b469582c31b353e5e32e94b90b063e5c7c04f8d896242125f7c15f17dd3c562d694b925263c5244bc6b520e6225c2bb8f8cab0b3ddc9ff55839f0e3dda080c15d02be0402a98c7012a61558e31e94ccaa8f1a2449b9546aab34bfc441415582ba0552aaac4a701a5545626d813eaa27157c3708ff6a62719b498954b589b252d2836cf5d20d9476606991d8a59f161c2cd92ce964f037c254410982ee17048948109164e007a8bdc59503890b8e34482e29b9f05dc2e08567265e373c0d5917aaa031c04a8a510d8b624432945c61f1d6d42860bc8073033d2c9e9458b2687934a4c23e847f07924282a76c10d28c5) (q (ReplayFast.packedGroup 6 0x38c409780c30faa200c3e8880901d2363cb1085c9041635bc027825503e903a604f80d7013230ac050806d18e2008c2228e31025e030c3ea88030fa2202407487db046e463464f813f0416013404a8d6f04be266486984b701d503a66388c2b1c8249546b7961f1c8230ac718812f046e08b464f813f28c6121c4cb406d98560284718812f01ae111423a82431c4e0fec0368429142901b6014820b1ade013c03687c90f9620744209255076a39042e2904903ea09546c740a181ae111423484711c4e31c4014812501861f543e887d710063b843e68809103652f471b820b1ade013c92a8e410142363cb1082550b9207d204fc0991856035c2228e3d013e31c4011812501861f543e887d70f9a202440d80ed1b1e03a4b1740ed8c8a5884b1a40e98d4e3904b1a80a18fb604940118615220e327c0268095041635bc12f806b05320724073409f9c7a58bc71e80991856035c04f96351c7a1a9c720846b1c4e00a41058de31ade013c8248d8f0c8a095409680a101d2327c647928f0b8620343e48803062d03a609a828513290286a2383ad1425027eb1a8099046a363c32280d7019e30ac3538e4108d6389c014809f013230ac1058d6f1bc6013c12a897b01420a1464f928f0b860c74aba40a1a88e0eb44c0409f825a30aa04ec6450bd61fd43fd87fd103a202442287c503e24b1c10f83c50cce0ba4173809f014216a439e857c813330ac06b844517622ed46a0802701320274638921b024a389c06183b708d217fc3ea87d11c621fe440188090bce4a0c71b85c50b8e17c472180e90d56390432586790c2a1d840768d8f012e49f41108d6f04a64c7c4b98ef91e820c0475e93f481db2ec48c6867f193e533c6b740e988d238c41db8d410d56390430a92930d7e53ca04ecd41088a11c423a8e311c4e0fec65540999856350401380d7088a38f464a87fb0fae02649828c70813338f4b1780d7088a38f46a085ed1856009c64a86a71c821fdc40b87fb108a1fd43ed8809103a2ebc5d984af08d6389c1da83fd07ee02640748c9f023e01346478d8f1e66453c6b7825304f6533c0f882991c3a184417683590a4e039c076885b013a1222074c5150421026606b84451c7a35042f68027192a1a9c72087fb108a11ac71394bd1c6e18541da83f51ac21f3c12480cf220e327c08f804d00d6262c06b84450ffa1f142578baf176616842bd84df10f221ec2428ea701d2027404c88470c86079c33340e98fea1f6c0e580e881b727340eb8a6481af035c21a867c81af047406b927f1c4e036c35c8c71086a44cc71b46b9848604e406c443581ae083c08e40d781ae38c421a823c8cfb08f471844359a82035c718811d2bf248f4afc80d7086a38c206bcd41023a036cafc80d718e200b433e84232c5238da33ed5f9023a036c06b956f24d6389a08ec6b91c62047411ec6b31c6d047635c8e3101b619f4615811d047a31c435c8e311e5a049401180db0c0208dc4b596231b1e1f44713809710120edc4348b791c82185493694e51d253cb67778e2708920fec53846b9985608f463881250046047406d86b907ea3cb471b92451b1e025c05c96250fa93cb61fa84af18e2036c32f95f90c52105c9228e271b1e025c05c87d50fa23b84404962116f2171c1e1857b15cf21fc44d86b48d7330ac11e8c71024a008c06d811d0c023bbc35c8e37212258943ea896b21aa58b24b5c2370172025c6c746b998e2036c92284db1b1e025c05c87d110122de4720849b0416583233ecf2d0cf71aac720423d823a45f406d411d9856047411e86b92bf238c41fa8d410cfa389c4b592830be2390c74a867a92d7045c3fd87cf2c1601ba35cc3f5022e350401380db0d7231c49558e27082e38dc2f396250ff61f54b1546b99a82009c09a8c9f24861f2c3fb86b9205a38da35ccd412af20774713423d847a38c4afc8435886a132cafc4435898e29c211ec11d022e30ac6a0802701b608f463884351c6e179c3fd87d70f9e02e4002806b00da42440c585ff1e8633a221ac0db023a08f46388c2b1a82009c2fa843503ba389c7a1867b99d20b346f14435822e1fec3eb87cf017200149c8423d822e30ac8638135193e08f45738e36847b01348638e271a8219ec26d823d090a07746c787f50136096496f411d98563504afc811d18e204944c2843507ea4aac71386b9098e38c235cc3f5082e25aa21ad5f9130a260c26184e11c61047661580db2bf204741fa84351c621ae42638984886b350421a896b9c6e58dc816411d9856138471886b92aee260a08cc4171ddd036e71e962f023a036c6388e3d023230ac4b5927f1c4e113c04483b31f7d25ae08e8119185604dc64f80db18e238f46a08251005a285c76b844f0faa389c3fc92490bce38da08cc4af023a045c06d8c711c7a046489083f5215e25aa890c0db18e238f48a5960e823331c401181171c7a3504128951b0ff61f5c08c80b9193e025c6c7918d0d4e390208ec0db18e238f408e8e310d72112c4c2411da24230ac06d8c711c7a5684128927f1c4e047427055a1a24230ac06d8c711c7a285cb0a84e0a243036c6388e3d024a58444c289791c62113cb0b896b9c4e105cb1a40dbac6638f4afc8c2b12d6036c0208d8f224258bc08b8645026a327c0268c8f0136096440787e301ce07449475121abf2035404980a3193e) (ReplayFast.packedGroup 6 0x152c7f951e792d6479a84fc183213d2eb618d8bac93c7532c4f145c5822e17124b2c11712c91e0e13e87828a4f0b1c29354518ac652d21fbc6fb07ed431e23a90c69f3b1d0c7ce4f158baa3c524a6c94d02c13e5e2e78f96a89f05ecaac512789de449a0c9c0390325512e1bb94baa88f4c0c626542d8bbe531a55bc539156d4ec61bc944a9087113c4214ced99da44729d0d29304a11e36342878c819b10dc26a91c71fb606b4066433586d60cd29c8c5490aaa273a921c73f24854df62d0931f8c5e5142982c17729cd4bd60e889f8a5bf51d44fd52c993f2072c4e252abab2e26fa952ca0b2543073c4c852959e96423c524528d93ea073c4bd528986d62892941c9d703aa264264ec355193927761b3836b13b949ae7ae937f2451490e257816aa47b3d947008fcca473453c527521bab7e28628f0d1e112f547e69708fa4a3df1ed4aca51e1821a261a8d3c1d7138546360eb89d6915722ac4e25189916a270a8c1cdeb14d5455614b898a9fa73f4c4e551538ae615c49d8514f83ae27128a5c1d9131944ce0eb89d2a24b28240e7898ea243161c29891a6a20321347cc4d8d8abe22ea10fcd8d043e034a86ac9bd03aa25da869d43313a942e60e585b5099627f27ccc55f1f323dea857c07f175d424614989c0a093055c879502794d62a747eec1d1140d3f169d08a689f5756344f9479593f21e5452c4f3383aa28726ddc18909e236ea10fc697043d3cc68e1869d1e5b17348c44f298da65762766c31d0622270a713c1571f2a208a710c73b0e7e29726ddc1650dd6506a6d9c70123f1363e0d28a4e9b1b0e143a34b098c2a1082561c11b0256328a55ccac315711e363c5878d0e761cfc37c8b08866b1cfc19a4d6f8d2a47ba6b0c62f147d091623c824508f5356e2ab8fdc9a8322dc3a94d17834a54124f2cffb08f9278e4f189e496c718a45b14cad995a2a8a662c31513ed32b618a8a4a993f26444bf8977218a25f25eac12d024204a45ea4c9d86da0dac5584c958b9e4782645c0ad04ea4a32643c129025a2f6a616c129025a2f5a587c73f28f12ae655c92a5161d2ae66d98ab8985729848b18a3c984f0db41b98a3a97b3155cada45b7a5ea578a271c5b709c52ed638e89fa97674704a274ab9a5122ae25d7c38901f62cb4065842e975b1bdc8134b638d9222ea5acc6652bed2d0e14e8dba9663232443095f6965b03ec09d43078e761bd41838faa9657048c0958bd4932b28d45528689151d07d661681f48b5316a44ca49eb8c963ca206cce9301b110d634b80d30869205e0ad89c08f3f16fc3cf88169333054415449979e8250b24b2c9db12ca271a4cace29184a0ffc70f46c7a0161b1c749497196562cc24b5c3b907765552174c96b02560ba4612496b85d22f624b2c1d52305036633480d892c717f4a7848c78ce24df2451c62104ee3cc2433d45d2209212681d895a908321046ee4845878e3b32420c18f19c5205e2ce80b10d411f6e3a091b48f930fd427047838c2a126c75d4761823e4a3a02bc05711451ae62c395ae8cff19e43bf467d8abe158c775467b8b0a1e0a33cc5852171190e0cb895a8c23185475d45f18b0e44022f3cb431721179691c84de813b177c1dd8f770139171e1678e2e8b8b133c59641c78b82071a2d4c5a91c42100461145a987f20fec613457d8a4e345c15b8cac8a4f0ad41668cc4890f13a44f5443584f61d1a203c1d713a90ff60eb8a7687ef1b6c79c43c58c2a187439a43ad8b82556a18bc235229d0c0683881c485db0bb46458255190d0bb612c8d5a85d304bc0928c6c85cf084c31094e8847b0ffc92140c3830a0c2a05fc04100921202001c0bf0006030a116c1731f89087e1c2912483cf271c4c081d514d104760928c6e81db2eb45d284f516b1035e6c6825b04b23272050c1311c55027e1309294813b0ee4a9a409987ea0f62036c0a11c6208f404f8d4100da38dc0508e310132035c222809c80db350406b806d013203b41068d6f014238c4222811d1b1e079c638802d0256030c3ea87d10ff2202474485c724f9079e1068d6f04aa1854718844517622ed423a80371c4e077465587f50fee0fd42e1881727ea327c0998f132166079c14283ad288e4ee414c41e78ace25cc86586fd12c5047607680a11c62026403680d7088a3cac638802d0256030c3ea87f910061adc64f820d12ca35ba076c0a10cf638c204ec09d18e211d48a98e2681430264050806d01ae11c463884691c4e00bc22280ed1c82083c71b85e5023a363c04b80c116521f541fa8803041235bc9618c9f026e455208ec06d014203b4720820f1c6e026406b847118e211a4713802f2126589c64f40ed814201b410792c881d3025c5b140a18132035c2388c7108d2389c01784452c3a4a843fd40999c7a58d404c809f841e01b204ec12b005a231c2f340999c7a58bc71e8d41013231c404e8d6f013e58d204ec02d00da32543fa87fb10121f5c4b8809c813f0834036409d9dae1a9cb098d8e813338f403680d7088a11ac71396351a8200d471e8baf176618a41068d6f192a32ac41e87f50a96207440486a71c8202646c78255258e014c002809d1bc502662578069175e2ecc0539093193e097c02894cf00a607c430884071092219c17690a91c3901b604f809918560284718823d01ae026404f8c2b014201b46388023088a)))) (q (q (ReplayFast.packedGroup 6 0xaa45d9836703d2366c0948caf007e316a17ad5c712fd0a7e12280e1123a0384122837d127a094c0c382f91186291c485890d14b22a744e895af0e7a1bdc18a829d0da2584c0b88f751172229445388af0ad615cc2b6882910660a7c410886105ea1f92461c8c303aa22acb1a89d2918725f4b0a897e85f30df48cc817712a2470408380d309ca4c1404181e90a5e084461e87aa848b0384461824503ee0ddc380830d02f6396a122c8c3048a0be256dc8cf0fda0484a6b42f992660be472d4933948e281455090c514b10be664f84d10b4a4a940e7873b13f227dc7a5960d0df20a7446591cf249620b428d89fd05f2023c31e9150918709143da80e12a0e50d21b8ca5f0da244d2122ce5b01c20dfc49e904b2869038646194f711860384122837123de464414a893291870384122898b132225ec4bf85a506d6451446488cf10c222047d28f3b13063c5c43bc6c91fad0dc61b894f71cb621dc0e789f490ef16948b181cf141627e48fc89fc86e325dc4c589912c6625ec2d289e912da233c8b1888106d33e944c14245848a53dc070837b127a0da419b8adb052a091219bc37b03061ba485d87091e0a08bc8e091631e6e166c62782af0ba250b431f8083199d0916070837b06d224f43848f05131626341b8896d12fe262c2a988d503060dec0c394c106820cdc41c89850afe3dac1d581c31e6e21dc1e985990226126c122437191aa3f1c43a8561130625fc45e854e86d30da4a7b836906df0a54946436992ee396c4c585a501c20dec49e898d12f63cf414d897f034a0da4ab58341118503861b894f706e203841b782952c6224ca1b7c37106de03843da8a8107610dc61b780e1131626444be897b0b4a1cec37c83712496260c79d897f2b56571a79dc99120de26321b7c36f29ee0dbc26880e1070224f479d829515b53cee1c08177045e47040e18f370b0e41b4b15854f22fe565c1b9c15720c10dbe0708381127a26344c5897d21d225fa070d63d06de564c1b995b71e76073c5238a3321ce038446787ed29ae296279dd59306e61cec4c5897d2c6616940b986f921ce25b492588c91196260c430882d011e18f410b81ef05ee0be41598f3aab6f0dbcac983732c4656dc837c98b2ad641ba1b7c36f2c7b25dc14a89f486df396ca1a931506de56de0e794f7852a28ca1b7c6c9131625f44bd897f0b4a0dbc0d294f6a86b56dc50289f7286a281aadbd5b7039e5682adbd5b712f958ee735854eac730fdc155563793aa58d687489c2a06b158c81a53a586da4e92b19c9770396262a79dc2b91e7558c647b9258ac5f449454f562d8b0e41b2b11c98d039e2a72944c52d286d3c3e2c9900b0c3e0eb2581c5a322e522263328836900f0a741a08db48c271cf4b1143378e7a0d040ea8b0313110bd617a833705ba1d4c3098645100e17b444448b5ab424b2491488b521d250ca4eecf0f13ba3f8e52489d32b762a924eec553234627747f188f91482293489085a3098e4a248e74fe38aa656ec48a8a8922424844af48879105245da4eed1a30aa63f4c4e588df13ae168c89089dd239d3c3e52d8a3b14a623ec52f85532422448443c8a271eba3c3a747c9d31396270c4de855324223f8c747562b921e244447d88f921d2244ab0ec1cb2c3958a653b8a7921d228fab13ca5914b628ec5288a5d0dee169498f562594fa56ec51f562386822c0ab10c6f7263d08b639f86f90459587e0e589f72c3b56ec5055617a1d22a92b0ad0e9131945a64c6916912f9584e2aa855b153958460868a8cac1f275c4de90c5138558361b6836713ed4a26ada9288a0570d9c8b5851b2055582e4bd836b132157e62ad9484abd356d4512836b1499578e5538a4b2b762752ae3c99112fa56ec4b655c194960d0451d55b7931e25dc4c691b912fd56d6ada836306e2297aadaca2706ce28e2ad7ca9f06822962ad0ca05153e291c52c91b91539565e551892b14b5090e2cc858708f6090c23c51b793a6275c7e995f3236d565626389feab274a94550558da8ba0662a90c4692a41312e5448665154d27c662589f0aaef312c4ea43758dea3dd21b9c37506e62892962d2c513a9509e257942712e147160e78a08a1ab12f426889869cb743548e28e5b13a12b5656a8a46a1ab4354502409d81a603fc04e408789ae0f9c04385b6a97752eca7b54518abe4d0a8c2c55f2bd140861de8701204244421e4c3c71efe514426c86db079102762e9809ca0031a0c8c249ef93de0fbc80055758f7639caaadc3490f7a01b2aacce4d064a3642aaac8e311ed54d624b84dea19f05dc8678567070e4c12a8dc4e90dc249a475e8732a3c7478c128544f8386571c72e52ff81fa56da6e7c1771eca1704a2792ff1b9d53ce2bd8ea9166d532e0bb81c301fa034c04494cb21e553c61be8bb2a9cf002c00a894ca997070c80980451e49531e1a583b2a06b1bfc81a521f82ee0de40e18f6b181a487a91ec17706f2070c8e0896100be15fc7b58fd5256249841d583b72ae61dac1d8518786f247048c8817711b6406c91e93b12b26067c0cb8045276608648c382aea97b3a5c15754bb8d923ce24f7c4e913dd52d62d88f190a663f6aa3cd1210a9d43968728218a8eb0de49d0c34b0755468606793a09f23161c7c847118e22378a890c37d234244848d24ff3896a57023cfc27b0f3d3eee08d8fba8a97) (q (ReplayFast.packedGroup 6 0x2aac70080cb018a41c462dc2f918061694625873b18b615546678a3b1482570441c4ccf8aaa1be40b595bb098e294a62dccc525fe241a625c9d70aaa2bfa117c33507660eac1c087b506f22aac601833507660eac1c087b515560de411782f8955756f4070422f81c20cd41d5837d070238041d987b5045e2c442d6855f0b4a0d344188379213a5794555873b198a327cb1291bd0f192aae4eb8a4d14be0d045554b119e920574aa5422f81c20cd41d5838107661ed41a683790a9e08bc59c873b213a22f40ad8c5a845f038419a83ab069a0ecc1bc8f492036055c1174aff98962a2452f84c7106d20ee52c89d1153e45b45234337984e27e2102c377040a1b6c8c24335866e20ec1d987b1066a4b4c60189330a33333cb0789c4866b20ec19b833512720ce407083ab07661ec41ca87010a321f040b080cb008a00e458847c1801e00740a680c28a33396c28c95f115422a7c50295af14662a0c3e095f68a33434c2d294572592146457f907f0c7a0234483869f0432072c11a834113ea045406b45198a32155465645199392154428c4e5b819e2c5c10481450276135408a4b17a626094219bc33510760cdc278815d02be396c07092d30ace42841d987b11aba2c5c06290391e2f01c47da891511f643144794e5b9076159c07083b30f620eac9a183949abb03fc8ec4b17aaae038219bc54f066a055c07083ab069a20ec1d987b12aa20cdc1178933153d08be3d880e10b422c5c7108c5b149608bc53d43378116414419b4c5b8b42247c64f4b17962e2a9a5acc4cb147d2c5e2a485a115a63a9c43d92111f4a2a24a998a7c920f275c4ea89cb120e273219acb171076316c2af83ab069a0ecc3d88b5914b22a844e88a9f140a56bc49981a502de0ddc51991451192233c7de87ed066a09640da4b5996b2333c1bb94330aaa1694a2b92c90682072c6568f351a1320e44ff4ccfac3e4b225acc9c513ae27541a085a52c1e0ddc4e09145119221847eb8b590d923e0c4e54cc593862be44e44519939614644e04ca9819e2a844e88a0514b228cc0b781a5228a233c3f681b501be03946548140995b42e40e58879242a27d2654c4d51519327e51d8af914a1316e2a780e1162e316c9c890d3193e32a484e8bc49953184c9644c9f8b4222f4aa190b8917b271445e89c898b72a7c4e8861314b12f164e28fd312552ce652f861313ad2c5e87980e09623467409d4aff811a4aa257dc4d7264120ee1d987b5273620ea4d7c4cb292520eead0883b259222d4b1b89d29077038444c83ab069a26b45518a07244e296c53c83410b4a069439e883b1f4926b64d68a4b2b8228ec51f85a50da235724d6c3150dee589c8748a0928d629ea2e2c5c5135a58144d74adb8c664e3a56ac63329592b4639b8f9f0555149e661852705920acc6544a818b5e4faa4f8c5930b1a185c80549b982ea49ca3cad14514b515ae80591f686df16849ec40e181c20d14a1d836f01c20d144dc856a86df0dbc3ca8a048e2f1bd42a98acf0ae240121b7c56b0f2a03841a2836f26da4b4c1d5837d07560d349528a070dea154c26889f9252a473c465859f0b46168443689ff0a9e07544de8561198a577438b920913f90dbe2b5836f01c20d144dcca8107550dbe1b7856b93161e5407083450ad60eac1be89768ad71e5407083450ad6542c4bb456b93e226e43ca8977131a15ac4be91a312fe154c84788cb119e21b44409211130a2b442a78ad512da45a4a0086c91efe260a56ac1772a5a0c547d4898295a325fc84788cb10da3d3a4f8c9b91321146628c91448f2b0384a6f879493c3470c1184795ac4627c44f080e1068a1e5496994f693e3262c4f0c1cf0f2a26e495085530362396c4bf91632822260a3cac9e1137206c456a81cf0f2a2a8456d8f4a93c326e4b118ad502e626448b5897e9373038443ac7af25f91f067a689e88a332384467436b96b2146441c43378c7a56a49f8808f10d2472a117ca5d0f622a9c7108afa81c308bc07089f1045e0384962422f845e038419b8a9f131e0dac8c891c486d72974553898f12262a8c2a986f5224a0de47e38875204a158453d8a370a9e13341b59310866f08bc0708d29066e58ba117c0e12aee08bc0708913131e2a7c892829524b108be4dc822f01c22a8c65687c10a9e1bac3698e12937308bc07095872c5d1f062b08913131e292c5538a5d2c5e3d2c0bb90dd119a1f94982952d0336020c42d8831137229ea117c0e1045e1ec460187c1045e157c3d880e1153e244c4c78a4b154e29740e78f4b14122334ad591db02ee3d24418885b0fca29ec0af89b982ba278400f9129152108be07095770f6a1f0407089b9075258bc0bb822f2c5a070a4dcc0e107560e041bf912515a22bfc58889b916724f6c58b47c18a9e03843e087b11789300eaf18a5c978b03844c78a4b154e2a7c52e84d106ce49e24dbc5d70c661bfca8847c18a9e263c5258a9f154632b426887c092a3300c118494f926a3de441f491d8c6652ba27acbd1178a13d45b048c38592342245cc07b272922ae08f89b68fcb01e4acc456bac1625fa17aca9d062a40ac52c429fa6e2526a122ca4d2c2e297a070c0e1048a0a7c17a95a523dd0bd614f80e1048a0df4aa6894f05ea0be65238aa124de296217ac29f01c209141be954d129e0bd494181d51156470446f89c3053a) (ReplayFast.packedGroup 6 0x2324430919719522a0a1b8c9d1140a49ac54e88a506e90bd6141829f048a0274070946505ea28145508a5914ee504c54e42f5848a55440704283853e0a0c869828314ba0a7c504809d154e0914070946514f61544a08955115450a0e141829f848a027407085c106f24ec40c18f6b2a4a470479b8961076200448f795170b2a313c8eb87011e2207a4872428383760274141833b048a4b2414f94570e0203841bd82f5289617442ed85df06e208142aa81cb0b5a34221bdc5a506f615540e58cad107242744ff437b8b4a27048a288c9119e21844408fd71f4a1b2478889c886e31c0439e85a5137a0db41b889c90aa2132c7d2924b107221ec43e85211396218442688771f310dc646f870106e2241c07f85b709ae33421b8c0cf0b5a0f2217ac54f2bd622f45e2892b1f26400a14fc1bb013a0a0c96487b528ae0cec07083b106fe0d340e5829f140d0a0e12280e12aa203840dd833b013a091414182f50e7a51942d287b507620d341bb829f146a281ca268a7885eb0914070946502f6169404e891514fa15442658fa515fe24ac41b887b10fa033c2a7865f10c221342b088831fae3f648ea86c920422a92141d4650b4a297c528873b0aa23e9443c887b10fa3d74430886d0eaa0dc436b8a5b28a2153a122c245153e09141bd809d01c22a845238a59121e56ec7a582f513a2232458888612c7509161bd809d03760cec0708245154e292c52e8c031c420d9ca8286f9203615cc9258a7a848b16940dd809d01c20dec19d824505060ea452688f91386184c2aa854f1072448452095e9144a1e3446488cf10c222047eb8fa50d923dfc51f43a9850609140dd809d01c20dec19d83a9234a068ca828915167251e21d4c09d01c2091414190e91fc61cf42d295b5075256ec662909d20fe241a1d4c0e122ce02741bd8e010376091414190e91fc60a744eb8b3918960c4c809854f0b5a0ea42af95e51b510a0e12285a503760274070837b0676297c47d89c514761cecaf5854f22420eccada909d199d091604e80e106f6236c80d83b32bd256f439e85a5048a58a414f82828767169452f8a3b14a21cec37c95b524950dee1bd8a9f06f60274499437b813a06ec19d837b154e28245258d1714b90dee04e8519013a03841bd856721420ecc39e851d072a43cc044956702ae05d448f854f02be16aa28ec0e1013a0ecc39e837b0ace428487980892ace055c0b68175123e153c0af851d0b57510400d8f168a3b06ec07090f31ef2022404e85ab0e7a0cec28e906b047e555c0a280df2a72198c50589f70d0a2d0a331c1a5036a1fa43f78fbd11a20ccc7b7829d149916aeb068a4d06ca282a28eca3913ea431451243b38b4a297c4fc8a3b0e761d446138665193e54cc529437b81c202742d287b5048a22641d8873b135a29e41a6828395f2292204ec0e105060dec1d9809d153e0a0c04e90d306f624f455180e1113229ec1bec4cb268615842a7904920c10a0e04e8283070224f407091c10552244c5258a5d154642fc1b18a3711b644844ea8dbb0a9d0a0e04e8a9f013a06ec14190d30dfa1ec497b818721de4c6c07090f301124c5498e833106f90a0e0708aa3135a2264869409d81c202741bd8283076742ec8e0955d2a4a5582141c187013a0deca608681127a1c2414183b303760cec0708a0513a22a7452c81a502de184c36883210e7a153c28e8a770c5e1c5445288a710aa21843318fd70ea62a0c2cf856f0cbe033ca1c8a8d11b2413c519451d921e427404395f115062a343a985ab0a390ece0dd809d050616941bd893d06760384964837f2c26072c503949b107223044ff8881213a42e21bfc5a513a6154ca4d88391182272c440909d1f4a272204ec283030e02743d886fd127a466c1a692f706fe20ec4e88a4714b2153c189829d07650dfe8c492c9053a0dfc30983130a9e0eceb1c8da886ff16944de88bd034a52ec2a7409d850603841bf83b3275e027485743b3ab424b2445a9229137a46e44e1437f850603841bf916701c258ac909437fab42038496488b506fe4274747437f935a22d44e942838376061c07082830f624c6c8778567262a4c74a718089032e067c0ba8ec106fb159c0cf8175032e428431e906b048208fc0f493e9028a04ec0b484db23aa0452141c1870b7e0384141837b1f164be489694c1260618849a1921f0ac20df406580cf018a16cc8a68c4d06fe080c9b78153003d0dfe31080e10d3a43cc0a693ec86fb038414192f9268615840c3837b298244b4310921f0e12412c07090f301123c14aab9225165d0a0e0708899030e0a0c1be837f011243843d586970d26136c7658c3d02850df607081bb21e602241be823f018a457c00b94e68507038444c8187019e0ecc1bf80892aae43843d5869305063b2a1d9c0e1019e06ec1bec0e11132061c044955721c20df41d487a3187a3b2c7a3821686fb1eac92d95ed1d950cd62d69572845f155492e41bb866a0ecc1d5834d06f20e043da822f1556396c19a83b307560de40dd83810f6a2aac17c41bb9e6a1cec2d280e1066a0eac1c0837d07661ed41178aab069a0de462d81bb028212bc79d8555199e28ec4448a409e77331426b89069e6b0cd41d5838107661ed41178aab1895396e54f8a4b13aa29745538a870df257221bec0e1066a0eac1c08379069a0ecc3da822f06fa))) (q (ReplayFast.packedGroup 6 0x418c28694c11eee50b49ac84e90ac225542d7957308164cc47db95cd1f5a49841bd421f8e82530419b85af0b7e1a74a238f3c821f06bc3d6856109d60cdc3a08fad053e16bc27489550b7e05ec9da821f07de0e54087879b092e12742ce8f3d0456054c1bf422b8b7e13a43a085af0b3a1eb40ae891726b23b749e695730ba23d0c2d7847f07a21dbc1ba8a1304560d1c50e84cb14290d1e7148a150c5e287a115cd59143a08ac265862f07363922115c33d14a1043e0d7821f02f613ac274856112aa0a7c7d683370f5a0fbc1ca810f0e8216bc2df8fd502ba007c8f29359087e167405880b52ae644ac2d784eb066e06bc10f817b09d215844aa829f1f5a1eb41f78395021e3f540ae801f26b216fc3a0843f0b3a02c405a957323ca08ac2e88f4309aa33ca115cfad053e13a42b08955043e0fbc2758337035e05ec3d68395021e3f540ae801f26b216fc3a085af087e167405880b50f020d1c7cb95730bc2181c12540b58dca1b743b380b50bc1043e14f84e90ac225541f78741066e16bc27584a30932127c4f6926101564ffc0878511223e50c436e8767278a1784115865c872b239c1c38f1310e50dfe76e851086f704f4679421f89d215844aa833707e616fc38488a9222106be27583370e823eb42d784e90ac2255438485bf180e3acc80f821f06f63abc3459163224e06ba1bed331032d0dee34e83e70ac2301c2f094e50dba0d1c7f38fe886f316bc9f743778b8233ca1bac5af0ece19d41ec957286e7031c1b8c43b1ea90d16a6d8e7d0d6639ca19bc1ff02f61c2c2eb830b279a3f52181ce690d561ac473b42f58d521acc737429f8b5e05ec958416f85ea05bc7d68087060628345548a23142227cc39f9285039e0f2c8b18979143e2854a1286f5053d0c0e17a808706ee07dc241830326864a12181c0871f560bd60b7808705ea4aac7d6808716350bd68b1816f1f5a461c17a84d10996260a17ac16f06060bd491e854f27f215ec43c8f5d066e1e5451a433782de0c0c17a923d0a9e168419b955511f50cde0b7923d0a9e0de48e081831e6e0dcc8bf430382de3eb40438a2285eb021c8cc923d01be043490d854e82df05bc0438a2082df05bc0438a1105ea153c309892b137e132ca328a1485eb1d340439475010e3eaa070c0e11416580452f416f82de1d34043834b27750a0e2fd8ece840b07544df41bb8aaa15444e4416f82de0de40c19517262e0de48c8857f230905be694808713e606ec0b785a5010e283451189e9039e233c4bc888128ca570a0ddc08713e6021c976416f8e9a021c1a592d281cb1d3404380e507024e82072c74d2869038666393a513f10276af495b51475021e04e94df050602740dd834501c2243c52c8a9d13a2584c1908205154256ec523950b140a504c822937f034a49ac1b6816f14ee18a446788a50fda3f241d592d327a206d42a78a33060603940438a8c850706ec04e834501c24bf444c83ab0f5e2a7453b834d1542155c3178a590e7e504c8028a05062a0de452342459f4a4844538420590ea02720ddc09d29be06ec04e8345040a542c9148553048a02741a282052a1606ec14182f50642154c04e83452a164b4c0e589f92bfe52144fa42f5937a2714a2190448507091404e820503760a0c2a980e1013a0d14a8583ab069a072c4fc908f213a233c47089fe8507154c07083452a1626f44e2926b208a21e4314808d242244e44e580cf0b6219d412680b32b0108161228785037608147f18a5a840b09143c281bb013a0d14070820507565434418834d050619d49e2909d0d3e154c37a868522b6232c436837106421c6c3578e08850702741a280e1040a543412286f50f0a06ec4ee82f4840b09140dd8283040a583419b428381c206ec1228785213a0a0c0e589f72c3a27e2102c3710642072caff820513f90dc64e1944313920c5410242f58a9e248436993d913860c548db4245837602741a282451f5a542ca2b4245837602741a280e1048a4bcc1d589d7149a2454552834d14be15548bb882b105e20a47538881114a55f490894010a9e2a244258a7c848b027443a824485073a3c4e24245a8ae06ee12280e1037605dc7b2809d25fa1ebc1a2950d1c020eac1bc87b311320d3417a90f30112055c44182830a9d0bd607088991492296c53c86f90e7e220c14fd24b0b42153a122c0e1037605dc7b2809d25fa1ebc1a2950d1c020eac1bc87b3113229345528a7d11060c5437b937d0a9d06ee070809d068a091496981bb25fa1ecc44c83ab069a43cc044934302ae15842a785a1050629e451a8fa51ebe1e52141c6d320c24d44a1384c7278a29c2122c09d01c24bf43d7834507560e540dd87b311320d348798089048a292452d891114f21be439f924b0b461684542854f019e2fbc0ae9488848b03848798157013a4bf43d9889901121ebc1a283ab072a06ec122854f0ac205740af90a121d651040b688fb22d623e2122d17916b24182102c4cb0e2d06ee070809d25fa1ecc44c87af154a29f41be8a4d14162a9453e81732346154c18a931f1f5215b42d188a515123ecc9e28a92813b0a0c54f82f505060a7c122809d03760cec0708a051542296448789d1034a0db439d86130a9e0dc4380837506ee3ad4a25829b0ba2176c19982051066167c2d688b72be2529a1bacaa114b228141b68a33228a) (q (ReplayFast.packedGroup 6 0x2e2a275cba316ee0ad45c744b596ee0b3c5e944a39a9e0b3c73a449f82f6256a24cc5670e65120e2418c6905863162241c2b5059e31721e5d30328110f2679c94d302c90eee1dd8d85056a35ea1ddc2cf058635da1dcc3b90776368c1628e0a87770ee416882b71b990ee66818cc9057233621dbcd1d1a9a0ae469743b3936a0ecc25e84c113650ece4da89b10763134459a43af8af63aa456943078b4a154c18343ab834654121d4c40b07e50e566d5809c870317042ce434b8a4e15f2124c2490139021e043834a86ff17348ff437d9d5e3e5a1bdc71d13fa280ca3489fe86a716148e641ed802245620e6c073003a065a069cedf279a1b143c0401d8022004ca73401b8a5a430a00bd30500230db400d801701a60ee448088f311f6176478c8011120a243c481935b10f23d7499b837d1229006e00b871d11aa0734480401180222bec069401186da24041a9836d03da1ef42e9801b0bba19dc1bf829311ee177c37380d30776004474182970d5e199473f88dd21124f7200dc36d12020db406983b906f6176200bc353122100460f683530022007400d801712262494488437f922607b61bf88f3121e07b40e788d506a61c74488437f86da243c1bf835301a6004400e801b002e2454488934712021bd42a985a103b2235407e8e012aba25ac99d924311f50dfe493890106fe0df6069939706f90dfe493893e86eb0e941d38ddc86a70db4480837501a60d4c1dc837b9e324d5a1a9c0d3121e0d4c480890506f656cc1bec29311ed0dee263874d1f6a15ec43c8f5d06ea24541bd80d300220eec00e83b91aba12b434090e311f50d4e48083530f72174c2ee8677121e24a41ba80d3076e004400e801b002e241448a8913098e1994819873b1cce135c48185511f4a0efc8b8887b268e23e443088b32a610d4e1a99011127d0dee700935686eb17641b6c08701390936126809c86c706cc134424f849e02721aec4391e1611e217ac2f5155e2ba41b08ae285eb0bd41ae8b1485eb2b1c1af8ac485e30c4414e833d28923d3a115cd5d0275087e2a9930e840b1bd47e541d59a560b546f641af9c1a03963578e0681c70db4587908e813b02744df81af14264b740d78a1301ca038c507834f1421038e0d78a1301ca038caae935c835f039407181af13e60754511925103aa288cadc80e483ab06bc4f9809d137e03941a69223144228740b78a0f127a0c4c50f8205157906be178809d81ca038c0d781d51426027410f9232813b0d34a5f9187013907560d78a2301ca0d5450841af83aa27cc0d792e71425087e0b78a1c835f06bc072834d274107560d780e501c656b4508834b141a0d8c1a88a0f2a16284a0d7c0e5069a038c9118a13035e27ccad6935c835f2874072834d24464c8a072c8f5035e087c50e816f141e03943d88a1103aa5424a71931521f60bd450689f3142a05cc46c8a192b161ec4a6341d5843e06bc0728a1d137e07541a581cb075e27ca0eac1af29f603960d78a1d043e038c1158a1501ca288458d87b313e60bd497640e5943a03944df81cb03aa27ca072ca1d0b4a039450d822b142a288c0d7816f141e087c07188f51622012c4f99265142d039610f822b142a158c0d78a1d02de283c51186f901c616842a481d513e6072c4df808b1fa2065c2a0815705ea1ecc5108fb901ca232425790d685eb087c071808b21c25472115c1af143a05bc5078a230df2087c2a884cb03aa03944f98a21039626fc5808a1b0b424dac508421f943a287c11589f3043e288c0d7816f141e05cc8b58a10843f087c4df81af02de283c0718a1121e60bd48dc8a2085eb28440d7816f141e1ebc7bc93d68457287c10f89bf035e05bc07188db03aa0e04a65421f835e05bc50786f70636072c4f9820503aa4bcc5608a20835f06bc50e420581c612f426384cb1432285c7d18a14835f284c0eb8a13035e288c4df80e303a227ccad695c4835f06bc50941d59636038a0d7c78501c6074458d89f281cb16949bd40e381c6039450640e3943a25e491680e3021a28744bc821f1426466410240e5852a25e2071c979143a48b450e821f142605bc4bc80e3141a23d40d78a2326da28840ea89bf2a1203920d7c97901c6286450e821f142628340b78a0f11ea53c45088683097e1cfc1b3891b266a285c43c81d50af626fc5f78a1a81c728644bc82531e6626fc50e81cf13e6038c50f9141035d038e4bc80e3043e284ca7191911422288c507873f0d121be43c395ab1429087e8a08a1c835f25e450c8a0d1426284450e816f141e1bdc1b181af14464bcc8748a20835f12fc39f954f213104f637b8fa6821f0bd418140b5866e16bc274856112aa1c240bd810f2712087c1c3822b016a245c1be850e816b087c1c38fad19e613a42b08955021e16bc2758337035e08ac058821f0f3602ac9ac80b52ae6102c384817b27124cc409e422b835e087c3cd83850e1205ec08793890ac213ac19b8741053e16bc27489550b7e5384059822b1dd24d6405780b52ae64cc48884347868e2a0c25a8a8c868f12f42638a7e84570cdc2d7817b0ac2057428793310339087e3a094c10e1216fc08793c702f64e24286856109d60cdc7d6829f0b5e13a44aa821f1f6e418c7bb95cd2ae63dfca16933108164d64115908b06f508ae14f87090b7e043c9e3874109d60cdc0bd9389043e) (ReplayFast.packedGroup 6 0x56fc80d8a72957b03a41b6834905be03a41b68a6d260e01b2557c36d14da0a4c51b47d98d3e30e478c943906070fb445a40e985be2af44da80cf0cea0c0c2d8874d088a07a407487d9022e0a4c5608c790006025c3e8880904422de43208e810d322abc34f4ac1822e1a9c32286af158231ec001809721492b0608b869f01f62b0463b8ca500063bc46474ac18d3e083c59647d99b2a1ac435786a71b22364c6cb84d929160a0cade8ed081d3033c2e08445090216442cc87d901d2365435786a71b263fbc6cb40e9822e000c3e88809012e03a45bd8e668fb316642c88c790d5e1a9c63b8fef18f503a62cc8591022e1704001802f0fa21f643e287b501d23a0434f8eb7155f188407d8d750b86329a3dac5eb1df50c0e1b68a6906da29bc56082df06da2af456289ef136a033c33a85b103d21ed453586e106062abc7758f7c958b26d406786750e861d1433c86070f6a093453587630eb219f4444872c95831cfc52747b58aa629bca408a65212a12f446688cf10b622042bd85b52bb215bc3da933314c12af655e80fb0b620db416f8675019e08cc112877b13d22bb430285970cf22394984958100920cc4775882b06023e5427f801104f6278c9d14abd8b620b7c33a80cf136a08cc3bd869f13d202cc3a186790e8a5604198823100320abcafe8e411ba60af468342df86da0b7a555ca7d0d0629ca16fc1e905bd27664d98a8d097229da4d9c4cb097a29ca450c4bd15150dce550868315190b7e3dc82df0f760c0e26c85b10b8219d44d989b511420dcc3038591087220ac44490351d7a1a6408742df85be16c41818675019e26d4240847d0b22166421d882b0f761704555872b0e46185c2a289d907e52abeaec8a4f14d229bc53285a126512aae41595bd02ca06f407a80fb026e007c3a8905f071a0bec10b4aa9905606f2540c52909da24ca181d2690f750b7e77587b90f761b8433e94a1060600640d682df0afd0c0e77587bb0f720c0c370867d0b5a0054ade91f086073bac3dc87bb0dc2528433e84e90c0e170400f81ab029a3e745268932821f043c3578302949b175421c878c944728f453789c72b76293a063c0c7035a5262510c6270b8d287e8c68aa0943b270450dc1d714650b8eaec8a6914c228a453282e314dd22a62e095a3003e22a4024847a943327fc54181d114c5285e37d86ff0d12174c3c04a158ace126445d90d886f33de476f8f9a813b0de404e48a191420272509d1670139245648a809c94232c5c04e424384860272507d19d0139243e487809c941b478c04e49f3aa420272482c9050139240e481809c8d8f1b1c04e47db8fb602724f8d5cf0139237646e809c916b22d404e48b3916602724f7cfe7013927a68da809c93cb54a404e49ddaa7602724dfd4ab013926d69e2809c93674a9c04e49b1a45602724d6cf1f0139269e951809c934b43d404e4181830202724cbd09d01391ec63d8809c8f5f1ebc04e45d38ba60272336c66d013919ae335809c8483090404e41e983d2027211fc23f013908d611a809c847308e404e40d181a2027211dc23b013908de11b809c846708cc04e4227844e0272112c225013908a6114809c8193032404e424b84960272339c673013919c6338809c83d707ac04e4247848e0272062c0c50139032e065809c92f334e404e46758cea02724b5c183281d15ae2b5809c819f033c04e4841806e00fc4208c2892c30e1482b495586b646fa4a6c59d1e16110a49fd0b7070e05dcaae91c1038603f493a82af1e7924f69b3801e92671d64495c8890e6524a654b862f14e9249e52c829d148d24964be829d12fd0eee1dd8d0d1a220ae4687491f814a41ea071c1a501c5246e32b85c6802300444f8491580222a022b5c0110ad504160088104922700447874911802227ba16fc01105bd243e00894ee920f004490740cd80220332482c0112341240e0088bae920300445d946c780221b1a06cc01101b123ee008899691f3004490c40c38022030a1d6c01107590c06008830091ef004496b48f58022418a479c0112499238600895d291bf004478a48dd802251b246dc01129f1236600895ca91ab0044ab648d18022573227cc01109f1231e008910e82130044084410180220402272c01109c922f60089472916b004494948b38022231a454c0111ff52266008951e911300447c74887802243da3a3c0110e8d220e0088cca90ef004477c487580222532439c0112219212e00891d69077004487c46e380221b8a418c011219120ae00890708fdf0044a9547ed80223e820c0c01103011fa600890828f6b004442547b380224fb23d8c01127951ebe0089038830b00440c246538022194a3acc0110eb11e56008932e8f1b00448564787802249823a9c01123d51d460089012885f00442174717802244fa346c0110d191b9e008912e8d130044805466980223f32331c0111e81184e00888868bc300447d845df80223e222eec01110e5176600886688ba7004474945c78022178200fc011003d16de0c88ddc8b5705d47604585802227922bfc16102ca011c572457daa3225ba128c2510139153e2a785c71a75153e16382cb1a99149e64e8aeb1599075666f81d505960b1c6a241e793b6079a043c087069112d625a8ba28a3b26949dc89a68a3314345b48b9d05862e02286c50d16ca2dc2286c2b5059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc7b881931d352a4e54986a70d5e33ec6e282b71c052a4e9d48a93056e33e43548d009527370c3548dca952308ec5df8bc1044e02242b38a9b1d5e05d45498a9104952a6e5e08eaf1caa3fd414487212ac52a4e72a820b05112a4611f913d0f5d2a2e1b6895b20d633ca539c5612ae63d0c7c04a3983062662517c2fb28a526ae62882b918a9268e69182b91aad26862ef87aa92d717044b5494d856a0b3c6e347658ace059a382c01300ca0eb2293c9a313422c144d544b586da33ca17ac2f50a4e32741a8822d1569128e8c58e88847708ec04343c9898a2c72120d3030a3108ee11d824106da1dcc3b286750ede19ac9b1896f096a4c0c9e68f790bae1c141e48a2f02f628e42a2894d15ca3fa4811840b068e128a4a6c7730ede4d8c4b793cd0bae3de438283c9147205ec981814d096a48940b48039129a408c2219081122e297e3ca960694734d8c2b28195129928be3b7877312de4d8c0a6857f02ca05842ae8039129b4fd410c49118b7a507a11dc91104751176236845c9167054c15442d985b232c46a682d11a5d0b6616c8cf5059e335216cc2cd05b237f2251c4a31bfd08ee11d80868eef0db44ad423b847609043b9876f12dd08ee11d824106da4c0c4a682a9055600640a9939d0d8a1ddc3b788b3071e28ba4a6c23b04820db41a487730eca1dbc4a6936302ae33cc4ad880702f63f444ff8a0513fa3fa483a8a02929b3e6c4ad48b38b7e22cc34b894c945f3de439b91f51572397c6a382d919dd284e6cf8d2f13cf0b0c6fe423b810e1dbc33587770eca1dcc120823b12de1ec62e09303055200640d591951db508ee338876f11c219ac3b9823b0706060c99687b12382043415785d70d3207dc14447b18f6219c47ab86c6936729941168a00932f25dc116898092b308b453449118cea021a484cacb097a2b22403c22d2c051f66188831f157d08b60e887d9045a291c0e489d10ace4d0c95947d98fb22a72116c1d1100e0c4419d8aa1045a2962481c15d003d201e0d8839703a250a43ec8a9d100e0d22450c56701123a6c3f28a1302ea20ec46e48078ace0b841cb8fe50f420e2a3ecd12325651e863468ff68daf0224115455996623d2a06dc82b1212007a063c0ef018d02ee3ec80e90ab21e843cd8387069202ec2429275055601b41a493072b8229b44038a4e8177156407487a106920e1c3cd87d9017603f493a8a9114aa290c15588068177033caab86d701d21e841c3879b030e07a4067883101b6135478c8ea1122204fc775820f1bea381c6358c99017637fa3d0c1e90ea11d5e5328293145d15660f487510fb2156493a80e9030e07ac0f487a10f360e1c4f782ab0eae03d4077801f132e13bc82f8f13075a140c0b295bd0dd91d5e074879b0fb608cc067875690633b344e38313862628f23ecc0e9275e00ec48146d7959a1f6436b80e9071203ec74b948703d207ac47087bd2b4a0aa4ac1872510623afc112884b042d1b5e074838901f616c4067867503d2093411286d7060120c606391dd003d1b5e2cc80e9071203ec36b47d9959a03a41c480fb0466090406387d90b0e166405f882b23ba17723ecc0fb03d20c023abc0c71db6212c09d46d7817e10ba341ca9f288a29a22acc43709aa471c07485b10e8252d40d688a885bf3b6c33440e9957a0db4074868123f657f4a4083730b4a0b7c25784d915563e9443c8f5d0ab21a0c1f08a5f0e7a1b5a2acc0fb15263d6c9968a4285bf03a434091fb2bfa033c4ac40e986da1f640748a6905be132c25e8a611f26299216fcabd06da03a453485a514de0b7c51e86f9214e233c4408fa5045e15ec53089c70096576216fc36d0fb203a45348a6f157a425cad28a6a81d31f6407d8253157a06c4074873b019e0b7c3ab88a10282135426c8a8d14ee20c44e88559277a48ea418c8311659228607d80cf27a51d5e1aa8a5885bf1f6406780fb27a60db455e87d901d20b7c2d2873b01f6033c0a08b2d106206ecaae85b526764bba16fc0fb05bd03a63ec80fb01d229f416fc4d9019e023409f40e985be2a841b680e9157a228454984bd0b4a0f847d2887910aa12242bb86d7954216947d2887d109a21ec430855106864da43aa8757154a1b2436b86af1536100c1de8f7a92b303ec0a048a19542135421b8f8514fa0d2452f84cb067e38c23ecc36d0fb228e41498a6e8fb32af416f836d1516228453487d90d3e299425e89591ce6154426c8a608fb3135407e9463019e1f624acc5a50e7612f456285b491432af439d82df06da03a44ac88a10a8205dc0c18f1928de169414989c1145e28942aa84bd22e12566545834912b2296419f80cf0fb239024acc73b2bf61e2c4678881069216642d28fa503ae2564563953f13912566036833f20362942450cacd0b4a256443c8fa51582279c0de8f6501be03f434f8a73114226cc53a8e73026e23ca450c4d9009622847394ac192b221e40eb85a51f4a272426c92ff0d3e2b044e649598e763d743c58959069a071406f80fd213628ba545ca8b159b51bc5344a8b8b5a167c2c1873b15162b1c4e38ac50b3e160c7d2822f14c212f47c28a64958f4e4456381d71f4a49744e484bd1f0a2732563c73b158b21e47ae95fb0f152a2e2d6859f0b0e1cec0bb903d037a0d3406f80fd0f161a7c46788811f4a29cc53a8a8b09b22b0625e8e7294e7) (ReplayFast.packedGroup 6 0x58c0b38989131a262c2a4898102df4d14102416782c6059c0f3898b0b8213a40b1856113020d244c683550b5e0a7c19b8553063e423c46588cf10da22048a18f4522c61b240ae89830fca55cc9ad801f130a06b421d83d10f19059e4cb816382de262a076c84309d203b44348163047e08ec4548b97042d058e0b3836d10860e843a680ed009213a4434860709da13bc29a86ef1e2222a410b84172596058c1648ad7179e1ac45e448a98b2213bc2c0841900f6243c23f416786da210c1d0874d01da012427488690c0e13b4277852908d219b445a86ef0e2e26dc10b808f02ce0b2456b8bcd0d662f22421c36d01da0824024884329ba4d521d0c4ef09d20e84076804902d221a411f85910b0208ec454847e9157560c1c48288874313a4076860709da0e8445586ef01da13a443486070b2613b44f487250dd922ae07684e910d216442778529115626a433a8f551172243a4d4c3a101da181ca6148ab874203b42778ec101da22a61b684e910d2106429b8ead11510e8698183a0908713a407688a910d10e8627480ed10d20e8423488ab10862e6c3598b98908714cc29480ed09d221a41d08469108622ac21685350e660db404789e2915713a4076886909da19b438b484389d203b443483a109da22d429a853703fe0c2a1d0c3a109d203b4434859312f22e445c0884306da03b429a8529172e1ccc3de8ba0874313a407688690b2625e41b685910a6a160429488ab172e560423f873308321ef40368b4716a20e8409289a8915713a407688690b2625e41b6846b046a033c5aa88ab074226a4589832702622e1a455c4e901da21a42358ba90d622e9a421c23516aa0c9c52e474f86da293a2f3c259191e047c02694a9101d13d61b681e681db0db4076808f011a079a164c50d05922e42076cb1109ea0fd4076823316aa1d3c2948533085617ec27684e90c7a1bb2076c5290a6610ac2fd84ed09d216042f38b1126aa0b2407645e7a9861bb439286310ad50b262f38b5f05922e722f3c2cb05ae2d5a076c4e901da179c4e7474f84760db427684ef06920abc3a6874f11562a6c322884295372d245a782c5169522ae5ae8bcf058a2e223a7cbc316b60b145c244f5a4620db48be8041162e164c2c884ed0a6614a458d842b084e17ec38b820b0c7a08d411f865d09ea04d40628a9a89eb482c27484ed0dda164c2c08781163a13d42748bcf16a622ac5a244f589d22f4427a8bb10e9e2a6258ec4ed0f6e3ddcb034b1b8a6614a410784250272023c0f34b1796220db429b85291152023c0cc4b15a2aa29a2454c5950b26164429b858103ce256c26c8f65037a03d44544b11808a537247dc4c709a22612241c8fb0906314a587cd1516ce0782580c14d003d2bb657690d515ff13045464afb89de052c44943b3895e0ecc74f85c482170fbc08584a695db43544c54a9b8a6e14cc2778a9a90a700dc01f819688a312cc22844559ffa214c22a4aeb8f5a1f6a1e2c7ad21e23fdc1e2868b0cc52ba621c85c695c73d9476d884a95a701fc3a84acb95962a72566ca77152a3b0c54f4acb952a3e5454f4a4d8b9e293249fc741127d1f0600c87c095930db4ad3491b863e246a563c63328f51bc625c86f0958b097c7dd4ac186da1c7255fc36d25592af635f85c691b716f446d46c78ce21b1a55ac36d259d23d63a088f489630efc2584aab81a22a2a54dc067003d2a4602a81ec951707a41284919988e24645f6412382462f824dcc943129e0a9c49a49a78cea11f24a6c0a300be007a003c919188e001a48dc311149124666238b2a8ec3185448d44b18962398a2f4c7010931179618f8315862a28f2286c31f063a274a24ad4d912a10b9624a954483c3078469289190d4608ec69085e905ca23ec11c83bb0d621a9c35783b71a46347cabc8d1b0a1a2fcc0148761103220547708809191e31fc09a91af093611142f2476197e61a9c6918d270c8a0e9c0968761053231fc12b8c891a311436abc836d134e108c85884df09c20cd424d8cf31db64872172c919047602dc125891903c208ec69086b10d4e1abc69383b71a46347c32b878318fe14341b6894d04f609dc68c8d0b073a01441728f0903e1253632b878318fe14343df8d19073a28a2286c25304c61efc68c41e192320b3c15a823b1a7e17b40f088fb005a14346bd86b10d4e1abc9408dc11ba225343fd87830fae3b5c648450d923208ec10d824a83c324641b68349059e0ad448c823b1a7e08e41dd89b927aa143435886af1baa37044a6875f0ee255e40548dbf01aa00d40f08117134e04d43fd8c0f19221f3c0c892c09373246411d8d3f04720eec1b682b5059e11141a4874d21a2222c44688090ff2323c0ee8c911b7e43343588dc0935726ac16782b5171926ae5b982b916cd23ee24189aa91432e7c1618b6a8b1302cc12542c1995e0b021bcc37904760db44ad8cf30ace1f94879956701124d0c87e858902ea08fc0f4833102d2007c115814523aa228426d4589aa5a023c0ba8ec126150de61b6858912b61c941bc87291ee23d144dc458986da1ddc2c490f319e516263bb863d06da0cc42c48aab24d20d222c4c77706da0d242c486330e421ca4392863906da1b843ba876311f650fc54d948f071e2ae46798a9115152aae0f4820f02d2052474d4a9b8b7e3abc87745898e420db44ad85890a66)) (q (ReplayFast.packedGroup 6 0x367206dc63d0eb252e47fa84da817b02f4063c36d0f7502f615280870ed602f4107836d000a082c32180870f5a08cc3b58cbb047e18ec04b823b077242ec48d88ab06ae036c06382b71491036e6b48ded15fa09ac7768e0e818f1b4c04387ad2176246c82f876b0ee20adc5228a4728fe48147c081d912fa031c29680da856f2c1414e8eed0d4e3692152c23b010e1dac1dc82331976191411f863b012e02f4107836d054a0adc3d690bb14d628f42f2829d1b4e302c092820b0ff632da15bc36d0f760db4152820f0e46065c51181831ffd0a96107822386da190a05ec23f047608cc107863b077232ec04b864504462034407881110123b843e687d70f8a00ac0c78be919b6008c09282a5017a334c222844b023233520c7c23b077208cc65d823f0c76025c107818f05722f9c0118862831f2bf40118125017a1114225844f16660464678402b846632ec11f863b012e08ec1dc820f1da600ac45482d1056e303c092818f00d6082c0278d62915308fc31d802b04760ee41198cbb012e083c4548afd1be6049405e84450896046459948a98056025c10782c51816218e09280b88ff709548b2463b95362bca161c9ab058500161b68639000913ce6e795010706581a250c9ed07e50b963d68348800b00142e88863045a0b9450384a111521eea250c00509e61eec3de8771094113ce43182e5000a08b45038a9d0f761fec3de42e590c608b400285f90bee17d42fd85d10c520c7c31d88d50d462774ab887bb0f7a1fd458e81870ee21b4c2a6942116fa0abc7058df3115e00640a986b10d4e13cc440859d05b2383c2da82e5140a26fc58a49dd800a17dc66d86d30fe9235646a87ba92e350847e784fa91ab001431d88630ba24f3485d870902f608b4184838511430a4c4fa463b800a17443dd87bd0ee22354250c1870bf217dc2fa85fb0ba21a8c4ad8183216e0e1ca17863b06fe52f424d80fd09420b6423c85c490c729ac43189c714d200142fc85f70ba21eec3de88a114c2132c85595d9197a23564ad88a9a17a42ec0a582ae914317442e7871690c700142e885cf0f761ef456f871714d202d4aec85a114d61b4c0c385f70bf617442e68a6120963e944318f3f099621f4531852120c221346ad815700d21a8c10892872c0e1eac4ee89b51d75206654e87fd940e1fee0ec893f13191fe60eb8a948feb1eec3de80b52bb223b4116893f1405178e51e8a6b2c4229821ddc8d519e500161b6863900090b0e4508b82800b17ec2fb85d1162e3a2c2fc85f50bc618a4ab887bb0f7a061c3a687710c76001416181e10bca489a161c2c3267a34ca161c447292208e41dd80d10192111428c86450cce222c44688090ff2323c1618c810fea137c9b0814b120e245a3fac44708f20edc21b8aec85870774161444789c2171450940058ba23a2c2e68117000a206416181dd0ff61f5c99e8447077608e4241844f0005111e99e821b088e092a161cdf305863672223c1dd0fea1ff440487c5191e434422388a9026a279a454cc970586323240cc1170ba23a2c6968d3310320eec12589dd0c8a032c06288a9251e320409a8133076e3c9407f897091532c3c1168927244e22a4520829d14a522a622385a3076e3dcc09a89f71db621d240ccb0f1a6634d408b82390906113c91380030da622a43ea4005822e2b5c4f181e1123606240449573056a08445fc945d1aa63524014820704a60a6440c88150f9a20240358005009a4b1c641827507752cae1c78ab92b212c5e2fb85fb0ba22c5a58eccbd16370db43de49e793ce367a58bc2ab0d452c4e26d897126492a2e0658a8a910f20ac4434ad7859e0ae45874a9b9536317415b8c6895370b441628c5891db2a5447695d894e702b4051824a936f02c476449a984f209f43d449878fde3b6a4b5ca3d14d629a48bc95d891ab201c469ca051406281c8bc89f691533b841e0430f830a0c3a42fc5671239210e3bc896b0d111d2e4f486750cf11d1e70c86af1c2d1b5612380dd04a11b3661986a51861146e392884489231af43a983f1866e1bb21e8c75b0e950e862f087a2872f0fc49a9410983b204221b4c5832b350d9e0b1899086b738cc6008e22869718143a343418696330a183c20f0e690b2632b864b049108164bf833f03bf0db44c041a98682293a0b5c055003d04260e885a50e760e5c46981e712ee4adc0bb810912fa1be41ad8f5b1192232c4668fbd10c220b442d834306223d8ca4b86cd0daa05ac129897f124a3a44a8282ef065e148c0d185790352191496381bd1022037c8f081df092105ae1cb9606821325fc1aa833f02ee1cec183898d0ace3d9c81d870102ae064c01c885f07be14cc02d88d5131225ec0ae8109003e261c0d6954724f606f44c288c901be028c05785ad10c241e42ce9497095e197c33d4167911212620b1c97f0e7e058c4c5833b02ce25dc4be89250df256ec7a5950506ce25b446581a30ae60db441689811d220c44a81851b12f605ac83d810d21a9059e4bf816306760694a82897c82c725fc0b381631302058c0f38163045a25dc2e081830e020d241028989090e0f7c93486e10b5e157c7ca898b11a2546c45d897b228a260c2fc88cb0aa2132c8808a72840b08b44bb818306aa1cfc4c585a103ae25b410295f50f16233c44095a906d108164c581d712da159c1c1801682cf) (q (ReplayFast.packedGroup 6 0x2b7c58490b684530db400082410ebe1dc40c9802b000a08a43dd42d988b2176c15387af049604fc9fe8ab2859f053478093cd06724e1c161c24b0bb64ff411842298e1216fc044817b2096084430d82fb0c7e02f4a058061189a57520dbc14b298a1f944874193810e1d7c000876b0a320b0c3b881930ede092c351802b000a06dc190952d045109c60a5921c845348d431f81950c3608420dbc00506da000401580870ed61dc43af81930ede092c28c82c301524f54351895b105606dc31f861b042242c40998ae2836f021c3af80010ed61464161877103261dbc12580a927aa0db44ad882b00561eec3518efd02ca01845728ebd0f3247020c9c02b06da1eec043876b00020b0c28c86a30ebe1dc4015836d000a064c29785e1044e196c114859d0296245c52f874883273e1c3b082c30a321a8c3d58193192a196c11480610b3a052c48b81b72a5a1d220c9cf8705861a8c2e386190c3609c40c9821084e31a8c4ad833904e10a0e2f087aa839b07343d740618aca15740b2402b8e561c94000836d00560184043818f82a205f44cc817b0afd01861b6834900561c8c395872500020db43b787710ebe1eb40308283029a3de42bf818f122e0294058824a831f0904679808927fa116416787af0b121672030c2410c7a18cc2e0854500c205349e68f790afe56946e7818f156e06f20c7c43d035a0fbca168083033d018612085c10a8a18f43198061220a0674ade83f30106063c0a981ad003d063e2ce957f0926171416c40618b82090431e863303ce01840c7859d016603ec0de418f916630340d695a5046101860f385c10482092c06580a90b8215143a88061037a3b6c571814311661ecc9a5821080c306e403084a080571c8c395872500020db417a83490ede1dc43af87ad06923e743ac851905861514351863d0c660b941be933b06e256441c6822704964f540c7802b0d1e10f63f283f286e30b941618ad703c20ad41b88d5286fb3e743ac82c30a321a8c31e830b299a13cc21e857f029616721b8c2c303c20ad441889272b7a0d9c26886a7076e54d44d142e585864bac1c782e485eb1c9400086a30e560db417a81030ee20d2217ac36d06921c9400086a302921cac1b6876f1f3a15fc3ac817905ea33ca190d3d50fd90bd683587af044e092a172cb2b15722b5c0f082b51a890b3e1c882f516de2e541678bbc85073dc44ad417d86fa1a8a0b1c17728a9040e0be81770e91036eaca8a048003000411f823b0466083c1b681e902c60b9414183210e4a1cac39187b90ee21d7c4249303041e17040c185452076569410791f31dd60dc4a9b80db054e3bd407484db02061eca1b8c14503cd0c861b681630f750c362868a6b0642271a172c63d0f750a0e0b1836d0f760004a5288b302c607a4105823f0466083c1b6872b0e4618cc3dc87710ebe3de415589990552176c00a801905ca0a0c1f983ad0c850a0e2de859d0a8a27b4249828b20d20a0a172c6990b7a45742ce416386da0b940b14283827e001c4cb416382c61e6c3cb81870b7e07a41058001047e08ec107836d0f7a0a0c3b5877101da110c1b8830d1d7a22cc7bc847d22923ab44ad43718a6215044cc818502f6109c8f9837110d1110e00281630c2a00042df836d050603b43cb842106fb266451c849e82c7061c2df800106da001404393030f5a02f4758816305fa10842eb93cd06f90bf617e899886fb0db4000820b041e0aac97d864286d329ac53095d928d2298a0b1c36d0002021c3d68187017a3ac43b8876b041608fc107800502c64bec1b493cd0c850da6000818706da02f4002820f047e082c043876b0ee21eb4758816325f607a415386431af202d40b44163830e4c0c04385bf047622cc7bc82ab13320aa42ce85d70bb6006431f8ebd1d5a32f423e89e312b6110c74f80fd11da30b44b6941b131902f63d594c12b1100061b68001069100ae1b4837d031d00060158045041608ec119820f06da1dac3b8875f00021cac39191030f5a18f43ac8163017a170486e818e86fb3e5c7fa912702d1063ea6e94c506fa05920b1cdb30f8235e205ed1030eb218f411d8233041e0e3c55c8db90d4e1ac405e80db1c9502f611d8045071e2ae44ad8db90d62537411f8655017a3baca1f84811d5e16f426d8bba817b2ae41c7815d033e1f94643853d003e538405588dd02c6149a000c02b041600140ab823f0466083c0f2836d0c52063c6bc8149017a000218ad1c112b5000615281f10002256c4ed81d7165a51ba0f8d1331539063e015820b000a055c11f823b0466083c0f2836d0c5206240c7826b054a0c549138001847609ac18a892703b207c40ec8293000107c66c08c651836359c04b8023009e500a000c26b0f761dac35386b103e200046338eed2b060d5c62f41f184d61eec6c18eed2b060d5c6be40018c8a025c110880d101e200c3eb80b90006000401185a317fe3dcc0f843159b46302c62c8d771abe0a5c011804f00d61914972927c854b09ac19d8a6b14d2293c51e85530dee0a7438d882705b509ae48d831514d5063e0bd80bd95be0c2a015c23f047608cc043874d0ed618ec1dc8cbb012e0a9405e8f9504d60a4c963880d101e20243e687d70056063a135c23f0c7608ec1dc82331976025c32282b704d60ae631e8eea856f00bc2f5844f111d09ae6f98cd3058a) (ReplayFast.packedGroup 6 0x2b941de845108a61a942e58489091a1f741f2809501cd13ae2758ac1141113ae592941513f1127e48d81d9131a25f437b849f09d6260c7d3931f114a15cc2b8883312fe249419e833289d71ef43dd81d912fa26340bb8fc302ae45e44c485af256212869d79606893f0d3c4bf43d38c5e155c462417d82fa231c0be8181176a29aa0c0c7bd0ee21dacab983bd0a22055c3dd80b502be0574000822d0fb2281c4fb8a050dee154c044822b13fa3a648e48181136627fc2d1921110f621443578450845708b498f85a313fe0a4c067822b13e905f63de876b0f7600041e9849f045a281c5028a03063e1b4c2d084a113ee1bdc8b9931f0d6605f44fe44a1a2c657fc702449f94d637ac1e9c7bb02ee0e1c13583d314d257644b585a102ae3f0c2f143d38f760e2424983d3093b0a4c5134493852628d21e9c7bb070e0e241e98459852628921e9c29d069a1eec1c483870842154c1358eed2716000419d810f095e0f4caf08f7322a62292210ca33148e0bc454a43d38c5e0f4c5228a3f12a641821e9c62f07a624a41788a2a87a71eec803815722f200aa081c7bd0ebe1dac3dd9571271613a4000830d138e08b44de89c507a63e0457291f123e60ce408180470296116421089c287a700044e387bb13a20c340ec896d138a08b44de85310aba510c24983d3233e2702249c22d137a0e2484844598b3a1c2485b94d9075a1274a4a444f83ae29621ddc7bd061a0eec1c3955d0e9a13c4000830d03ae2b34519862f07a70d446f342cf810e1dc42748187061a29a416785131f02157453090410396216443e89fb03ce4d6c7d28fbf0ade0f4c06693af14ca40a451442cf810e29a43b8876f0002113c51e82cf039627ea167c30d09e242ec0a68f0123e635e4167850114c218bc6988df118c620f2227c0870ede000418682e1053a3de46d186af1b41112e000830d07763de417f8421853a2c146d18da11dda1a946d243bb89e20bfc1dbc0870e9a0d3c37b81d722ee519c566434b861a0edc39b834b124e36a21dbc23b010e53240b283b714d6271ca0d95d8876f08ec04394c9076e07c41a7829d02ca48848fa83890776273c1f9c2f113810eee0eb941b15290ede0b28a491386506c522434b8e6e0d2c8d3830d19650d2e39b830d196628f217dc6c900020cec31489e3003a079417d8a6b147a271c38c88a710420b7414e8a4e85f7278c39b81f105f6271465989c285f708cc39b86c9076e0eec17d835706964cea1ddca3b1b52361c1968dee876f0d3417d82ff83ae291a17dc1d70e321bdc61d8a588587075c54e406189d2523200ec06100020bec04382c306da3b7c4ad84eb0ec61dd40ab823b19e6007404492cb06420dc41dd91632781018600082fb010e0b0c76f84eb0ec61dd41b683f3007e48c4054882b00c2059418684f10a16140c17f861707ea19ba030c00105f6021c1618edf07e648c427587750ec602a40308371076e01e4108406185f60fcc9188001010e0b0c76f84eb0eea1d8c05485f70dda48742eb86bb02960184108835d032a023cabf912680c30bec161820d084201849e04443a43a052c743957f15dd108610690dc87e70df41f9800105f6021c1618edf09d61d8c3ba823b042200e4a6e8321084210f600f807902c1108601c94dd0ec61dd40a5859d130e02ca1f9c00105f6021c1618edf06da13ac3b187750bee08ec30d820d076e0fcc27884e90dba142c19085c706e2325418683f505fd0fce91286ed238608c435d933f27fa09cc135933b1bdd0ede1b682fb127251740fc88c72c0d0df611d824a85870bec000896f029a021c11d93cd0d8a1de42d7816900723de465f922505850dde6c789fa86e3057c48142ff9a6e44ec6fa42fb80024d8c048c36d06e217dc35f82ab0dda3f544ad823b06e217dc77f87750d7e0aac62785c10dda4c0c15781511faa006424a824b0ec64c64007801505fe143c2ae82fb05ea024217dc6bf055e05441558c4f04220bec0df42ff88c6419c9248ebd05fe08421b8c00111090d7604491ac85fb267c4c041e18b8a078415a83b685b305444cc82fd1d3a53020c9c355266e063e41a832e81c729bc5358a4f01c627ea0c0c8d3140a27dc5038f7f01b627fc2d18f7282fb08b414989f7140e27d47b990ed097a26ca015ca9511d25762002c6d3152900060c980010d7e3bda000c36d0692064c0be8f79031e064c0be88b3294a00ac000836d000a0aa41558999002a175c36187bb2ae2108431f808d1262457c4ad8389030108a607d8eda831f064c0be802b06da00147bc82ab1332175c31f837103cd05f61b680010452064c0be82d9031e54b40f3417d800209041b6822906ee1d7c3b8876f032605f42ed82a706ba0c86054832086bb0fcc1ae837d003d0fce0fe821100f2079a1bec29f03cd0d7617281e710a654f49f3824a85cb05a400f95df03cd05f6000824106da08a43af87710ede064c0158005279a0abc0be81e70a220064007815307b6066c295920119e60b941be835d0b8d0df630a88e70f750d761ae865b01aa092a1b8c19b05b315940f342cf80c21d22114c75f0ede064c015800106da00141208229059e256c0be82e505b10c864db824a85eb170400c8153092a37a412542d98b820db43af87710ede064c0158001000a1eec85b83870c2a511c569863f05b21c5a172c5c10f76)))) (q (q (ReplayFast.packedGroup 6 0x3ef44368fc9152a14440818927148e0ccca8181a31466040483d41038ac208b450288d114660a449a18366800b0db43b787710ed6000412581e5000a040c116815b058629645508a0506aa0b4415285e9153a0c7c84788cb10da3f2454a851102ba48144688a33052205f41b342a594b20cec4938a4706220a947a542d195420db452c822d140a2744add8a4703ce5574a3742c382b6040c002876f04960db416182d10f750bfe0eb89bc85b715542a989d285a30db43b5800103ce07941688d8d0c86287c9c8822d03ae26f44e780e90b423f4c2da88792aba3d748a289c085a33b3432191a706760a740eb82db1162275a161c36d0ede1dac00080c70bd20b7c0ec836705a20b0a16fd33b045a0e3c4fb831113250b460bb80fb1eca0b7c09d42c380021dac2f4836d071a0b0c3a880451e910b0e11688a082fb158444193430dae0e320adc103045a00143b7824b0ed600043d6815b02fa0b0c1b4848d0ff90b0e3b7824b000a040c0ad81d70f5a0b0c32a417d82fa1eb40f8861b22f2075c32a417d8f5a05f40ec82c482fb0db424f817d1c361d42162c7ad06da012c4cb415b8f5a08b40f2836d0676296454e8a05063e056c4938a4705b60d3c37b881f104220a44538f6d1e9e274458a8a9502fa220a0adc7ad153a1dbc3b5800102b60b1427886d302ca4f82162c9d1045a28141c381830f5a2a743b8876b152a481443882d082b71eb454e836d0ede1dac000848d0fe9040e002876f0496040c0f2836d0ed6000419d8a69149e056c537873f058a17a499d8a3d2a0a1be42b98377249605dcad48a60858b0db40f2815b0f750a967f588c882b70db45278a690ee21dac19d87ad14d6154c0ad9573016a09ac51e82a5053a18bc16d8a61104a0f1c440921114c5056e5358a692bb241848bc84cb1855040e002876f04960db43b58001149e271c08187ad14d60b3c0b2802b27c1040e1b687bb06da288c3bb8a690ed600046c695d91176158c33e8a6120ea298c07489b0800b1dbc125836d0ee21dac0ab8005058a040c4118e2728fe1dac1b68a4f14d6271c16781e701d24b7a081c22d02064d7c0ad89bd138a0b0c3d689d70e7e0d540ec896d01d23f4c2bd88791eba1a9c3c542c38ede1dac000850d0772274a081c15706da1dc416189cf1f2a040a161c1570e9a0b0c38781d715950b0e3b5877102ae0b0c116836d0ebe1eec3fc947f05a22a7450381d9070e17144c642d18c860db43dd822d0ed6075c50281d30776262a161c36d0ee21dac16887ad0caa113c1b688310ed60bfc1db82c28cab1eb41b687710206273a168c2d10c87453c52c42d1943e0b4430dd1a7148d0b46add81e712b6273c074947e858b00143b7824b058a0b4216ec36703462b22168c76b02ae0db43b780010f760b4416e822d0c330da440c848d863e0ee636993c886d30db43fa42dd86da1dac2888a6b02f61eec3b78771000200ac0f5940b20963bac53083690c5e12044d89439087233f40be93390dd2171a168c76b02ae14440f2836d06760b4413583b914d6293c0158a3d1e9e0a74453882105b90ee61b687bb045a18642468a59077227e230cc22d06da1eec52389f70773127cad6835707711236116836d0f760d3c1dc804b25690ee60bb836d02ae1eec3b585110ede1dc40008fc31dd60ee4776862b1dea043a1dcd03d11660ee2168c36d0f761dac288875f152e2914aec8a9514ae0d3caa4849f200e56b42468a74858b1dac002800102ae28543578cfd058a0b446d043b982ae1abc675400582ae1dbc3b580010c36001450a83b8800b186c32181770ed6055c288836d000a066c2b283a714d61864aec40058c36190c3b7824b0ed6055c288836d0caa0014015cf2914d5001632a876b02ae14441cf802b0cde0d9c0ec8005153919be1b68b152c0e412c24f402b8ed6055c288876f200e3bac063862b1c8a00aa32ac76f0ed6382a321c76b02ae186c288836d0ede167c679880713f628144fc8a070a920c7c369839f1cb218ac50593bf2285186e1b6895b02ae1dbc125836d0ee21dac30d8643138e208c535947f149e079c16780e88c871dbc125861b06da14346c08c651292025c44887d110122de47768e088c3717040ab836d0ede1d7c3b8876b00021eb47ca8e270c860a5c14983670c36178c074955d2752511c3d8464382ae1dbc3b583b88c570db43d6817c8c3720c4168839d063a39641c189c08c330db43b7876b00021b4c530862f1cf1178e40b8a308b8b02eca6080e88793131c1e4404b845a27dc0258a068b3f280c1168a668b1327f41168a608adb29e4293c71d13f914663548e568a2732e466044f382b61fe2275c1d9149d123637b83111f4e4c7c452859f0ae615c42b785a30b4220cc42a8181144e294c52b902909d2033452a4181867a3d42025c6f70e1e0c442758aad0aa6074402589fd2bfe132c7d3931f114a22b42b6856f0b46168442a884f13fe280c2b0818113ea521c5008ff9222a3eca0c0d029136a2802025c4eb155a07442a986f70e1e061c188808b0aca123450185af0096060406d89ff0b46484491b8f7310f61b24314885115ca1e0481883bd0cbe1144500448d81163f7a229c8f111de1bdc12990ed140212f4229893b1405114e25e85650aa6045c37b804b13fe168c908923708663dcc43c887b0d921b2c315885510a2) (q (ReplayFast.packedGroup 6 0xdb40b6830d05ea08cc0008681076e296454e89d115421cfc2ad934123d90ede3bb836d02da0c341d58a1f0eee0db40b6830d075657ec17a914f0d0208cc10d80010676554c4648fbd065e0a6c44243ab86da05b410d818f14d6293c5148a6f14d2060c2a994850c52411c1c0c23b00020dba17ac087070253140b2836d02da0bd428185af046600747ac41af803a08ec00081ae8703021c0b2836d02da0bd42d784e906721ddc2e0823b000212544f182fb035d0bd604381650b5e13a419c87770b8208cc11d800103c2125417a437984661cdc17a436f95c239f43538e7a86d300bc1e08ee30171040e13181b3073e2ac2016c02d094502c6058810286672fec0928c56860f000495e816c85eb00042be416d810605b4183808682db05b4041816500020da4199833b05be020c4e38a6f2bb257ac5368a6903ce00040b2816d16c2060c7b2823b22623374530819120ea2fc47df884b0b6203a417a905e8667020c0b6816500020ccc18e8cdc866705b4041816500020ccc1b4c83119b90cce16f80830666079a0b6c2df0106208c4ed84f302da0cceaae909082db0b7c0418a1f13b620c44e19091067603ec321829d2a0a3d2c0d188cb037a20b40b68954860f000476841a9835229b217fc5d70ba21a244bc42f9923a198a177ca03152a0744aec42e59c260b5c66e42df8106256a16ecc790d5e31da168c439017d07862c388ea81070004041894101063d241bc408385a2438404382d10df61c04745853b0002217c044808f01060b743978639041e21cc22384e103c10b7629d85350e421b843ba86630ee605a40a58eaf149a138408742d1810e0004a8e85670e620cc442f92690eea198c3b98763244a0b4490e9231007e1fb40a58e9b01120d747ed843909be11e2168c56700021cc43b1877310be198c3ba951d066249a4168808901060c1ca6e816904960db40a5865b070233ca168c0010ace1cc42b390dd06f10b3e2fb8652858b1b7437285c68587195c3df42b78d621abc71442a5a7863d12122ce330d5238e2120c05f279d08b61b885610fc907960f286af0d4e39420f2c5191c9d073611886a1231d05f682d888c82b7256450240e3808a092a05ec53309da2882015c0970c8a0ada002c79728310006043836d005600043d69183000200ac1b6822d140a07644ad815b05890006015836d12b600ac002821b06da1dac000833b017a293c537837701c654142f48a3c817b0db43dd802b06da1dbc3b580010bd20b7a015c00504660db43b7875f0ee21dac000802b017a4cec0e68d43042605f415486af1b71063e99d833b149e28f4537829d031e3d2a0e6c00106da0014119802b017a0e341398212817b00ac2e08005047208cc3b7875f0ee21dac05e83830166073476c82410d46120c190859d025206ac0dc83672bce21d20e6c00504660004109417d8b8213bc0d58e970b3a09d40594103981a08c205ec183037e16640028bc723821704119875f0ee21dac05e823107964ecc35180170afd02f6015836d0ed60004aae817d03cd00ae002875f00561eb41b685c1000a08cc3af876b0002040c05e81bb84ee084a05ec389017a1ea429780168207001411987710ede1d7c3b582410642000411885d529d102f61c491c1017a1ea4351852f0afd00ae0c1802a8097060c85b955d208d00ae1c390b70d6e070a002c36d0096293c081876b00020cec002837713f633cc40387ad0bd229bca828a3c800b0db408180050ed600040dd802b0bd21eec1b68177016a0e1c79b91c110a60b92015c04b06da06ec4c08a6902061dac51e81cd0f5a29ac13586f709a200ac288815f094100ae53495d900564b420e6ca3d149e29a419d8a6f267654147a586f9034615cc2bc88cd207a41ec42d838d01be043453284bf0916145c8e741bb86da012c5278103000a0cec06587510c5629bc0dd8a3d07562b220ddc36d0206001406587510c560792081c04b000a0db40f3895b018a032c0678751138e20ac1a6810314d2293c5118a6f14c6155439f955d0b4628a4a7f8a6525fe4b84122410386da271c3b587ad070e29ac51e86f714d2293c167836f2bb1012e1b6804b03ce001402581cd02060db406280cb019e06144ad8a1f1f7e1d44aae834d28de075c4e289c12be6554caa388cf139a220497f81bb24210736081836d09ea032c4ad83870ea1040e1b681e7045a0db406280cb02061eb417c82ff0c860cec4158751071a03ec0de81a3143e075ca8289c282070db43dd836d12b6032c1b6876f0ed64ebc1ab810314b22a744e8844b0841040e899836d06ae453c0eb89c307e61952025c00506da040c3d6815b039a18ac025829181961d420e6c7ad06da0a5c4c5849f132d056e3d6822d0ede1dac0008618820700141b6876b0002056c0be822d14160734081415b820608b4002815b13f20a440e6c1d906ce2b240d581cc85230db40f2c76b000205f20adc00506da1dac000815b02fb17a43dd415b86aa040c116823f06da00040ad89f706220a747a58cf31196233c067882d11022864177935b03de1624045821482b7040c0ad817d052e56f41b3417d9492154c0b781d9148a231c1b3415b867654140ec82dc820708b41b6876b00020cec52c8aa1140a040c54e85e9148e54140d18ac91629040e5508a590e7e0d541168a0506760c7c84788c91196) (ReplayFast.packedGroup 6 0x38cc3558e3902b60db45d4863d0f761ef477687931c320e7c535871d01b62a2c3a840db9212036c35c957e838f000471586b31c661aac71c8e2302b60db45d48bab1e26276407c80fd0eee071c39587230a8a0dd40ba83c90b0a2c6458f41c78ada00041fd83f9185238cc099820f04a106de07a80ef105623cc7e941af80020fd41ff83d91c4506a60008374831f3b6c3bb416d80de1f2c3e9800282b7000471e40bd8a6a02f2071d3070351021e000934e8107000441f4037800224d2019c047291500c600082508057000412640258ac2477c3f6401d912651da000c031003a055c0cb8033047e00740ad823b06da00dc08b8031031e00040158307010653f44f18e0d1842361c6358def0c8a009404b82572c320882041c36d00560c1c0ad81b1047600dc018818f00020c347068c211b0e37bc0f08c9901f657ea015c033047e056c11d836d006e00c4000808329fa0e0c0b680e9010e0c343a68c6b00563bbc07184170289020e019823f003a055c0ad81b104760db401b81170062063c000808313c638346108d8718d6078464c80fb2732270c11989c1053a09546b54083806608fc00e815b06da00dc000816d0dfa061c3d180bb010e1d347688e2710d23b340158c6a806700cc00e815b06da020c183816d0712021ca898e270526178a00ec15b06da000400e808302da53f40438831036d038e1b7869f01fa527a00ec15b0002071ca7e823b06da00dc08b818f003a0c347068d87174233740b284f1035e08fc0748c6b012e0da46fa80870c0e141c74a850110863bba00ec15b0002071ca7e823b06da00dc018955d2036231c0cb80e31db6037c07e82e3045608e400e8135074e491a115c03702b6406c0e388c7047600c40cb80e31db60004a7e80fd047e03a426d8144838f071c1b6826b045508ce04b80232c3236da115c15b036208ec1b680370062063c000933b1c1a30846c38def071a03ec64c81e18136179a071c18f243a038c0b441c7810e0db4135815b047600dc0008cdd1ef236a49138927038e532446382fb069648e20e3c00119ba3de46d48927047638349ef90610d5a25c20dbd5132b61056e1b682df06da256c01b81c70ac24d0c01881c71ca615840c780870b5e08ec01b836d204e06dc4f889f913f60c7c0ad800113ee251437b829d069e36f4115838f0716114c4fe41c786da409c0db89fb063e000450186d30eee50ac0db836d204e056c2a98a0313f627e40b78a0b030e1b4c2d0831f006e00c400081c711a627dc0ab86f7069e45cc17884af1e4627d40a187a3050a1e920e3c1b706da409c0ad8553140627ec4fc816f1416061c36985a1063e00044b093fb0d02071c4d981e114323cc44f741e1896624dc8b941c7836e280c1b689fb02b6409c2a989f902de282c000870902f600dc4da89ff06f6131c2b284d71796408a0dbc36d1296409a0cac36d14d505f686f935a81ab058419a8168806f00dc018800106da079c6798367010653f417e8925032e3de46d44037825200dc0188001025a2f7a048c4eb14b100de27a823f010600ce018801d043100c61b6803303ce00cc1b68233006208ec16d8001006e25bc679814d010e05ac0f0907a806f00cc1b68cf3046600dc051891e806f08cc0188195006600dc74381b7046600c40ca801705b6020c00e8033246241ec02a83710dd61d8c221827f042500ce1b6823300620b6c01b80010266033c06288750296053476d896f12b6286436480830116055440389fd0b3e123c502403185b608cc01b836d00024d8c4428c4f006204cc06280331552256a019c2db000208cc018813919ee033c0999363110a313c1b6808320f6201c06d403180620db40e3403180020b6c9b1823b031e00cc6c38ba11a6e00c4706403384760b6c00080331aaa0b34682403386da05f41a482db000232d41198b75031e344c9b18885189e08ec01b874d0eea1d8c98c832101aa11149b0846319ee352c01985eb0f6a222c44688091dc2323c1da8c8507ea0fe48598d51010602420bec00105b64d8c0c782cd19822d84018c645010e1d8c2f6800105b622149b1823b046600dc3a6877526320c8406a844508c6199c018817c838f4b540e342db847e08ce11980010472083c11d82dc82d700dc051816a82234704088402b8476063c0008e0d1b0e00ac6fa4233846602dc11cc18f06f908ce11d820f031e00041198d930d5e3652119c0b70466083c000836d047608e412a83a705b61abc3598e7102520a6440a85c3194e04dc4c042db84aa08ec04b80011cf619145bf42398476082410780011ae61abc6ba4233831e000411d824b1c1a083c072418f831e020c119801d031e08e40bb8193070108e60c78083046608e41b68cf3011204ec35b801d0701064e35b81c304f6411a0c7c087046608ec000818f0e82064c877801d06dd064e0c987770002063ca7e837904661a8419c88848327021c3bb8001031e53f41bc823309f20594442418f85b60db40b6877704360cec0c78a59153a2a84534819303ce5574493418f8eee0b6c17a836d010e08cc11d821b00020eac0c794d903c2313c44243ab83ae0b6c1b6816d0eee086c19d89d3138a271c4eb8193053a079caae89c285b70db40b68777061a0eac1db83810c520ee416d81d713a627144e0948513ad0ee65198a59153a2744afc8aa0876f))) (q (ReplayFast.packedGroup 6 0x1086000894287f3000448a43f3800215aa1f8c00114210f56000894e879700043c843c18002283a1ddc00114190ee600089f2876f00047c843b580021c421d5c001120901b6000806c81af000406b42e980020ba21c0c0010fb50df6000900886f7000455a4379800227921bac00111310da60008ccc86cf000466f43638002464a1adc00113590d2e00091d0869300045f542ed80020bb21a0c00120310cee0008340866b00041ea433180024d32190c00117250c5e0009156860f00045a642fd800238ba17dc0010ef90bd60008e1685e3000461142e38002387a16fc00117490b76000878085b700043bd42cd80021dfa161c0011c490a660008e2c84f7000471f426f800238d2136c0011c8109a60008dde84cb0004672426180022db212fc0011b5909760008ba684a3000470a424f800233a2126c0011b3109260008ce0848f00045d84245800238a2120c0011bb508fe0008de0847b0004636423b800234ea11cc001184908ce0008dd8845700046c441f5800230420f9c0011bad07860008c7083bb000471841db800238da0e3c0011bc506de0008e42835f00046da4191800238720b5c0010d1217647f0415b886e528a08ec001048e11c412441118002091a081c3ed1add03ae8e0894d085d039e06784f4814317342eb83f0813f02444bf406fa9e65762035c0cf0969017e33a804c804f0db43db402386da00041ba802700462602028c09500a2097cabd92c2804f00040358001004e38e40378023093646bc26f844507ea027c69e825108d6017a04fc00100de009c71c809f212630a411a811c813f00040378023004e38e471e91af049a11ac28a8d6d0146322470c8d8b04ae126c222809f06b630a4088816a813f0004107812d185101be00080a080d7048464d405f9956388a019c3f509bd009e013836d000230a4096802306ea2602013c001004e1a041078244804f000412882490066009c0118ba9175601bc0358d6d00be090404f816b121e25346148043007e21040968e2312da05dc0cc898512d21584b0d409f8482470476c803920be11bcac7406b800201bc1288027013e30a403590ca813f000412880331a7a4954783809e80d70004037802704a201ac70c8a73049200cc0118ba9175600e423791ac80d700041a6839f00d630a40b591c1219501be0008251049200cc0138d3d0d0209d413c8d6d1c3201bc40087f703ba388cabc824480df000430781f31bb901ae0969300807302b40dc8950806700040138033185200e46ee404d8002092201cc00100aa34f46d782cd19c600e40a681ed02d6093a019c00106da38ac097802303522602013c00100de000464d80331852047c69e8027009a00c4073818900d61f2c3fb809e81cf000464d80331852047c01185b712d9027e000902d03ba38ccabc8e22806700040378001006209240538c9b1a7a008c0198d6d00a2027c40087f703ba24bc711403380021a04075402987ea0cc2011c0330046084400080e7005238e409c806f8d5638aa011c0010046326c0148e39006635b413788011de601bc1368d8a81cf000401980e71ad900ce00080231936040c6148033005238e41328245041609241288ddd014e0db41ba819113be43cc1168cbf1b5d040e000802901d7083412240e784a201bc1264033800200cc01482511c721aac71581390422000469e81f71bba38ec6d782cd2b3a338a019c001004600a40198d6d051601be0008023193600a471c826504de207440a823518de0dd461b4033800200a41058244805300040198d6d00de082c0008e33000201bc0198d6d035e09340ad800100de00cc6b681af0046326c6c5809b04b2045c614804d00520a0470c839f0366039c3f087f31bba06440ed4029800201bc0198d6d035e362c6148023028600a4126804119361a7c71e836d0f3638642178102805300040118c9b009a026c12c8117090a135c26a80eb1dde1f7c71187cd005208f20d7c2771d7e0c5c10493e880df00040198d6d0492094405382c904ee08c2019c0010046326c019806f1a7a092412880cf035e259c01380351852492471141af80020e7c71e8e1901b709ec161406f8002008c64d825f022e01bc09d82351b16170c40a8375053101be1078032809f17dc55e40338002008c64d825f00a238cc96188050fc6045c0198d8b013603ac242860d04d209341248041103a20543e788011de60d8c70c804f027230a471e879b019e0a6411081c90c8201bc34c85cd035d013e00080da8067000471980331852013c0adc13901b71acc715404f8002008c64d92c3100a1f8c12f8051022e31bc04a8ac501ce12140d98e1904f61a7c3cd8e3c80670004034802319364b0c40087f7027600cc1cf8e1904f60c5c8168d3c806700040118c9b2586207440a825f252d008e0008117006604dc09a8c29049a056c01191071912126c75f860b1c3235b41cf804f04ba07d2011c001006604dc614813518de008c12881171c7209141058d6d0b6e013c13087fe8067000406d8e2b0d6638cc0db89d901e603e407e877721e60dc401941b78002036c71586b31c66107c0a280cf0002036c715815b06da1acc719841f028a1aac71c863d0f761e4c3de80010d6638cc2fc804324821e0400081331852010c3b48e95274e338c2ae818b036e1ddc012819a81b700040e38e2b0d66) (q (ReplayFast.packedGroup 6 0x1bc442c886d037d093e1b680e914d628f4343886f138e0f84317907b0b0e0edc45288ad10aa226c87f824f0a9d0ede1b680e914d628f437b81be80370db410287ad000a29ac0258a3d01d218bc07e83b709ce006c4e343b786da00144da854f01d222bc440935b14d1006e0bb907b038616643cd801b09590e7e42a884f102506061b68005040a1eb4535804b147a1bdc0748181066b213c45681bf8bca3ea20c0c36d272e0604002898101d20eac1f089d9040a1eb4535812d1ab506061b680e9000a4e5c1d583e113b20e2410287ad14d6012c51e86f70e8256b44e391c1063650040b8886f07a622b42718681077a213caec87ab12be356c2d7852f0a861c1c0fc80690a1e4ed427280450431012e0c1942f06da00143a08589052a26041c3804b0ea2032c0f48110800b0db4074809103020cd454a83b7148e00144e8893f162900161b682050f5a0cd4074809103022a541cf83b7148e239c0c181890ad216fc0e18005037d0ede37b8319076e27440e981711316138c54689b508122a0a1dbc293146656b4245439f866a0e24a374335830202441988387071203a41cf887d10da0cd21cfc4cb0af6574219ac0e90c5e155caf08458849f033c44e4181873e03a404f8091049e0e9419a8181040a1eb43a082f5192a02742f090530c7d06061a68387071211642658319027a3dcc45285730ae220cc0c0433586da2c541498a33071203ec8b088d8849f024431780e8840b1d0404f80e91d660814a8985af076e110c1278091067a076c21f83ca849f0db451e8a6b053a18bc6e4420586da1d341df824f14d6081419a849f0a9d0cd61b6851d01d2111419a84e10882398a1dfc7411d6603a422a862f0e1e0edc074855707020cd473294612bc222bc44083bf150624847d243bf877e4d6c54a44558e1e0edc3a080e90c5e123407483350a9e3994220c3bf2bb10ede3a08317280d08161b687410e9a093c53586fd21de4c3483b86810b12127c22080fd0d161a4433183750d8e08148be823728e222f45178e270a2508161b687410e9a093c53590ef0d02127c220868b0d220dd437e86630d8e0edc9868eb3040a42a400c82a8840b03f4102811101962aa2220c36d075603a419a854f09b6248c2588b22887f0a746b0409f86da027c3a7843f2b5a127221fc6430e9d0eae1b68a6485e30db44e3409186da10fc1c480912b5a0bc48e080fb0882093c3a695a508aa038c95e82a9075602ec27843ab8d260eac39286e30676516c2b543ab8d463e1c77e93870756545222ac389030e548a21fc2f1087e0242220c09105e21bf44ab843fab7a0a4c50e43fd805604441e4c6010ced0e9e1b6874d09961a0a1a4c36d022200ac0f580bb0ced081607e80c5087e3a92048c2f10122433c4ed409186da093c1a48205067e02421a4c3a712fa25fc1b682f1131603a4265834f0692581a1d3c36d03b22c521a4c6fd0712255c26f825085e3093c178836d0e9a556a178c33f14b5093e1788a9d01d21bf454f87ad21e22964127898b03a627442b38177099e0cf40ee82471222137a127ca592b7a544c3d68a9502ca4d7c19e824e85e3075c0ec82f106922754ade898e86930db40eb90772c0e41dcade909085e3274c4c695ad0925095e332802281d303a44c183490afd03a62bf80e914f229dc12b89fd03ae56f44e44257a23215fa074c36d0a4e29dc07483a7139103a6074857f14fa56b41498a2a81d329dc2bf81d705e227244fe857f01d229e43c282570ace373c3ca81ab15910e9e0eb857e85e307442bf40e994ee07644c1836d14ee0744178870f0f0a27f40bb8f650f7629440748a7b067e0a42074c5c10aa61e1499b88cf1102484453885b101d2017c24683950b2623944a8434983b229da178c3fd13910a461b6955a84af07644c140058b2a001211cca9d03ae07444e9901b140d062e1d3823280170db4863800b00da062c11c80fb04ae11c426d8edb272e1ee43dd872b24d24374a2d8349138d095e0c5823901f6050a11cc36d130248bc28e812d0471062e1b685890316081e14a89808317033c1b6800b0b1201b40c58f610a9e0f24115814301fa095c12d825108820a620c5cf61026a035c32587bf0521002e863857f016e197c24184f308e248bc2a784db026a062c9cb85891ec2035c17686910f361d440e1800b0306081a0c5c36d09061ee43dd92692bb211541df82f1031656f44e3458986da28a22c2c36d14d915fe1b68a608afb0db42608a64838f0d0c0e3457986da25922b6c36d01c50b966e482bd19fd0b2e17282cb118515ae10982770221156e92481190289153e1b68a628a77074454e453582f21f0a245c36d0a6a0e245508a6914b20e0c5238f4b119a216c465882d11923ef437c873f069a079c4c581811d22068c2bc8523024204c483d848b2c2114d61b6833114d1146647281a3030114561b6894a8a1b12d4879877689f31a2417d43979e5a0e5c1b842ff82ca0cea0b3c75902cd0a1e0fd82868003000417f44f3800216a2278c001162513ae000867e856f000415b44bf80021b52259c0010e8d128e000874a8593000416444a180022aaa24fc00115d5125600089b8872b00041ca448d800227a2241c0012c1111be0008a1688a700044d2444b800225e2069c00101a5075600081d4888f00042a7409d80020272221c00115a1) (ReplayFast.packedGroup 6 0x16ca1d9c5d50bb6013408883b30ba60e241da85ed0a110ed61c4804d02220ecc0a5864d09de16fc06c85d50bb611942e982c905160ed409c85098a1216ce2f582908a13052474d8776876b052c32684ef0c9e16fc2ce8149059212a41da85bf0dfa16cc2af91d329990ed60a5864d09de193c2df859d287a00140a1820d02ca14242f58b1b0769183606781108767044401f80d90592357414581f90f5d0366026866d01b10ab61c4952281b3013408885db0baa036432682c9055a0d2458d9523071212d2156c04d0016193c16482ad0fe20ecc30542ad822217cc156804d0592173c2f6827f11f2002c25b812d18690ab608891b30be60b242ed828b2b1e0ab4442460b8242328a2f9c04d27fa0b2408885ed03ee0a2a2f6c66d24e117ae2ed85d50ba615b21cdc005018e2b0403689ff140a07c45058a010b46154c1cd86f52001179e0eb83aa831f063c3d745e586fa17665548776832720ac0c945cd8e4a2c6a2dac51500090afe2da802283e737b40f982bf1b3517161a4806c885710ac07445c38eda01b22dbc74105b916d635386af04dd16a641d800a8b3f00c476381108aef548c1a4413b827615da2bfcea304ea15de5ea800a8ae71ac435382988ae305dc2a1456b946627d40e885888ad320ac3bb44f39056150a214c42909e603a22a1cedb127914ee1d584bd030100b62f9802c87cf1b34617425d96aa2ee4192825c87a7159c1e98544879700c49db811080f701ec07441df87ce03a20b7c8f50795002e00581df1322262c4bf835502de26142d1853b12fe077c2b8896d131607444bb856b0a8505be0ef898b02de07444bb416f92fe05bc002857112da15ac2b4457192ea077a2b5c00b03be0cf44c8873f06aa262c0bb95a512fa1be4a8285732b52492c074456983be150e149897a82df002c0ef899112fe1cfc1aa898b0aa605bc99b831f1312232c43691430d923dfc5ec80e88a77001447d821e801712d429d93e5001514ee4ed81de86db09f4088435786da0d5a293c36d25350c561b6831486ef0db41bb416386da058a186c36d061909ae1b6826a8a3b0db450c451386da26a2278c36d1445139e1b6875689cb0db441844e386da3f12270c36d2901137e1b68ab889b70db44f144b786da4cea258c36d2599124e1b695fa89170db43d4445986da239a22ac36d104511061b68eec85d70db4175443f86da3efa204c36d19410d2e1b6834a880f0db456f43fb86da55c21e9c36d2a4d0f2e1b693f2877f0db495c43b786da4aba1c9c36d25c50e461b68eb0871f0db458f438d86da2c821c5c36d14790e0e1b688fe86bf0db447e434986da1ee219ac36d07210cbe1b6838c86370db41c9431386da0e2a127c36d071d08e672383fb1c99081e0ae85ad06e2243c77242058ac63c82076c4e901da3baa0f3d0c124f506fe1b688791eba079c00581be83cf0db443c8f5d03ce06fe0df81c483cf0db44e3831b0dee154c43e886d0e3618a4586887b03ce023410283ab25fe14c4818420586da1d043648ea710a2271c25e82052afa5762102c5af0aba3dfc16e8ae50a9e197ca3e41f186da27ea0e2c36d14dd06fe7a58a4e835f022c0744195a036002a0c8c42901d104262c185970599033633182fa8163023c074400581622a3c0028195146a2a740ec81d103ae263450389d301fa05dc83d92ff14b6161c2ca859b01d2002c0668aa5150a4b849ad40e386da02d419b87bb07f102c60ca853b016102ee25b92768163001405d8a07090a265454e80b10015035e1b6869f2ae902ee50380bb153a02c6058819481772a740028195146a03a400584b70aa22a941af80bb266615dc2b792f08177215442d8879119a498c2b8927a800b0db40ca8a5b017629241a780e3140e0014551833f01ae2a740848aa507121ef40c84109867e541408481a311c902ee0ca8a9d01c602ec50340e38a76065206bc36d03e229aa05dd55d229500161b6800514d62a74058c239229500161b68a6b153a00143dd8aa503a2281c05d85a3150a19d405882da81770db452d80e9099629ac0e88a0706aa1cfc2a89171239e2924379909e800b0db453580051fb902c61b68a5b14d62a946ac835503220e0c39b9227035d027e21b8091a22603a202cc407164a006e1b6861b1479002e1b6801b013e03a400580910e1e1ef402c833f0d0602c4a7e8a4a816318bc265831903b23dcc4c785a103ae2a6446389d480b3006c00580910e1e0a42025cbe515e1002e1b6809f01d2006c2c2800b0b124e5c4ec804b0ada29a437e939707560f8439e85510b4a20e492e854f10f621f4430884d0eaa1b247cc8e6b2bb1012e1b6801b01c60a42005c36d037e012c00d85850016197c332854f052a1a9c4c08291019e56f401889c70176235c189826880170db4103836d04a606fc04f80230096006c2c280b1147a0d5c14e800b0436302419783d510661b246a0400b84a6035c176864b0692188402c800a81630db40c38183070e42ec0e294bd01624e7406785c5022106fe1b6801b01c5012e1b6804b01fa081a0c0c36d14d1012e1b680df0036161407489d907561bc442a887924be29a200dc36d040a1eb40028a6b009628f437b80e9066a0db400281810036081c2c4401b86da00140c08589040a1eb4535804b147a1bdc07485570c5e006c4ec83ab07c2100c1de824f01be))))) (q (q (q (ReplayFast.packedGroup 6 0x2a20fc41f0015107620e800a811b0234005407780ee002a0d7c1af0015033e067800a89ab13540054135826a002a09bc137001504e609c800a80ff01fc00540ff81fe002a07dc0fb001501d603a800a81eb03d400540f781ee002a07cc0f9001503f607e800a81df03bc00540c5818a002a065c0cb001501ce039800a80fb01f400540f381e6002a078c0f100150f4e29383d2807309e401c44d38a724a2a23bc99d0045014608d805088a316c427543d18d7a0f42216c5a308a10d0633a8340859f1af41674427801e261a1fac6751ea90f6e1fa83da87af0fd41eb40e9885a03a2212c42501d1108e21380e88843134c0744417882e03a220cc41901d10f1e1e380e8883f1364074441d89ae03a220dc41b01d1103e20780e8881b1034074440b881603a2046c08d01d1105631a80e8879b0f3407444118c6203a21ffc63701d10fae20880e887d3107c07443e7884603a21ecc41501d10f3e20e80e880ef01dc0744085810a03a21e2c55d01d10e6e1f580e887230fa407442b78ac603a2159c5db11bd0a1e1f694b284cf34bc1598d1c831f0ffc61f417f8a664f8a0a7c69f069209b2092c63d01d10226044800a823f16c433a85b6815f159c1e240a98152047c0928c4481532f6c08d8be280c71a242e982dc80bb0adc0114025804a21a4777855d0092181c92080ed00c6103405786dd0dc218d42e985c70ea60fe41fd805d046a02a42a2814f0b3219743cb80c6829f01247778063015e082c31a88690dba174c30385c70dc21d4c1fc805d046a49040128119081a02a42ae80ed07f615147578ff5029e0a240bf8407055505fe11a830509b60d1c1828d651afe367c1338de4829f21a4777855d081a03b41fd83910a8904be605812f1b3d02a6303875301da0fec05480490ad1017643480af0dc23bbc03186070c6a0fe41fd87530dba171c2e9811900924904076808b0056001c4db822712a205fc02e814f003d05fe43480af0dc23bbc03186070c6a0fe41fd804924821d4c076808b081a00942ae8545018e1c2426d88691dde15742ad839a815f018c024860724823bbc43490b50c6a0fe434482dd0cd60a1c02490b51dde181c434863507f20fec92080250aba03b428c8ebc80c73bbc303886900c60fe402492410aba063c012808b042e07fc31084db2745018e303886900924904777855d031e0094076808b015e1d9c3ad821700c63c0c162817f248e157421685390152575c45c8f5309b607dc0878eaf03560f3c08a91d282ff00ac32b810e80c7022c05782170eb61d9c434860700924904777855d031e0094076840b07b2018c1f384db03fa05fc1fd854482ff14f40c2817f0152058a031c7670c420b141fd86571d5e3b5401580a5029e018c00f43e78ece0eea1ecc7670aba063c06387970e12136c1ddd3a90d4e1abc701439b80160f3c61640af8c0e21a402492411dde15740c7808b015e0e6c16e86890c46085a1cdc66b050f178406340af811601244348eef0c0e490401282870eba15740c783fb015e157478191f30d8d001e003813f827e002a057c8690092181c920947f1dde15740c7840b1daa05241cd805d015e007a1cdd17d011604ea143c55d031e0b743a080c6831f1b842378732804b022c012819682c700ac0f6813a826716fc3838544815f1e1c0578132804b21a4777855d0fca0092099c2fb011f0feca70402590d20dc474a80490c0e4904777855d01163aac29e8025011e04ec0559404811f43847888eab0a7a43748b185970b361d143a087432a5e1c5c0b1847715ba12bc04790310735023e643800a804b21a4777855d0116437475583710092181c920916322fa08d4062920d004a4d64069800b0e8a1d0c344816308ee1c5c143821720ba04b41f3408b8266022c0478eee811704cc01e808b011e419a045c1330116023cab7408b826600f40c7808b0775063e01e83d90ba21082099c4f5007a147c28480c5026614948338077031d149601e85e48a13142427a80308a3f13d4284803d077513d627a956e8a3315d4a3f45099dde13d604684f487ff39b41ff8e6289bf14dc8bd448b8916031a25ac1b10eed06d63f38f5d0f161e2434085250a3e06d45938846832b2a7c26f8a37096a2a1c26385a30b0a076400581d11412075c4ea8a5d06a206540bb8aa706921a14471944f000a373c19744df8b0a076400581d11412075c4ea955d2b5a292c5538a5d096e38847a588c91f7a146225ac58503a228240ec800b03ae27540bb8f65155e03ec76d8669019e2cb206cc22701b111de1a680e11d6a137a0eac2c11d2a0752232c14d08ca1ccc45d950e88cb157c3b243b383620b2608b84b48473159407440eb850203aa114c2391869036608882c901b20ecc114846526ee11dc09c822288ef08a4164846526ee03642ea85db009a044406288b508ee0d743bb447781b2050c232c5d50452044402685ed0bb6174c32682c908ca09fc10844658f4e548c58d422984520ecc2f985db05620cea1dace530eed08a602681110baa176c2e980d90be60b2423284770452093c26f828d026a03fc1da446589de17cc026864d0c9e119412785c12361119602681110baa176c2e980d90be60b24146813501fe03ec26f860d076b0d241a38e4c8767176c02685d50ba60ecc2f585c48767013432682c90bb617542e983b32a46) (ReplayFast.packedGroup 6 0xf46047805f0556181417c848d0b6219d41a58391005611ac21580b102c90be63a287430e820f4417c86ec8557017c33a8001023e112c16d80c70e8a07ac499408f883e017c04782ab0002047c22580c706431d140f582d182ce15e2155c6750556034401542ab8556107c047875b083e12bc2d886750056001414b81812bb2418422a87ed0c790aae20f808f0eb6108402f84af0b6219d424f82ab0cc652e416886810d3e00ac0648297030257640e283ab0af6073ca7a887903e2037c99a834d0a110aae392805f07220aac024803b08550aae392871f0842107c00c849f0cea2a4c01582970d3e18840648ad5018602c4278408f80be19d424682db0e8618140b586ed10be15e200cc5b10cea006406984dd0556023c76e8151091a1d1498185b10886006421086bf0cea0c841df870106ea0fae1c88af4877f12342c683810cea0e542d886ed1e5a17dc75b836e86430064099416f847215e2047c019011e04ce11c8579083d023e155875b003204cc22f816f011e32fc1df832107f504ce09981a18cea00c2099c2ab07d604cc627853c82670fac28682ab0c0a006435f85b10cea116c21c843b0b8e0e4401581330e3e1c940d0842b0412189a099c0c7137604cc901850f030a567229ec50d05561d6c00c84210b6219d4240859d082e10642e086750056085c645813a8a1b16c433a859101da12021f5c2ab0eb6006422f816f011e51c44dd8321077f4c0c9b043218a7a3dc4157c321077d05be06880c90b2a163c0a99273121e101c30d40198556313c00c82ab0b6219d40b785930e8a1d041e880d30e6e3b740a882af08a2033c019938311b6198c0278605000a18bc0ed8cff05a63542157c16f05563b740a887370e8a1d041e880190d7e180c0b580110e162bd430f867506dd05be155816f08b600a415794e10b821432157c2ab0c060f6c02483b8811f1b84047416f85563b7c98182ab0b6219d4abf8033019e120488d843902de00aa0d0c621215206820b7c16f044606ee044877682df1cdca6c823081cf033c018401985561afc25785b10a520abc00c875b01ce1bb42b081bb02a64804abf8431061a001436480c70c5e1c54452885509120fac0b7873689132a342f389cc87d70f842448fc10d0e286c2c441bb9dba0aaa073c2ab00321d6c29585290c0a313c33a936100610066157852b0a521afc2d88675072a110c5268edd0032039c2fb860500be08c40dd836e81cf123433a86ed092213fc07342af8cea1c9c37086df0ace3b7400783db01cf039c22842ab8b6219d4000811f05b60abc1558015001e0fac2f4860900c6031c102856708a6033c08b8ada8bd30adc06343eb80020abc0a8867508961634155930305b6047c32d841f018e101c2a283eb0bd215e232dc5b10cea034c7c08001055e003c00a82ab0c120f6c22980cf0cb640542bc465b9e8a045a304c6090bf61252304c1eb0cea0ee430446579d2a065a2b9c5730045195607d81408a1320ac74b85dd00f61422329c225253d193608686188c87049424c4641819e050231fc1af0c71160e2c1859705b918f6058819c89b71d9c01543d58ac2047c572802507a9113e0bc844e81e3394c26d813b01e2007a31cc41f0b6d18de30f895c899b1334546463588d20262318c1af207518ae026847502210c9e19382e0814f029c94f4623867e0b82252c6e70949186e0c2844e8c3310dc26c460f819e269a306d09f09d6043429f93848be703ec996455d81f615741c4907c8bdb0e442a242e194b20b840ec874e8bd70f1c93444ab83be107425545e587c212e42ab89468bb7032c09d45a989aa16a409f42e185c2289c149874e8b6f033c00542e18b6e27e407d874f265a0b8451d45d582ee15722dbca5903a21d3a2d9c0cf07e915d607e85428ac703bc2a144db81ee04ea227c39b0a8910161ef840503bd0b8652c81d9089e2714170819514b2136c52b85750ac600140e883190dee1b3c4fc916f284605dc0ab83a70939158e22789c514b215a497a42e194b2453c2d984db14ae15d452c81d113f205dc1708a53093a41d416b848e893b08e40d7819885c329640e889f902ee16cc170849d02ee158c1ca8f71018d16ce52c84db14ae1524170815703ae27142d98675019e07444fc85b70d922cdc75388a710f64fdc2bd8005095e127c2f885628b6f19d408f837d0ac516ce52c92f509b6295c529815714b241d42c2c1af0472437226dc57505c229642c285af03ae07441d189c513f215840bb92b10ad200142a986f706f61b249fb88af1102066c0ae8ec109b6294c581939326b612bc52a81af03be108a26dc675019e446c240801f0b3203d483d437b8b5e05dc958856109d21444ab98f7906f61d0408f8f87013a026426d806286f70dec2b145858ada15d69c0864302ee29640ec857500da031c24ec55d093915d6321938114b207642b4c1770acb022474d456382ee40f40de80fb065d15761c480fb0385156e0448196884b077c212430f8e120e14ac281f70d7e0c3a29bc3910849149e2b385258112444217dc7ad0e820bea28fc1df0955146606f813a8a1320ac00f839b25d113d615b81df01d113ae086903689bb0f141e3850e89b70e4409944d983be129a08bc1172ad1135e08b87c88067045c0194145822e1372089c1170225002e0a2800a8283050400541438286)) (q (ReplayFast.packedGroup 6 0x10ec084834b111200642d8867503d2007c0ba808e80c73e542d8867507ea11e4068890f07b605d40588f268003004433a80010896160c3a285b30eb215e450a806480bf16c433a8063019e017c000844b01a61d142bc806582ce07ac01b405f80c60344a6e805f0022127c2d886750dc21d6c393871f0e4a059413884431fb6019423c858b011f1514269810e80cb118c014859d016214e4074406380be004433a8341134e0fd4912816528ba011c2c8858b0872160c2b3801f0cc61c7c01481750bd9017e0088675091a0b6c3a2867b06a61b8436f866301a248740148165040a22240ba83ea8033004424f867500be020c392810f1146084a008c115000a023c0318065003212bc2d88675023e0e54246838105c2164c2c68743110a058c01485570c5e19e406780c901a2254401981050a060042082c0050dda07f42fb833d03b5004608486e507f20a1c34a810506de05240084163823e00640478115110a12343a1859300c619d421083bf078e1b9428183f90cf210541c882ab01a20dbc05881610c3a39820a5ce530fd1047e08a8063011e00642d8867500621284064845f07f61d6c19d94dd0b3a09c411694c4822b045403186df00323e74370808f02d6217c17f411580c61b8404780190b621d6c392833b02ca068406780d104e2537410c8fdb006602c2047c06300ca00642d88675046a181428681e9011e107c26a811f022a1b841ed84812236128c2c584390e4e1c9433182171d7e08043128a930292007a08ac11f011e135420f80630c0a019411a86c9095e19d4002862f02960454246838108a201b424883bd056644244654115895e018c3648065046a023c20f84d5023e052c002862f03d214342d8875b07f6031c4db81150e2a09ac0c2942f016a278208ac065011e0fec11a850d0b62018c3ad89b7018e12bc364841f09aa047c0a586050276058c0f981150072073208ac06300ca08d4302808f083e047c25786c909aa052c06381f30276058c06f88af1102229442a83fb0a1a16c43ad89b703d219d408a8f1d0ac20394240843105de42142bd8a8c83e716c433a8f230bc200a4acf4163844e1784289414b800a18bc2ab85b10cea0c3438a88a5115a2154427848907c2100c1de848108621464842411f811e107c0f480630c0a019411a80190cea083c0448137023e0014186862f07760f147038441062a058208fc0630b6219d437083db0207120488d85990bb1023e03282350b6219d40478481086e040c0198113816215e2081c67500ca08d42d8808f090210e421b858b0946446c28680630c0a15e408182390556198c2e380c70d76113c09d85130225040e0328235011e19d42d88481086e00ca047c1e900ca08d40318605003219d4047811f07b63e5427f81e9046a040c2bc820903d208d4152819b04d605d454881290242310a081c6750205047e1ec8419020715e4885819902ea058a047c45b00ca08d428680630c0a16c428580291d8205941ec840b083205240a5808f10ba3a6c06340e5847215841ed40bf92ba1512047c2f90919018e000801900c600dc08f867505b6031c20f83210895018e33a82db08961d1408f800100c6033c22980c70062128430382051265018e00c803708961d1433a8583023e000403280190b6208d405f81eb08a6018c1ed808f044a039408185110af1040e2498339066e09ac19781f281cb52840b38338811f16c433a81eb00ca0004031844b0e8a16342c9837d12a2023c002846f0eb2040c019408f8cea0b6c08f870f018d019633a805f00ca000408f844b05b61d140f5808f01c907f60c095d9038a16840e790610dea238c8e781f102ae16241a6905f110d023e16880c680cb104c072857905d6017c30280651e5a1bb435d806103fa017c0f485b10d121fb424680e500ca023c00c867507f648fc019830926c10bae0fe805f0c0a019404781e907b6039400c85b10cea3e74175875b0e4a1c7c0198437090215e443387ed121e13bc7ed8309922209c454942eb83d2181433a848d02d6217c22886330dfe03241b789130eed07f607281fd0ace15e20fec05f011e01940fe86051e5a1a24032808f091a14c4297852b0a52006433a802b26c2001413880c70c5e0f141358a930f360c22159c2e1096e0cf484781c483fb18143948f2d247d0196032856107a1019633a806515ca11ac01540658b6213a4047805f0c0a1b7437083d108260324235850f06e201e40bc839700ca11dc91f83fb0c2d01963ad83710cea16c44f886e100be1b74274820103fa07e4162826b0566019429a83ad05d62afc5ca447787a216c420980c908d6143c1b88079042d0ace386879705650e5e0bc8675091a05ac2c680110c4a0e5c1b7861d1e39104e33a802a87a315e407243c599ae368415e824081cb19d4067802a811f017c00c8675083e023c2f583c5078e2b9430286dd07a205ac20a82ab016211dc18680e487a317ac06383fb0af20f141e38ae50eb6017c2d884dd09d219d4058815d05560b1415984390f2e1204227890e85570e4420a842a8267047c06382da811f04cc210805f0b6219d40478045055618141e885bf06c61bb479680610d76110c2a28413033e0592221c14902d10f46047805f08420aac30282f9091a16c433a834b018e0f4433194b909b611ac90e81651622052c05884d30855) (q (ReplayFast.packedGroup 6 0x190a00ec6070092039401280ed008245f404b86eb07b60ae443394b1016203a435e80070a723fc43c3801c812f02e4020846108e619b48be86070092039401280ed0a16018c36d85c70eb2217c1a483b7030e16742b6805f220a4054793800705d2085c56a817702ea02ac2d4929d23f9018e28580b9078e0094002939f223a2c6c422862f05ca01b2020c02500c63cbc375939f0172017c303804901ca442c02080c9029501062f88041012d018e05c80490c0e018c1ed80290b5a1b6c88280db2a82243a031c60700920394058812500c5036e02e8ae908fd03063978bf7069102e63038049013202c407290dd0c0e012407280990162444401281950172001413586d1032e3a5411f8343020902e6058812521c2195c24c40258002009202fc0890592181c02480b101320f6c2d68079041e022407280ed0b8205dc00b8571033606e4080850b02ba08b448781ed120e10ec015805f0b3a19b423481872bfa24ac06b40778caa03ec0628edb028601dc00f409b8026158a04bc155003d018ea1b80e8808300ac0568006807f134457f4035832e15e2010c0630042307401a86a7183500d604b8c17006a026c616812108e200fc020409b97d200d40fa8c2d22fa0b4c5fa4097826200d2031c0350432018c8be8c2c80c7018c60c404197c2028c94f4035806a30140208c1b046e086401a8c050082306c11b8bf503ea308404b82d5183d025e3b385cc80831a9c3578c1d0042306201ac0350042306410c8097043600d401082190056026c60f81f5008202e416b8be8817301140a6947108ca058400285610da2065433a802515c9010602081f48137086c01a8021043207d430282170c42026c015864b157a010204dc0350042086460c8097a2fa018e3578c1a80830c9c6054035808200d460b4041983a191c0fa825b008204d45f083a501364592020c21b17ae044404b8b79101e1f5c05c8003005e111460a81190d52306201ac6ab183900860608115004204845f0849b00c5008601080c12af230540208bf5006a07d4065813517c20e944b38bff01d6162412c8263180a304c06d8c2081d70a040758c13036607c2020c0c1004207d48be8c1b046a30143228041026a2f841d2928e808300840208115253e028c0908be0822b07d4000856c8183008460b86b1183645f45fa80c1088a033c23a84cf19563052060cc170d62306c2fa80c1184100865eb8115183600ac01086b1182d00860fa8615220e2f8461080db18260e64131811b023e008208dc11b088a000c08fc7d7103630da08acbd70c2a192c08a812702562f8424d8783023e1a74602811d08d20a1404b8c15024600bc0f1412b824e045432581f517ae185408d80030fae206c09584d50d3a3fb41298c21186e1e6c1cc8c1282572f5c093811b00061f4440487d5100602540958c050222096411085c90416533c5ff412b8bea49b409581f4824f04542fa865f03ea1a04222926d023e2f84093812ba48a2fd416a8c1f0ece3082093cbd7088a00843e88809012a12bc0fa862916762cfc602811104b2087408c822106520cac60a8649089a211c44a86b4823f04543258bd70c2a126c3c1869d02220a140918063101e1f5c5eb802117c21e0c6028111012e046405c802f182900860848ed7182a008482a41158bea2f5c60b812b184204540018445018349b43b3876d018104565eb8c17025604fc610864b022a047c3e888090782048e60981f5041608dc6028bfd064a087208fc64b022a304c0fa827d180a0c941704115850a1efa060c5f503ea12bc08a8bd7024604fc60f811f24da166c093820b046e00945ff8c05182a095404b84490bde00bc0608b290fa2132c404821d067a0e3a093cb41167a0db425f4115822a305a091c12b17ae045608a917d0245045660f811503e9048e3588c1a823f2cf45a08eaf0c2a305c60f81f50d62306c2fa8f0d0b8e1d0c8458123027e45f408ac2d517e904260178ed6820b14540f840d38d8257ba050c2450d520a62047c5771635018e031814517d9019663e8c41024e39d2031c4c909820ec2030c1eb0061017602e861500c10176000856d00b90186000856d0ae5017e25d84cc809f08e40cf400180320004008c297052a1622000c0010cea04cc0008005002216c433a84a100be0c34135831f209602840bd81f7009e16f421b902f021611e4064890f0c0613bc3c6815301860c1429f9180809f07140008005002216c433a83ab009e10e48e18479078e0ef42f2404f8d32043c2fb8877009e0c2a02fc67509421b2400c8001000a00442d8806106a611e421b84390876018c3148715115e220402f85f7091a18547f682c5157a0c3c3cd82e100ca2c140ec8a4680cb15f4aec857b0301018e33a85b108f210dc364810f0d02018c089819080c718bc38a8297114a22b41cf83aa80c319d400892470cea128431480010c0601841de86c90032001400885b10cea017c1678615091a48fc42283fb08360fa420691c30dda1c5455e86bb114e15147538297025e57642a684fd057a11543f682e880bf37e43588dfa8033004433a80cf00020064018820f01120c349234019802216da000c01100be3e5400086df0032018c2bc808d0c71018e2bc86750c1e12841ed401980be000436f8f950022127c2d8867510ce159c03185910b16165c2cc84370872) (ReplayFast.packedGroup 6 0x15e107800a809b033c024c06508f9011e003824a808712e4265838d05262bda01ccfed086a1c9403a8b012b0500761f780f9094d004e00780a5000e0364009801d05120a3c01c8211007a49241f492671522125402480430c664472021c5c7108a146c1fb40398026010a01bce5d0d56393200ec0390026001c108800f014a001c00e8037011601341e5403789d200f42e0800f014a001c06c862b29da089441580430152185c99885c7075a1aec36180368087001c109401d807a170400780a5000e0364023926707b6202c112810f017a0f3c207807b08e6118433a882b003e06ac00e40398026003c0528039008600f41ed805c8087001c10a804300d64b6a021c00f000e00c404c81108073004c007800700ae00e4315827900d601da01cc00700ae003c0218279013200e40a1404382220a2c02180a3253e03dc3bb8e53003d0266795827900ed015e00780a5007a015c04c805d81621dda02bc00700ba04441128031001e029406c8213007a015c48b80c3049e21dc3e0843c818713a42df81871125015e05485ad007a13a47c080c3049e16fc2f08057003e0cec0a886171579030e33a887701862af4563911c80bb003c052800701b20134315847508c609e408784a900ba02a627f8501010501761e380c908ea00f4274800f0152093c43b80c300ba243c03c82af00ad0176153805d0b8d02a606785bf0bc2015c487811702ea185c05f404d807a003c052809924e20234329828a8027003c052800701a602a413f8273022218ac04c804d011a004c94f404d800e003c06980a9009a09fc007800701a609cc00780070222036c16480c481b718ac96c811081a7010c01e80b9822209d403b40a9809a02e400780a5000e03640fd81f901a6036c0728225015201ac00f814d03a90396023828d076a253206dc00f041a043c23a8f2b24e20a32069c00701b207ec0188111044a02a494883670ada19d40ea40a981062af41604077923204fa031c08d027d013605c800f014a001c06c81fb0b8e02a413981110c5601dc062804d0d7a034a026c27f04e6044402180a50c56026428f804703f6171c27685c1009a018a069c1fb0b8e1b1401b407780860264007929f00ed02a600780071202010c01e811104ea02a409f40b9801e029400380d9069a07dc0fd84b7014f17844d040a58bfe17e408740a1867e095a04bc5890d0e0eaa031c043253e029456c404d8a0a141c0414047809a0f7408840278afe0442007c00f082e10640038218801f001c007802700c60132013c00f000e010c088400f808e001c013800f0142109c0078063000e0ee4018809707ae04e41da40a18462173c1dc8098804f009c01e8043008e001c1dc80310276135c95f80ff1d89009e0238027000e018c00f83b9007200c404c90550272173c2e88603042a08c410182b10d45004e0068013014215e2023c00d008d02862b882c8808f018c0038047018a00c2023c063012d009e0238063004e025e00383b90071009e00380972af2009a04bc04700c60196003803080c717fc31a4059896207c2024c6030002026201cc031009a010c053402782720862012c031009a0afc09c92ba8043028435986ab04dd001e00380250692018a003c021004e012430382050dfa061c2df8065000e1ccc85a82b90b5a52842bc91f123e6033c57d8f8701b5008601280270c0e019401c8063000e1c943bb856d030e16fc0108737296e3b7497d81ff216e14140d5861280430b8485d84e5004208cc120824d08020a7449384f5097a290a013c063000e00943038005004e0c3404b8eff0ada09343bb90bb05c2249c14e80590715025e1868005032a1b442b6823e80cb018c0128b1b01da001c01c80490c0e081403280630e4a1ddc2e0871f0af2085c382809710560eb431285750751025e06280ef0275019600387770092181c1028063000e009407685c10692061c37e8733216a0494233845b26f2012430380991f060f6a01cc063000e0094024860701da083c104806524fe11a4235846708b6106401583db012e139418682050e02363436d87770b82060c02b93ab0072150a04bc7770af204dc1a4842f0f3e0eea032c6070412083c0318025032a001c02480650af2023404c80cf0eee06c404b84e5046631846b28df7068601440c08c9324be03f443c83ab10aa1aa48324097a5f60d22032c00700ca025c04684cb03020c744e84097800e15e2032c0070af2181c1078063004a0124046809907b62c6c1a484cb09723ae410286fd0e662a3423086db06061292031c0250081017e35781da803b15142ce879d01a5001e003801d00be3a6c2d58196800f007405c800708ce11ac234802501da030415c802b294201041a48393030e26dc11640418ada01b200ec007095e02e40128195077a00143688b1b003a06dc1a181810aa6497443d887d1d4e495c27b83c72bb1007601280630dd5001e0128195008200143688007003a2c6c73a86b11d05010600e86070092039402080b1024a190c29f80e8808302e4003801d0c0e012407283db1ed21f941034007803a02e422286070092039401280ed22fa19b4239846100820f6c7b480651112030479c820f07260d240038f1d030e1e1c2ce4065832a001458d86d1036e0e9c73a4041832a06240588041000a2c6c3688065188205b463e40419112)))) (q (q (ReplayFast.packedGroup 6 0x12bc00b8181075e576200bc5c10056055c00c8001032a034406480030af207640bb8567152a3a6c3f280170162007c2a181b909de4d8439c8ce68057000c164801901a20324001882b005615e405880790066150c0868010805700d400140298b7e4caa00cc0190ce6018200cc019004f0044001401980020062012c2c9000500660018027004a04ec01483e7003200aa012c003004a043416440258062009c0078003088a0b24016802b006600941f38cab066500c61bc8003059215e40168389207a0db42cd8282804f000c1648003005a009c08e8039006600c49d787ef006d00e69cb810d006f0d240144031810a15e2016c00303d24ebc1a4856d02520782015c001069100a60948121189100960948c72803300cc9cb82c880070064001400b87560604025925e800715b4012800b0006033c016855d00da00ac3bb8b1b0052009e0138214805b033c012800b00da2c6c015813b01f60db401487768057022403f93af0eed00962b685c48017065400584d5083e0094afe814f09ce00541d285a5038a162405d873b04c6079a012c00b000600ac26a811d0ada0094234847108da16fc7628093005a061c06e402d84c20b7c01683068057000c005841f0056001458d862f0ada076a015c0030062033c0158037027602b4350856d057d00de018800b019e00ac0f481eb0052000c26a8137041200dc2d6856d057e008c93a805f0dde1e6c01c903f0d4100e67738357096500de067800b001e040a018c187005216fc0ca800b095e11a42388601046e00c409d803b041219b401b845d298a06342b682ed146628c42f183ae806f530c54040318c02061c01485bf03d219b4018800b026e000c3978a81042e117489b87770372023a018c00b026e19b42368469030e16fc00184d52986117405594c529a2175c93a80a703724a7410b40298dfa16fc001800b083e022474d84992596159c3f2819702ea00a4022890f02d2007c0c3813b23aa02ac22e40038032000c06783790016135420f8195008218547f68037006204742fa8225086a09dc91f87250422020c03f8038806f00640ca80410d02033c314800b09aa107c25780430056197c35a889f1102497c0c08a8d06860f8401b9072808700640ca8041041e000c067827d0275010600180cf06f2002c00784d5008219e4018802b0bf6010c2f087ab04f2083c09d40438e9a0d242b6804680831d34314800b09aa107c257865f00820d24021804784da021c270404385c21d34ad7833f24be138457340418bea000c0678379001616fc02080430e4a18cc3ac8a81014e177c7c3845d070a22ca021c5f50c6623da020c5f50e9a2c6c0c383a0800718a400584d5083e12bc001865f0cea065400a925f10fe226c35a80970082188c148404180161354001865f0c5212bc20f8675032a017400a925f10fe226c35a95fd09ce1a1c43d88610bea003c31988f70e4a3dec5188e6b05c10056a3781808007002c26a80cf005618440188015001e19e420f8445003201040c681950062083c015861100860d24392872b0006025c1a186a70045000e00182d90ada06743bb8269216e1392001c63b00061f542b68ee104f60b0c5ee8264808743bc03682cb2bfa266c1b48e10808306542fd8040802b002c00780cf0cf2135420f8019032a039c2fd802b0c220054020c005163648fc3688f4719da57f47424015808a2c44005800f09aa107c31980410e4a1cac391839301aa00540a480be806f15bc44b400b806e002c0678047009a01ec024804328c603cc00383f08093002c01b80cf009a0124003806a806f002c0678047009a11f4336805500f600dc34f869b02b603f40708777011208a201bc00b00f60154026805701c200da02ac05500160134031833480d727ac4b9821280c7002c067804d00ae1a7c1ad80fd02b5015e005807b008e013402180fd28c5010eafe80431ce50156067847d00c606540058047009a08dc03d805700e9002e067806b01160504005803d00aa001c2cf408b819e022c02683c10281022e04c80cf00c6002c045879b0ada083c0104099819e090c23e823700d616dc01d805529320c0202ac05501de470400f406b8eee033c035408b819e018c0204075800e028c1a185890302132c6c8818f04aa08246b840638cea0122023c075000e18ac067804d008e19640314047819e012433a86730cda011c04583a1163601d4003808d024a0862045c047013e033c0248675032a0134afe807b029e39cc1a1853a80eb011c04f80cf009219cc3368675009a559403a812516360e84afe80d709ce14ec25e946e80eb02340c84047819e0134023861903be03f43bb8075000e0f02023c0cf009a011c0468191000e4aec315407b80320d2202ec61524a5011e1bf92750c2a1d84929804708f9013603d805d088a033c02683790cea19cc04c802105c2022c0038237085200ec05183490f361a5c34980a505c608ac128823d065a000c12f87d5157a3b847bd82fd17ba02248dd8248814b14ec35982f5073a0902051c1db0d660772045c08b0041026602686750ad9022e1b6814080f7190407f80df00f6001402e804d0cea2c6c0ca94db09c614543bb85a5140202ec31f407b819e195203ac239035e108a035c08900150176067805d00d6022405c821080d719543bb40658b02164423d405d819e) (q (ReplayFast.packedGroup 6 0x410c3cd86290bba01fc10b404f802e21ec43082e121e2011e0ca856d232d00961648025007f15040f887770a2a00fa012c02505c1011600b8045206500ce11c80b1005500960f885b503e2060416481cb05e200cc04481f10302072c17885670016071437e80470f5a43c47f28025128a0c4c16d86930d8d011e00b81810aa2010e0ca80358ada20e2019c01703e206041c5836503960bc42b382c906ee05cc2dd800b038a06bc01583ff006a0eac21987eb0b12010c0ca873d04463a6c01981792bb20dc40af80c501e1010e2b390f10d1a2514ac14035859210740f8818103960bc42b382c9035e0494074400b802e16e43c2800b05c21cfc17881810b46131c01683ab006a077c02181f100b20ddc0e7821f083a06bc002903b0716093c37c8f4b02e62edc464886b0f1d010e00b82e1030200b41d5803503be16f426385a30086002c178878502ee011c1c584b70df2087c8e780050a9257642d786e124d2121c1e6846e808f002c178817705c2060401683ab006a077c11c85bd00865034023858909d6161c2ca859b270615142e984070599011e00b82e1030200b41d5803503be16f426385a3228a238c467800511021c04243857b2bb100d600b82e1030200b41d585a31f4a21e47ae91451e9616241c58047002e0b840c085a31f4a21e47ae8f4b071621f4426887b1d4e154401683ab098e010c00582f10e7e1e142dc84b1034a4dac0da937f0a42003c00292690ace00d4aec4047a10e07c2021c7850692005c0ca8077002e065433282e10302010c1c5856d0ab1010e00b819500160bc41708f671f363b7ca80834d0ada0daa01ac0170b4e2d8c2a54033802e131c2bd934910f500b600b85a308664ca2015c0e9001e10aa012c0170d921b8424795d88017002c0c487768017005c0c084c70aaa485c43c8f5d004e1624012800b1fe60eaa013d14505c1002e843800a802f00b4035805500f200d40bb800d004e03d400b856106e2066a00bc055004e03ec02d80fd00661a1c0268079006a005c06f805f02ee00ac04080470af602ec43e81af10da013c01fc5650009009e02a801700be01e401a81770056010c0ca907b05c2161c2ca85990b360214032887910fa3d744368f4b007e022c2b8807d0196013c09f8005001e159c37e87ad21de00a44888637004d022e039804f000a159cac6404f863204f4027408580aa005c02f8079006a05dc170907b03463b6c0e18043032a0aa419e8569053a5414036837b007e1e6c6d8401780aa01e401a81770056010c0ca85f305c2016c1a88085007e45144678881002e41ec2cc859b00ca027414f80e30a8601cc81d406580560204023857b1f4a12bc0324017801a05dc06f80f501fa00cc00b95bf06e20202042c387066101e60eb802a808701e40c4804280f301e40428034801b00340bb809a810b00b414b874d010a071c1a480550baa0a4c02d4085852e0c44293805e80f31d3458d8087005901de03b8079030101ee70683a3004501e63a68b1b010d01de00282e10cca131c2a9883680eb0e94241406b852e00b2032c4d90099018626584c50055009e030802707fe104427c406180c210aa031c5ff22ea00e40484061a9d60e4436f86d907e5000600092be80bf0004520405b800228b202bc00107f90156000851c809b00041a3404b80020f22024c00106b9011e0008920808b00048074043800210fa020c00126e900fe0008a88807b00049b9403b80024eb201cc00124d900de0008676806b00044e54033800229fa016c0010a9d00ae0008a82804f0c5c36c841107e5009639f82e08017002c1c5401d8b32007200cc1af21b9005e7b3849d211a0012009c551028202dc9ad887d109a21ec428887910aa130c2d18433000e43fc22b80df0d02197c0a1892d021d002e7a582e0800f05f47c64003820a0012000c0250032009c0008013000e0db400b862b00ee089401e81928003009c0158001002e00641a495650712023c349939716361bf403285c1000615e420481770a8a002c4ae810700b601da005c017000615e400580b1032100ae00c803300560b8401a8017001600640518345004e000c2678c752ab20a140164035802e002c00c8033068a009c003847d0ce62384001864d253205bc29b40338016005c1a2802700320db400c8017000600b485140198032009406880031202004200cc0190002005c0018031006600fc00882850c1500ce00c80250192034400b8003086e0044142810b09e500c63cd83488033000c008801700060064a7682c88033002c00b810f00020d141c9866d1e5619cc0018349007e0b84164857902ee0e2420482830bbe0a2412e86248017005c001800b00320604268812d17d9006614b80028017083c001800b099e0062005c00b0002049458d400b80d20b843148003052e00440898001002e000c26781dd032a1cf401295af001618342d29397071612dc57c81c4805b005c56180028057005c003823708f90066000801700320774119823b088e0ad42fb87251dfe097a00cc001002e00ac6ff8d2f05aa0aec6fe80191b3d00ae0008017058e111c6a78267003317dc3928efe802f006400080c9000600ac00b8579163600140ab8195095e1b4411686eb005a0d0c0db402d80de060200bc0030af2005c0158019019208b200bc003059200ac0ab8001032a) (ReplayFast.packedGroup 6 0x5a02fd00d002d017680e801680b7172c00b4057810e000a02ad365000501461988002809f4cdc001404b9d1a005a024d1a9002d011e83a8016808b168c00b40438646000a020c34f000500fe1ac8002807b131c00b403b83a6000a01cc1d7000500de19e8002806b0c7c00140338526000a018c1d1000500a61aa800280470d84001401d80060a5c00e4021802e000c262831f282d007601081430376008400e81408043008407e80ff1142000a00ec0cb018a3b6c00f801d1551008600183b3004603140d88777009200840a1402380060ecc0a0802181fe074400a40118392000a004c003001200443a680210006005c004801100ee062c00b84c50249008601080a300620cc2004c003052e002401a80148013005c00486650022008c3a68029006e194403b80d9006600ec09d80ff0002049201ac0170012004403b82e11072154409240338272083c0884009802e01dc0048033056e1ddc0d79289005500ce00b874d0cca00440118029006e193c01c807700120004017877701821b2433088c1110221949ad85a7152a0224111928906e203cc583402f81f24e32014c0170cca0044011807700121d342fe85f501821dda008c6230005002e14b80028013005c3a68077002200a41a480310012002a014c017000619943a6807b12c600e2008c0030e9a00a4001829700221574a37400b802e000c33281a88013005c3a680770dfa0024020800b0bea030439980830abe0592008c0030e9a0044014c349010d0046001801700221d34170833f01424c9c41c88b7117e075c2a385170aa2215444d80190052436c82189cd0c521074031842480531a042ae8fc101fa12aa008c1d90005002e300803c80131bf47f2803c8007002c0048003002205ec3bb40038016000a008c00b005200442b287768017005c0c080090016071417083872abe060c0e180470d02037c8d5804f075500a600b81810012002c0e28385005207c4170955f03064e5c0e180470d0252741d540298012002c0e28385005206547f285b48053005c03b81b10302002401483ab039e002c0e28009283a165c34b80ff007e12b2014c017090a0b2401280070002037c00940258c621dda004c017004a002c0e285bf0302131c02280290012065403b86fd006600bc2bd822f2bb20bc40bb84868067005c00481950302154401a82e0805f005c0c0887b10fe226c430800b038a01dc37e85a3056e00bc02d8732805f005c00581c50c5210441ff90430bbe1a0415680968013005c0228181098e168c012838b001200bc00285530dee3c6c43e886d0086012c36487131e7e18a4019404b802e00941c58181008a00240178005098e168c78d887d10da002c0e2874105ba16bc0254043802e0e2c0c08025008a00240178005098e168c0df8f1a805f005c263800b038a1bf483b87ad2a263f941b182db0b021b241e9845500dd002600b802907560604012800b038a19c433585e10012001483b90f10f5a025c02e8923056e1cd2004c0170cbe00a41d58433008a060426385a3004a06c41c5800b038a3c6c43c887b10fe20a442a88511136115c004834d0712162404b8b0b20521ad40288629175a00cc1784009802e0e2c0c084c70b463c6c32f8029075610cc43d885108ae10b4017887f113621e442a800b038a19ac33885e10e8201141c1835f0f561a0480e91a912461ad429183e502120254314862d0faa00cc1708ee100120bc41e18159034e0a840a34029802e060426385a3004a002c0e2939700aa015c3408029000a3c6c43f889b0086017c32f89af0022023420e91e7019604fa02fc017071600a400281810aa601dc0ca84c70b463c6c43e886d00be010c02a802506fa070202fc6c9222d010e00b8181098e168c01480051e3621f4436800b038a01dc0ca87410716015c348879b0086012e7a795d8808702741fc40298016071402b86910d16015402280250dfa010c0bb856715ea00a42c084df0f36091c066856c8087005c00581c500ae1a2c3408025272e060426382f10aaa485c43f889b00863f940ca8665208618a4173804b0ada008a02dc6c91fae0b82021c017098e0bc42aa921710fe226c00581c50dfa1a44345868105c21e6c02182b700b6065480b904280b7198c1ba872d0cbe520a021c017098e0bc42aa921710f63a9c00581c50086544caec84551ff9010e021801680af005c02a8025001607149cb80450302131c2d18b07095a05fc05984310b2e16648a3805b0dfa43c41e9819505e21994117887b10a2115c05b805680b7005c0228055095a00942cc8181098e168c1c5800500ee3c6c0ca81bf20f6009202cc0af00090156012800b038a013e9cb804e808b009400581c500aa4e5c022804f802203f2022c0170302168c012805503be3e9443f889b10fa2134436887b1d4e154400581c50b7e0fbc299852d0a824e5c8f483ed098e0e2c0e181bd0a86161c2cd805905e215e4a008005009e125c345879b019a011202cc01703be150495895d9080a3ff4034945e80ab005c170804707be060426383ab00aa10cc82c4047802e060426385a30016071442b885510c221e42bd8f1b2bb20014a89804680ab005c1d583df0a820604263800b038a070c0de83890b0e025c80e892310aa0e6c43c85430af64844aec855525620bc2022c0170d0215042968195008a))) (q (ReplayFast.packedGroup 5 0x1ad41f1805305c22004151805a8033000c0468013001600140218629000e291c0b886f7002e006403488a51052516200cc003000e004c5238017004a2a3400580050dee05c400a808d0c521a0402186c9003220bc17982f7053607bcac181eb04290066000800f0f8e01243bb80df0bb6240200bc04105c1004e0008777000e17cc00a400f895e0074026400d80021dda005c0090f5a015a003c0390007000400380010016000c01289cd13a2005c4de82e101f600b44eb83891d2e003403f89c2801b000400b89bd001617ca001c00113a2005c4de800b00f621e442a8f5d0006275c02589cd01fa00344e082e10052554c7a58681209a270a006c00113a201ec43c800313ae3d7401340038012000c0028001002e26f483b800780662702001c00113a201ec43e886d0aa2005c4de870f0c5e01e44e1800313ae1164340806b006627349cb89c0800700044e8807b10f23d7402782e08003005c170800b0032004c0bb800100062a34003800500be00cc55085d51465000e005800d02ee03f483d8edb03861664004801d001e002c00380890276032c00f83ef005e019c220862100060c5c91f400780161592000c1770016000407e912920f63b6c0e185870b32166c2b2800900f621fc44d887d10da1544030800b000a022431780790276032c00386810882524c32f82cc800f002c01784ad00e214b488840018016000401080df01f6001c2734021801641ec76d8143035a01cc03e801e802700640058a0500420004500800701be004a010c0090032281403d887d003a003c0118a030b5e158493480210009008e02381570016156a00cc00b04720064004800b006e01b401580c7004602d40028035004a013450289f7008a1bdc8b986c907a900ae004800b006e01b401287ad0b0a2814505802d1401009620e801c8047002c0d7806d047200140638023007a011478d887b10fa3a9c4368025140613ec7a78157202a27da012c03d001606bc11c85d502ee06640ab9061006628c2011c00b140a175400a4017801206c400b8033096a00c45198a8d0b6a159c0158a470f422a841b980230016009417080631f5e554a015c5b50ace2a34005803f00a22a8403b86f9035e01941ef81250055014600487ad0d1a0b8417d82db006e170a00bc4b5002e01641298515000a159c00581b10a4a0c6c02840598a2a00140d8856b0012002c07f801d001e49a404485650446481c09d40178012145402c400380ea000a009c013002d001e0038016801300240ca407fabb6000a03dd35b002d01e6af0800280ef493c00b406f926e005a035c923002d01a6a6a800280cb2aec00b4063a1fe) (q (ReplayFast.packedGroup 3 0x1400382e12b76006a002c003007200145504007800600e4170800d006e001cad28014800f0014063806c800b000c01d8001000a001c00a83890eed001600180390012000c02b800b001e122c38187070de6004c0028043148e00542e98171002e07943148055114a20a417b81ef051e004407d8a04801f00cc009800f0016001434080190c5e007c00a86970039007e001862f0d02010c0228f7300d6289434b8a428033000c3408013001e002c0028043004a006400e80451ee62b3c0378a42803b000c0198013001e002c00280432c26242c4868a47151a05c437b801700f22294456882910aa226c17982f700ba) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37043 : (runProg 6 (evenMask 217) (s37043,get4 s37043 0) p37043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h26 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u90 := (R u26 Z1307 26)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s37043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z972 84),(R (R Z5066 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1856,Z6798,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R Z7759 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨Z1192,(R (R Z5166 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1994,(R Z7072 u92 92),Z1994,Z1994⟩,⟨Z2787,(R Z7850 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z340,(R (R Z4152 u14 14) u78 78),Z340,Z340⟩,⟨Z1403,Z5584,Z1403,Z1403⟩,⟨Z2196,Z7287,Z2196,Z2196⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z4758 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z6494 u92 92),Z1608,Z1608⟩,⟨(R u109 Z2314 109),(R Z7593 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨(R Z1065 u22 22),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1880,(R (R Z6847 u64 64) u92 92),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7777,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3833,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1266,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1266,Z1266⟩,⟨Z2038,Z7160,Z2038,Z2038⟩,(R Z2838 u120 120)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4248,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u26 Z1429 26),(R Z5769 u112 112),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2222 43),Z7440,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3080⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4848,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u24 Z1636 24),(R (R Z6566 u64 64) u92 92),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u45 Z2330 45),(R Z7692 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R (R Z5130 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 Z1936 109),(R Z6883 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z7795 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3878,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u26 Z1315 26),Z5256,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u56 Z2059 56),(R Z7226 u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4508,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u26 Z1526 26),(R Z5992 u92 92),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2239 107),(R Z7460 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z774 u80 80),(R (R Z4907 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1754,(R Z6628 u64 64),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7721,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1155 24),(R (R Z5148 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,(R Z6995 u92 92),Z1975,Z1975⟩,⟨(R u56 Z2737 56),Z7818,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z308,Z4056,Z308,Z308⟩,⟨Z1360,Z5529,Z1360,Z1360⟩,⟨(R (R Z2101 u112 112) u120 120),Z7259,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z2984⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4676 u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1582,(R Z6230 u64 64),Z1582,Z1582⟩,⟨(R u107 Z2272 107),Z7519,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3189⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4974 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6738 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7739 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1018 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1863,Z6812,Z1863,Z1863⟩,⟨Z2574,(R Z7763 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z184 84),Z3774,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1196 u88 88),(R (R Z5171 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2017,Z7092,Z2017,Z2017⟩,Z2807⟩,⟨⟨Z344,(R (R Z4168 u14 14) u78 78),Z344,Z344⟩,⟨(R Z1409 u92 92),(R Z5661 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2200,(R Z7292 u64 64),Z2200,Z2200⟩,(R u107 Z3044 107)⟩,⟨⟨Z565,(R (R Z4762 u14 14) u78 78),Z565,Z565⟩,⟨Z1618,Z6518,Z1618,Z1618⟩,⟨(R u109 Z2318 109),Z7599,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R (R Z5105 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1886,Z6852,Z1886,Z1886⟩,⟨Z2628,Z7782,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R Z5211 u22 22) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2046,Z7191,Z2046,Z2046⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4376,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1474,Z5786,Z1474,Z1474⟩,⟨(R u107 Z2226 107),(R Z7444 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3092⟩,⟨⟨(R u45 Z638 45),Z4866,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1655,Z6586,Z1655,Z1655⟩,⟨(R u45 Z2335 45),(R (R Z7696 u64 64) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R Z5135 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,(R Z6900 u64 64),Z1956,Z1956⟩,⟨(R u49 Z2700 49),Z7803,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z283,Z3882,Z283,Z283⟩,⟨(R u26 Z1319 26),Z5270,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u56 Z2065 56),Z7244,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4592,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z6034,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2243 43),Z7472,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z783 16),(R (R Z4912 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1769,Z6666,Z1769,Z1769⟩,⟨(R u49 Z2495 49),(R Z7726 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1160,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1160,Z1160⟩,⟨Z1981,(R Z6999 u92 92),Z1981,Z1981⟩,⟨Z2768,Z7833,Z2768,Z2768⟩⟩,⟨⟨Z322,(R Z4104 u112 112),Z322,Z322⟩,⟨Z1369,(R Z5541 u93 93),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7264 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2994 u90 90)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4724,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1586,(R Z6310 u92 92),Z1586,Z1586⟩,⟨(R Z2294 u112 112),(R Z7529 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3196⟩,⟨⟨(R u84 Z921 84),Z5018,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1818 107),(R Z6754 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z7744 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1869,(R Z6839 u92 92),Z1869,Z1869⟩,⟨(R u49 Z2590 49),(R (R Z7767 u64 64) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z189,Z3817,Z189,Z189⟩,⟨(R u24 Z1209 24),(R (R Z5176 u14 14) u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2022,Z7126,Z2022,Z2022⟩,Z2830⟩,⟨⟨Z348,(R (R Z4180 u14 14) u78 78),Z348,Z348⟩,⟨(R u26 Z1414 26),(R Z5700 u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2204,Z7421,Z2204,Z2204⟩,Z3067⟩,⟨⟨(R u16 Z582 16),(R (R Z4767 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1622 u93 93),(R Z6534 u92 92),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 Z2322 109),(R Z7622 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R Z5109 u14 14) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1890,Z6859,Z1890,Z1890⟩,⟨Z2662,(R Z7786 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5225,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2050,Z7196,Z2050,Z2050⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4400,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1488,(R Z5797 u112 112),Z1488,Z1488⟩,⟨(R u107 Z2230 107),(R Z7448 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3101 u92 92)⟩,⟨⟨Z724,Z4876,Z724,Z724⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z6598 u64 64),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u109 Z2363 109),Z7702,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5139 u14 14) u78 78) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1964,Z6935,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z7809,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨(R u26 Z1323 26),(R Z5305 u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u56 Z2069 56),(R Z7249 u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u26 Z2959 26)⟩,⟨⟨(R u65 Z446 65),Z4612,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1574,(R Z6098 u64 64),Z1574,Z1574⟩,⟨(R u43 Z2247 43),(R Z7482 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1774,(R Z6710 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z7730,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3733,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1174,(R (R Z5157 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1985,(R Z7008 u64 64),Z1985,Z1985⟩,⟨Z2778,(R Z7839 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z329,(R (R Z4123 u14 14) u78 78),Z329,Z329⟩,⟨Z1382,(R Z5554 u112 112),Z1382,Z1382⟩,⟨Z2155,Z7276,Z2155,Z2155⟩,(R Z2998 u90 90)⟩,⟨⟨(R u43 Z522 43),Z4737,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1590,Z6342,Z1590,Z1590⟩,⟨(R u45 Z2300 45),(R Z7556 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3200⟩,⟨⟨(R Z957 u20 20),(R Z5049 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1830 107),(R Z6763 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7749 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R Z5095 u14 14) u22 22) u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1876,(R Z6843 u92 92),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z7772,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u24 (R (R Z1222 u20 20) u22 22) 24),(R (R Z5181 u14 14) u78 78),(R u24 (R (R Z1222 u20 20) u22 22) 24),(R u24 (R (R Z1222 u20 20) u22 22) 24)⟩,⟨Z2029,(R (R Z7136 u64 64) u92 92),Z2029,Z2029⟩,(R Z2834 u120 120)⟩,⟨⟨Z354,Z4216,Z354,Z354⟩,⟨Z1420,Z5753,Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z7436,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3076⟩,⟨⟨(R Z613 u80 80),(R (R Z4808 u22 22) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u24 Z1627 24),(R Z6546 u92 92),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 Z2326 109),(R Z7688 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5114 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u109 Z1924 109),Z6870,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2669 84),Z7791,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3874,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u26 Z1311 26),Z5248,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u56 Z2055 56),(R Z7214 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2916⟩,⟨⟨Z392,Z4480,Z392,Z392⟩,⟨Z1492,(R Z5866 u112 112),Z1492,Z1492⟩,⟨(R u107 Z2235 107),Z7453,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩,⟨⟨Z764,(R Z4896 u112 112),Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6606,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7708,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1151 24),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1969,(R Z6982 u92 92),Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z7813,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4012,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1327 26),Z5522,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2088,(R Z7253 u92 92),Z2088,Z2088⟩,Z2973⟩,⟨⟨Z463,(R Z4632 u112 112),Z463,Z463⟩,⟨Z1578,Z6198,Z1578,Z1578⟩,⟨(R u43 Z2251 43),(R Z7488 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u16 Z797 16),Z4927,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1780,Z6722,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z7735 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3758,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1188,(R (R Z5162 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1990,(R Z7033 u64 64),Z1990,Z1990⟩,⟨(R Z2782 u120 120),Z7844,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z333,(R (R Z4144 u14 14) u78 78),Z333,Z333⟩,⟨Z1386,Z5569,Z1386,Z1386⟩,⟨Z2177,Z7283,Z2177,Z2177⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1604,Z6406,Z1604,Z1604⟩,⟨(R u45 Z2310 45),Z7585,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3205⟩,⟨⟨(R u84 Z968 84),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1849,Z6791,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7755 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R (R Z5067 u14 14) u78 78),Z979,Z979⟩,⟨Z1858,Z6800,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R Z7760 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3763,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1193,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1193,Z1193⟩,⟨Z1995,Z7080,Z1995,Z1995⟩,⟨(R u56 Z2795 56),(R Z7851 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z341,(R (R Z4156 u14 14) u78 78),Z341,Z341⟩,⟨Z1404,Z5585,Z1404,Z1404⟩,⟨Z2197,Z7288,Z2197,Z2197⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z4759 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1615,(R Z6496 u92 92),Z1615,Z1615⟩,⟨(R u109 Z2315 109),(R Z7594 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1882,Z6849,Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z7778,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,(R (R Z5190 u14 14) u78 78),Z1267,Z1267⟩,⟨Z2041,(R Z7162 u64 64),Z2041,Z2041⟩,Z2839⟩,⟨⟨(R u24 Z363 24),(R Z4316 u22 22),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1432,(R Z5774 u112 112),Z1432,Z1432⟩,⟨(R u43 Z2223 43),Z7441,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3083⟩,⟨⟨Z618,(R Z4858 u93 93),Z618,Z618⟩,⟨(R u16 Z1637 16),(R (R Z6568 u64 64) u92 92),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 Z2331 45),(R Z7693 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R (R Z5131 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1939,(R Z6891 u92 92),Z1939,Z1939⟩,⟨(R u49 Z2686 49),(R Z7796 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3879,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u26 Z1316 26),Z5257,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2060,(R Z7238 u92 92),Z2060,Z2060⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4512,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1532 26),Z5994,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2240 107),Z7463,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z775 u80 80),(R (R Z4909 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1755,Z6646,Z1755,Z1755⟩,⟨(R Z2456 u64 64),Z7723,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1156 24),(R (R Z5149 u14 14) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1976,(R Z6996 u92 92),Z1976,Z1976⟩,⟨(R u56 Z2746 56),(R Z7822 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z310,Z4076,Z310,Z310⟩,⟨Z1362,(R Z5532 u93 93),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7261,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2986⟩,⟨⟨(R Z507 u78 78),Z4692,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1583,Z6298,Z1583,Z1583⟩,⟨(R u107 Z2276 107),Z7520,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1801 43),Z6740,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R (R Z7740 u64 64) u92 92),Z2522,Z2522⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1019 84),(R (R Z5072 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1864,(R Z6829 u92 92),Z1864,Z1864⟩,⟨Z2575,(R Z7764 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z185,Z3810,Z185,Z185⟩,⟨(R Z1197 u88 88),(R (R Z5172 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2018,Z7098,Z2018,Z2018⟩,Z2827⟩,⟨⟨Z345,(R (R (R Z4169 u14 14) u78 78) u112 112),Z345,Z345⟩,⟨(R Z1410 u92 92),(R Z5662 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,Z7400,Z2201,Z2201⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1619 u93 93),Z6526,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2319 109),Z7601,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R Z5106 u14 14) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1887,(R Z6855 u64 64),Z1887,Z1887⟩,⟨(R u56 Z2633 56),Z7783,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z5221 u22 22),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2047,(R Z7192 u92 92),Z2047,Z2047⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R u24 Z369 24),Z4388,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1475,Z5789,Z1475,Z1475⟩,⟨(R u107 Z2227 107),(R Z7445 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3095⟩,⟨⟨(R u109 Z657 109),Z4867,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6588,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u45 Z2337 45),Z7697,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3263⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,⟨(R Z1144 u88 88),(R (R Z5136 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1959,Z6906,Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z7805,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R u26 Z1320 26),(R Z5272 u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u56 Z2066 56),Z7246,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u26 Z2950 26)⟩,⟨⟨(R u65 Z437 65),Z4596,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z6058,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2244 43),(R Z7473 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u16 Z784 16),(R (R Z4913 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1770,(R Z6670 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z7727,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1161,(R (R Z5154 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1982,(R (R Z7000 u64 64) u92 92),Z1982,Z1982⟩,⟨Z2769,Z7834,Z2769,Z2769⟩⟩,⟨⟨Z323,Z4116,Z323,Z323⟩,⟨Z1371,Z5550,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7267,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2995 u90 90)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4732,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1587,(R Z6312 u92 92),Z1587,Z1587⟩,⟨(R u45 Z2297 45),(R (R Z7530 u64 64) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3197⟩,⟨⟨(R u84 Z922 84),(R Z5042 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1819 107),Z6755,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z7745 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R Z5092 u14 14) u22 22) u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1870,(R Z6840 u92 92),Z1870,Z1870⟩,⟨(R u49 Z2591 49),(R (R Z7768 u64 64) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5177 u14 14) u78 78),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2023,(R Z7131 u92 92),Z2023,Z2023⟩,Z2831⟩,⟨⟨Z349,(R (R Z4184 u14 14) u78 78),Z349,Z349⟩,⟨(R u26 Z1416 26),(R Z5715 u93 93),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2206,(R Z7422 u64 64),Z2206,Z2206⟩,(R Z3073 u64 64)⟩,⟨⟨Z593,(R Z4779 u112 112),Z593,Z593⟩,⟨Z1623,(R Z6536 u92 92),Z1623,Z1623⟩,⟨(R u109 Z2323 109),(R Z7626 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1126,Z1126⟩,⟨(R u45 Z1892 45),Z6860,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2663 84),Z7787,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1308 26),(R Z5230 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2051,Z7200,Z2051,Z2051⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨Z380,(R Z4404 u112 112),Z380,Z380⟩,⟨Z1489,(R Z5802 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2232 107),(R Z7449 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u16 Z732 16),(R Z4878 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z6599 u64 64),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7703,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1148,Z1148⟩,⟨Z1965,(R Z6936 u92 92),Z1965,Z1965⟩,⟨(R u113 Z2718 113),Z7810,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3979 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1324 26),(R (R Z5426 u22 22) u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2076,(R Z7250 u92 92),Z2076,Z2076⟩,(R u26 Z2962 26)⟩,⟨⟨(R u65 Z449 65),Z4620,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1575,Z6154,Z1575,Z1575⟩,⟨(R u43 Z2248 43),Z7484,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z794 16),(R (R Z4918 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1775,(R Z6712 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z7731 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,⟨Z1185,(R (R Z5158 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1986,(R Z7021 u64 64),Z1986,Z1986⟩,⟨Z2779,(R Z7841 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z330,(R (R Z4124 u14 14) u78 78),Z330,Z330⟩,⟨Z1383,Z5556,Z1383,Z1383⟩,⟨Z2173,(R Z7277 u64 64),Z2173,Z2173⟩,Z2999⟩,⟨⟨(R u43 Z531 43),Z4741,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1591,Z6344,Z1591,Z1591⟩,⟨(R u45 Z2301 45),(R Z7560 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3202⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5058 u14 14) u22 22) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1833,Z6782,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z7752 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1042,Z1042⟩,⟨Z1877,(R Z6844 u92 92),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7774,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R (R Z5182 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2032,Z7141,Z2032,Z2032⟩,(R Z2835 u120 120)⟩,⟨⟨(R u24 Z356 24),Z4224,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1423,Z5755,Z1423,Z1423⟩,⟨(R u43 Z2214 43),Z7437,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4817,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u16 Z1628 16),(R Z6550 u92 92),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2327 109),(R Z7689 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1130,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1130,Z1130⟩,⟨(R u109 Z1925 109),Z6871,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2670 84),Z7792,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z269 u14 14),Z3875,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1312 26),Z5250,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2056,Z7216,Z2056,Z2056⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4484,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1519,(R Z5989 u92 92),Z1519,Z1519⟩,⟨(R u107 Z2236 107),Z7455,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z767,Z4901,Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6608,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7709,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),(R (R (R Z5145 u14 14) u78 78) u93 93),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1970,Z6984,Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z7814 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4016,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1328 26),Z5523,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7255 u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2975⟩,⟨⟨(R u26 Z475 26),Z4640,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1579,Z6206,Z1579,Z1579⟩,⟨(R u43 Z2252 43),Z7492,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3185⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z4932 u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1781,Z6723,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z7736 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3759,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1189,(R (R Z5163 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1991,(R Z7035 u64 64),Z1991,Z1991⟩,⟨(R Z2783 u120 120),(R Z7845 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z334,(R (R (R Z4148 u14 14) u78 78) u93 93),Z334,Z334⟩,⟨Z1397,(R Z5572 u112 112),Z1397,Z1397⟩,⟨Z2178,Z7284,Z2178,Z2178⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z548 107),(R (R Z4754 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1605,(R Z6410 u92 92),Z1605,Z1605⟩,⟨(R u45 Z2311 45),Z7586,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3206⟩,⟨⟨(R u84 Z969 84),(R (R Z5063 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1850,(R Z6792 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7756 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R (R (R Z5068 u14 14) u78 78) u112 112),Z980,Z980⟩,⟨Z1859,(R Z6808 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R Z7761 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨Z1194,(R (R Z5169 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1996,(R Z7081 u64 64),Z1996,Z1996⟩,⟨(R u56 Z2796 56),(R Z7852 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z342,(R (R Z4160 u14 14) u78 78),Z342,Z342⟩,⟨(R Z1407 u92 92),(R Z5653 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2198,(R Z7289 u64 64),Z2198,Z2198⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z558 107),(R (R Z4760 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1616,Z6506,Z1616,Z1616⟩,⟨(R u109 Z2316 109),(R Z7595 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1071,(R (R Z5103 u14 14) u78 78),Z1071,Z1071⟩,⟨Z1884,Z6850,Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z7779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1280,(R (R Z5191 u14 14) u78 78),Z1280,Z1280⟩,⟨Z2043,(R Z7166 u64 64),Z2043,Z2043⟩,(R u56 Z2841 56)⟩,⟨⟨(R u24 Z365 24),(R Z4360 u22 22),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1468,Z5776,Z1468,Z1468⟩,⟨(R u43 Z2224 43),Z7442,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3089⟩,⟨⟨(R u45 Z634 45),Z4859,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u24 (R u16 Z1639 16) 24),Z6574,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u45 Z2332 45),(R Z7694 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,(R (R Z5132 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1943,Z6893,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z7799,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R u26 Z1317 26),(R Z5258 u93 93),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u56 Z2061 56),Z7239,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4536 u93 93) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1560,Z6014,Z1560,Z1560⟩,⟨(R u107 Z2241 107),Z7466,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z776,(R (R (R Z4910 u14 14) u78 78) u93 93),Z776,Z776⟩,⟨Z1756,(R Z6650 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z7724,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),(R (R Z5150 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1979,(R Z6997 u92 92),Z1979,Z1979⟩,⟨(R u56 Z2748 56),(R Z7826 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z320,Z4088,Z320,Z320⟩,⟨Z1365,(R (R Z5537 u93 93) u112 112),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7262,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2989⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4700 u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1584,Z6306,Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R Z7525 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3193⟩,⟨⟨Z883,Z4999,Z883,Z883⟩,⟨(R u43 Z1802 43),Z6742,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),(R Z7742 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z5088 u14 14) u22 22) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1866,Z6833,Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z7765 u64 64) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3813,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1198 u88 88),(R (R (R Z5173 u14 14) u78 78) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2020,(R Z7118 u92 92),Z2020,Z2020⟩,Z2828⟩,⟨⟨Z346,(R (R (R Z4171 u14 14) u78 78) u112 112),Z346,Z346⟩,⟨(R Z1411 u92 92),Z5669,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2202,Z7412,Z2202,Z2202⟩,Z3047⟩,⟨⟨(R u16 Z577 16),(R (R Z4765 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1620 u93 93),Z6528,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2320 109),Z7602,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u81 81),(R (R Z5107 u14 14) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1888,Z6857,Z1888,Z1888⟩,⟨(R u56 Z2639 56),Z7784,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5223,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2048,Z7193,Z2048,Z2048⟩,(R u56 Z2852 56)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4392,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1477,(R Z5791 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R Z7446 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3099⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1673 u88 88) u92 92),Z6594,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u109 Z2360 109),Z7699,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R (R Z5137 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1961,(R Z6907 u92 92),Z1961,Z1961⟩,⟨(R u113 Z2712 113),(R Z7807 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨(R u26 Z1321 26),Z5276,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2067,(R Z7247 u64 64),Z2067,Z2067⟩,(R u26 Z2953 26)⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z6066,Z1572,Z1572⟩,⟨(R u43 Z2245 43),Z7477,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3158⟩,⟨⟨(R u16 Z785 16),(R (R Z4914 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1771,Z6682,Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z7728,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3721,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1164,(R (R Z5155 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1983,Z7003,Z1983,Z1983⟩,⟨Z2770,(R Z7836 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z325,Z4120,Z325,Z325⟩,⟨Z1377,Z5552,Z1377,Z1377⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7269,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2996 u90 90)⟩,⟨⟨Z512,(R (R Z4733 u14 14) u78 78),Z512,Z512⟩,⟨Z1588,Z6314,Z1588,Z1588⟩,⟨(R u45 Z2298 45),Z7535,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3198⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5044,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u107 Z1827 107),Z6758,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7746 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z5093 u14 14) u22 22) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1874,(R Z6841 u92 92),Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z7770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2025,(R Z7134 u92 92),Z2025,Z2025⟩,Z2832⟩,⟨⟨Z352,(R (R Z4188 u14 14) u78 78),Z352,Z352⟩,⟨(R u26 Z1417 26),(R Z5716 u93 93),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2210 43),(R Z7434 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z606,(R Z4799 u22 22),Z606,Z606⟩,⟨(R Z1624 u93 93),(R Z6540 u92 92),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 Z2324 109),(R Z7629 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R (R Z5112 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u45 Z1899 45),(R Z6862 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2664 84),Z7788,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R u26 Z1309 26),Z5234,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u56 Z2052 56),(R Z7201 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z383,Z4420,Z383,Z383⟩,⟨Z1490,(R Z5818 u112 112),Z1490,Z1490⟩,⟨(R u107 Z2233 107),(R Z7451 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3103 u92 92)⟩,⟨⟨Z750,(R Z4884 u112 112),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7704 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1966,Z6944,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z7811 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3980 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1325 26),(R (R Z5463 u22 22) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2079,(R Z7251 u92 92),Z2079,Z2079⟩,(R u26 Z2964 26)⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨Z1576,Z6182,Z1576,Z1576⟩,⟨(R u43 Z2249 43),(R Z7485 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z795 16),(R (R Z4919 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1778,Z6713,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z7732 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3737,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1186,(R (R Z5159 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1988,(R Z7026 u64 64),Z1988,Z1988⟩,⟨Z2780,(R Z7842 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z331,(R (R (R Z4132 u14 14) u22 22) u78 78),Z331,Z331⟩,⟨Z1384,Z5566,Z1384,Z1384⟩,⟨Z2175,Z7281,Z2175,Z2175⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z542 107),(R Z4746 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1592,(R Z6346 u64 64),Z1592,Z1592⟩,⟨(R u45 Z2306 45),(R Z7563 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3203⟩,⟨⟨(R Z959 u20 20),(R (R Z5059 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,(R Z6783 u92 92),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z7753 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3557,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1063 u22 22),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1878,(R Z6845 u92 92),Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R Z7775 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1255 26),(R (R (R Z5184 u14 14) u78 78) u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2034,Z7142,Z2034,Z2034⟩,(R Z2836 u120 120)⟩,⟨⟨Z357,(R Z4236 u112 112),Z357,Z357⟩,⟨(R u26 Z1425 26),(R Z5756 u112 112),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2216 43),Z7438,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z615 u92 92),(R Z4821 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u24 Z1630 24),(R Z6562 u92 92),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2328 109),(R Z7690 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,(R (R Z5128 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u109 Z1930 109),Z6872,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2674 84),(R Z7793 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3876,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1313 26),Z5251,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u56 Z2057 56),(R Z7217 u92 92),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z401 u80 80),Z4492,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u26 Z1520 26),(R Z5990 u92 92),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2237 107),Z7457,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z772 u80 80),(R (R Z4904 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,Z6624,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7711 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1153 24),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1972,Z6990,Z1972,Z1972⟩,⟨Z2731,(R Z7816 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u78 78),Z4020,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1329 26),Z5525,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z7256 u64 64) u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z2978⟩,⟨⟨Z489,Z4648,Z489,Z489⟩,⟨Z1580,Z6218,Z1580,Z1580⟩,⟨(R u107 Z2270 107),Z7498,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4967,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z6725,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z7737 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3384⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,⟨Z1190,(R (R Z5164 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1992,(R Z7036 u64 64),Z1992,Z1992⟩,⟨(R Z2784 u120 120),(R Z7847 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z335,(R (R Z4149 u14 14) u78 78),Z335,Z335⟩,⟨Z1398,(R Z5578 u112 112),Z1398,Z1398⟩,⟨Z2179,Z7285,Z2179,Z2179⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z551 107),(R (R Z4756 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1606,Z6414,Z1606,Z1606⟩,⟨(R u45 Z2312 45),(R Z7589 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3207⟩,⟨⟨(R u84 Z970 84),(R (R Z5064 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1852,Z6793,Z1852,Z1852⟩,⟨(R u113 Z2553 113),(R Z7757 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z988 u81 81),(R (R Z5070 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1862,Z6810,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R (R Z7762 u64 64) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3767,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1195 u88 88),(R (R Z5170 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2006,Z7086,Z2006,Z2006⟩,(R u56 Z2797 56)⟩,⟨⟨Z343,(R (R Z4164 u14 14) u78 78),Z343,Z343⟩,⟨(R Z1408 u92 92),(R Z5660 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2199,(R Z7291 u64 64),Z2199,Z2199⟩,(R u107 Z3042 107)⟩,⟨⟨Z559,(R (R Z4761 u14 14) u78 78),Z559,Z559⟩,⟨Z1617,Z6510,Z1617,Z1617⟩,⟨(R u109 Z2317 109),(R (R Z7596 u64 64) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1072,Z1072⟩,⟨Z1885,Z6851,Z1885,Z1885⟩,⟨Z2626,(R Z7781 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,(R (R Z5192 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2044,(R Z7169 u64 64),Z2044,Z2044⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z366,(R Z4368 u22 22),Z366,Z366⟩,⟨Z1471,Z5777,Z1471,Z1471⟩,⟨(R u43 Z2225 43),(R Z7443 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3090⟩,⟨⟨(R u45 Z637 45),(R Z4863 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z6578,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u45 Z2334 45),(R Z7695 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5133 u14 14) u78 78) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1955,Z6895,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z7802 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨(R u26 Z1318 26),(R Z5267 u93 93),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u56 Z2063 56),Z7240,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2942⟩,⟨⟨Z429,(R Z4572 u112 112),Z429,Z429⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z6026 u64 64),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨Z2242,(R Z7467 u64 64),Z2242,Z2242⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z782 16),(R (R Z4911 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1768,Z6664,Z1768,Z1768⟩,⟨(R u49 Z2491 49),Z7725,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨Z1159,(R (R Z5151 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1980,(R Z6998 u92 92),Z1980,Z1980⟩,⟨(R Z2759 u22 22),(R Z7829 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z321,Z4100,Z321,Z321⟩,⟨Z1368,(R Z5539 u93 93),Z1368,Z1368⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7263,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2993⟩,⟨⟨(R Z509 u90 90),(R Z4704 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1585,Z6308,Z1585,Z1585⟩,⟨(R u107 Z2278 107),(R Z7527 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3195⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5016 u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1815 107),Z6753,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z7743 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),(R (R (R Z5090 u14 14) u22 22) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1867,Z6837,Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z7766 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3816,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1199 u88 88),(R (R Z5175 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2021,Z7125,Z2021,Z2021⟩,Z2829⟩,⟨⟨Z347,(R (R (R Z4172 u14 14) u78 78) u112 112),Z347,Z347⟩,⟨Z1412,Z5671,Z1412,Z1412⟩,⟨Z2203,(R Z7413 u92 92),Z2203,Z2203⟩,Z3052⟩,⟨⟨Z579,(R (R Z4766 u14 14) u78 78),Z579,Z579⟩,⟨(R Z1621 u93 93),(R Z6532 u64 64),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2321 109),(R Z7604 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z5108 u14 14) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1889,Z6858,Z1889,Z1889⟩,⟨(R u56 Z2645 56),Z7785,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z5224 u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2049,Z7194,Z2049,Z2049⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u24 Z372 24),Z4396,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1487,Z5796,Z1487,Z1487⟩,⟨(R u107 Z2229 107),(R Z7447 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3100 u92 92)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4871 u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z6597 u64 64),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u109 Z2361 109),Z7701,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1146,Z1146⟩,⟨Z1962,Z6915,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7808,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨(R u26 Z1322 26),(R Z5293 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u56 Z2068 56),(R Z7248 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2958⟩,⟨⟨(R u65 Z443 65),(R Z4604 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1573,Z6094,Z1573,Z1573⟩,⟨(R u43 Z2246 43),(R Z7478 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3176⟩,⟨⟨(R u16 Z786 16),(R (R Z4915 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1772,Z6694,Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R Z7729 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3722,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1167,(R (R Z5156 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1984,Z7005,Z1984,Z1984⟩,⟨Z2777,Z7837,Z2777,Z2777⟩⟩,⟨⟨Z328,(R (R Z4121 u14 14) u78 78),Z328,Z328⟩,⟨Z1381,Z5553,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7271 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u43 Z519 43),Z4734,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1589,Z6320,Z1589,Z1589⟩,⟨(R u45 Z2299 45),(R Z7538 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3199⟩,⟨⟨Z936,(R Z5048 u112 112),Z936,Z936⟩,⟨(R u107 Z1828 107),Z6762,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z7747 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R Z5094 u14 14) u22 22) u78 78),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1875,(R Z6842 u92 92),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z7771,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5180 u14 14) u78 78),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2028,(R Z7135 u92 92),Z2028,Z2028⟩,Z2833⟩,⟨⟨Z353,Z4208,Z353,Z353⟩,⟨Z1419,(R (R Z5745 u93 93) u112 112),Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z7435,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4806 u22 22),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1625,(R Z6542 u92 92),Z1625,Z1625⟩,⟨(R u109 Z2325 109),(R Z7631 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z5113 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u109 Z1918 109),Z6869,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R Z7790 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u26 Z1310 26),(R Z5247 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,(R Z7205 u92 92),Z2054,Z2054⟩,Z2893⟩,⟨⟨Z386,Z4476,Z386,Z386⟩,⟨Z1491,(R Z5854 u112 112),Z1491,Z1491⟩,⟨(R u107 Z2234 107),(R (R Z7452 u64 64) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3104 u92 92)⟩,⟨⟨Z762,Z4891,Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6605,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7707,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1150 24),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1967,(R Z6945 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z7812,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,Z4004,Z296,Z296⟩,⟨(R u26 Z1326 26),(R Z5521 u93 93),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2082,(R Z7252 u92 92),Z2082,Z2082⟩,(R u26 Z2965 26)⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨Z1577,(R Z6194 u92 92),Z1577,Z1577⟩,⟨(R u43 Z2250 43),Z7486,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R Z4920 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1779,(R Z6721 u92 92),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z7733 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3378⟩⟩,⟨⟨⟨Z174,Z3756,Z174,Z174⟩,⟨Z1187,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1187,Z1187⟩,⟨Z1989,(R Z7030 u64 64),Z1989,Z1989⟩,⟨(R Z2781 u120 120),Z7843,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z332,(R (R Z4136 u14 14) u78 78),Z332,Z332⟩,⟨Z1385,(R Z5567 u112 112),Z1385,Z1385⟩,⟨Z2176,(R Z7282 u64 64),Z2176,Z2176⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z545 107),(R (R Z4751 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1603,(R Z6348 u64 64),Z1603,Z1603⟩,⟨(R u45 Z2309 45),(R Z7578 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3204⟩,⟨⟨(R u84 Z967 84),(R (R Z5061 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1841,Z6787,Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R Z7754 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3563,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1064 u22 22),(R (R (R Z5099 u14 14) u22 22) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1879,(R Z6846 u92 92),Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7776,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3831,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1258 26),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2035,(R Z7144 u64 64),Z2035,Z2035⟩,(R Z2837 u120 120)⟩,⟨⟨(R u24 Z359 24),Z4244,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1426 26),(R Z5763 u112 112),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2217 43),Z7439,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3079⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4846,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z6564 u92 92),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨Z2329,(R Z7691 u92 92),Z2329,Z2329⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R Z5129 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z1931 109),(R Z6873 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u120 120),Z7794,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3877,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u26 Z1314 26),Z5255,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2058,Z7225,Z2058,Z2058⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z402 u88 88),(R Z4496 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1523,(R Z5991 u92 92),Z1523,Z1523⟩,⟨(R u107 Z2238 107),Z7459,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1742,(R Z6626 u64 64),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7716,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1973,(R Z6993 u92 92),Z1973,Z1973⟩,⟨Z2734,(R Z7817 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z300,(R (R Z4052 u14 14) u78 78),Z300,Z300⟩,⟨(R u26 Z1330 26),(R Z5527 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R (R Z2100 u112 112) u120 120),Z7257,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z2983⟩,⟨⟨Z500,(R Z4656 u112 112),Z500,Z500⟩,⟨Z1581,Z6226,Z1581,Z1581⟩,⟨(R u107 Z2271 107),(R Z7512 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3188⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4969,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z6730 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z7738 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3761,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1191,(R (R Z5165 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1993,Z7071,Z1993,Z1993⟩,⟨(R Z2786 u120 120),(R Z7848 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z336,(R (R Z4151 u14 14) u78 78),Z336,Z336⟩,⟨Z1401,(R Z5579 u112 112),Z1401,Z1401⟩,⟨Z2195,(R Z7286 u64 64),Z2195,Z2195⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1607,Z6442,Z1607,Z1607⟩,⟨(R u109 Z2313 109),(R Z7591 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3208⟩,⟨⟨(R u84 Z971 84),(R (R Z5065 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1853,(R Z6796 u92 92),Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R (R Z7758 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37043 ok37043)
