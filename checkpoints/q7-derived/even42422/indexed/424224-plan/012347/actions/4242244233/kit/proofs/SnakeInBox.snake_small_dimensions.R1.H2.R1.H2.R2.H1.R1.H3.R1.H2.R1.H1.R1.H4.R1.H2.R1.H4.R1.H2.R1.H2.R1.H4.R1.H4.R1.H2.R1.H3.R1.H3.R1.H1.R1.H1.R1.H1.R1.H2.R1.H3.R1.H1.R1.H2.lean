import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29357 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 3589) (lf 3589)) (node (lf 7661178377) (lf 8881049655355408) (lf 7661178377) (lf 7661178377)) (node (lf 10892383759) (lf 16521178964052) (lf 10892383759) (lf 10892383759)) (node (lf 17074789935) (lf 22026412068) (lf 17074789935) (lf 17074789935))) (node (node (lf 22720877189) (lf 219513) (lf 22720877189) (lf 22720877189)) (node (lf 5444222897720151054) (lf 12527371054104) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 42567) (lf 14526153525262) (lf 42567) (lf 42567)) (node (lf 16807930421) (lf 67137584) (lf 16807930421) (lf 16807930421))) (node (node (lf 21242383) (lf 33337176110) (lf 21242383) (lf 21242383)) (node (lf 5588619561984091158) (lf 12529518537768) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 54887) (lf 31193878584) (lf 54887) (lf 54887)) (node (lf 66451187) (lf 8319482677219408) (lf 66451187) (lf 66451187))) (node (node (lf 79387) (lf 8878025998356496) (lf 79387) (lf 79387)) (node (lf 28642216581) (lf 33317503022) (lf 28642216581) (lf 28642216581)) (node (lf 12674635349149736) (lf 11426236222476) (lf 12674635349149736) (lf 12674635349149736)) (lf 209815))) (node (node (node (lf 3412485) (lf 212309) (lf 3412485) (lf 3412485)) (node (lf 31317118601) (lf 7189177199251480) (lf 31317118601) (lf 31317118601)) (node (lf 107089) (lf 17344989544526) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 34402760740) (lf 15195757161) (lf 15195757161))) (node (node (lf 44898955) (lf 221567) (lf 44898955) (lf 44898955)) (node (lf 5516420955310679586) (lf 14594338760728) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 31765077) (lf 16795911120916) (lf 31765077) (lf 31765077)) (node (lf 34021427893) (lf 34422185008) (lf 34021427893) (lf 34021427893))) (node (node (lf 14313150027912) (lf 32262643779) (lf 14313150027912) (lf 14313150027912)) (node (lf 16255314473) (lf 16515252404264) (lf 16255314473) (lf 16255314473)) (node (lf 30724709) (lf 67216956) (lf 30724709) (lf 30724709)) (lf 34560404205)) (node (node (lf 12817) (lf 14038120553488) (lf 12817) (lf 12817)) (node (lf 61186757) (lf 16518491463732) (lf 61186757) (lf 61186757)) (node (lf 65393321) (lf 8319473550413836) (lf 65393321) (lf 65393321)) (lf 218397))) (node (node (node (lf 43330181) (lf 218465) (lf 43330181) (lf 43330181)) (node (lf 61429931) (lf 23125344280) (lf 61429931) (lf 61429931)) (node (lf 32401366673) (lf 55361080) (lf 32401366673) (lf 32401366673)) (node (lf 32409246417) (lf 8386134933005350) (lf 32409246417) (lf 32409246417))) (node (node (lf 23257750149) (lf 17068640497680) (lf 23257750149) (lf 23257750149)) (node (lf 8201201173) (lf 8739900922829848) (lf 8201201173) (lf 8201201173)) (node (lf 113355) (lf 28364535850) (lf 113355) (lf 113355)) (node (lf 65400503) (lf 31972685880) (lf 65400503) (lf 65400503))) (node (node (lf 13906453) (lf 33874049120) (lf 13906453) (lf 13906453)) (node (lf 21732013667380) (lf 33331146848) (lf 21732013667380) (lf 21732013667380)) (node (lf 64342725) (lf 16799283079276) (lf 64342725) (lf 64342725)) (lf 34560931519)) (node (node (lf 30781297317) (lf 8949219376785424) (lf 30781297317) (lf 30781297317)) (node (lf 28088907) (lf 17343125714998) (lf 28088907) (lf 28088907)) (node (lf 61707947) (lf 34396993550) (lf 61707947) (lf 61707947)) (lf 203051))) (node (node (node (lf 52252295) (lf 209261) (lf 52252295) (lf 52252295)) (node (lf 6589011471) (lf 6415945641256984) (lf 6589011471) (lf 6589011471)) (node (lf 15727897157) (lf 28356665356) (lf 15727897157) (lf 15727897157)) (node (lf 65923827) (lf 22832767018) (lf 65923827) (lf 65923827))) (node (node (lf 38084235) (lf 17068642594840) (lf 38084235) (lf 38084235)) (node (lf 24340417173) (lf 8953893374980120) (lf 24340417173) (lf 24340417173)) (node (lf 47701) (lf 31730751536) (lf 47701) (lf 47701)) (node (lf 34559356649) (lf 34409577532) (lf 34559356649) (lf 34559356649))) (node (node (lf 14592727393412) (lf 7258445358575632) (lf 14592727393412) (lf 14592727393412)) (node (lf 35395) (lf 25195566) (lf 35395) (lf 35395)) (node (lf 62770887) (lf 8174200038640648) (lf 62770887) (lf 62770887)) (lf 34560930497)) (node (node (lf 5299825683971458054) (lf 17474107503632) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14649952781) (lf 28479367226) (lf 14649952781) (lf 14649952781)) (node (lf 32408717997) (lf 16787446984724) (lf 32408717997) (lf 32408717997)) (lf 210231)))) (node (node (node (node (lf 4650039322884967428) (lf 204101) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587435529) (lf 17336668045328) (lf 6587435529) (lf 6587435529)) (node (lf 6020685853485732878) (lf 32262643808) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288819943) (lf 34402754596) (lf 34288819943) (lf 34288819943))) (node (node (lf 44372613) (lf 212349) (lf 44372613) (lf 44372613)) (node (lf 15179469329) (lf 8949357889481752) (lf 15179469329) (lf 15179469329)) (node (lf 36375) (lf 34415123470) (lf 36375) (lf 36375)) (node (lf 33484564181) (lf 67139632) (lf 33484564181) (lf 33484564181))) (node (node (lf 10876099081) (lf 26222881846) (lf 10876099081) (lf 10876099081)) (node (lf 25549431974) (lf 22573773864) (lf 25549431974) (lf 25549431974)) (node (lf 118501) (lf 67151416) (lf 118501) (lf 118501)) (node (lf 17488635880682) (lf 8390129521055848) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 79499) (lf 25814966288) (lf 79499) (lf 79499)) (node (lf 20745735) (lf 17350626701358) (lf 20745735) (lf 20745735)) (node (lf 65393383) (lf 8174200575511564) (lf 65393383) (lf 65393383)) (lf 206089))) (node (node (node (lf 9705989) (lf 210263) (lf 9705989) (lf 9705989)) (node (lf 15965644998792) (lf 8455814603886616) (lf 15965644998792) (lf 15965644998792)) (node (lf 15192072783) (lf 17070915895380) (lf 15192072783) (lf 15192072783)) (node (lf 15195755057) (lf 11704605889574) (lf 15195755057) (lf 15195755057))) (node (node (lf 53288587) (lf 26210229264) (lf 53288587) (lf 53288587)) (node (lf 32662973107) (lf 17343117850648) (lf 32662973107) (lf 32662973107)) (node (lf 31765017) (lf 28363481126) (lf 31765017) (lf 31765017)) (node (lf 8883537143515316) (lf 34406428722) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 27955370120) (lf 16520106008652) (lf 27955370120) (lf 27955370120)) (node (lf 10985778093516824) (lf 45137966) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 28625477) (lf 15971289976900) (lf 28625477) (lf 28625477)) (lf 17626208790764)) (node (node (lf 38679883792) (lf 17061789064208) (lf 38679883792) (lf 38679883792)) (node (lf 61180553) (lf 14180396604468) (lf 61180553) (lf 61180553)) (node (lf 28628523) (lf 11426507803662) (lf 28628523) (lf 28628523)) (lf 199973))) (node (node (node (lf 69127) (lf 207203) (lf 69127) (lf 69127)) (node (lf 23264578189) (lf 17477872450584) (lf 23264578189) (lf 23264578189)) (node (lf 63283857) (lf 14522662278152) (lf 63283857) (lf 63283857)) (node (lf 34557254377) (lf 15965226037286) (lf 34557254377) (lf 34557254377))) (node (node (lf 11839114384516) (lf 26212326424) (lf 11839114384516) (lf 11839114384516)) (node (lf 8202250789) (lf 8458838260885528) (lf 8202250789) (lf 8202250789)) (node (lf 128723) (lf 15971283161130) (lf 128723) (lf 128723)) (node (lf 66973367) (lf 16380765699128) (lf 66973367) (lf 66973367))) (node (node (lf 22309397) (lf 17487010528368) (lf 22309397) (lf 22309397)) (node (lf 17062196783) (lf 24174422062) (lf 17062196783) (lf 17062196783)) (node (lf 29151847) (lf 9638992943112) (lf 29151847) (lf 29151847)) (lf 34291445439)) (node (node (lf 30783396517) (lf 12526297312272) (lf 30783396517) (lf 30783396517)) (node (lf 61709003) (lf 16517131452470) (lf 61709003) (lf 61709003)) (node (lf 15195231821) (lf 8596276678510612) (lf 15195231821) (lf 15195231821)) (lf 216367))) (node (node (node (lf 9290325648739332) (lf 215409) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14911036967) (lf 7260370577680408) (lf 14911036967) (lf 14911036967)) (node (lf 6128138514200037396) (lf 14526153000972) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8813030826419378) (lf 14316489175082) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 54338191) (lf 17480959458328) (lf 54338191) (lf 54338191)) (node (lf 24340154516) (lf 23129519144) (lf 24340154516) (lf 24340154516)) (node (lf 58043085) (lf 23912542258) (lf 58043085) (lf 58043085)) (node (lf 17625670871272) (lf 16245742149692) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 78361) (lf 8736188997316624) (lf 78361) (lf 78361)) (node (lf 104131) (lf 28504533038) (lf 104131) (lf 104131)) (node (lf 8671741968485542) (lf 18269364232) (lf 8671741968485542) (lf 8671741968485542)) (lf 34560402113)) (node (node (lf 30917873831) (lf 25807601680) (lf 30917873831) (lf 30917873831)) (node (lf 31864494789) (lf 34124382266) (lf 31864494789) (lf 31864494789)) (node (lf 34019330765) (lf 16787446986772) (lf 34019330765) (lf 34019330765)) (lf 220471)))) (node (node (node (node (lf 99973) (lf 203083) (lf 99973) (lf 99973)) (node (lf 14103628297) (lf 8883523556536336) (lf 14103628297) (lf 14103628297)) (node (lf 32132931215) (lf 17074692878448) (lf 32132931215) (lf 32132931215)) (node (lf 34288291535) (lf 17616119817252) (lf 34288291535) (lf 34288291535))) (node (node (lf 44380809) (lf 219517) (lf 44380809) (lf 44380809)) (node (lf 20905766181904) (lf 14588952212504) (lf 20905766181904) (lf 20905766181904)) (node (lf 111303) (lf 14523739169812) (lf 111303) (lf 111303)) (node (lf 32947153589) (lf 16383181627440) (lf 32947153589) (lf 32947153589))) (node (node (lf 12853769) (lf 51167290) (lf 12853769) (lf 12853769)) (node (lf 16930540709030) (lf 14594342955048) (lf 16930540709030) (lf 16930540709030)) (node (lf 120551) (lf 28371355708) (lf 120551) (lf 120551)) (lf 13378667733375068)) (node (node (lf 31245) (lf 16515797671952) (lf 31245) (lf 31245)) (node (lf 102023) (lf 13218614373428) (lf 102023) (lf 102023)) (node (lf 63296229) (lf 15961736372236) (lf 63296229) (lf 63296229)) (lf 206095))) (node (node (node (lf 18106885) (lf 212315) (lf 18106885) (lf 18106885)) (node (lf 7931188747) (lf 23125318680) (lf 7931188747) (lf 7931188747)) (node (lf 13040392721) (lf 17074673999968) (lf 13040392721) (lf 13040392721)) (node (lf 15195218481) (lf 22294847526) (lf 15195218481) (lf 15195218481))) (node (node (lf 72205) (lf 25807570448) (lf 72205) (lf 72205)) (node (lf 32527967890) (lf 14039199553560) (lf 32527967890) (lf 32527967890)) (node (lf 127705) (lf 14526159816742) (lf 127705) (lf 127705)) (node (lf 8883537139837108) (lf 16791473518642) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 13383187) (lf 28479367203) (lf 13383187) (lf 13383187)) (node (lf 8471209515) (lf 17066903007286) (lf 8471209515) (lf 8471209515)) (node (lf 26511909) (lf 16246171031632) (lf 26511909) (lf 26511909)) (lf 17626207213788)) (node (node (lf 26147) (lf 12388848396304) (lf 26147) (lf 26147)) (node (lf 15971964259524) (lf 17341499883572) (lf 15971964259524) (lf 15971964259524)) (node (lf 62773995) (lf 19073622030) (lf 62773995) (lf 62773995)) (lf 208165))) (node (node (node (lf 10231303) (lf 201065) (lf 10231303) (lf 10231303)) (node (lf 23264315532) (lf 25809673240) (lf 23264315532) (lf 23264315532)) (node (lf 42515) (lf 28355622920) (lf 42515) (lf 42515)) (node (lf 16593399697616) (lf 13491315439654) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 14041895736452) (lf 25809667608) (lf 14041895736452) (lf 14041895736452)) (node (lf 15718443557) (lf 16513104920600) (lf 15718443557) (lf 15718443557)) (node (lf 128667) (lf 34415137834) (lf 128667) (lf 128667)) (node (lf 16271069753) (lf 34414305336) (lf 16271069753) (lf 16271069753))) (node (node (lf 24333593221) (lf 5921439209238544) (lf 24333593221) (lf 24333593221)) (node (lf 66945727) (lf 17066620905518) (lf 66945727) (lf 66945727)) (node (lf 31247911) (lf 5851894024521736) (lf 31247911) (lf 31247911)) (lf 17626477227198)) (node (node (lf 15692245060228) (lf 8949356815739920) (lf 15692245060228) (lf 15692245060228)) (node (lf 8247326714725514) (lf 8954172279420982) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12815647716463716) (lf 8314939138657300) (lf 12815647716463716) (lf 12815647716463716)) (lf 203057))) (node (node (node (lf 9291426235945476) (lf 202101) (lf 9291426235945476) (lf 9291426235945476)) (node (lf 8468059687) (lf 8738114216421400) (lf 8468059687) (lf 8468059687)) (node (lf 8600134121530564) (lf 16795909023756) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271074869) (lf 34404333610) (lf 16271074869) (lf 16271074869))) (node (node (lf 74257) (lf 51206240) (lf 74257) (lf 74257)) (node (lf 93751) (lf 17477876644904) (lf 93751) (lf 93751)) (node (lf 49759) (lf 14527773581362) (lf 49759) (lf 49759)) (node (lf 17625670340824) (lf 16386402865212) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 14955017) (lf 11564211523600) (lf 14955017) (lf 14955017)) (node (lf 11406618723124228) (lf 33873262638) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 16267922985) (lf 15961199505416) (lf 16267922985) (lf 16267922985)) (lf 17695063011520)) (node (node (lf 86569) (lf 17480554707984) (lf 86569) (lf 86569)) (node (lf 31863442061) (lf 27430797388) (lf 31863442061) (lf 31863442061)) (node (lf 8882986311862476) (lf 17617726241812) (lf 8882986311862476) (lf 8882986311862476)) (lf 210235)))) (node (node (node (node (lf 75403) (lf 213327) (lf 75403) (lf 75403)) (node (lf 14107824649) (lf 11565285265432) (lf 14107824649) (lf 14107824649)) (node (lf 14321487285390) (lf 17344721109068) (lf 14321487285390) (lf 14321487285390)) (node (lf 17487022118094) (lf 34402758692) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 11279883) (lf 213375) (lf 11279883) (lf 11279883)) (node (lf 7933291059) (lf 17337741767704) (lf 7933291059) (lf 7933291059)) (node (lf 126663) (lf 14526155098132) (lf 126663) (lf 126663)) (node (lf 33484557013) (lf 34420609072) (lf 33484557013) (lf 33484557013))) (node (node (lf 28089589389) (lf 50380835) (lf 28089589389) (lf 28089589389)) (node (lf 7664849433) (lf 17343122044968) (lf 7664849433) (lf 7664849433)) (node (lf 120515) (lf 31730751548) (lf 120515) (lf 120515)) (lf 13378666925963324)) (node (node (lf 78990) (lf 12388846820368) (lf 78990) (lf 78990)) (node (lf 61181637) (lf 24184386612) (lf 61181637) (lf 61181637)) (node (lf 61196969) (lf 34396469260) (lf 61196969) (lf 61196969)) (lf 218393))) (node (node (node (lf 51712645) (lf 211297) (lf 51712645) (lf 51712645)) (node (lf 10492233332311050) (lf 25814970392) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 32401366733) (lf 17488066179168) (lf 32401366733) (lf 32401366733)) (node (lf 12955629021863984) (lf 16377544466470) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 9434636550935556) (lf 14182422453264) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 7664330277) (lf 8950869717981208) (lf 7664330277) (lf 7664330277)) (node (lf 63059) (lf 16795915839526) (lf 63059) (lf 63059)) (node (lf 33353271) (lf 17624981891122) (lf 33353271) (lf 33353271))) (node (node (lf 47003283) (lf 17070935568468) (lf 47003283) (lf 47003283)) (node (lf 16021045) (lf 50419808) (lf 16021045) (lf 16021045)) (node (lf 61196965) (lf 16798746208360) (lf 61196965) (lf 61196965)) (lf 13449173914926142)) (node (node (lf 10280713976038404) (lf 12388858357776) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 15971964259464) (lf 17341768299574) (lf 15971964259464) (lf 15971964259464)) (node (lf 65920747) (lf 14312731078670) (lf 65920747) (lf 65920747)) (lf 208167))) (node (node (node (lf 43848327) (lf 199021) (lf 43848327) (lf 43848327)) (node (lf 16241060825228) (lf 16513104895000) (lf 16241060825228) (lf 16241060825228)) (node (lf 108179) (lf 34415120392) (lf 108179) (lf 108179)) (node (lf 124531) (lf 34403285030) (lf 124531) (lf 124531))) (node (node (lf 10615528971) (lf 14182424550424) (lf 10615528971) (lf 10615528971)) (node (lf 15719492117) (lf 8742237385056280) (lf 15719492117) (lf 15719492117)) (node (lf 32817757) (lf 55343152) (lf 32817757) (lf 32817757)) (node (lf 13237654827085880) (lf 16386939738168) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 12389946041476) (lf 6414020422152208) (lf 12389946041476) (lf 12389946041476)) (node (lf 67207870) (lf 24452820014) (lf 67207870) (lf 67207870)) (node (lf 64869095) (lf 17614233421832) (lf 64869095) (lf 64869095)) (lf 34560932601)) (node (node (lf 13838864935) (lf 19352548368) (lf 13838864935) (lf 13838864935)) (node (lf 14649955909) (lf 33336389690) (lf 14649955909) (lf 14649955909)) (node (lf 34019333837) (lf 8597238751192084) (lf 34019333837) (lf 34019333837)) (lf 202035))) (node (node (node (lf 22722974343) (lf 213369) (lf 22722974343) (lf 22722974343)) (node (lf 14914706983) (lf 13218607033368) (lf 14914706983) (lf 14914706983)) (node (lf 45651) (lf 28357189646) (lf 45651) (lf 45651)) (node (lf 16808995381) (lf 27938287664) (lf 16808995381) (lf 16808995381))) (node (node (lf 10876100109) (lf 25189411) (lf 10876100109) (lf 10876100109)) (node (lf 8470160935) (lf 13218342791208) (lf 8470160935) (lf 8470160935)) (node (lf 12391577405141072) (lf 16795918985266) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 33355323) (lf 34421659708) (lf 33355323) (lf 33355323))) (node (node (lf 29031213192) (lf 13216725880848) (lf 29031213192) (lf 29031213192)) (node (lf 53840517) (lf 28479367214) (lf 53840517) (lf 53840517)) (node (lf 6489413298765219880) (lf 34395420680) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 201987)) (node (node (lf 14103629349) (lf 8458424870280208) (lf 14103629349) (lf 14103629349)) (node (lf 8318658068976780) (lf 27699232846) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17075330663) (lf 11429460593700) (lf 17075330663) (lf 17075330663)) (lf 220475))))) (node (node (node (node (node (lf 5637) (lf 198981) (lf 5637) (lf 5637)) (node (lf 14107824679) (lf 8951418400057360) (lf 14107824679) (lf 14107824679)) (node (lf 14919441935) (lf 17070934782036) (lf 14919441935) (lf 14919441935)) (node (lf 6597218146260130862) (lf 22027460644) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 38081157) (lf 199555) (lf 38081157) (lf 38081157)) (node (lf 6589010449) (lf 8456776676568088) (lf 6589010449) (lf 6589010449)) (node (lf 61011) (lf 15971275821070) (lf 61011) (lf 61011)) (node (lf 6705727369736931380) (lf 31165806640) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 10884489743) (lf 26222880820) (lf 10884489743) (lf 10884489743)) (node (lf 5588619561984085014) (lf 8878991292263464) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 58983) (lf 31730751544) (lf 58983) (lf 58983)) (node (lf 66451179) (lf 8389851421921360) (lf 66451179) (lf 66451179))) (node (node (lf 30235) (lf 8948394743058448) (lf 30235) (lf 30235)) (node (lf 8036632797480068) (lf 33855422510) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33483510503) (lf 11426238319628) (lf 33483510503) (lf 33483510503)) (lf 198921))) (node (node (node (lf 5509637) (lf 214357) (lf 5509637) (lf 5509637)) (node (lf 31317117577) (lf 7259545943953432) (lf 31317117577) (lf 31317117577)) (node (lf 13040393805) (lf 17482429022286) (lf 13040393805) (lf 13040393805)) (node (lf 15195757137) (lf 17623367602212) (lf 15195757137) (lf 15195757137))) (node (node (lf 53287563) (lf 13420736819216) (lf 53287563) (lf 53287563)) (node (lf 5516420680164066322) (lf 25809698840) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 23374361) (lf 34415126548) (lf 23374361) (lf 23374361)) (node (lf 34021419701) (lf 23906512946) (lf 34021419701) (lf 34021419701))) (node (node (lf 14313150027912) (lf 32263471216) (lf 14313150027912) (lf 14313150027912)) (node (lf 16255314457) (lf 17065010315304) (lf 16255314457) (lf 16255314457)) (node (lf 27576901) (lf 67157564) (lf 27576901) (lf 27576901)) (lf 34560404189)) (node (node (lf 49689) (lf 14587878464528) (lf 49689) (lf 49689)) (node (lf 54889097) (lf 17068247281716) (lf 54889097) (lf 54889097)) (node (lf 8742248285587624) (lf 8601223407130636) (lf 8742248285587624) (lf 8742248285587624)) (lf 220445))) (node (node (node (lf 51718789) (lf 220075) (lf 51718789) (lf 51718789)) (node (lf 31452124810) (lf 16515799769112) (lf 31452124810) (lf 31452124810)) (node (lf 63283917) (lf 14518635730952) (lf 63283917) (lf 63283917)) (node (lf 34557255401) (lf 22295900198) (lf 34557255401) (lf 34557255401))) (node (node (lf 27552717445) (lf 17343518406672) (lf 27552717445) (lf 27552717445)) (node (lf 15719492147) (lf 8880638412233752) (lf 15719492147) (lf 15719492147)) (node (lf 128733) (lf 14525355555882) (lf 128733) (lf 128733)) (node (lf 66973427) (lf 32779565112) (lf 66973427) (lf 66973427))) (node (node (lf 22295061) (lf 34142485600) (lf 22295061) (lf 22295061)) (node (lf 97855) (lf 33868019808) (lf 97855) (lf 97855)) (node (lf 64342693) (lf 34421712492) (lf 64342693) (lf 64342693)) (lf 34560929519)) (node (node (lf 24337795717) (lf 12526287350800) (lf 24337795717) (lf 24337795717)) (node (lf 20223499) (lf 14043226085430) (lf 20223499) (lf 20223499)) (node (lf 8812479994762410) (lf 6274108103346196) (lf 8812479994762410) (lf 8812479994762410)) (lf 204075))) (node (node (node (lf 13628773830791) (lf 197999) (lf 13628773830791) (lf 13628773830791)) (node (lf 14911036971) (lf 12389922138136) (lf 14911036971) (lf 14911036971)) (node (lf 12504566293) (lf 14523737072652) (lf 12504566293) (lf 12504566293)) (node (lf 64349875) (lf 12254899627050) (lf 64349875) (lf 64349875))) (node (node (lf 27821153931) (lf 17343520503832) (lf 27821153931) (lf 27821153931)) (node (lf 32930883237) (lf 8954168252889112) (lf 32930883237) (lf 32930883237)) (node (lf 32815693) (lf 31999188016) (lf 32815693) (lf 32815693)) (node (lf 34559355625) (lf 16244131530812) (lf 34559355625) (lf 34559355625))) (node (node (lf 14592728181380) (lf 7469551592681488) (lf 14592728181380) (lf 14592728181380)) (node (lf 38467) (lf 33317483566) (lf 38467) (lf 38467)) (node (lf 62770855) (lf 8385306272746504) (lf 62770855) (lf 62770855)) (lf 34560926401)) (node (node (lf 24606232199) (lf 14044580845584) (lf 24606232199) (lf 24606232199)) (node (lf 5984586550283113540) (lf 32241664058) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34020383437) (lf 34398564372) (lf 34020383437) (lf 34020383437)) (lf 213303)))) (node (node (node (node (lf 69253) (lf 206149) (lf 69253) (lf 69253)) (node (lf 14105727525) (lf 17474107523088) (lf 14105727525) (lf 14105727525)) (node (lf 6020685853485730830) (lf 33336389728) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409243343) (lf 12254093272100) (lf 32409243343) (lf 32409243343))) (node (node (lf 22722978441) (lf 213919) (lf 22722978441) (lf 22722978441)) (node (lf 20897309675536) (lf 25809679384) (lf 20897309675536) (lf 20897309675536)) (node (lf 60951) (lf 14522128550932) (lf 60951) (lf 60951)) (node (lf 33484564149) (lf 15969252575280) (lf 33484564149) (lf 33484564149))) (node (node (lf 12853773) (lf 26220216374) (lf 12853773) (lf 12853773)) (node (lf 33067462322) (lf 17065010295848) (lf 33067462322) (lf 33067462322)) (node (lf 120549) (lf 67216952) (lf 120549) (lf 120549)) (node (lf 129661) (lf 17623922301032) (lf 129661) (lf 129661))) (node (node (lf 16004629) (lf 14179335445520) (lf 16004629) (lf 16004629)) (node (lf 27037191) (lf 17488066179118) (lf 27037191) (lf 27037191)) (node (lf 33481412265) (lf 17614502906892) (lf 33481412265) (lf 33481412265)) (lf 208137))) (node (node (node (lf 18094597) (lf 214359) (lf 18094597) (lf 18094597)) (node (lf 31182900360) (lf 8737289582694424) (lf 31182900360) (lf 31182900360)) (node (lf 13040393745) (lf 17345794850900) (lf 13040393745) (lf 13040393745)) (node (lf 15195742769) (lf 11704606938150) (lf 15195742769) (lf 15195742769))) (node (node (lf 44906123) (lf 13424494929936) (lf 44906123) (lf 44906123)) (node (lf 24474904210) (lf 17480556805144) (lf 24474904210) (lf 24474904210)) (node (lf 111317) (lf 14523743888422) (lf 111317) (lf 111317)) (node (lf 8883537143507124) (lf 13080607619122) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 75283) (lf 17069861826636) (lf 75283) (lf 75283)) (node (lf 10985778092986392) (lf 12531149073460) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 28625445) (lf 16246167885892) (lf 28625445) (lf 28625445)) (lf 17626208790748)) (node (node (lf 18979) (lf 17336668019728) (lf 18979) (lf 18979)) (node (lf 61190865) (lf 14592713467956) (lf 61190865) (lf 61190865)) (node (lf 29152811) (lf 8385307078052878) (lf 29152811) (lf 29152811)) (lf 202021))) (node (node (node (lf 3936775) (lf 209251) (lf 3936775) (lf 3936775)) (node (lf 31855040165) (lf 12389920562200) (lf 31855040165) (lf 31855040165)) (node (lf 16520780028048) (lf 28355616776) (lf 16520780028048) (lf 16520780028048)) (node (lf 34557254353) (lf 16377544470566) (lf 34557254353) (lf 34557254353))) (node (node (lf 14038137640068) (lf 13424497027096) (lf 14038137640068) (lf 14038137640068)) (node (lf 8202250773) (lf 8740313239693336) (lf 8202250773) (lf 8202250773)) (node (lf 108187) (lf 16246161070122) (lf 108187) (lf 108187)) (node (lf 64868023) (lf 15970863194168) (lf 64868023) (lf 64868023))) (node (node (lf 24333593235) (lf 17350645315704) (lf 24333593235) (lf 24333593235)) (node (lf 17062194735) (lf 25817016366) (lf 17062194735) (lf 17062194735)) (node (lf 27577927) (lf 9638995040264) (lf 27577927) (lf 27577927)) (lf 34291441343)) (node (node (lf 12392635386500) (lf 8456775602826256) (lf 12392635386500) (lf 12392635386500)) (node (lf 53843595) (lf 17066889363510) (lf 53843595) (lf 53843595)) (node (lf 16806894181) (lf 11427312061460) (lf 16806894181) (lf 16806894181)) (lf 220463))) (node (node (node (lf 9291425160367108) (lf 216433) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 8468585999) (lf 7471476811786264) (lf 8468585999) (lf 8468585999)) (node (lf 6128983214411523092) (lf 14527763619852) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125557) (lf 16378081341482) (lf 125557) (lf 125557))) (node (node (lf 54337163) (lf 26217631784) (lf 54337163) (lf 54337163)) (node (lf 32796664996) (lf 25814978600) (lf 32796664996) (lf 32796664996)) (node (lf 66435797) (lf 28366630962) (lf 66435797) (lf 66435797)) (node (lf 17625670871256) (lf 16383181627452) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 6564361) (lf 8876926486720528) (lf 6564361) (lf 6564361)) (node (lf 100933) (lf 50380846) (lf 100933) (lf 100933)) (node (lf 119401) (lf 15961199501320) (lf 119401) (lf 119401)) (lf 34559353537)) (node (node (lf 30914203270) (lf 16518482026512) (lf 30914203270) (lf 30914203270)) (node (lf 28105345677) (lf 17349552955450) (lf 28105345677) (lf 28105345677)) (node (lf 34019330733) (lf 34398566420) (lf 34019330733) (lf 34019330733)) (lf 198969)))) (node (node (node (node (lf 71303) (lf 212301) (lf 71303) (lf 71303)) (node (lf 7663276553) (lf 8953892301238288) (lf 7663276553) (lf 7663276553)) (node (lf 32132404935) (lf 17349570787440) (lf 32132404935) (lf 32132404935)) (node (lf 8953355324476622) (lf 22027464740) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 5921439234722948) (lf 221565) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 10703752285147152) (lf 20426290200) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 126681) (lf 28358766612) (lf 126681) (lf 126681)) (node (lf 34022484709) (lf 34414305328) (lf 34022484709) (lf 34022484709))) (node (node (lf 10884489737) (lf 33337176122) (lf 10884489737) (lf 10884489737)) (node (lf 7664855593) (lf 25813893160) (lf 7664855593) (lf 7664855593)) (node (lf 124647) (lf 28374507580) (lf 124647) (lf 124647)) (lf 13378667733375036)) (node (node (lf 16001549) (lf 17065553489936) (lf 16001549) (lf 16001549)) (node (lf 60661447) (lf 12531129150516) (lf 60661447) (lf 60661447)) (node (lf 32407669417) (lf 14312462643212) (lf 32407669417) (lf 32407669417)) (lf 214291))) (node (node (node (lf 37032581) (lf 215387) (lf 37032581) (lf 37032581)) (node (lf 14376787499) (lf 12392631134232) (lf 14376787499) (lf 14376787499)) (node (lf 15187876369) (lf 17349552955488) (lf 15187876369) (lf 15187876369)) (node (lf 15194169905) (lf 22295896102) (lf 15194169905) (lf 15194169905))) (node (node (lf 20191755) (lf 25807586832) (lf 20191755) (lf 20191755)) (node (lf 32528492178) (lf 8458288505067544) (lf 32528492178) (lf 32528492178)) (node (lf 111257) (lf 14527770435622) (lf 111257) (lf 111257)) (node (lf 126583) (lf 34406430770) (lf 126583) (lf 126583))) (node (node (lf 4938833749578622995) (lf 28479367235) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5660817894048293914) (lf 45137978) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 62247653) (lf 16795926849616) (lf 62247653) (lf 62247653)) (lf 130687)) (node (node (lf 84517) (lf 13218336499728) (lf 84517) (lf 84517)) (node (lf 14871376267400) (lf 17478939361332) (lf 14871376267400) (lf 14871376267400)) (node (lf 65919723) (lf 19074670606) (lf 65919723) (lf 65919723)) (lf 197927))) (node (node (node (lf 18619911) (lf 202089) (lf 18619911) (lf 18619911)) (node (lf 31720821924) (lf 14176633773080) (lf 31720821924) (lf 31720821924)) (node (lf 109267) (lf 14526151952392) (lf 109267) (lf 109267)) (node (lf 17624595028176) (lf 15965226039334) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 14041896524420) (lf 25809683992) (lf 14041896524420) (lf 14041896524420)) (node (lf 15718443541) (lf 17062862831640) (lf 15718443541) (lf 15718443541)) (node (lf 17209452237978) (lf 28366627888) (lf 17209452237978) (lf 17209452237978)) (node (lf 13237654830239832) (lf 16248963387448) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 28628560517) (lf 11840188854288) (lf 28628560517) (lf 28628560517)) (node (lf 66944695) (lf 17341499861038) (lf 66944695) (lf 66944695)) (node (lf 27037223) (lf 11288260397064) (lf 27037223) (lf 27037223)) (lf 17626477223102)) (node (node (lf 85543) (lf 25807582224) (lf 85543) (lf 85543)) (node (lf 105037) (lf 27430787130) (lf 105037) (lf 105037)) (node (lf 12814822679300172) (lf 8385307883359252) (lf 12814822679300172) (lf 12814822679300172)) (lf 207153))) (node (node (node (lf 20573393543) (lf 205173) (lf 20573393543) (lf 20573393543)) (node (lf 6319525391) (lf 8878851705825304) (lf 6319525391) (lf 6319525391)) (node (lf 7755433910044820) (lf 34415122444) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16807945813) (lf 23906509872) (lf 16807945813) (lf 16807945813))) (node (node (lf 2285640201) (lf 33337202808) (lf 2285640201) (lf 2285640201)) (node (lf 8470687283) (lf 25813867560) (lf 8470687283) (lf 8470687283)) (node (lf 48719) (lf 15971285258290) (lf 48719) (lf 48719)) (node (lf 128635) (lf 34420609084) (lf 128635) (lf 128635))) (node (node (lf 5047131659050690568) (lf 6344751189086224) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 11406619796866052) (lf 34141699118) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 16270021221) (lf 34395418632) (lf 16270021221) (lf 16270021221)) (lf 17695063007424)) (node (node (lf 6587436581) (lf 7262018771392528) (lf 6587436581) (lf 6587436581)) (node (lf 8318658068976836) (lf 16520105222220) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8882986311862444) (lf 17624974026772) (lf 8882986311862444) (lf 8882986311862444)) (lf 212283)))) (node (node (node (node (lf 99979) (lf 216399) (lf 99979) (lf 99979)) (node (lf 5335924988247821320) (lf 6344752262828056) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 16383207117966) (lf 17482160586828) (lf 16383207117966) (lf 16383207117966)) (node (lf 17487022116046) (lf 15964957603876) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 19682827) (lf 215423) (lf 19682827) (lf 19682827)) (node (lf 7933290003) (lf 17475181245464) (lf 7933290003) (lf 7933290003)) (node (lf 33074291910) (lf 14527765717012) (lf 33074291910) (lf 33074291910)) (node (lf 33484556981) (lf 16386939738160) (lf 33484556981) (lf 33484556981))) (node (node (lf 28089589385) (lf 50380867) (lf 28089589385) (lf 28089589385)) (node (lf 16255315497) (lf 14041347037224) (lf 16255315497) (lf 16255315497)) (node (lf 124611) (lf 31999188028) (lf 124611) (lf 124611)) (lf 34560407285)) (node (node (lf 97434) (lf 12526286298128) (lf 97434) (lf 97434)) (node (lf 52267657) (lf 14044590282804) (lf 52267657) (lf 52267657)) (node (lf 65397481) (lf 8175849842965516) (lf 65397481) (lf 65397481)) (lf 211229))) (node (node (node (lf 39131781) (lf 213345) (lf 39131781) (lf 39131781)) (node (lf 10492234942923786) (lf 14041898588184) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 28105874065) (lf 17488603052128) (lf 28105874065) (lf 28105874065)) (node (lf 12955629020815408) (lf 16789862899750) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 23257750155) (lf 14594739316752) (lf 23257750155) (lf 23257750155)) (node (lf 7664330261) (lf 7473263518194712) (lf 7664330261) (lf 7664330261)) (node (lf 63051) (lf 28364529706) (lf 63051) (lf 63051)) (node (lf 65400563) (lf 25517652024) (lf 65400563) (lf 65400563))) (node (node (lf 14455021316243) (lf 17483252431956) (lf 14455021316243) (lf 14455021316243)) (node (lf 16793237045) (lf 27425554508) (lf 16793237045) (lf 16793237045)) (node (lf 64346853) (lf 34420663912) (lf 64346853) (lf 64346853)) (lf 13449173378055230)) (node (node (lf 5263726380768838660) (lf 8456638163871760) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 15971964258440) (lf 14594346625078) (lf 15971964258440) (lf 15971964258440)) (node (lf 62772939) (lf 16374323245070) (lf 62772939) (lf 62772939)) (lf 216361))) (node (node (node (lf 52236935) (lf 200045) (lf 52236935) (lf 52236935)) (node (lf 31720818828) (lf 17062862806040) (lf 31720818828) (lf 31720818828)) (node (lf 109141) (lf 14519710525452) (lf 109141) (lf 109141)) (node (lf 30729779) (lf 8386959566732326) (lf 30729779) (lf 30729779))) (node (node (lf 10615528967) (lf 14594741413912) (lf 10615528967) (lf 10615528967)) (node (lf 15717386773) (lf 8882974874460184) (lf 15717386773) (lf 15717386773)) (node (lf 49757) (lf 28371355696) (lf 49757) (lf 49757)) (node (lf 13237654558650424) (lf 34422185016) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 14588969297028) (lf 10464703033360) (lf 14588969297028) (lf 14588969297028)) (node (lf 67207870) (lf 17066889341998) (lf 67207870) (lf 67207870)) (node (lf 61198023) (lf 11425699351560) (lf 61198023) (lf 61198023)) (lf 34560932593)) (node (node (lf 5298136284355380230) (lf 16512031159312) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 14651005509) (lf 33873262650) (lf 14651005509) (lf 14651005509)) (node (lf 34019333805) (lf 17616115622932) (lf 34019333805) (lf 34019333805)) (lf 205107))) (node (node (node (lf 40178311) (lf 214393) (lf 40178311) (lf 40178311)) (node (lf 14910508559) (lf 7190139271932952) (lf 14910508559) (lf 14910508559)) (node (lf 45639) (lf 14523737596942) (lf 45639) (lf 45639)) (node (lf 16271067701) (lf 31165804592) (lf 16271067701) (lf 16271067701))) (node (node (lf 4464137) (lf 25200174) (lf 4464137) (lf 4464137)) (node (lf 15988452903) (lf 12392079583272) (lf 15988452903) (lf 15988452903)) (node (lf 52837) (lf 55343160) (lf 52837) (lf 52837)) (node (lf 32302651) (lf 34422185020) (lf 32302651) (lf 32302651))) (node (node (lf 56701588) (lf 11564224630800) (lf 56701588) (lf 56701588)) (node (lf 60140229) (lf 17070915889198) (lf 60140229) (lf 60140229)) (node (lf 12674084653025320) (lf 17623360262152) (lf 12674084653025320) (lf 12674084653025320)) (lf 203659)) (node (node (lf 7663276583) (lf 14587881629712) (lf 7663276583) (lf 7663276583)) (node (lf 8318657665534092) (lf 16520373657678) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 17075330639) (lf 8174203796737060) (lf 17075330639) (lf 17075330639)) (lf 198973))))) (node (node (node (node (node (lf 5639) (lf 200005) (lf 5639) (lf 5639)) (node (lf 14103629321) (lf 16512031178768) (lf 14103629321) (lf 14103629321)) (node (lf 6020685853485732934) (lf 17345812691028) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819947) (lf 15964957597732) (lf 34288819947) (lf 34288819947))) (node (node (lf 22722974341) (lf 201607) (lf 22722974341) (lf 22722974341)) (node (lf 15179472425) (lf 8738251655375896) (lf 15179472425) (lf 15179472425)) (node (lf 42519) (lf 16246153730062) (lf 42519) (lf 42519)) (node (lf 6705586425683814452) (lf 31703726128) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 4463113) (lf 26219692084) (lf 4463113) (lf 4463113)) (node (lf 5588619561848556566) (lf 25813873704) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 58987) (lf 31999188024) (lf 58987) (lf 58987)) (node (lf 66975475) (lf 17623379136592) (lf 66975475) (lf 66975475))) (node (node (lf 15480339) (lf 23123221520) (lf 15480339) (lf 15480339)) (node (lf 101959) (lf 34124382254) (lf 101959) (lf 101959)) (node (lf 63296231) (lf 11426239368204) (lf 63296231) (lf 63296231)) (lf 200969))) (node (node (node (lf 9703941) (lf 217429) (lf 9703941) (lf 9703941)) (node (lf 22726396040) (lf 7470652178059288) (lf 22726396040) (lf 22726396040)) (node (lf 15187877453) (lf 8954175500646478) (lf 15187877453) (lf 15187877453)) (node (lf 15195757105) (lf 17624978221092) (lf 15195757105) (lf 15195757105))) (node (node (lf 40705675) (lf 13422884311056) (lf 40705675) (lf 40705675)) (node (lf 5516420955041973266) (lf 16518484123672) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 31769177) (lf 14522669618212) (lf 31769177) (lf 31769177)) (node (lf 32943483573) (lf 14317562916914) (lf 32943483573) (lf 32943483573))) (node (node (lf 27955371148) (lf 34142519422) (lf 27955371148) (lf 27955371148)) (node (lf 16255308313) (lf 17339889270824) (lf 16255308313) (lf 16255308313)) (node (lf 27576869) (lf 34415148094) (lf 27576869) (lf 27576869)) (lf 34560400093)) (node (node (lf 49681) (lf 19352542224) (lf 49681) (lf 49681)) (node (lf 61190853) (lf 17343125190708) (lf 61190853) (lf 61190853)) (node (lf 120427) (lf 17624166620172) (lf 120427) (lf 120427)) (lf 205089))) (node (node (node (lf 51726981) (lf 197987) (lf 51726981) (lf 51726981)) (node (lf 31452124810) (lf 17065555587096) (lf 31452124810) (lf 31452124810)) (node (lf 54893201) (lf 14519709476872) (lf 54893201) (lf 54893201)) (node (lf 32409244369) (lf 13078997004326) (lf 32409244369) (lf 32409244369))) (node (node (lf 27560059533) (lf 17480957361168) (lf 27560059533) (lf 27560059533)) (node (lf 7126927893) (lf 8951007156935704) (lf 7126927893) (lf 7126927893)) (node (lf 113307) (lf 14526160865322) (lf 113307) (lf 113307)) (node (lf 64874167) (lf 67139640) (lf 64874167) (lf 64874167))) (node (node (lf 11422413333) (lf 17074693664880) (lf 11422413333) (lf 11422413333)) (node (lf 8471211567) (lf 34136456288) (lf 8471211567) (lf 8471211567)) (node (lf 60132005) (lf 34423809652) (lf 60132005) (lf 60132005)) (lf 34560929471)) (node (node (lf 30783394469) (lf 13218604936208) (lf 30783394469) (lf 30783394469)) (node (lf 5948486421909898250) (lf 14180665039926) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 121453) (lf 11289873106964) (lf 121453) (lf 121453)) (lf 207147))) (node (node (node (lf 70153) (lf 205711) (lf 70153) (lf 70153)) (node (lf 8468586023) (lf 13218338596888) (lf 8468586023) (lf 8468586023)) (node (lf 15725791765) (lf 28356669452) (lf 15725791765) (lf 15725791765)) (node (lf 64874163) (lf 8386135469876266) (lf 64874163) (lf 64874163))) (node (node (lf 38084231) (lf 17475181233688) (lf 38084231) (lf 38084231)) (node (lf 32930883221) (lf 12392635328552) (lf 32930883221) (lf 32930883221)) (node (lf 47693) (lf 32804497456) (lf 47693) (lf 47693)) (node (lf 33484559065) (lf 34411153468) (lf 33484559065) (lf 33484559065))) (node (node (lf 14430743) (lf 10464712994832) (lf 14430743) (lf 14430743)) (node (lf 101059) (lf 33855403054) (lf 101059) (lf 101059)) (node (lf 64868007) (lf 17614501858312) (lf 64868007) (lf 64868007)) (lf 34560406257)) (node (node (lf 31052354215) (lf 14182019800080) (lf 31052354215) (lf 31052354215)) (node (lf 5984022775292528652) (lf 33317503034) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 34020383405) (lf 13076581087252) (lf 34020383405) (lf 34020383405)) (lf 214327)))) (node (node (node (node (lf 71301) (lf 209221) (lf 71301) (lf 71301)) (node (lf 7661177353) (lf 8742236311314448) (lf 7661177353) (lf 7661177353)) (node (lf 6020685853350202382) (lf 33873262688) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288819919) (lf 12254094320676) (lf 34288819919) (lf 34288819919))) (node (node (lf 40182409) (lf 215421) (lf 40182409) (lf 40182409)) (node (lf 20905766181928) (lf 14039194301464) (lf 20905766181928) (lf 20905766181928)) (node (lf 6165082517612825622) (lf 14522665423892) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34021435093) (lf 15970863194160) (lf 34021435093) (lf 34021435093))) (node (node (lf 21242381) (lf 51216442) (lf 21242381) (lf 21242381)) (node (lf 33065624742) (lf 17339889251368) (lf 33065624742) (lf 33065624742)) (node (lf 124645) (lf 25523158076) (lf 124645) (lf 124645)) (node (lf 16809519725) (lf 17624190737512) (lf 16809519725) (lf 16809519725))) (node (node (lf 10765) (lf 14591652309008) (lf 10765) (lf 10765)) (node (lf 106183) (lf 17488603052078) (lf 106183) (lf 106183)) (node (lf 61197993) (lf 17615039779852) (lf 61197993) (lf 61197993)) (lf 199949))) (node (node (node (lf 9710085) (lf 218455) (lf 9710085) (lf 9710085)) (node (lf 31182899336) (lf 8878027072098328) (lf 31182899336) (lf 31182899336)) (node (lf 15187877393) (lf 17483234328660) (lf 15187877393) (lf 15187877393)) (node (lf 15195230801) (lf 8385585177187366) (lf 15195230801) (lf 15195230801))) (node (node (lf 53302923) (lf 13424763366416) (lf 53302923) (lf 53302923)) (node (lf 32528492723) (lf 7262019845134360) (lf 32528492723) (lf 32528492723)) (node (lf 65385173) (lf 28363485222) (lf 65385173) (lf 65385173)) (node (lf 8742593090398388) (lf 16241715607602) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 13380115) (lf 17482178690124) (lf 13380115) (lf 13380115)) (node (lf 8202774059) (lf 24204329012) (lf 8202774059) (lf 8202774059)) (node (lf 30722629) (lf 16795923703876) (lf 30722629) (lf 30722629)) (lf 17626208786652)) (node (node (lf 20003) (lf 17474107497488) (lf 20003) (lf 20003)) (node (lf 61186697) (lf 16516863017012) (lf 61186697) (lf 61186697)) (node (lf 32298539) (lf 17614503431182) (lf 32298539) (lf 32298539)) (lf 204069))) (node (node (node (lf 10228231) (lf 216423) (lf 10228231) (lf 10228231)) (node (lf 31855040141) (lf 12527360039960) (lf 31855040141) (lf 31855040141)) (node (lf 108115) (lf 14523736024072) (lf 108115) (lf 108115)) (node (lf 34557252305) (lf 34403282982) (lf 34557252305) (lf 34557252305))) (node (node (lf 7189451020506244) (lf 13424765463576) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 15719494197) (lf 8881050729097240) (lf 15719494197) (lf 15719494197)) (node (lf 128715) (lf 16383600024618) (lf 128715) (lf 128715)) (node (lf 8953906156129462) (lf 16245742149688) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 28628560531) (lf 17488084270200) (lf 28628560531) (lf 28628560531)) (node (lf 50691767) (lf 14592710305838) (lf 50691767) (lf 50691767)) (node (lf 27577895) (lf 9776431897608) (lf 27577895) (lf 27577895)) (lf 34290392767)) (node (node (lf 15691170269828) (lf 8738250581634064) (lf 15691170269828) (lf 15691170269828)) (node (lf 61710027) (lf 17341768319030) (lf 61710027) (lf 61710027)) (node (lf 15195228749) (lf 7329776712829972) (lf 15195228749) (lf 15195228749)) (lf 198961))) (node (node (node (lf 9291426234108932) (lf 218023) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14914708015) (lf 12389932099608) (lf 14914708015) (lf 14914708015)) (node (lf 32941386437) (lf 15971275296780) (lf 32941386437) (lf 32941386437)) (node (lf 16808995443) (lf 16240641865770) (lf 16808995443) (lf 16808995443))) (node (node (lf 54337159) (lf 26216546344) (lf 54337159) (lf 54337159)) (node (lf 32796664980) (lf 23129538600) (lf 32796664980) (lf 32796664980)) (node (lf 66435789) (lf 28366633010) (lf 66435789) (lf 66435789)) (node (lf 17144231350488) (lf 34414305340) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14955029) (lf 8947295231422480) (lf 14955029) (lf 14955029)) (node (lf 13578312261) (lf 32262643758) (lf 13578312261) (lf 13578312261)) (node (lf 16270021223) (lf 34395414536) (lf 16270021223) (lf 16270021223)) (lf 17695063011568)) (node (node (lf 15829951401606) (lf 17068237844496) (lf 15829951401606) (lf 15829951401606)) (node (lf 29717011085) (lf 17488066179130) (lf 29717011085) (lf 29717011085)) (node (lf 31869737645) (lf 8386957150813204) (lf 31869737645) (lf 31869737645)) (lf 201017)))) (node (node (node (node (lf 75399) (lf 216397) (lf 75399) (lf 75399)) (node (lf 14107828777) (lf 8954167179147280) (lf 14107828777) (lf 14107828777)) (node (lf 32132404879) (lf 17350644529272) (lf 32132404879) (lf 32132404879)) (node (lf 17487022118118) (lf 15964957601828) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 3938827) (lf 210303) (lf 3938827) (lf 3938827)) (node (lf 20905766178832) (lf 16513104901144) (lf 20905766178832) (lf 20905766178832)) (node (lf 108231) (lf 19886012436) (lf 108231) (lf 108231)) (node (lf 34022484693) (lf 16248963387440) (lf 34022484693) (lf 34022484693))) (node (node (lf 21258769) (lf 33874049082) (lf 21258769) (lf 21258769)) (node (lf 7664855577) (lf 16518488317992) (lf 7664855577) (lf 7664855577)) (node (lf 118467) (lf 31193878588) (lf 118467) (lf 118467)) (lf 13378667733366844)) (node (node (lf 9998691924977676) (lf 17340431398928) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 54365831) (lf 8949361647578164) (lf 54365831) (lf 54365831)) (node (lf 65393381) (lf 16236615331852) (lf 65393381) (lf 65393381)) (lf 213273))) (node (node (node (lf 39129733) (lf 218459) (lf 39129733) (lf 39129733)) (node (lf 10488934797427722) (lf 12530070088728) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 15192072721) (lf 17486992433248) (lf 15192072721) (lf 15192072721)) (node (lf 12955629021876304) (lf 15965226033190) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 20193805) (lf 26222862352) (lf 20193805) (lf 20193805)) (node (lf 92725) (lf 8739763483875352) (lf 92725) (lf 92725)) (node (lf 65385113) (lf 15971282112550) (lf 65385113) (lf 65385113)) (node (lf 33354359) (lf 8386961177345074) (lf 33354359) (lf 33354359))) (node (node (lf 40708755) (lf 28505325652) (lf 40708755) (lf 40708755)) (node (lf 5660817894048289818) (lf 32257400890) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 64344805) (lf 34415157328) (lf 64344805) (lf 64344805)) (lf 13449173917031518)) (node (node (lf 10277415441155076) (lf 7190000759236624) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 15970887895176) (lf 25817543734) (lf 15970887895176) (lf 15970887895176)) (node (lf 62248651) (lf 12251141530638) (lf 62248651) (lf 62248651)) (lf 200999))) (node (node (node (lf 18632199) (lf 207209) (lf 18632199) (lf 18632199)) (node (lf 16241060825228) (lf 14588952206360) (lf 16241060825228) (lf 16241060825228)) (node (lf 108227) (lf 16246152157192) (lf 108227) (lf 108227)) (node (lf 17624595026128) (lf 16240104994854) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 73231) (lf 26222866456) (lf 73231) (lf 73231)) (node (lf 8201194005) (lf 17337741787160) (lf 8201194005) (lf 8201194005)) (node (lf 25475669) (lf 55341104) (lf 25475669) (lf 25475669)) (node (lf 13237654830239800) (lf 16386402865208) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 28635902613) (lf 10464699887632) (lf 28635902613) (lf 28635902613)) (node (lf 34141732534) (lf 24442858542) (lf 34141732534) (lf 34141732534)) (node (lf 6453313995429153830) (lf 11288263542792) (lf 6453313995429153830) (lf 6453313995429153830)) (lf 17626476174526)) (node (node (lf 7394316839) (lf 14175560037392) (lf 7394316839) (lf 7394316839)) (node (lf 10891859525) (lf 28504533050) (lf 10891859525) (lf 10891859525)) (node (lf 12815647313021004) (lf 12251945788436) (lf 12815647313021004) (lf 12815647313021004)) (lf 197939))) (node (node (node (lf 22720877191) (lf 203659) (lf 22720877191) (lf 22720877191)) (node (lf 14910510631) (lf 8949220450527256) (lf 14910510631) (lf 14910510631)) (node (lf 8600134121530516) (lf 14519711049742) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16808995429) (lf 16379155080240) (lf 16808995429) (lf 16808995429))) (node (node (lf 4464141) (lf 51147822) (lf 4464141) (lf 4464141)) (node (lf 7664854567) (lf 22573767720) (lf 7664854567) (lf 7664854567)) (node (lf 65119) (lf 16246163167282) (lf 65119) (lf 65119)) (node (lf 33356411) (lf 16386939738172) (lf 33356411) (lf 33356411))) (node (node (lf 29165431433) (lf 6415119933788176) (lf 29165431433) (lf 29165431433)) (node (lf 55941829) (lf 27405621294) (lf 55941829) (lf 55941829)) (node (lf 16267921961) (lf 15961199507464) (lf 16267921961) (lf 16267921961)) (lf 17695061958848)) (node (node (lf 7661178405) (lf 7473125005498384) (lf 7661178405) (lf 7661178405)) (node (lf 7754883078391948) (lf 17344738949196) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 8460567284127916) (lf 11429457447972) (lf 8460567284127916) (lf 8460567284127916)) (lf 215355)))) (node (node (node (node (lf 99987) (lf 221519) (lf 99987) (lf 99987)) (node (lf 22726658697) (lf 11565288411160) (lf 22726658697) (lf 22726658697)) (node (lf 16383207115918) (lf 14596203128910) (lf 16383207115918) (lf 16383207115918)) (node (lf 17486886587598) (lf 16239836559396) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 37558923) (lf 217471) (lf 37558923) (lf 37558923)) (node (lf 15450533427) (lf 14044582942744) (lf 15450533427) (lf 15450533427)) (node (lf 111193) (lf 15971277393940) (lf 111193) (lf 111193)) (node (lf 33484548789) (lf 34421659696) (lf 33484548789) (lf 33484548789))) (node (node (lf 28089588361) (lf 51216480) (lf 28089588361) (lf 28089588361)) (node (lf 16255315481) (lf 14178785991720) (lf 16255315481) (lf 16255315481)) (node (lf 16661580728514) (lf 32804497468) (lf 16661580728514) (lf 16661580728514)) (lf 34560407277)) (node (node (lf 97422) (lf 19342580752) (lf 97422) (lf 97422)) (node (lf 61186759) (lf 14594346100788) (lf 61186759) (lf 61186759)) (node (lf 33483510441) (lf 8316587332369420) (lf 33483510441) (lf 33483510441)) (lf 212253))) (node (node (node (lf 43326085) (lf 215393) (lf 43326085) (lf 43326085)) (node (lf 5372024291182003210) (lf 14179337542680) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 63283919) (lf 8883536441438320) (lf 63283919) (lf 63283919)) (node (lf 12955628752379952) (lf 34403278886) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 27552717451) (lf 26210254864) (lf 27552717451) (lf 27552717451)) (node (lf 15718443571) (lf 14176638508056) (lf 15718443571) (lf 15718443571)) (node (lf 6237280849675981850) (lf 14523744937002) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66974455) (lf 31165806648) (lf 66974455) (lf 66974455))) (node (node (lf 76309) (lf 32263430240) (lf 76309) (lf 76309)) (node (lf 32799291) (lf 28499296340) (lf 32799291) (lf 32799291)) (node (lf 62245573) (lf 16386966215788) (lf 62245573) (lf 62245573)) (lf 6885977045520137278)) (node (node (lf 24338846373) (lf 8738113142679568) (lf 24338846373) (lf 24338846373)) (node (lf 104011) (lf 25817563190) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 16236883769358) (lf 62772907) (lf 62772907)) (lf 197931))) (node (node (node (lf 43851399) (lf 203117) (lf 43851399) (lf 43851399)) (node (lf 6589011495) (lf 17337741761560) (lf 6589011495) (lf 6589011495)) (node (lf 15726848581) (lf 14522126453772) (lf 15726848581) (lf 15726848581)) (node (lf 32302643) (lf 17617730960422) (lf 32302643) (lf 32302643))) (node (node (lf 9502943711335430) (lf 26212352024) (lf 9502943711335430) (lf 9502943711335430)) (node (lf 5550549658663143444) (lf 8953343619162136) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 24422989) (lf 28374507568) (lf 24422989) (lf 24422989)) (node (lf 34559356661) (lf 34423760952) (lf 34559356661) (lf 34559356661))) (node (node (lf 14592728181394) (lf 13214578389008) (lf 14592728181394) (lf 14592728181394)) (node (lf 67207870) (lf 17341768297518) (lf 67207870) (lf 67207870)) (node (lf 61197991) (lf 11425701448712) (lf 61197991) (lf 61197991)) (lf 34560932545)) (node (node (lf 5299825684777029154) (lf 17061789070352) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 10891856397) (lf 34141699130) (lf 10891856397) (lf 10891856397)) (node (lf 31871310509) (lf 19879981076) (lf 31871310509) (lf 31871310509)) (lf 212277))) (node (node (node (lf 44372615) (lf 215971) (lf 44372615) (lf 44372615)) (node (lf 5444222897855681574) (lf 7260508016634904) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 61017) (lf 28357193742) (lf 61017) (lf 61017)) (node (lf 16271059509) (lf 31703724080) (lf 16271059509) (lf 16271059509))) (node (node (lf 6581132809) (lf 51167278) (lf 6581132809) (lf 6581132809)) (node (lf 5586648824694721558) (lf 8738116363905064) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 54885) (lf 28371355704) (lf 54885) (lf 54885)) (node (lf 32298555) (lf 34423760956) (lf 32298555) (lf 32298555))) (node (node (lf 29031213192) (lf 8455813530144784) (lf 29031213192) (lf 29031213192)) (node (lf 55937669) (lf 17345794844718) (lf 55937669) (lf 55937669)) (node (lf 12674634408839208) (lf 9776968768524) (lf 12674634408839208) (lf 12674634408839208)) (lf 205711)) (node (node (lf 6587436553) (lf 8458837187143696) (lf 6587436553) (lf 6587436553)) (node (lf 8318658068973708) (lf 17482446339150) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17075330607) (lf 8385310030842916) (lf 17075330607) (lf 17075330607)) (lf 203069))))) (node (node (node (node (node (lf 9739) (lf 202053) (lf 9739) (lf 9739)) (node (lf 7663276581) (lf 17061789089808) (lf 7663276581) (lf 7663276581)) (node (lf 6020121941324106766) (lf 17483251645524) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409245391) (lf 16377276031012) (lf 32409245391) (lf 32409245391))) (node (node (lf 40178309) (lf 211325) (lf 40178309) (lf 40178309)) (node (lf 15179472401) (lf 8878989144779800) (lf 15179472401) (lf 15179472401)) (node (lf 60999) (lf 16795909548046) (lf 60999) (lf 60999)) (node (lf 34022484723) (lf 31972685872) (lf 34022484723) (lf 34022484723))) (node (node (lf 6581131785) (lf 16518894116916) (lf 6581131785) (lf 6581131785)) (node (lf 25683650215) (lf 14591099696168) (lf 25683650215) (lf 25683650215)) (node (lf 6381115388755739682) (lf 32804497464) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 66975467) (lf 8390126299830352) (lf 66975467) (lf 66975467))) (node (node (lf 79507) (lf 12392629037072) (lf 79507) (lf 79507)) (node (lf 27041351) (lf 17349552955438) (lf 27041351) (lf 27041351)) (node (lf 32407670441) (lf 6696456936770572) (lf 32407670441) (lf 32407670441)) (lf 201993))) (node (node (node (lf 18092549) (lf 218453) (lf 18092549) (lf 18092549)) (node (lf 31182900388) (lf 11565298372632) (lf 31182900388) (lf 31182900388)) (node (lf 10892384785) (lf 16521157984340) (lf 10892384785) (lf 10892384785)) (node (lf 15195755089) (lf 11704603792422) (lf 15195755089) (lf 15195755089))) (node (node (lf 44899979) (lf 26217619472) (lf 44899979) (lf 44899979)) (node (lf 24609384083) (lf 17068239941656) (lf 24609384083) (lf 24609384083)) (node (lf 25473561) (lf 14522670142502) (lf 25473561) (lf 25473561)) (node (lf 8883537143515348) (lf 16791473516594) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 27955371144) (lf 27431583820) (lf 27955371144) (lf 27955371144)) (node (lf 10981448363298840) (lf 17477328748584) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 30726757) (lf 14527778299972) (lf 30726757) (lf 30726757)) (lf 9024618900871388)) (node (node (lf 25440785) (lf 16512031153168) (lf 25440785) (lf 25440785)) (node (lf 56986249) (lf 14042957649972) (lf 56986249) (lf 56986249)) (node (lf 29153899) (lf 11426506755086) (lf 29153899) (lf 29153899)) (lf 198949))) (node (node (node (lf 6907426824589445) (lf 202083) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 61429386) (lf 17340433496088) (lf 61429386) (lf 61429386)) (node (lf 32401365649) (lf 14522125405192) (lf 32401365649) (lf 32401365649)) (node (lf 34557255377) (lf 14315952304166) (lf 34557255377) (lf 34557255377))) (node (node (lf 27560057477) (lf 26217623576) (lf 27560057477) (lf 27560057477)) (node (lf 15717393957) (lf 14588955371544) (lf 15717393957) (lf 15717393957)) (node (lf 108235) (lf 14527771484202) (lf 108235) (lf 108235)) (node (lf 66973415) (lf 14319173532728) (lf 66973415) (lf 66973415))) (node (node (lf 22292997) (lf 17349571573872) (lf 22292997) (lf 22292997)) (node (lf 17062196791) (lf 12531118139438) (lf 17062196791) (lf 17062196791)) (node (lf 118375) (lf 5005819820644360) (lf 118375) (lf 118375)) (lf 34560925375)) (node (node (lf 24338844293) (lf 7471613176998928) (lf 24338844293) (lf 24338844293)) (node (lf 54368971) (lf 14592981903414) (lf 54368971) (lf 54368971)) (node (lf 16806894187) (lf 11289874155540) (lf 16806894187) (lf 16806894187)) (lf 208171))) (node (node (node (lf 4757210232804084740) (lf 211313) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6589009423) (lf 7190001832978456) (lf 6589009423) (lf 6589009423)) (node (lf 6128983214411523140) (lf 28356671500) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65922739) (lf 22832771114) (lf 65922739) (lf 65922739))) (node (node (lf 27821153927) (lf 17475181250072) (lf 27821153927) (lf 27821153927)) (node (lf 32930876053) (lf 12530074283048) (lf 32930876053) (lf 32930876053)) (node (lf 64093) (lf 67216944) (lf 64093) (lf 64093)) (node (lf 9024343486091480) (lf 15970863194172) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 14429703) (lf 8454714018508816) (lf 14429703) (lf 14429703)) (node (lf 102083) (lf 27699223598) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 18268315656) (lf 60657319) (lf 60657319)) (lf 34560406209)) (node (node (lf 24471752326) (lf 14594336663568) (lf 24471752326) (lf 24471752326)) (node (lf 5984586550283113484) (lf 33855422522) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32408705709) (lf 16237689075732) (lf 32408705709) (lf 32408705709)) (lf 219447)))) (node (node (node (node (lf 75397) (lf 197963) (lf 75397) (lf 75397)) (node (lf 14107824677) (lf 8953342545420304) (lf 14107824677) (lf 14107824677)) (node (lf 32132931271) (lf 34141699168) (lf 32132931271) (lf 32132931271)) (node (lf 34288293583) (lf 8597240898675748) (lf 34288293583) (lf 34288293583))) (node (node (lf 44376713) (lf 217469) (lf 44376713) (lf 44376713)) (node (lf 10703752285147152) (lf 14176633779224) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 111315) (lf 28358762516) (lf 111315) (lf 111315)) (node (lf 34021435061) (lf 16245742149680) (lf 34021435061) (lf 34021435061))) (node (node (lf 10884489741) (lf 27431573562) (lf 10884489741) (lf 10884489741)) (node (lf 33067462310) (lf 14044587137064) (lf 33067462310) (lf 33067462310)) (node (lf 117443) (lf 26328467516) (lf 117443) (lf 117443)) (node (lf 16807942717) (lf 17624191786092) (lf 16807942717) (lf 16807942717))) (node (node (lf 31253) (lf 23123247120) (lf 31253) (lf 31253)) (node (lf 118471) (lf 12531119189044) (lf 118471) (lf 118471)) (node (lf 33483510501) (lf 18805186572) (lf 33483510501) (lf 33483510501)) (lf 197903))) (node (node (node (lf 18098693) (lf 210267) (lf 18098693) (lf 18098693)) (node (lf 87595) (lf 8948395816800280) (lf 87595) (lf 87595)) (node (lf 15192072781) (lf 8954176305952852) (lf 15192072781) (lf 15192072781)) (node (lf 15195230769) (lf 12254360133670) (lf 15195230769) (lf 15195230769))) (node (node (lf 7118946179815563) (lf 26210235408) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16654588274322) (lf 7473126079240216) (lf 16654588274322) (lf 16654588274322)) (node (lf 56994457) (lf 28363487270) (lf 56994457) (lf 56994457)) (node (lf 8883330578753716) (lf 16379155085362) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 13381139) (lf 27700019278) (lf 13381139) (lf 13381139)) (node (lf 16524801587) (lf 24472764470) (lf 16524801587) (lf 16524801587)) (node (lf 30722597) (lf 34415151172) (lf 30722597) (lf 30722597)) (lf 17419646130396)) (node (node (lf 22051) (lf 6415944567515152) (lf 22051) (lf 22051)) (node (lf 61190793) (lf 17066620928052) (lf 61190793) (lf 61190793)) (node (lf 28087851) (lf 11701385712654) (lf 28087851) (lf 28087851)) (lf 207141))) (node (node (node (lf 6036999) (lf 199017) (lf 6036999) (lf 6036999)) (node (lf 31855037069) (lf 20416322584) (lf 31855037069) (lf 31855037069)) (node (lf 43603) (lf 28355620872) (lf 43603) (lf 43603)) (node (lf 17624595028200) (lf 13078997006374) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 14041896524426) (lf 26212332568) (lf 14041896524426) (lf 14041896524426)) (node (lf 7664323093) (lf 8951419473799192) (lf 7664323093) (lf 7664323093)) (node (lf 104091) (lf 16795916888106) (lf 104091) (lf 104091)) (node (lf 127609) (lf 16383181627448) (lf 127609) (lf 127609))) (node (node (lf 28635900563) (lf 17488621141116) (lf 28635900563) (lf 28635900563)) (node (lf 34276212407) (lf 24184383534) (lf 34276212407) (lf 34276212407)) (node (lf 29150759) (lf 10188751906824) (lf 29150759) (lf 29150759)) (lf 17626477227246)) (node (node (lf 15692244011652) (lf 8878988071037968) (lf 15692244011652) (lf 15692244011652)) (node (lf 54367883) (lf 17479207796790) (lf 54367883) (lf 54367883)) (node (lf 16806894157) (lf 8174201649253396) (lf 16806894157) (lf 16806894157)) (lf 201009))) (node (node (node (lf 9291426235945478) (lf 199029) (lf 9291426235945478) (lf 9291426235945478)) (node (lf 14911036943) (lf 8456639237613592) (lf 14911036943) (lf 14911036943)) (node (lf 32939281045) (lf 16246153205772) (lf 32939281045) (lf 32939281045)) (node (lf 16271074901) (lf 16378081343530) (lf 16271074901) (lf 16271074901))) (node (node (lf 14175577117830) (lf 16518890971176) (lf 14175577117830) (lf 14175577117830)) (node (lf 32796657812) (lf 17065559781416) (lf 32796657812) (lf 32796657812)) (node (lf 33880910028) (lf 14526162962482) (lf 33880910028) (lf 33880910028)) (node (lf 17625670865112) (lf 16248963387452) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 7656974857) (lf 11842336346128) (lf 7656974857) (lf 7656974857)) (node (lf 11428727301) (lf 33336389678) (lf 11428727301) (lf 11428727301)) (node (lf 15194181161) (lf 18269368328) (lf 15194181161) (lf 15194181161)) (lf 9059872261923008)) (node (node (lf 30917873286) (lf 17343115753488) (lf 30917873286) (lf 30917873286)) (node (lf 31864494733) (lf 14183642995788) (lf 31864494733) (lf 31864494733)) (node (lf 34019318445) (lf 8598063384919060) (lf 34019318445) (lf 34019318445)) (lf 205113)))) (node (node (node (node (lf 99975) (lf 210255) (lf 99975) (lf 99975)) (node (lf 14105727497) (lf 11842338443288) (lf 14105727497) (lf 14105727497)) (node (lf 16383207118022) (lf 14595934693452) (lf 16383207118022) (lf 16383207118022)) (node (lf 16524813913294) (lf 16789594468388) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 11278859) (lf 211867) (lf 11278859) (lf 11278859)) (node (lf 91699) (lf 17062862812184) (lf 91699) (lf 91699)) (node (lf 126675) (lf 28358768660) (lf 126675) (lf 126675)) (node (lf 34022484661) (lf 16386402865200) (lf 34022484661) (lf 34022484661))) (node (node (lf 19499129481) (lf 34142485562) (lf 19499129481) (lf 19499129481)) (node (lf 16255315509) (lf 17068244135976) (lf 16255315509) (lf 16255315509)) (node (lf 124651) (lf 31703737916) (lf 124651) (lf 124651)) (lf 13378667731269692)) (node (node (lf 50149007) (lf 17477870353424) (lf 50149007) (lf 50149007)) (node (lf 54890181) (lf 25817019444) (lf 54890181) (lf 54890181)) (node (lf 33481411241) (lf 16236615333900) (lf 33481411241) (lf 33481411241)) (lf 214297))) (node (node (node (lf 43324037) (lf 207763) (lf 43324037) (lf 43324037)) (node (lf 10492234943714850) (lf 23125324824) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 54894285) (lf 17350626701408) (lf 54894285) (lf 54894285)) (node (lf 12955629021876272) (lf 16240104988710) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 20191749) (lf 14044983498768) (lf 20191749) (lf 20191749)) (node (lf 8202250803) (lf 8880500973279256) (lf 8202250803) (lf 8202250803)) (node (lf 63069) (lf 16246160021542) (lf 63069) (lf 63069)) (node (lf 31780407) (lf 8390122273298482) (lf 31780407) (lf 31780407))) (node (node (lf 47000211) (lf 16521179750484) (lf 47000211) (lf 47000211)) (node (lf 5660817893911712794) (lf 34136456250) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 61196997) (lf 16248990390376) (lf 61196997) (lf 61196997)) (lf 13449173917023294)) (node (node (lf 10280715587439138) (lf 7471475738044432) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 15971961637000) (lf 24452822070) (lf 15971961637000) (lf 15971961637000)) (node (lf 62248619) (lf 8386131711779854) (lf 62248619) (lf 62248619)) (lf 202023))) (node (node (node (lf 37556871) (lf 209257) (lf 37556871) (lf 37556871)) (node (lf 31720821900) (lf 20426284056) (lf 31720821900) (lf 31720821900)) (node (lf 124627) (lf 16795907975176) (lf 124627) (lf 124627)) (node (lf 17624594501840) (lf 16377544472614) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 10615529999) (lf 14044985595928) (lf 10615529999) (lf 10615529999)) (node (lf 15719492133) (lf 17475181264920) (lf 15719492133) (lf 15719492133)) (node (lf 25475661) (lf 21788720) (lf 25475661) (lf 25475661)) (node (lf 13237654830231608) (lf 34420609080) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 28635900549) (lf 6343651677450256) (lf 28635900549) (lf 28635900549)) (node (lf 99006) (lf 25817541678) (lf 99006) (lf 99006)) (node (lf 62771943) (lf 8174062599686152) (lf 62771943) (lf 62771943)) (lf 17557085609150)) (node (node (lf 7392742919) (lf 14587878470672) (lf 7392742919) (lf 7392742919)) (node (lf 14651005515) (lf 50380858) (lf 14651005515) (lf 14651005515)) (node (lf 34020383467) (lf 12251946837012) (lf 34020383467) (lf 34020383467)) (lf 199987))) (node (node (node (lf 38081159) (lf 211321) (lf 38081159) (lf 38081159)) (node (lf 14910510607) (lf 12527361092632) (lf 14910510607) (lf 14910510607)) (node (lf 8599858840176788) (lf 14522663851022) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16808995413) (lf 15757360) (lf 16808995413) (lf 16808995413))) (node (node (lf 6581132813) (lf 51216430) (lf 6581132813) (lf 6581132813)) (node (lf 15986880051) (lf 16515252378664) (lf 15986880051) (lf 15986880051)) (node (lf 25473617) (lf 16383602121778) (lf 25473617) (lf 25473617)) (node (lf 32831035) (lf 16799258171452) (lf 32831035) (lf 32831035))) (node (node (lf 40183944) (lf 11564214669328) (lf 40183944) (lf 40183944)) (node (lf 60136133) (lf 17344989535278) (lf 60136133) (lf 60136133)) (node (lf 16270021161) (lf 16236078462984) (lf 16270021161) (lf 16270021161)) (lf 17694793523392)) (node (node (lf 5513169417) (lf 7473262444452880) (lf 5513169417) (lf 5513169417)) (node (lf 8317833031813260) (lf 14596228294734) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 122479) (lf 11429459545124) (lf 122479) (lf 122479)) (lf 219451)))) (node (node (node (node (lf 13351210519684) (lf 211285) (lf 13351210519684) (lf 13351210519684)) (node (lf 31317118629) (lf 13216727978008) (lf 31317118629) (lf 31317118629)) (node (lf 16383071587470) (lf 16520352677966) (lf 16383071587470) (lf 16383071587470)) (node (lf 123505) (lf 16789594470436) (lf 123505) (lf 123505))) (node (node (lf 40704651) (lf 219519) (lf 40704651) (lf 40704651)) (node (lf 5514450355327091730) (lf 14182021897240) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 25473621) (lf 16246155302932) (lf 25473621) (lf 25473621)) (node (lf 34021427925) (lf 16799526607920) (lf 34021427925) (lf 34021427925))) (node (node (lf 19498866824) (lf 32262643747) (lf 19498866824) (lf 19498866824)) (node (lf 7664325145) (lf 14591102855208) (lf 7664325145) (lf 7664325145)) (node (lf 28627557) (lf 67151420) (lf 28627557) (lf 28627557)) (lf 34023009005)) (node (node (lf 49886350) (lf 25807576080) (lf 49886350) (lf 49886350)) (node (lf 61181577) (lf 25817038900) (lf 61181577) (lf 61181577)) (node (lf 63296169) (lf 8386956077071372) (lf 63296169) (lf 63296169)) (lf 217373))) (node (node (node (lf 51714693) (lf 217441) (lf 51714693) (lf 51714693)) (node (lf 45176458) (lf 14591654406168) (lf 45176458) (lf 45176458)) (node (lf 54894225) (lf 55361072) (lf 54894225) (lf 54894225)) (node (lf 32409246441) (lf 12254362756134) (lf 32409246441) (lf 32409246441))) (node (node (lf 27560057483) (lf 16518884679696) (lf 27560057483) (lf 27560057483)) (node (lf 8201201189) (lf 8458425944022040) (lf 8201201189) (lf 8201201189)) (node (lf 113363) (lf 28364533802) (lf 113363) (lf 113363)) (node (lf 65400551) (lf 31703726136) (lf 65400551) (lf 65400551))) (node (node (lf 22293011) (lf 33337176160) (lf 22293011) (lf 22293011)) (node (lf 32799285) (lf 32257400928) (lf 32799285) (lf 32799285)) (node (lf 62245541) (lf 16386939738207) (lf 62245541) (lf 62245541)) (lf 34560931567)) (node (node (lf 23264053893) (lf 8878850632083472) (lf 23264053893) (lf 23264053893)) (node (lf 20748875) (lf 17068247806006) (lf 20748875) (lf 20748875)) (node (lf 65918635) (lf 16374323247118) (lf 65918635) (lf 65918635)) (lf 199979))) (node (node (node (lf 52240007) (lf 207213) (lf 52240007) (lf 52240007)) (node (lf 8468586027) (lf 17475181239320) (lf 8468586027) (lf 8468586027)) (node (lf 11967695381) (lf 14522663326732) (lf 11967695381) (lf 11967695381)) (node (lf 64875251) (lf 17620146888742) (lf 64875251) (lf 64875251))) (node (node (lf 4866635141830415366) (lf 16518886776856) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5552520258781471764) (lf 8883524630278168) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32815701) (lf 31193878576) (lf 32815701) (lf 32815701)) (node (lf 33485089513) (lf 16243326221372) (lf 33485089513) (lf 33485089513))) (node (node (lf 7471476828873860) (lf 7188076613873680) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 131265) (lf 50361390) (lf 131265) (lf 131265)) (node (lf 64872167) (lf 11425702497288) (lf 64872167) (lf 64872167)) (lf 34560930545)) (node (node (lf 5299825134215644166) (lf 17336668025872) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14651005453) (lf 27405621306) (lf 14651005453) (lf 14651005453)) (node (lf 34020383461) (lf 16375128551444) (lf 34020383461) (lf 34020383461)) (lf 219445))) (node (node (node (lf 20573393541) (lf 217465) (lf 20573393541) (lf 20573393541)) (node (lf 5444222897855679502) (lf 7471614250740760) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 45591) (lf 28357195790) (lf 45591) (lf 45591)) (node (lf 16807938645) (lf 31972683824) (lf 16807938645) (lf 16807938645))) (node (node (lf 12853775) (lf 32263430190) (lf 12853775) (lf 12853775)) (node (lf 5588619561984091174) (lf 13218611227688) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 58981) (lf 28374507576) (lf 58981) (lf 58981)) (node (lf 66976507) (lf 17624179727422) (lf 66976507) (lf 66976507))) (node (node (lf 56701576) (lf 8737288508952592) (lf 56701576) (lf 56701576)) (node (lf 30791801541) (lf 32241664046) (lf 30791801541) (lf 30791801541)) (node (lf 12674635349150760) (lf 9776970865676) (lf 12674635349150760) (lf 12674635349150760)) (lf 206083)) (node (node (lf 14105727527) (lf 8740312165951504) (lf 14105727527) (lf 14105727527)) (node (lf 106063) (lf 28504539220) (lf 106063) (lf 106063)) (node (lf 15195741743) (lf 17614509198372) (lf 15195741743) (lf 15195741743)) (lf 209815))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71a84327964f974008f9583dc3aa18160f321e9e6183bc4fe83ad13a3e4d0da3e454730d19471839cdae834e0d244460e35728dad837c2ae0a7803d836c9d639760d71e389a5575c9be57560d344590f1833cf424219121575cdea35a889e2508cee57560cb37b8cf2831c67638a5e473649e45830c95e0bd5e473ae9e4582fc89e33b88d5820c98a0cd55db0469e81575c8d6410904e445908643c91324488da639a8c4238855cb2c090f150bc0fe039803d4b7ced21af51d757595da572a0260c3869a0ce91d60d1834a50b92de072a08203f82ee0bf82a22498616187856228983d582ec2fe0bd806a8215fef35a9fed82dc9660bd60b3180a0af199a0ab3f1a0a74458fe53f0d12e3f060a380290ed414d12e4148919827cd863638a3923ac95e23a609b44e903743690357f7cbc622387f1791cdfe3a855e335189d639555df35b862e79155d325095cf273889e33b8e2a0c788d5572d5ca5768346259942d572d5d657695ce57295e21a891d60d1834a50b92de0cd833a7eb830e072803e03f82fd572d5da27a9fde5778d6e47583460d2942e4b795d237c868e39b91324458fe682595ca808c2f60bf806a0a5a021825c53279460930aa88e9823c1d2799483b2208839822cd82375607f2eb8e063935fdf81f9fdd821c69a82080ae0ce60831a6a0267eb830e00f47ef227893e27c88d221086d61fb607f25a82fe576834a04692dd81ec9d623a60772688e553f2d0fa3f24f2f43e8f2d81ccd7e35d8a39438d0ea438606f306882d81ac6a23a8a0672688335818ce0e3828a39817c8ae3828cd1816c4ee74360570748831814c8a627488e9813c8a623a604b1ba88e1811c8a623850834219081810c26e155603f1c889357f4cb1e7f460333458d3628e4d0f3af8d7a3438d2637fa03180ecec280dc6a21ad60333a7a02f3028c1228e602b18a8601809c69a0cd6023039a01f00fa01b0c481c20cc4fd34008fd1805c9622cd8ddd804dfe6410600f41ca00b44b9129801cb3632b60032768bc63965fff1c687717fed1164445ff74469ff223550474118e2a43e91197fcd0fa4115fef27a8dea7ef8e6e7fad1127f9d11644c4f2b41091163ca5fe31a88ea17f7d42e0d195d97f6c96a0bd5fd72ab8e9d79ede7a4445fd335e8b0628e8e0e3028e9d7f3c8a634c8b7228e5fcb3438d2628e4f3b4458f397f1d08242191017f0cd921855fbf37a8e297eecd7a7edcd3a7ecc95a3755faf0c483350dcc0620dc5fab27486ea2394f670358f073d991063c14acf2b38aca24d5fa72de8c297e8cd923a85f3f2b39f3d7e7ca2e09c85617e6c0b20f54f334218f317e5ca662d15f9329a8b457bcdef23d45f2f2ae9f2d069c156269419f067801a0695f8f25889357e2c96a0be5ecf2b18b7a7b383dd7e1ca823545f832d584ee04c84717dfc34a5135f7b0d192f57ddcaae30a5f7309b85ca7af5f6f04c84e611c5f6b3609f672588b42376501741b90157d8deea3d35f5f1c787717d6cb522ea5f571c8803d7d4c6c223286e57d3ca2228b83de00a85657d2c02600c83de28985657d1c95624d5f4302188de0b05f3f03083d97a2c0867a25f3b33185597cdc556156802a28983dd378ce8e3b84dd3374892637850a743a90a57cccac67cbc0ba0f75f2b28b8c297c9cb7a1205f233b386b17c7c1ee1455f1b3d991067c5cf9a1455f1329f8be57c3cb7e2695f0b7b685251c1c6ca1f887053eac95623a4e634418fa9394ce522618e617c1c6ca1c15f0303089357bfce8e30a5efb2ab8b45439d0ca4395ef702e83d53c6cf1a7bcd10a3e75eef0538c35430c3ce0f48026288848d3c0cf024305eeb4418f657b9c08a2a2839d3dbcaae3718b453bdcef63db50972838f024254f4b4328f497b8c0822a183a12dacb5211b4b672d98b6a2695edf1469edb3d991063e65ed73da8f7f4428f7d3edc25a14f4efb3be8fb57b4ce8e3ba448b2db84893ded1063de4faf4428fad7b3c02612147fb1fe89821fb5ecb2598771403d0ea4035ec70228a8a0e65ec301e81913d5d0ea3d55ebf3318561423cef64238a0d7aec35e02884e60ef5eb733185c63565eb318d864a53c5eaf7868da276d5eab0268a9a0ef5ea70539ea32db848d1d2c74a1cc89357a7cb7a30b5e9b1598a2e1235e977a58c663189da57a5dcf63169cf97a4cbd20cf9e8f0c4803d1ddc71e1c883dd1dac77624887697a2c6ca2378a821c14b773a28ee92dccb762dc89a57a1c9660be5e8325982fd79fd0762c0d1164104aff2c089f62bf5e7b445907579dc77e1f25e731e7883d79bc9363a489a579ac2aa0be5e671c6878e21b8831798c71a20e5e5f1e387e5796dab66b384066b54c372de848d30ccc362888c31795c96a0bf5e530c186721995e4f2d48ba12f4c30e0cf4bb32ec8bd228e5e4b2ed8bd628e5e4714c8601790c9322499e3f048876d78ec95218e8dad78dcc4e3119ddd78cc33678bc30e0ac5e2b553977e18a9745051c13e05189a5789c3560dc5e2301d8195) (ReplayFast.packedGroup 6 0x233a2a75728da53c9cf264404ff31998ff244962a31e587f58a7ccc2354629b04e81918a5c62e36b629324c87718a3c71a20b47cf25d87cd2ebcbbe2eb628b1df90218a1c99e1fc628325a8b3a377627f2ce8dd189ec1d2093622b88a8e5d797c87279762773afa27335e8ddd89bc1160bb626b3ac8dfe899cd7a3a7626304582fd897cd728674b2f2cb8a39896ca8a7c1625740d907d894c84679a624f04882fd892c71a22562471a98335890cbc622187e62668e5d88fd03644e8e75838e0e2235623b27a82ca35c8f2644f8e6988dc80a8268e6988cc87a879622f36486a6185622b26687f5889cd921a98ead886cd6a886622300a82b1848ccd6848621f2fe8e71886cbf639a621701c80661fe62131e48a39883cbb21e487e5154cd8a1548cd1882c97639a620728e879a303882d880d1327fea06d87fc95219195cd428cb4e28f8af62e9906642861fb37aa1f735a8e6987cc0320ac61ef37ca1eb35a8e6d20acb7220a87a1852c63a85261e71c68831842e10a85b8e55878c7961fa61df04789622d0a1c1876c8168268e71869cd6a867cdea39b619b1aa833944bcb9e31c4d632588b4244b876d090c1aa0904d573588a1a3555ef37899ef214a61831df880d83dd05240f505b2b183dd3bfcefe416606f2738dee19e8e297f3c3c61875f6f37f8e9d7aae1a63a75e6b1df880944bc93237651171e38831444cbfa1a58e75442cb421da438b0e283867c151073608dd943ec71a1d850f701a807223940b702d893543ac6fe81150db1c78a39432ca7629e8dce24c8761431ce1686747ef27887ed42dcd127f350af257a199426c96a860509326c9111422cd7283d45b716c85b5421c87a81b4373298837141bc35a7db4fb70d88fb541ac40a7aa4b6b0d78b69400c95e79a43b70d683b5151c36215145430d88541152c362152453f0d8853d0efc35a0ef43bb0d683b911cc35e11c446b0d7846911dc35e11d446f0d7846d11ec35e11e46e31b086e11b9c6c21b9436f0d5836d203c9e620348d722788d5233c89e23349f327889f139bc9ea39b4e7327a8e7139ac9ea39a4e7b27a8e79206c9e620648172798815202c9e6202481327988110ddc3560dd436b0d583693fcd0023fc505742190553c9d0863c94f434218f41004d0ea0044f0f43a8f0d402d10a4024f534428f51419d10a42d4aab4368aa940ad0da40a4f774368f75246d0fa246426743e8265418d0fa43d501f445901d409d1164094fbb4458fb9408d12e4084fe344b8fe13ffcffe42b501b3ff90193c8d06e3c84f1341b8f113f7d0ca3f74a0f4418a0d1e2d1061e2505f44190c53c7d1063c74aab4268aa9283d08a283505b4248a0d25ed06625e505741a8979408d05e25e501f4188979246d0562464f2741689191e2d01e1e24ef34088789099cf2609940133bc8011875ca9a0f0c35a0f0604b25589d28124e7727a8e7578ecd6e78e48e327588e1854c96a8546163259a1617e0c35e7e05eb72a19eb5874cac67a74cd322b8cd109dc8b209d48e722988e523bc8a623b47a31b487a183fcdfe83f5e471a79e45817cd8681761cf2b58dd1872c9622cd8dd97f4ce0e3828c127f4a03237461c71c78935870c71a21f877186fc78e1fc61bb8288dad86dc6a682061b303282e586bca262d161ab0b28605238c8a634f88e17f5cd8e7f561a734f8d1a80b4baf2eba09d868c71a24d619f3998dea3b98e2a2cd8cd637645b716985b6709619b0bd82fe0a6942d865c73e24d619323299c97fdcd027fd618f1448c757fdc89e273867e7fd618b41391217fdce2a0a49ff5861c3aa72c618335e8dd63778d167f4617f07081ca00f617b1da876629a8ab62d15113252911185dc63635b8dad573cd6a37a89ce19f8cf2444e0e638a504335a8dea2508cee36b90f2445904244495cd830c2aa830617309e82f585bce063808a3985ac98a2688e5d859cbbe8594f474008f45859cbae28e616304682f1857ceb637fa001856cdb243b912b44b89ea44a8e6d3ecd0ea3ec61577dc8dd97f9cdf227a868e35c8e6d3f9dfe63f961533608ddd7a3cdf21a3a09559cc8b224d40e7093833203980fe51cc30e7a353134c4947259c60571c6887e815614f18da14b35b8db1824c95e82461471a99fa1850c1621f3613f30681d23a7893220e613b061803d234c89e234531359c95da4c4607b256a07984dcdde2ad893584cceb284bcd7a375611f175a11e176612b3f286053bfc01241b8efd824cd4682448eb22989d623a612704688920936123227827a235611f020839981bc71a81b504f421904d40bd12e40b611b34b8e55845c9ea35aa11583dc69683d61172fe8c7639da00a433607b229a079844c8fe23e8605843c89e250829233e89c2235604b229a0497eac8a67ea50d743690d581fc9a6393a07e2f187a1842cd7e2c18dcd841c9da39353130d29311840caee36c48e31bd88e183fceb235e8ea13eac8a62758d463ea607b34aa07983ececa329609322989d68245e5b)) (q (ReplayFast.packedGroup 6 0x978ca72111806e0e665d3110a5d1977c0d63c48f5d7e5caba7e565db2b183d97e5cc927e565d72ae83d927fc9fe15165d32aea5cf02c83d9972c12e971cb5211c56ef2fd96ed970cac60f465bf02e83cd2e9cb4e2e965bb02c83cd96dc0b296ccaba0f565af1a186ad96acc5214665a7026a575968c16211784a9967cac60f5659b3d48f9e147659702683c1964cb5611c658f2928c522a4a40e0db658b3148a922bd658702884f695d658302c803d95fc1e2145657b0b880cd95dca9e0ef657304ca545950cb56950656f2ee8a39943cd3a943656b58c867a582560717a9605959cffe3dc656304c84c2950e542145655f2b19ef5956c2169544917014836917fc5961679c3d17ec5fe24585f9955c04a789655304ba545320cb622b18c82953c82230b654b0149e25951cb56131851e950e33211c4f1b028a54105cc51e3c68171950ca9a94fc4ce1479eda0ef653b4068f1594dc12e12e84716eae5366ea85aa7056537160857e6e2653318aa0a994bcc0239c652b019822e922548f0d1948d949cb622f8652325689d634aa04520bcc161c9882d943c96a0aaa50e23b414b09a814a00f651f2208ca1946e04a54e62db37ca2d991cc0ba91c65171a68339202d13a44f9036420880a23d89f103fc95e03f82a60bc6513120848e05084b5943cd8237687520be5d9b7669cf23179d95942cb6e29f84962fa41a3124807a068650718a9795935c34649f5aaf9359c2a6fd84026ab64d793583ea1069ac1935dae20fb9c916adc9d62769f056a9ca7a2a08e516a8daa610583fe10b9aa16a9daa610883f26ad5aa79359aa5940c01e06544872de848593fd34e0d296fd93ed65e0d1946993dc5de09b856593cc01a00c82b593bc01600a82b593ac94a217a3554ddd3760d29759939d2e60d295f58c0e3022d164e30d293358d4e3528eee3ba54063530d283464ac53970d2939536ce35236c64df90b8251936c10a03c803d935c40a6fa64d300c82c1933c34652664c79319651932c14690b8191931c34651864c34d2834252b64bf0d2934d92eceba1ae64b781182c192cc0760b064af2ac8d998dfce668d3a37d92ad52e33c9531929e4a6218886a55964a74b3885e4af64a32cfa329927c9ae27c649b1a8a429925c9ae21789f1924c1da075803d923c07e922c13a0656487335a049920c142065647f1a2867a770647b020808a23964772858c2d91cc3de3638ac63ab646f1baa3857aace5a7aa8e5591ac8862f18cad919c976202645b811a45a81364637928e59917e04e811826e916c0860ac645706284ad914c8922cf877136bcdea36ba0a239a644f85ba29d912c71a2088771911c01606564432b383dd90fc33e7a4899e90ec72a20c6437267833d7eac9567ea6433255877180dcec680d642f01d807e239642b8fda4297aacdfe2eb9ea990ae17e0ce64278278ea9908c10203a803d0e8c07a0e8641f37b8e29906c13a07764171f88251904c11e093640f2bd8ffe3d8640b37c9129901c99a1f964031ca81ce20c63ff06a83398e1c11e8e163fb3b4a0018fdc30e0cd63f316186018afe2be1b863ef22482518fac30e09d63e736ba0d238c63e32768bde39663df0d292d116fe10e0a4867214c85bd8f6d50e14c95318f5caf603590ab3c490a98f4de8e3f99fe58f3c30e26963cb20888958f1c06606563c3211a3bf1df88118eec3420d193918edc34653f63b30d083464fd63af2f28e598cbcd6e8cb63ab249a0693c9cf2636c63a712d9ea612863a3262a39f1a883358e6cdee2e78e2d8e5ca963bf63931e889a58e3c9b28cd638b41591213efce0e3ab45bf3ef85bd8e1cb3e22487695e8cd6e35a97a18cdccf28cd638333c8cee5d56373252a3718dfcd72542637b8288db18ddcfca44d9fe5803ce7680389f18dcc942254958d1d5c9ba235473b1d5873a24d4ab72ad8ab224d636f26a88d5253d5962539851572d5ca235630329aa3018bbe2ee0b9636b26a886a44ad12a27c43a329f849e0e8636735a8d6e4e863638629fbd8d7ccf286ecdea86e8e6d8d6d08227c635736ba3537f189f18d3cd6a35b95118d2cd6a35b979d8d1c1321308469450c49a1224fd33f491413efd04e3ef63434258f618cfccfa33c95998cee0a27f96337839a0c982ac2ca14c868e35c9e8e82a86018cccf7e3e7632f86e9fe58cac71a21e87718c9c1227a063233508e518c7cf022e95e5f2f19e5d8c6cd828ba512b44a90710b1c9da2f187e50aec2c600782b98c5ccee36b5fd335e8ea27f48ea98c4caba0f7630f2fe8e758c2c50e2fe8c758c1c14e00f63032998e518bfcdea7fd5f132db9f118becdf21a48e6d8bdd06278e448705084858bcc6d226962ef03287698baced680562e7340a0c58b8cad631d62df3778e0e3828aae29a8a398b6c6928874b332c68b3228e62d729da2d32d88a398b3cec284b60c737ba0c58b2cb4237762c740386e18b0c41274062bf4068f618aecc223078a398adc03e8acc31207583318abc2926f562ab) (ReplayFast.packedGroup 6 0xa06c64619295f1a05c04a2958375a04ca560db680f1479eda0ed680b0628249856cd6a8565127276818a2f791252ecc5522ec8e5da01c9660a9808da00c28e3bf67ff0e384a19fec3fa969658f0f1a58d9fddaa67c1629f222a29d836cd4683667f33f5864d9fbcbce12d67eb19095cd9f9c1620ca43db02e83d99a3e68e00f67e333ca2959f7c0760ad511721d91159f6e69212867d70d19515804e1a6804a0bd0a2c9be0a267d322286ea1fa438b0478b3e0e2a3859f3c0ae00f67cb259888a1dc6317250a315849c1aa84944ef223825111ec4ee11e67c701283759f0c10a0a882ed9efccd62b58da99eec88e092642f4158fed449c78e21d87f143dcb9e5464f4704782513cfe42e065408f1be90f690ba47a023496f3cf8f4640a912625b60bf26fa0bd9edc6ea2559f5603b87658a7c18a09446ff355899a261a29e1bf8a761f96357252a3557e1c8e67e1a04d9ecc27a82d6183211a1819e3c6429e367af4d9862e4e264a3048a4a19e5e7968e097619eacd9687167a7616a0925d966ef124a6ed9e8c6d62b5a2499e7ceee6a2613f3ada13d9e6c1227a1679715aa38233e98559e4cd423478a398aac9428aa614312984a22e2a1419e3caee36a47a32e087a17d5c6ce7d5678b191863a5c8677f85ba77d411c902407428b0a290459e1c77e038678333b8e2903ac0ea00f41cf21f9e6103ac3c603a81ce1ca80c59dfce5a3958d1a792677b40d90499ddc77e40b90229dcc90279a676f01ea6dd6eadd8616a9c2d162dbaa7099d461629bb99dacff283167670f787262b1883d9d8cac6115675f2b383d99d6ca1e28a8b459c6ca129c6675728a8a36366a695997ca3628c86d299767531129f2e116665b28a86ce28c86d2996674f18d9725838c942838674b18786123628561896c08a896630324689797f5dfd68c06747020839d19bc11e11543630d7836219b67430de85dd93de4f6175673f1429c619cec26e15867373658d8a792637b35aa1ea2bba3799ccccbe3548a12366672f2b383d19cac15a12347231c89f45160c58275467271448aee31e67230de84b582fc94282f572b9c894ea18e97299c8c64618b95119c7ca7e0e7671b2888be19c5c92618566c7249a6c61864cc33308e119c4c72203e876d9c3ca1628b8d519c1c0ae0495fa337aa70576cc69e7e85da70b69bcd73edcfa7698c5276c4a832a0807e7c1670b3648ea976ddd0276d8c5276b6707388a1a59c0ca1a28b8be19bfc77e2118c022028e759bec7221dc66f7211a49d9bcc1ce09366ef05081999bac0ee09366e73b186b99b8cb8a12b66df2a1839d8d7cd6a8d762f78bd91199b6c63a35b90623f29e3a180a6d7335852e17666d31ca883d9b3cdfe39666cb1c69f459b1c3c600f62ef1b588ca8bb66c30b6a6699afc71e2b466bb1a491299adc37a1134baf3068dfe3a78bae39666b321197f5892c76e8928769071c71a071629735ba2959abc95686866ab802a2f99a9e0d236a66a32ffa3bd25bce2e1f3c96e1f3669f9a78cf233b97399a7d74a33e98099a6c37a11266971b388aa24d669305d818200f668f257829a0bc438b0e284599a2c91e0bc668724782f599bc9260bd664b24b88ae1588619963c72203158fb046a66e9924db763e893526ed1328298665038c89e26e901d037c0de00080e136acdaa23e8db5826ce76826a3bd331c5de1748cc615961e721fa1e588dcd6a37c8bf688d639b26783318b7c4169635e970ff8f19766de967664daf35a8dad890c9c68e6614b276a241432ca66432509b3af90993dbca6a3db511335c9111253c41295545ff16985fd228e372253478b254a149099c8a209946c71b187893bcc6c63bc437326aa2dd068c14206843570d58371919ccca28b8a2630b8cce3ab55d727a95d57b8c5ce7b848e325588e13a9cbf69198e71361cd8e361a06280b8ea57d1c8a67d1482b269815220a60e735aa0e67ef66830bfa01a50b667f22a86ce25a8d7a24d667b3b3a67734b8e5199cced61af666f28a8a1e9938b45411cd02411635b8d6912199ac93e26f8cee411d0462354e2344c9ffa3886667222a631998c6ca28d8a1e25788e681182aa354665f38489a548acdf237a9229781c48e1285e037809d1a3129e05996cc2a20f66572688e59994cd6e18ba4eb26ba4e9993c89298c664b1b286ce259876d991c18a990c34245e42c722382c598fe512129663b364893598dc8720b1c6ca1b482c598cc6ca1b3811a259876598bcbca394662b25688e5989c96a988c8aa1b38d8224d661f0d191a9986c37a116661734b896a84c661376085ea72b660f0de85d5071c1c61e78831982cebe89962df24f89f144bc86644b5aaf21e90f96a8daa26ab4b2f2c58b2d38cceaa8b78ea1389ce2625b8e31981c14e11f6603254a33a852470701f8a7a1c165ff58b962233b96314cad32a0d29685450c14245065fb2e18a3994fc0a294f506b0d6906997dc0b204965f3050847d97bca7201e839997acaba0f465e73c38f81))) (q (q (ReplayFast.packedGroup 6 0x6a6c65a67b56df4f6982214396dd6a4d3c614497e507dc1f607a9a915aae69e60a98063409745198ca5e9f145f36a6820a6be44e319884e217c96a92dfcb7e7c98e9d775cb463609f8d773ddd678d9dce3109dd1775ddd67788c5a77a60bf25689d62ac606b074a5157f5ccee81ba18a82f5c277629c420fa9cb1705c3120cc5bab1a685656e2cdfe7f545b76e285b66ea45af16b9c15501c58615f5403500857a1689c19500dc261639d452efcbbe8c853ff303a28d4fdc96a8b253cf40ba00a79a890e39a53af36086154e3cd5e37653477faa2414c6c45e12b4b234fd93ce1ab8b2250186a24f352c71a8833681a83392c8d3464eb93fe4e3868e0d192c62c893194ffe8d24f353fb79ea49d4fae8e60ce536f37c868e26ec53226e9fe52c8d3ce4db93fe80e94064eb83062c8940219e89ce37b93ea3b593fa88791323cea0a67fe866a38b9fda1178b8a8fe53eb1af93cd4dbd3ae0c18b22500867a2738dee4fa940686991323cea0a67fea97e19aa0ca81b8e2e14b845e4db8cd62e2a43b176a3fb09e832a4fbc16212b53eb4f391771a886ad2c8d3aea6193fe4c693ce92e940637c93f62528d6a26d912aa6293ea2768b2290e93ed2c8d3ce45d88524fe8ed28fe8b2291a643b4f3a4ba5018df24fd894a35a89b644aa98a4fa8bde21091761e387f2063817ea6386724dba0b60a5803e076a439a63c1624f3a4ba5018df287a91323ce93f626d83069ec8329a62d3ce4fd885e4b793f9a61d3cea60cece1af5a4b692a72e72e697f37b867a0c18665887cdea887697b300877e202a52da5dcbca3b2a675a5ce146268a245206d01e40d89022064b2f0de8b2e11368eba3a8339a5bc0c20f561b309ea1b18e3cd6e8e34ff337b8ff238a676b37b853219da769204c81241c4ab33958dd23758ab285b696b03d9e81a59ca66374696305f818e00f4817211a49ea2e9071188c816364a55e188695f35e8ea9a56ce8e30c69572ae9ef597ec8aa22b898e264a5f9a54cb5211d41932f387f904fc19204f8331a53c0260068125a52cc4a2e969473118ba5a50ca4a0dd454717a8545a4fcf723e3a93b0ef800a11c6937923a52a1d96933268833da4bc9667d5803e03d87654bfd6464bf834651552ff57692fd92ec6a292e40e70748882039692b41ca00a8b6692702ba4194bfd2fe0d29645a48c1ca0cc61e3046896627486ea7ea888aa0187660a69f5605ea1e1a47d5460d292b9a46d3660d2973da45c3ee1049c79354ca6a36f8d51a44d33e14496d9a43c02a00c81dd787cc523179e1da40c01aa40623f212a23da42e0420bc69072fd8811a40c14ea2568ff27289ce60c4db32528db19bcc87e9bc68fb7b9839ea3dca721db68f3116844e02c83dd151deea398a5962818545a3be71e12b8395a3ae8e20cd606b81a8926a3868e725aa8e30bf82f602b806a05268df01ba8db29c839da35c8b222982c1a34c69a1ab666f28d802215882c299b86159d1cdfe3ada14591cc5ce9d15d63025804207980d5753ca9a3168af5402ca4641a86e24028f6970fe3a6020a71e0e784ae2859c2f053848d707e4720cf408f255808d15fc57e7079d621649d4d15fc57e70f8572761457f15b857e70b68cf75f85ea756481340ba00a20446b71a686b5a32c3aa13f687b35f8d7628e9fcaa1e68c73068dfe98268c325a8dd570ac0a213383bd700dc0270a83fe6fb68bf35c86052dfcb7e12050fb21b90f9a2ec9e626ba289882c8a622b8d5d205cd923ab48132058812243a2099cac6960ea9cb59a8c60e7cc5b8b6ee9bc216b9b898a0cd7a3afa2818e3c94a8e3636f7a0810e8214b2b2ca8b1281860173b2a01543acd3225690e98bcc84a9a850cb25890c981fc93e8db4f6f3218f6d7d3c30e0cc4b832e0a7297d2c60e7d29f4e12349ab8bca07d1fbc9aa1fb64cb229a4c97f4cebe7f468b72c48dcda2cc7922e168af34aa049a2ac95a3b38d2a82268a72f388861fc68a32c4a89f1c78761a26c62a5e0689712ba71e12868931b486ca1fd688f37a8e2da22c8b222b855d3a9ce762438ea5a21cebe84b688318c9089a1fcb2e11650c780589624316053256a051a1ecb1e374678b9e294ca18b94f12afcabe36641c721f81c52c8cb222c2a16da1ccb22a1c687726ca0c9a1ccb0a28e686f2f387f21e4a72a12b62f322aa2f1952cf56952686b26c9fbda19cbc622187e5a18d3de82493cda17c87620dc78e20d685b2f78e5da15de3a8a594c978fc96678f68532218ca11c0c702239684f1e3886e8a3684b1e390851c9c72620e5fdf2769fdd8a9e2a6235684733e89428a590f22c0a10da10c50a845683f1c9893588fcbf688f9e69a0ecab62d1683702187659bfc9ae9bf55cb25289aa33e95ca9e36833217a6b1853caee85364eb335a4e9a0bc286235682b2f7818a9c8613f37fa13d817e45e8176827047a29d883c9da222811e81286ea346876a2c6a20e2cc6823255a04d361cd863a8681f829866929eca7a7c1681ba06943e19094c9) (ReplayFast.packedGroup 6 0x5aca4565bca092931ea065a7645788092de5c162038698cee8806437336869a1a8a4561af86863b490968308df290da1ea44c8b027fe834a4d595d22c864571a1906990dc34a4d4506b425a4e20d290698deccda47dd1f6930635f336869a1a886864cd935a4ce8346a8192aa4cc82aa7f6610b84286ca94854330d2933947dc34647cc34a4aa50970d2935941aea064cc4ceb0c189ce0ca827a0d09fda52b4cdb50ca456336a6725c04cdb1a894325c296c237ca37a1a696b20b291f247da4361a1895218ea1ea856a35e44c91365a7a0a67fe90623cb8fca78ea8be33a8cda2a689ce19e830638b866a2d490963dc906a0b9827a9b6645750c96fe50c96c21a696b21a8970a90d9fe644c9ffa829868637c89ce19e83068908e2e19a96525ba8b8a117a45590dd4321a8970a50c96c250ca436a60970590dcdf28de94321a686865ac97025c182ca7f9863a25491368568fca2b5a8be0e986be3b496fe2bb866e57a637b50c95da52b543350ca43657686a21a1834652794bea819495842c95a842543350c95da8dea43657686a21a189b20d1949e52f8dee89791323cea0a67fe830619ea97e81b866a38b852e335845e2e285da09e832a05884ae518637b0d194b950ce98257692de50ca4c657686a28dea43657686862528d6e26d834652794b237c912a2108852047a27a52954334b7a98250c637b0d194bd50ce43657686a21a1a4c68de9431931c34652d54330d194318dec94a18d834652794be52c8df28de6437576869a9335a9f26d91290d6c35a2a7909559bc48e12b42d70b59bba0b89a9d0b5c2da0b59add59ad66a576a4c559ad5da47585e20ea966a78ca436722966e1a28346599566f47595da59a85e278c83aa59b91d6576966a1789e3290d83aaa0b86965248ec69cf9485a0bd66a57691d61789e3290da72b0ea9c8990dc3aa18c8636522966e3b58ec252194922fea72a30c9cbb074a436815566f72e868a51b566b47595da1a186a259aa82e18c8636522966e1af86a25249fe644ca0a61a18ecea5f932959bd1d657686861a8966aa0b86325249fe644e8f9218d948a0ea85e214b86be3b594861428bfa13e845e1969c4e9709d0d59ad46e59b82caa208fca44d9112897aa0259a682f1a895daa0ba9ce524682f1a191d60ea95da1788d727f991363f285fa18182ca806847ea0b948aa85a5be0cc8996258a72da85c3aa714865a721682f47583aa35c86867f991363f2860657682ca8449062178a14e5219482a80a82e51f88a6255a72e19e9c85a84c40e71e6a0f829a97d8c4c44a8c48459a82d2de4ca6a03a809329a81c30637c867226e6a034b79311204c8522fd8811a7fcb3a32b548f35c948e7f966ff1a5a6fda7ec332267a055a7dc7721da86f27d55e370a089c278d602b0fa9cf5154cd1e1545dff1a49dfd207c81e30c568726787e5523cfd280a532b5a1932a523602b0b2853280a69f39f18dd94cad5da4ca48ef0aa88eda7bc932a664ea7802902e2fd885a3a969eb0489e5587dcbf6411a1f58e2e38a8906237443a241411e23641191319c2cd7239d55d70a195d5959c6a69c263cf0d28b217a3c8b28f34fe735c8df27a38fe639e63ab18683a613f5e5f2769e5d8b5c6be4c44b0735f8b063775e4379081227a29e8532accae8b58ca981ec2caa205fb327588a69488d2a81e8dd27ec86ca29b808635f8d7678b8a3a85ba56584bca2636585621855e2304e9e2116fccfa18b85bd38cc6a28ea8e3284b69e7751a0426ee669f013a69d2cacd7a2588b2a37769e3724841671869df22287f1a76dc666d984e673069d7970a72e264a265713dc4e717dc661969c5d842e52234a89d66a9a10982be0ae17e69d30f4a5c23639f6d78ce5be0ce46fb255a04681386fa78c69cf0d19689a72c3424c74f2b3ca82e5a71cf560d569c30d194897aac9d637f9ea9a6fcd1280b65672d98e4d7aeca9a2bda5667ae69bb4178c057d4c05e7d4454709685450f0c09a2a6840a0f069b70459e55a6cccd691762b70a5a2b5a6bdec623b62733aca2718ebced28eb69ab0d094d9a69e246268a225876cc0287669a337c8e71204c8120dc699f3f2a111a0bc94a86eccee35aa1b9654d9aa66985ea654579366c8e1e67245533808551541c28623453974e595060d197910abc9c2a0b408f0ab808d814cd3a814699b2d0a939a65e0de813699327589a5808c96a80853974e59791833e0ce0ca410b04282f9a63c96a9a053975769395a5ec96286867b726b8846a5e426ba62899e262888a7eaa7d2878826a78b817a9eda0dda62c99e262888a1bc81861fa69871a48c0237c8e7988ac9da2f7a229a4ec9621dc648f1f5a48da39c82230c683b29ca83991cca8691c67c724d873e0bf669f29186e1927c20a95e646b2a78b5613aa93941bdeea3de9eba280906d8c8ca662f862cb27486ea1f9621f77d9ce213a9cb1863ccfa8384ccf33389a5862c506a325f8f0a59fd97c9c4a24c45e3733e86468385afb2bba18d)) (q (ReplayFast.packedGroup 6 0x87643031b296e50b1c6860b1a6e64a142c71a491f90acc02e13991720ac880e0b189b60d191ae92e88464748d6a0c09191203c30625283464718dee19e88e646b877e211a6f62059072240902e802880e06aa5164669a3e7f98ec647448e71b2819246342b300b834a0d19145008c95627586ca008803a23982b281149bb35a830100be64e00b43032528df29ae402f1398a3600e830245e802e4a19056159921626e96a1415e8d213943030d2830213982da1b286d245b802e4629056461c9daa1950575ae91862c8a5ae880402f00d802e5a6430325984e60b691720c0917a0c198fa25297a2461898a37ba662205889e2c8430325991721df84e60b689e663e97a22628302998834a4a0926a2728dee33b889e415912281b57a38e797a15a6c6a25a658fb13982da92ea7561a696a15fee662257898a8e897a3809a75549dd27633b929d5c5d26e33b928d5c4c856214917d5c3c96689898f95bec96698e42b335182b15bdcdee279877e8e256e74788193223818a06456bb274a6615adc8aa1b3895e98e56a72218bce8b244e713996b557ac6364d5ccee8c5a0d281b44e748e82da139935550cca3228a8c2ea69535763ea61d139d6a645a84e646a81167a053530a19fd53cdc6a6a4ca1453a9cbde99e49bb078917228c803628a802e1fb81ae3008c3a07783de3cd42db26e82da3a991d20d192853a9e03a26e8ea50b6c9ba0b68ea79879239139c34648e42db5b28e6626e917228c8a2a3008c3a0b684e606a8ea6258a6213a9cc021a48a3600e8a2a00b856646683de35ca98644e8f923a99352720865a72b535312e9cea17a9cfd3a9ca3200d848e1408ea673244e728c80361238a3600e8a2a00ba516159919a0f78f361399cca7168ea717a9cd5139c4e61309c710b6ce6628a8a3230e917226e8c021a48ea6008803a1a6935676482b60b69bd93a9cea635ca98644ca0a600b8a2a0f78c021a4a9820d1928219ea612a5f4ea70d1921526ed17227986ca28c8a3600e803628a802e25a95da57a85e215996ba50ca03a9a58d6626e917a462830637c868e3a98e7a3f9913245593522c8889e24f901e0f781de30e8f3620091295b2c7ee1ab4ea780e918a45c8c021fb96a126ed6ba80e803a28d95ea1788566576917228c803628a802e3a996a226e83de0778c3a06b8f36300834a4a14f376db9b7617a9b553a9d6ba7f6827a80e943257a91720d2927a4a18df21a383067f98ea644c8f36443a0a6a60928219e866a38b832a47893ef1178b8a4fb56c772d85ea76445af15f96c616b94015b1c57e16694015aed5da5add16a5a9c34a48e56a300d802e5a6c1de0ce55eb57aa62648555eb57695e9594cec2a5755eb989834a456543326d89ce270943152dc67a890525b214925a4a794b60c1867aa2ea24223c93f952dcdf237b929d523cdf22fd8e7150cc6ca4a0a52249a535b1a9a0fd4d5c95a988535334e88ef25788ed497c446a3751b324f9ff545cd1b245c834a49751b3497834657691b14d0c1864cdc1060945333262a6554c2d7fa2ff96e54b8c99e0cd5097275a04533acd823648ee9198c5a21984cdb318821e14a4ab31f581951fbd1f62ac8cda1a686a21a187ee5ac96c25c2934a5c08d7237b8306273867a86791323cea0a67fe8cea19a8e2e058845e9b896511fbccda1a8909633689ba92f8ab21a1869a336943237b89b227891f60d291524cd93527f98346a81830619ea35e44c913e4aa93322c88b027fe90827f69f8e0a8889e8908e2e09ea96a415930a4d08b8a00f877a05f87ed47dcab238589ba1a88d9e432ceda1af506b0aa9fa92accab243292e2336869a1a8868647da09241a96b25b0a4c65c2506b41a94314b8c9ba336869a1a886865b297065c693565c397a237c894a21a9a9d432cab2336869a1a8868643296ca5c197125c693565ae834e52e9fda0aaaa065a950cb336869a1a8868643296c65c093525ad97160d394b682496a1432cece34aa5221b29aa682f4ab326e8cda93f8cda1a88ab24d6834a5c24ab3336869a1a192e25238ab25b293565aea36a5be4ab3336869a57a8ab25a6a9825ad4ab3210886a21791524d493423b3a67a34b89da25890ca2ac569b5a69fe6a6096c55a6d13e4208372a6096f557accda1a6868657a96925a3969a4cca36b37c8d7224fa36957ac69a33686868de834aa819335523d2e25c1a9825c052e31a6868635aa4464b883465ac96c27f982ca18e948e37c91368cba15a5a78f2e3f28cd62b58aeea2f860257a83a686cc52e115a1b217652e39118cda4b8933a0d296c1911c94a25096f14b8ccda4b8a3ce5bc52e31a1a1ee44d9062336869a91193364aaa14e8c992e1911c68687b9136418869a91189c2915644721aa445915c68687b913e4209136418869a27ca4475ac94ae853a32657a56a3a8196a190dc13a911a41926ec9ba5b0a37b336943126ee37a99c869a1a8868690d96b25c2970237c830691596f2933970619e89ba830969d933c686) (ReplayFast.packedGroup 6 0x1c19d4e66556e70fa836e0fa88a62988a5666299961c1891662f56bb15a8572a2299795a8c8b2159569b01988aa22c813a9f3566f64b82de628550764782de62554331f09a4d501ca122858c291efc7be69545ff25981227ff45b73898e2e33b89c660b45af16d943217f9b8e1689bd115fc5ae500857d16bd40616b543316d85fe164859a6e44b6b0ed9ed62da53ff2d584ea9699ed611c53cf010821308480d54d4ceea3b98dc6397534309b82b547ed54647bc3424f4515347b915200881d21fb8339454d1fa0d291514b3c13a08c882202e81dd402c04e40252af04ea90146fc06246f529f3b2a1094a6c88a4d04fe71a38fe54a5c9465414b7f3648b7d4a4c62e8e3528f03ba6f14a2c8b299252771259f11198c41a198527308ca48d0abc9460ab526f1e693fd496ca5a7d44d5332f8d51495c9b6a3f47a39968021056c15a1e850eb27490e9494e63600850c78ba90c52ecc9da2ec524f0b2a6d948bc9468bb522b250a2a5489c9e69dd4baf3ad8bad487c8aa997521b062a7ed483c9be8b95203047a45147fc0fa96351f7274a7d147adf020f751e72ae84427e651df2218ed680151d3019a299470cb5204b90064058f7a42f847619e8ba946fca628af835546ec7ee1aa51af90c8705467ca56789519313081329714daf0d091910d3c34e5028342568434f0d3834a4b3434f0d38dad466d5b60d19865464c346504518f46393720d192ad463c34aa6a47032748701101c4064639e5a10a84266b0518f1019aba718842e7244407101918e0fe83fe6b8518f1019ace1029cf5101c3f610184026b5517b371917345e917270083f61019c0945ed17aa78840e1079c6945edbee6fa842a6fd51730f983f280a516f92992ca568886655850930d292a5415ca569554e6b4b6a3d24ac4daf0d194092f9c96604382f1287ca1e0d09f7d287df7a4a848ef0f981fe1458fa23d58ef678989f670a44e71469eda0ee4303286a1ad00bc4c62d5865a11b4023008802e48842db33b8dad00bc02e36780220b6970e13942db00882d900bc02e008922100bc02e0c0802248ba03a486430300b830223b917200888464868a1e202a98248a4a1f30091e926bc84626b88fa24389f28959e6923bc022487480b26b877e20293ce39a907223e89f1239c9621d8480f258876d0c0c30200884e70d2915d0c0c02299982db0d1919d00dc9d298a402f48980230b6802249f830246080360b6802249f84e600ba4ba4a68df245c92021a4a7b699992550c0c0220b6834a49f402f0b68022139917200b928a49f834647097fa4a5830637b86ca49c889e24f8816495834a460819247940370d191c100bc2da008929619e89ce0c1917200b80365ae927e495a2425bd912223c908292540370b6802293591c100bc2da008917249f929619e8306273927222796f64958dee28c803624f885227c90767fe8e2e4798b8a0d29182062966d008d172139802225289b600b885227c907280282b20c0880e0d1a4ba474480f0c0802226d9172252802e21489f241d9ffa20388e681b8cee0d191b5203d172008802e0c089b6252885227c90767fe880e239867a890834646b480f214880e239c346471480f27489b625289f241d9ffa37b867a0d1834a38b918e4518b8a062a8910c0d172008802e26d894a21489f241ca00a0ac90767fe82da0c0880e4a7925a81b96ba49d480f45d84e50c0c4e692e9172008802e26d894a21489f241ca00a0ac95da0d291890b1c9661b286ce1d88766048a7590accdf2886402f00889b645c84e600b894a0ac82c60c0913e42089f2210a6325c4430392e929235aa98647f42c700b82c600842b300b917200882da4a3830249482b24a482c64a396ba49ba2021a491fd0c0cdee0c1894a1b2a6f620590762279ffa49ba87681b83464838cd623b91bd0acc02e00882b20b1c34646f42b300b928e19e8dee00882da50c96ba4e5926e5c58d6e99a90920d2827a18d917e89b91dd008c02e45c927a0b182b24a0867a2738dee008830600b927a0b69172279830249a96ba493884a9dda2350c0c2b24a0867a27380220c1802e49e91722278cee5bda06e493911e43583010acc02200b927a13991721b2a4ba4a1880e37ca21a49a9136257a0922759062811920a335a78e0ac480f270889e008830600b927a45c89e64a18df22fda21a44c913a40790d61df924e0c0e66645e885a6be82b38c991d9008c02e49e84e645c86ca46e89520ac830292e928637ca21a44c8b02008926a0ab8cd6478a64688a430345c84e600b82b246e92824d4926a274a6421b286d228c8a1e22287e61fa818a2f942c72ff91f90acc30628c927a287924e1df884a27282b24a1a4ba4a08be219e8b9e68b96f50acc9e637ca1f500bc4e645c89e600b82b246e83060d0917a0c0924e1df82c692e928637c8d6a008926a0389132a6191f90b1d28219e8dee272877e0c189e61b282c680d928686991328299ffa407866a38b890268699ae68791f613087b6)))) (q (q (q (ReplayFast.packedGroup 6 0x14c9d5e13d9c7d693cdfe693520737f9206693d6aa3558a6e665867a2689a4e0cd52074818e0a37f89a22619a1e0a682a6a46a9228075abb2569ac1665d9966aea03a5cb5abb6659aba80e97ad6b0ca6a34c8dcd6aeca6e19f99960d283466aea03a6655abb26889924e99516891a922a6d833625a976a582a75e3a09cb20ea96bd665ca6e27389a23799b565ec972e33c867e38a911a41897ae252a7e289197693fac62a6634a6f268a39e26899966ae8dfe5ed86726b89ac23828e0e3798992959855a5e08532757a0661a18e9279496e213d8fea71f8fca6a785fa25a862e60a4a6b29b8a6a8115ae36b89aba37f9b565ed867237f97b638289a2891855a5e0a89a6635b57268a39d6b8cdfe268a39e5545ad70d292d56b0ce968195abb268833637f86a25d25a9f2b391e9698c5766f55a4f3a09df968bc53275959936649ca550bd42e0bc5a1f2579f85686c9ce0c1a0ce81b59a37b9a045667c346548599b7cc9cb1665ce820cd44f713d84ea6da9c2e73159931089bf1663c53275154330aea2ad1efc7be50c9a61662cdee0c1a42e19a598724b86150eec4d20ee5983137851d65fda320c9993d65ec1ee94f59772658331653d93e6a088ca69556a313496a1652ce1e69c591b26388a625fa25a1d087f15aec3fe5ae58ef265833d62fc3f610a9969624cac60f5802630d47bf1ee87bd5e8c822323a9590c6c3220c6571310e9f995a8c3f617a83bb2a783b90c6c31a64b566310aa5a9581ce1e62851e7131a5410e6c4c696442bf22b88b21584053014994a22988b2247998a01e96a2598998a0e6805265282be5a8997e0de998265d897e26485ce1278e5e667999638785c258191e6664842a5e8439b014994a5a8998a01e88a622c891e0e696630bf82b50e6c39a014994a0af96a2978843a598439b5a8997e5c483995a8d6a2646560765e997e65d892e653861a0fd96055c4d976014994a97891d610a9991598d992653997e014994a24b891e17385c26678dda65e861a36885ea59856570d984d20fe9f192bec3f617a95fd139c91e0bf42bf22b88b21588afa13998be014994a24b861a0af989201b843aa3b44e765e8052652892e01e84e6186971210fa8d92bec8ae22c856265e8afa62f997e1399892014994a01e9656a369985595d98265d84e66248052652971210f994e17a82225955713014994a57ec8a624a891e1db87721f5a259139d976660805265283a2665807a497969a66498ee317971265f842a57e843a6538a9a13385ea13955fb65d999210a8052652a6de57e4afb0af98926608afa66342bf0329982014994a0af998f0c999190afc8a622c891e02082fe0af59870328052652892a2479ee61db571315b997d595c05265288a622c891e15b96564d7837e89882be53082de646439b014994a020892a2479ec6a3d83995c3cc962f856bb2a69c295a8c31e6604f6301c8a7922aca4a0fc8a9a2bd464f08880d50d9c4d29fe42132ab88a9014d97e0d9821265396a265d840e3d88aba0148f5a3d48fde3e7970e145864e63b84de66688aa12991d647998925ae82e25c448ab22b88aa299a2d1193caba7cb9ef6178844219382e2624570f65d970e63b822208598925a698bd5c3c1fa08198921d6998d014d97610396a20da836e0148a566654f6365d840e5a883666648a4a0db8f523e78f6266584a631791d614a845a07f98ee5a699893d8d97610396a26648a4a0db8f523e78212653970e624998a5a698ee07f852a1458c3e31484d666699a26618ac63d8598b660832262f40532298062014998a1c198bd5c3d99265d8366032845a5c358fb2d88c2d5fec2e219357a3667892e2479992376971736892fd5aed97662f840e5a889163d78f1262482e25ae5713624804a65d840e5a89716665a8163d797123c48092033571701296a222987066628a620dd8f5e3c480dd5c4c40e0d9836a3d68fde19385e28c4570f01296a2103836a3d78f12084994e8b796e6666a55e63b56e702581fa03556bb65d98be624820e03755fb664892e247999e3768da257e56a322b856a1678572646a73a65e528b01da8d5084c3a6084856a4a296b9084c3ea22996e63d78f120848a622958a4a662999666487061d498be6248052026820a035421308485ea65e88ae17896a123bc4ce23b42135c398be5b9821266280623d78f123d39eea0fa83a60d997165c49892026a5960ed8a9e66697a263b84ce65d57a362497a265d9892265844a5fe88223228c3289182224ba57fb24a891e1d957a307880d55c4d9765e883b602897115e8c4ce5c457176648a9a875a59602898925c4d69a63b570f0c899813d8cb627bf4afb01aa8d5084cf5e3c48afa62f82123d887466244f6301483ea026a49d084cafa62f80520fa998e62f8f623ff8f5e3c482126648a9a2bd8c6665d42131d4989202682112becf623ff8f5e3c483ea2be998e5c399921d49892012809a0b880d92bec8a61d087d66648a822a6999e3688af95c3c8a6) (ReplayFast.packedGroup 6 0x449bed617e8d241487a65128d9e3a9985e616856a563978e61583067f9868e19e89ce44c91363cea0a67fe8fcaa5f866a81b8e2e14b853a3358b9617585da342837a09e90de58f832a3dea07a97250531e9944aa3490528a9d58e616a5325e350531e9944a5d545a77629bd669885a67af9df93bfcb8a968471325c8dfa3bf82ce1c49051807c01a1235f237bb8ca1724c27a7025c830629c8213b544b8f395da5125c3f70f9f4d720c88e2f39c82064585f37c8dee617547f26d9592567a2da1a4913244f869a829908251f88a227c834a214833a2c881d255d547f4eb852ea5f9f22566544b5128346a349541512e2de5579c928a8944a45d834622889b652a94fe56795921a2a37e37c912a0d288528a98b21512e3b60d1944a3b094aa51fa01e56686a291f547f3b0a2e9512c9b6535834652a959e564868a8b691328299ffa51f8ea6566867aa5fa41e14b8cd617585da0dea4ee51283ce846c3aa834c50a719601f2768dfe8465c93724a2a1535d4d68345c938b7955e8f3a01e3b19c928bb601f8ed83464b7830652a959a567869237b867a8bb9fe62f3818a44ca01e12b60d30d1959d724c88e2f3819206284ae724a0d18bbc34651f62eb8ba94d70d194fe8f494d58bac346612959d8b9c0be98262df8a6999d8b4dd0245c62c32218122a6662bf29c8a86376418f063a7fd84ecc0287e417b05ea1398abc7d612d62a782395758a8c346550584b1a88ea160bc346566555f60b984a557a29b0d295da2c86257070a42188dc69a7c862233af9fd23a8584b0d1982d5c6c69a90a56ef5bb984a2ff97195bbcbfa5bb50470ac877e411621b12891d51c9cc161c961f745c840601ba71d5d2c07aa36572f5cb867a5d25d737f28e515d1c1d282b88825d19c2309380660925b4f12e84c26d35bf33069bb707488827985747074803e8e6a40132fe81a5d145a332f8d99163c58e7549c221689d71698dbb615b9a616eddd661659bb5163dbf270c858e76e61f396fa5ba08f61db0268a9a8f561d773784de6d760af1b4a0ad0f6c43e2ae83d986bd06e3e65d03875a1ae974a1da74083e672661db0faaa11875dc3270484260fd9ab29749bfd86fe1ae70c9c121099ab186be1ae6b9840e6b661af106a2c184dc1be3c88fa5301c9f627e8c0584bc672599610b2758e023468e5582bc6ce82b802183fc9e69e160d30919eee32960cf266882e85b5c571339c5582fc8a6a6460af2208831819c96a2c19fcaa1ea8c17ddc2eaa358935693c02a00582c104fc066474813d11fc47e981815705583315c7c1de906879669356932d88c7e7dd568f5c796921a3968d5c7c6921a5971d80bcb42116602b006a4d1807c45ea07439701b8395801c96a8225f8713d9e2e8e45f7f29c8b457decaba7e69e817d4c27a9b55f2b364861e7c4e9a695783397c0c0ae7eb81dd7bfcace7e65cb700ca501330c9d20c4817e1e59cb62698bde2ee8cc179cc1d679c5edb91c925e3745ed72899f2979bc9daa165e5b020a73a286839d764c3063fc5d4f8fd833a9d2a12e7bd4ea335e80be3a85ceb274895a8115cd72228bde1fe5ccb06ba1d94d1dfe619e93454fad3ea0cd55cf18b95cd731c2922355cb7274a2a1724cec6720c75232b5c7300583868c45c6b2558106224a4dd716c1d20925c2b30d84a5358c11e3584d0f3439bd9702e4da0bb5c033ada62d6fdc7ee0cd5bf315c857a7125bef0ae93421755beb20a833d6f6c962a215b93a47834647e5b7702b882208d9b556dbc5c69b74ba73108ba56daca5201586e1428cc424285b5705381dd57fd43e57f863a58b4f070338f06969442329284227895ae35a6832e2dc5ac327687f16afc9d28355abb25689356a7c9d286f5a4f27687e968bc9621d9599707e84c2464a33214748a3228a37224f8946569428b251828902fd17602f599359aa4f95c8ce0a383a02e90956af0189ef14fec6263a4c5323a44e97005a2213a4c68a0eaa0ad3a0c18a1fc4b2b9a9a06d29bc85e4fea24102fc0be3a0a06502fce9602f8e9229b96ae2ca977a2ca921225a8d7a3828e0e379899226191b25dd9aba84d8a395abce9629b999619e8e0a17885325a5c55a7594b2b9898b2957cd9926af4e9702f8e9225a8a6e665867a3828e0e2688992a46a2460cda922806a9b615697223a5848e57ca75e5a583aa7159cae1319c4d3a4ce9226896ae89194f15abce9226896ad687cb9e60456af0d1a2465de4feb1a294a13a4d9965ab8e0a178855a29b867a3fa8e823a4853219e9d561a283465284feb38285e21568a6e665867a68b96ad3a4cfea55140bf02f8e925abd4ca0d1973d3a4d6ae02f8e0a268855a1788e915abc0be29b999619e89a23a485323fa9d4618b954d481c2920a095413a4e24653c83465de44f7006a1f102fda4e2618dfe3829a1e0a9829a9ce895e998920629b999619e8e0e268899a264898689183360cc8e823a58e9279b9a9e70b80be13d834a5aba01e4f656af4a4a21e5ab44f75de96d6)) (q (ReplayFast.packedGroup 6 0xa98701816e03289f5fe38f494d95e3d78e5f35fb72568d3aa65559730095957ded3965d6a0aa5f156eb5ba97860ea963520cc8320085f6f7afa45d7d4c95a34aa1317c4cd827ed5e072ee9e05797c88aa285e43802a19d730c9e68a257477d39745601d8061755c83259a4a16d9c2a20e385d16bec9322cea2c2790582f8aca49260b803d6a9d79e59383aa5c2491b2cd89626ab4717004908e0b38716246599f66aa72e718585f4dc93928f493b1616c27a7f658575fb8619614c18a88a584f50592869a0584b1109f7960bd97602d580f705803d1fecbda1fe87f21bba211601e12217457ef24d8acea5b57c31aaa4295e3e3d25d84f233c881b95dddf66047a9ed5d5e36223557230ab95ad248c6a6594833a7c481d200889215bccc1a83c4bdb2f6a56d5b4e9d272c4b272848b26a3c410b0a8810959eccd60ab42b318582b2116565336486a6187563f36486a63aa52632aba4767be4eab3aa92623ab559f7db8bb6827559b6d9a05a730415730d9eee055559706ba189564c4a69db84ad563e67e42654d728994d555de06289954ff6899a2a3169a31535ca2e30b54ab2f7a10551fc1d2a17544b005837e040a311445c1d244551b746d81126004adf1df884a2728bfa27a83068b68df22b751b704491b660152c70eaa112853526b1a98339248e262248a26e045a01a9f0829690aa6c600f860e499c1ca031526337f8eed46dc11246d980e5ff944a252a49641ca00a5b4a2da5ea51b746d911e04497fe8f3944a252a49641e906241c902e37f81124989776853a32658852631a9a2260ce8bee06a81d28f097ed44ac84a52d8bfe44a51b7044980a5ff944a252a49641d9ffa52d97a9411cdf227a904544ad226443511f044a2a2437c1125ff505306084b540dceeea5c4dab1e68b852aacaeea10496f2ce837aa3c43b392084a5044caaa04492de25b411336a83b25578112272896e80da8d25768b2205a8306615985a5e3867a1a3a3d27f9975644c8f3a8299ffa0caa97e7d4a06d3a9e6264fa4e0fa83913125bc96e6138dab36aa3cd25bc96e2aac1128a697c125bc1120ec955e36a8b2225ba98238388660d29852617978e7f9913a43596f22fe9afa2aa4e0f92e834a616496f0ec955e36a8b22044896e0ec81125578b220d2985649a93468db978d25bc34a219816a0c189ca616985649aa03a8e7867a2e794b6614830e0c4896e447832a435827a702a72658f4dab57681112e5c94a29b4adf44c913a40790369dc481b27a877e300a52e44c881a44e45b735ca6fd044c5b66678ea604485b6a608ade36a8b965354dab3b098492b7d59a46d83b25578ade5678b9653f934699c95912e5e31a51f94a92b7cd7a3b086a27f88daa5948e0e2b7893a2e54ea70d185b7044a98216d4bf3260899a39545b75f0811216d8bf136ac6a27f44bf35e398562fca6726134bf349a83b255793466168ec22fc45b704498565f085b68c6984d16dc67a56383b2557a242443902e0d08daa2c84113044999e3a9811216d92de60b4ea704488a20ec955e3a9959292590728029176567a2da52a4ea70d181110acc54e908411316d97c261581124b7984d044c3b2557985256381120ae97560a086463a9985a8a9a3b281a8daa60e903644e82b13a9ceba6f1411359ea4ba616a8d204445b716d999e1af85b60ec955e27188a20d28dee2c88ea63b1a8d20d191b656594fe567a34e1a394aa44aa7b62109576074928e0719f4e708803d3a9c8a22b7c67a29b834656445b70ec926a56397c2614830637b867a3a98ade3b1985a87f9756a34978e7f9868e59e913244da0a67fe8fca0d0866a16d8b221178b8a129838e0dea42a58fa07a1fb4adf3a9867a614958e49a83b255789c638588a26138eda2e7a242443911a40b90620d08b2236aa49a5e3863a1e2a14e2b78ad658f838604084593a9c67a614958e1ad978e18e9d8938ce37681e4dab81aa5165bc983a06aa2f1361c7ee4fa4bf335e8e3121cc8727979aa68334b9735ea2ce3778aae80c43b30ec87a651297c12b7e37235ba7968f943b32b783b21e9944a613985a0c18df21af8ed23b59856614867a2738d6a5b286928be913259e8f3a8299ffa2f3a97e19aa06e14b845e335a43a9e54b8f09ea7e52b7c3b21e9944a6138ade3b1926a4b14adf1e9944a56383b26138ec659e9c828ec453b5c88d850ecc3b21e9944a59e43b31e9944a414a8d20ec91765e3985230f985a7f991364188fca43289da2f7985a5e3853a2aae32658f453b18da14e2bb8daa23f8cd64228e5e2689bf50ecc7a6512a8d25e383b280e98590eccd9e0c1926649887a627a8df27f98d728f4868e44c913a5d58f3a8299ffa3a9985619e89cea5fa06e38b866a14b853a3358b962e385d61768d0a0de827a437963e0ca8a0e04b8bf20ec8ade2aa89021c386c6407585f49aa36d414d1761e9944a61687a65129052a34985e044d58e61488a25e3863a9809fe68cb868e2b58aee44d8cd658f837a986924e) (ReplayFast.packedGroup 6 0x8209c6964ac9ce5a298725058952191992a60d97da61197d20c18dee8c5a336884910d5f6e06a5f6592b4a184ee2f3888e885a0865f6e34a8cd97d14b1c1120ae82866f550db35a9e35207d39e8f493bd1e6cdea37b97d90bac03a0b493120ba981a5cf981e2738dea0a089ea0a297fe1e697e247ea38a5de8d829b296d65eb97f21a48ade0c1877e94b9812206913222481aa4079c220cc9e2e64a479b607879a6048ee65cf981a37a828a5ff895a229923a0d093d2062a38e5de8d8224d96d62fe9df630c881e2b09ed62f69a9d1e6d73e6068dea0a297fe43a895a48ea04a1ba8b3622196a634487621e490d90bac03a606973e607a1fe605403b00e82eaa6082ea00e879a5cf981e4b1977a3609c925ff95da27082924f497ae79098125b58df20c1a2da14386922fe913244e8f3a8298f920ca9e5207a852e8ea5e43360a015724cd8225a88a69488d2a52ac74a37652c7607a38a5cf4cc3142a8c91e6d5465368ece50ca8aa7f842eb00e936e1e6a8d2330811250082ea8d2811225094aa5a7968e5c992de5d6a0a24b154ab843a18e40f976e9aa96b1330e8d2330940361c97ca5d7a3d25e54cc34b78cc25d697665a797325a397268b691364188fca39392c78c995f5393c6364b14cc34b789d6a018cc23938df28f493965aca2da238869244c91368299062794a32614b96020e794029e34e4f5b0976e5f1869618b911244d90623f292c68c99611330d7d25c2979e18b85323308ed261a95da505850e73b4cc384296951e6d36e00e93125cf981e6058d6a5eb879a5ffa10e40fa00a8be96d51e6d73e275895e229981e5eba3d25de8df20c1981635a923a5b586928be913244da0a6418866a1179c926048eea238a8069eaa16e33097e22b797f29b28d8a9cd8a3a393879a335a0be9e383120c3962600f81da47f4cc3238a16e275a8062298bde52a9faa1ba8d1a0a68cc228ea92ea2c886e30c5c93275895e2298d6a48ea806238a7aa84897e227289325fc9c0a206a1264f4493321e89329b25c0b300884e06ba0994dbd546a349fe1163e3d24e2403b00e93124ca89ce5a2948259983064db869a3a9a026753a3f6820833a7eb9c925a043c737b9ff50bad7d25d9979e16f9871052c9ce7ef403b1639e42822869a809a0828fd9fae753833a9d283c61ae8ea63b6a37a00e9c0aa38814a92c82ea9c580827e7845a1238c9212a4ea71a68ea5724cd9e8de811200e9c928a9637b257a662a38608b60696d65cf923a60797ae2738dea0c1869247aa37a5ff9816229895a36089361c29e567f6806a02d829a9a0982e00f93d25fc831206b881a73283325f88842216a41a274a86e6045e4355195ae54995aa53694ae1a491ea1a6a37a04495a625693ae14ba97e764a0a63359132822a2da3b595a1613c16a4d951eb8bf920e23e9e42443458f8e69fe2613a3825e697265ac976e27386920c1a37a5e59fda795806aa35858e4e5a2da44c9ffa7ef920e52d8cd6044a04a5e1458f810896a1a48dea3b5858e2c18cd67ef910e3f8a00a19aa19e39c8d6613184ea47a9c798e0d84e5e38d722738dea8e7969e5a397328be830644c8f3a8299ffa19a8e2e1178b8a8e0975e8fe9fd98e0c9ce5cc8d725a7a2fa44c9ffa7ef8dea5a38306829866a1178e2e3cea38225797322e28306273a3fa0bd639f37a89ce8f496c21a5a25e44c9ffa7ef8e2e3358cf234097ca0449fda795a04216397c62e7a04a5ef458f3b5a27e7b6858d613d8765f497665e7970a273830614c868aa5f9d923fb8cf23408f4261c811225a9fda09ea0420a6832a61382167395fe356b95027f895258e6d73e8e4d77a8e3d81e8e2e3d25eb637b33c9fed8ddc6967fb543350c81117fbc9ce7fb618f18ba18d8dccb9e54e5bcb0a19bc98a8c8e2255a7aa8a8636f062a9dd8dac37a11462c30dea2c1666ddf66669b81828cd6a8c3a0a285363630e9844d8d7d78e5e6634f0a88be582bc022074a0ae1e85fdf0629fdd4dbd65e596936e59963330a5854e8fa598f155998d8cbcbcea1440ff03fa68d067c19e274a4c92d1de327274a6b29a8b4517ec3aa17e446737e846619a6317273a0c913bc18a13b42b380682b18bbe55e18762eb2b5a3098b7c6d64a562c36fba7418a9c94233b9755863c9c20a4a18d8a8e16e844480b21188092acc07e2ac4ba728f8ba57cac6a67ca5cd70629cd5151c57615161bb250a1b9796c5c2796442301284216dac7c26da51d308b91d14a5c9c24a54703257870149bc87a49b629b3048c0a306802228e5fcb89a8c0a304a8c60089fc900ec03a99b628b259a7c5151c40215150a32a490a1881df561dc4f3f0518f3d24cc932362a205899e70e30b62132419cc184ce3d250961232f188861e5a2c9365cd96a0f47971e59faa1ba88860a6a92d50be01a50b5eab3ad9ea93bfc66a3bf8e2d844de4a836610707481cd82ac3c61865d932739d91818c11e4424d335689f7a61a4b1f35e8ebe8b9a886a6f895a34c8b1e3734703))) (q (q (ReplayFast.packedGroup 6 0x269d81100c40275f5f0f7b98d468965efb48194c9729caae7a75c37262a285706d6d60d2933d0b0c3320c382c16ebd6266e3c34a4bc566f59b99f56bacb52a4f5aab02e9b5557cc4ea68d457718f9c1a15d9b8d18fc5721679bad0fce81a18f954d0fbd5f20fb83f21029aa90fbdc366ba83ee7295abb2299ab97b3c5ea71941a79b7a01e564415b05681a5794d62aa4485064f55c5729c9ef92dfcb7e7b35b5f7159b5e12e9b51715c4c27155e371138ac6a3c5dff01ba5f5764e6127574e9f24b89923a75d8301080d575ec31a6335d770839b2d753cef67335ca368e9a22232992d6ffcf7a91a5b7f0d984d27b75adf6b79aea1099d796b7c42e10a9add467e1d613184c26df50bb08a9dd1000dbfe42c90ba7ba8f560d5919e7288002733c4d295d5cc33d48f9e07f851d724c1fe4be5bff295a9496f8cf0e95e5bbf0889ef14f3d00e3c39b6a4f39dca6eec7427765a9f110a9555bbc1ee7a550a377c9de61e990a228f9d1231787a65bb9cb20ff8a9a6a79ce2121c49212156ef10e8ac67e650a37799df677c9d125bb90a16d3c3f67625a9f2d484ba8c7a93d6a4c3e6295a94613490b242e9eea3d5a576000919d660d7524754ba7a528ba629499827795a1f1f59dca29487a6a5290b242e9eea3de900e0d9a69e72c9de62ae843e97b849273891927bd9b81684de8a6f5599b1f099831d09dc93e2de824274f2307882326e0809646481321308f223e2592b12e9cb1617daf277290ab0138a465b990aa96244731d6974d066dd120199df208ea6ee738875a0669de66e08c5e04c81fe11c509f76286be0b89549066ddf27798a3e7448c5e01e813a08c819a1249ce22d497da72c92ce77d8c9e9628a92131889642787fea6e57db12e8a9a2bd8ffea4f578f07e998111ce54677d978e1478fa23e690a63de847227e8a022bd578f13084ba6e09cb210ea55d5d4c40e762574f77996ef10a9d8911bdeea3dea34611a846e6e0800a2808b560ef9df69579cb12a9d77a5b583aa58940ab2a980aa0ef56cf2089e9d5a7d626604850a5b554ab4f49812144962550cdcb21339d11500d7d25e7868a5c253ef12e84c213199994b1cb6e2e081a7069848d482d20a6065287271a88d4a0da92587527f2e09f0d47bd1ee4ca520b68797e147bd67e2e796753bfc3062739fe61a391323cea0a67fe8efe0ca50db5508cee5534e0f7f9868e38350475ea97b233b97b53cfc3fa6ff4e9383b8e75340cd028cf95bd241dc3a15c9d591aec26e92c46671cb9f4518ac50e141964113dc18a9ee428b2298f3d00ec03a0a2862a13d9766a3497261ae86660b49d8a7ec863a5d746bb5c982ca3b3975e18e97320c18df21a39fe675d913244d87ee73ba0a63f2866a12ea8bd13dc03a0a2862aa3482d213d8ece7ec943113dc90676289061ae8ed27de82820b49bba13d8e960d0985e1ab9cee1fb8bfa7608c3230d905a0749b4e7334907191a5051aed872191979e0a097d214ca9e5199c2d24b1462b5cf93120a2803a1ae981e18a97fe4369816241863e589866687797f1199d81e5ff96d65eb830637c869294b91328298b02199857a0ab4907607862a5ff90da60582d20ae82826f199263b297ae94c977a360a97a604981e5fc8bf630c9bbd18ac90618f864618a9626605977a34a9f69241c8a68e48906256a52234a8d8252a490760789ea0a098162548d6a24197e227297ae0c18df23a496d68be913244d8f3a4078f2e0ca890a68481620b98eea032a3ed3a4c77a1dfa0565fc49071ba9cd51aed1ee00e44ef21290450bac2ea2fe8bf65b342eb5fd8c025b642d71e3a2c90a2c03a0ba828a0b5869a5d8976637a965a5cc830649f84ee4eb852e5a786927648666335a0a644ca2da5d686173b5a27d13bd7320c1869a5d8976637a89ce4828616945a06a1aea42a06a969e5d48eda040869213b881a5d342d75d8965a5d997261ab8dea273920a0b486861fba25e5cc913244d83068299ffa3f2a97e19a8e2e81e852e1178b8a57d84ae3a4918e05d827a0b5a3ea90846170b4918d0a2c03a0ba89060a298768d78d821a6861614b82825f3830637c92825c18692199a0a644ca2da6198ed66f89f7289f52838d7927f1a69d4d0a2c90600e828a0ba4e930c189ce3cea0a67fe832a19a93ee38b428b0a2a8d20a082d21aba6721a187ee3a49bba73b9f7a13d8e962fe9d824168c3672184ba7334e9337a862a5db93968b691328299ffa794857a052428b0b497d237b828a044895a5c28e925e78ff31a68d82820a3f67db86153a4cdee0c189ce0b2862a14c868a3a48ff282c964e3358d667d9490700e82ea0d08906504986e61d90da044927e3b698665f3978e5e6869a81a8c325c196ee77f527f4a0978e6a79799241c34249f8eda241a1fe618940e50097ca1a6a06a30c97022fe9dfd241c9ce4a19872505895219197da61197d20c18dee8c5a33644389068d29cc25c6a026a62983549fd92a37aa1fe0a2927e50381125009a9f1a6971a) (ReplayFast.packedGroup 6 0x772804e1934aa33158aa1334c7425b9804e7724cb31338a06738445b12584592e9c29e3ea4b4f21388625fc4a7708ba925295d54618e977920ce16e3349e491b3c95a3448dcd148c6ce1b48831136dcae12e9cdd121ca76a5944730d095ad0edcbd656740030009df20ed847274485220f8843e10e9de66bc8c5e13684866cc820e14a8fa23c39eee7589b81136c6be11c8002148843e7799df62a49df22d383b63278a3e7448c5e762843a6bc83e2491924248f8a566e0814e5b684da7709f4a759a6060e0837a12497426cc857a0839dfa4f5852a3e8908e4278cb2a6d90ae3564a5777d9d1213796d9148c4720ed80021af98927449df26909df6312852258a8e1a5d3452377c9d1277d8c4a3278ca6a559b824c484de1249b3207b85223e790666668ba511cc6be0ed931212d814230d9c4277c9d124c484b611c83e22959df63128f2260496da1379b820d29ef24f5804a08b9af13c8ddf27449df631284720f89c42295800232784426bc804a6ef44730ed80021af9c426249df27448a5677d8c4a11c962a3278ca6a5587421d69b827729af207e96ad11cd75274443b777c9a42000847230f83b67448c5e779869f10f8e190edc47230f9df20009c4274484a63188c5e31293127769de677d99820f884421ac9af20ed9b827cb869ea3944731af84713c6cfa23d5894d386ca72151c54697a4473738800211c83e2386843e10e9af24c483b612b9b823c692ce32b8f893c6dd1277d8c9e13196d911cdce277c80027448f1a9579b8213091923de8f9a146852207e82066bc84727764f1b386931212b9ce27629d120008f1a58a842a1099de696d9af13c6ddf601e9d1277c8c9e329875a6bc842668799963c8a48a6e04f130d293d9386c4a64c44d0b124a5f1336e5be2bce5c22bc4bab2b19fa52bcd19e56644336b79d0673b84326b448bb1a4981d151caba96c80c2775419b3609ab9001c41e75f40031af9cb277c80060f880027798a9a28f9d12317819a6cc96ee4c49b8212d84ae0de85462bd9742762821614a93d63e88116429954a1918af1151d6ee6e09af26df9eee77d419b0009de677c9d123179cb200183e2151819a2ea849222e91d20788f1a6e04bab77c9d123178a3e7388b525f6419b15180027799df27448c5e72c80060f893121299aea6e0822e0668af732b9b76327454715180030018b4200043b77449df27388b5265e400372c9df200183e274480026cc931212d84ae1119af20838af677d8aae0ed8fa2336852a1459dda30f84ce5b39b810eddd1272c80026cc80060f8931212d84466bc8042083809a6f89d89000dd1272c9df200183e20008c3e3128c6277d9dda2ab87427728a520ed84466bc804e2ea9b8208c96ce8f29ce21e984ba1b890163e982221454bab01384ce07e96e63c48fa614543b71d09dca2ab9d1272c9c42018931212996ce23b9b81000dd1272c9df22ea9b8200084466bc9d8a0268b3e6088d0a74483e273884ba4c4851a0de8fa25d08ef618b83b5342c492981400377c9cb27448baa6e083e271093121298d0a6bca52a1e99eee77d80026a49bb9342ca560128af67bc9df60899dda036cc8a0364bab0f884ce2ea9c421119af266581fa73885263e88ef60d9848677d4bab1338a561468fa23d5a5560d59af21d49dc92a8df0a0d94a0741b9f1522ec1421249ec1225c3464ae4547115800511bcdfe8f8419b4f5834a60440db2ab96cd02ac34a47e400772c800602a9de674483fe77c8c5e7ec40ab72c80067449df26d390560018f5e3679d126d39df206690a2776874277280aa6cc820e7daa53a6da40ab4289dda6d38af677d8742772804e294809a4759a3e691974a01e849215a85467389dfa12e8b5265e9b82208823222587a61b8900640490164069eea3de846e43990be3c5a93e02a83b697183062ea80da2818aa20b281362738e1a34288ba8c0597b07ea561428db4e3188226590852a3e88f0e0d180dd066dd126d3819a4754f5f77c9d126d38f5e415daf21d69dda3189fb13d7ddf27449b4e475819a7159df62bdcc4a6df419b0269d1277c9c42129804a4158f4e3d79eea3c4836603596e677d82266e08aae5b39dd9001cc3e74480067798cae3278a9a0ff8af66eb819a6cc91d612b9b7665e9b81066d0a20665baf74483fe47584a66dd9b826bac4ce7b796b92bdcc3e0019de62a69d120ff9bae6bc9df228f8af66cc820e010a1d92bddd1277983fe77c8a3e2a68cae30f88862bd81a23ff9ce212e9ae9151e4726db9bd67629d6669882de17a85469fc5baf6bc9df228f9c4290384214f3cffe2bd40077449df27fd91d60019af24f38c8a1d49dda77287b66eb819204696360d194414f3c75a32940074758c3e0269b7e77d8c8a776822614a8fa23e68f563c38f7a4159c424f380d66cc80061249ce212ea5c57fddb4e7445b5f6d7a9d97f8c06e9b75fb31af96297e7cd1e8a65baf1af9bad372c34a4f54dbf36f8dca8655f7b0d293dd5a1c98a5a15f6b)) (q (ReplayFast.packedGroup 6 0x4dc9b247c867a0c189b6278834a2ab92b24448696383934644c852e4afa0a67fe84669078cd617685d6812827a0e381120ad893e04d9f4e1ffa90d0dac6be3b6a8d20d1836910ccbfa27e436b40696ca36789b627886ae1a184620da867a54d91122fe913a44f90d6420865627c843221481d2547465724f89ee0448c7234ea04a43d443327ca496210a80a546436b5b2856a73b86c654d84320f8837a1959c063f68f52245836e0da8a5e0169a1910cd45e0ea9c6696ea5ea10c46c773b91122fe91327439ffa7b58c327ef81d23359f4e93d9baa0de9ce69709ecd118c56a53b95120c18dee19ea2da2fe99ae73b913274386528299ffa4078c323f591d211985721ff84621b1501b51a949251b867a40651e70d19ad5474c69227d51af3ac9fb93c6e4963c6519f6128619450c69237c8e7aa618bee6ed984144ac47250550e72f3818a2239c3542fdf8e603482f263882d42bc88271646173358615428c34a4e193ba4ce8cee8dd509f7faa13926cc34a0d192b514dc18214d464f26c91aa193876a0c191328299ffa27da88e1178b8a5f0906f0e3818212a50670d19091415c10271c41bfa7081be33b9462408c6927fb43eb6b29ab20fa9ae53bcc8565f74cff82ba021339c68e1a4a4e12abc3460d292d91c5e6f64a6957114dc8924cd43631a38692526426714d826506fcdea9b081bd04ddfe644c8b0223486c28298f3a44d868e35c975633f8ce62278dee0c18e0e2ab832a0d889f614d813601587163bc501b26c9fe644c9ffa7efa24233583460d294764a9888a5dd96693c6cf1a54e5017492834a0d193e28089555404e0c20444fdf192a1013e9caee9804f9f8d0a8113e2c8a625697ed3d7c1aa3304f1f81581c62609fb53c6c34a27c92ba386c852823953d334cd3a2569105320c9563204cb30c18dee2739129320c11e4808b3e1dda3692fac4de8604bab17894a250f9e327aca729225c0aa2254b7f8bda06d2dbc34a4e243af35b86360eb86052abc89e26f901d2a8c27a0aa9fd604449c727196f52a7cdee0c19021299c8b60a19ef9126c9be1264a03960861927ece7239d8dea37c8d725dc49f737c8669253d38a85392f117cc5f255247e39e29e291f7c2d27ac86325df476b5459fe653c45f360886465d041f71da81f617c476b08881fe0859a8d0bac2ea4c246f78dc9551082c20a08582226a546637faa88d193d5161a394f1082dace0829b1d17fcd6e86a45732e79285151c85aa4145271bd8931145c3061a48819135c54e615449b271955d122c9be5d544837ac95fd116c9be9e041bf26f8cee250a0e506ee5de108412b21793c5000c12a74486be6bc81ba0009cb29579df606f9de610b8c5258a41bf06e812a000a95672c400306e812a74486be6bc80020fe95e612e845906ec12a74486be6bc9b8206e81be779842e58a8c5277d989273884c257941bf04a800229981ba690854506edaf27449cb20fe86be04a9b8213395e504add126bc822204a81ba7769d127798c661af9af21da93d6604800206f97f6211a4165f941bf7769d127798c6617f909d04ac12a0f8800206f843e7629ea67109d121af9af27389f261208f5a3d48fde3e7851613193ee12f9df61789dc29a89d6615c97f9120c04a00083560da8662772859e77e87e268441bf06e9dda04a83e274486be6bc9cb22a89df64c481be7bb9ce106fc09a00084ba14583be3e88f9a27d8a023d58f7a253a536710849e6cc41bb04a83e274486be00081ba3209df606f9de631493d608c9b32954845b7a99ce106fc12a0009ea606e812a0008c8277d83e27449af273884c647985160028fa23c3864d06ec12a0f89d126bc800272c809a06e9de61148a9a06f814e125848906fdce212e83bd06edaf272c809a000812a0f89d1206e9df62a784d20ef41bb2d88aae953412b74486be6bc80026e081fa04a9de606e9dda31998124f582461da87e246b97e61c6a6b106ec12a7799d126bc9b8207e80960f8800206f9df631484de61785261f48fa23e68f563c78e1a738813206e41bf120812a6bc9b8200081be2ea845a2df41bf2b180022d89d1207e80960f89ce213081be1ff8c2d120c12a7799d126bc9b8207e80960f89cb21338a9a0ef412b6e083e274486be6bc812a77d84de120843e1269dda31596d9126c0021358b6e29989fa1f7849a2fa49fb7449b327c78fa23c38cd1120dd126e09df61379af207e809672c8a9e0ef412b7449af26e081fa02583e21af80021209cb210f812a77684d6874914209193d64f4885e79993c5135dc4274481fa73884c2958851627e8f1904ac0027449a4232c8baa87491421ff9b3204a84d67708e9a1ce4cb37109d1273884c21d08516772a9c63e844830008b627449af26e081fa02583e21338cb23d7848132cccb27444f5f000849a12583be1459b3271089f69528fa13c8c4967b14e1b000a50a1089c4104ac12a84d9f1d06fdd12738813206f8f1e7c543bf7c683bd2a8c2261348aa1193c742) (ReplayFast.packedGroup 6 0x225a01a2f0953a9ed953e6ed8882074872630d824e6d79c220cc9f9a0c380e92f0cbce13d888e06284ae2cd9f212c9cd8204d951646a81be225a01a5288b261a99f2aa69a3f67f3a42a0e18c369f64b2704d954a26d95563b9a2da7c4913e550908224f8f192bcc6a67f44a9f82b91691acc52e17e4663262a07514ec66244445032bc9b5d06fd31204dc1364b7834604d81be1408a9ea34a6720de8b266b58efe1af450304d92de14081361ac81be242834657191c61a88ec614e490b2858392200cbc298f450304d92de14081be47945030d190421ac81364b781be26d953251683061fb92dea34950e0ea8d7237c8686278a67256fa1ee26e863644c913644e8fca3e48606242901e1dea0565618c0216d880255b85020628bce4c650431aca8d204d92de06f834678c8e6682b953254394ba516836290a83aa72781820c89b0d2a7c1bea8281351acc3461ac869a2a746b304d81be1ac8ed24ca4d0352694fa53d8c0220248b722d942506fc13680d834604d9042a3481be54d949e53b8dea35c869686791322c09ffa99c952e57489b25488c8251b41bf0d289b61ab868634081be4b692d247e92a506fc13641086be340a8d21ab87ee1a18e1606f837a2c98eff324a4f63208d4d324ca2628ba8f2324a63d0a7cefe14b827a17441bf82ba9c2524867a0c189b626ea1ee06f9fee93e884244c81123358e0e3ce852e176827a0a7832a05882528958249410c13680d83460d2a8d226d8d0241092da4ad92d24ac868e47e8a9d410c6ae1fb868682ba8d2415894a480953650e94ee37aa1ea18d9136410a15a4188fca5488ad685d85fa2298cd614b8956176a01a9cba0de03b8405480e8d21ab86861fb905626d867a66491fa517951218d83aa430dc86336d0c233651fb37ba1ea47cc46244c505726d95c254b950a7f9913266484633cea0a67fe8461340e67204dd17604d4a9f664909122dd3ba7f9939921cc9ce2a742eb30f82e91e5c3fe6ba43f30f883f11b4c8b6340463f1b48795148d25241543af21ca0010c2c52290f42670c282650b3c2ce0eb45ff18e85fd02ac1e202a4593164863d42ac42e42a51cf2589e5d1b3cd761b351cb10e9dfd1c4c9e61c450f7a359f85169c56a169508b19e99891e5c7021e550571c0a12121cd25221c440b102a1d9406c06a7dd4f9f3b2a0652e3c6965654a970f8a1f501dc38e177807612846c7406932904dc3461af86c604d8a960d345fb18d85f92a5d52a56e8ece56c9486a34939652c89b6278830637c89ba7f9913244d8fca2a5945218d908a242901e1dea05655f85b655989da2f7a36d2a5e8d2a0a837a5598a9628fc84655f46c71af83461b149ef22985528a846c704d96ca27ba8d21b18aae3b395c225296ca26d90f627c907241d907a41f8f3a41890d654d902e3f095123b395c235b856a0c1868a393945ea0a837a55c8a965628a3e2ffa3be4899e6a06a84ce2449f4e182811e331865e2e3823d2a5d0560749f4e33182b6351a4f67b581cd28fd02e47391ca30c958a2ff922679a8c7231d9c0e37d8dfa2a58a3e3e750f7214885e562912655c46c73b389b68df86c643da3de2528bfa47ca5ae80351f321a92b543dcece26d834a4b4894a26e90f6214a4a60de92c22768bdea1386ae799a72298f9ae29d446c73b389b61b1850a245a2da44f908247c894a26ea496210885247e51f33b3950a515811ea0a837a8c4956a4a385b656046c73b389b624586928b6913e42086c625289ba925884221491f282891fb47ea82a55681d290451fb510912651151f353d912653e46c78b6913a4358ece2fe86c6a0a811e55aa61a217a2e11b1d50a8b6913e420913a3e491363f286928df8bfa51583aa33084fa06a845e47c89f224e88fe1b188a147cc842217824a0629569466c69a3b389b60d291464b489ba210885292992c22768bde1e3a0268fd833a70d87e601fa49127bd49204da8d227b909143dc34a4b492b24a88a5f1a5a0a127bcece5b289b6245948a51a89ba59a8842214811e89e9479245e37e2fe952e53b894a1a5a00e214885e547a08e546436b3358b8a85a413704d919a0d1813626d89ed04dc6be04d932a0da8eda245834652e850e4b549171ab87ee1428346245945904dc6be0d1836a3b68a5e43da8d204d50f74a9850e5184a5f0daa8d25b286ae14286864068a5e54d945ea09957232ca1de5624a5f26d843244c8f3a8299ffa118891650e446337a830619e8462a5f436b0da8a5e4664fdb09e82861778d3a0444a5f0da89b60d189ef56e948637aa8d21ab93961a1a25e54a91320c1867a3838f3a8299ffa118dfbea23866a14b8cd62e2845e90e436b1af836a3b691e64caa8d226d86ae1a187ee0d1950e571953235c8bfa444913644e913e3f28f92420896211889170de811e80b4463543945a0ea8cc213e81aa117846227c837223f81121b1c60a229852e9cb9c4d118c842217824a062956d0dac6be0d1836a3b6a8d2118465783a8cc1118d01a))))) (q (q (ReplayFast.packedGroup 5 0x55480ea19e8dee06d94f20a3830606f89b6193954e2529bf254f94a21da953a9bd88462059072489890266b902e2fa464f04d955219e8dee553894a06f89b65528f1a29b907641e953a7fe90620628e2e8538b8a9c8943d0a3c34604d81b61aa828e02381be46a954e53c95561eb83622f288962eaa42a0de90510a3c34619341b704da7d60d181362258136023954e25289b61bd88fa9d1954a3c6907240b91aa1a98d9237fa1463ab855206f8b263358d423908e468ae953e06d8d4655041b704d808e553894a26d8f1a41e906241d8b0241c902e52891a64688eae2fb830606f889e23588ce0a3827e1b58bc254e86da8bc89ae205a25206c81b63698df637ea3952f0c18a4b887f52c9c6a63648dfe3ab8bee79b953a0ce89ef06a81d28f0953d23ec6f623e808e0d1830606f813626d89e246a954e55594a22528d6a37ca2fa44c913e225908227b9542227901e1dea05654fa6f67f7953923ec08e04d83461eb48734cf89ba4f847af26d954e555954a528894aa4a8f191bdc3461bd476b1ba81911bdc08e04d955254580ea19390361bda04a3488d4a8a6a9a51bdc136023954e252951646a953a0d292ba1bda6f66fc953d1bdc1be19e8dee26d90767fe8e2e2e286a6806a9a690a8c3641b464f04d94a2023955254580ea0c1867a37b954e26d89e23b8955668f89ba35a88428be91327fe901e38b877a1eb8b8a8b2953903ac136553894a06f89b627890da550a06e2278896443912221c90824138f1a27c88ce55287aa1b5819254e408f0d1864e03a8d2e06fa97604d89b646a954a1bd834a3c692ba23d88fa24f9542275a51a023a42a1a191ae555a23e54f928e3c746f7a5d954a34b907241fa00a435876a5558dfe3aca26a79ba6762fb953a2e2885e8738c69193c0ea04da7d606fa9764d6834606f813626d91aa5529556528a2da44f90823c6893e27b954103ac34604d955203a86f604d951653c94a21a2867a06f89b627888962f0953a1938ebe6fc9a3e744953e4fb877e422464f04d889619e81be19395551bdc136552889604d94a203a95525458dee19e89b62788b261bd953a38b8a6e32c910e23c953e21c877a8154b2704d951653c94a21a28dee0c1867a06f818a3868b261178b8219a8fee420837247d95412c9c7a604d8b265508d3a9464b2704d8e1a06f818a37b867a26d837241d9ffa9b88e2d2bccee61aa9dc103ac1365548b2604d951637b867a04d951646a8af255594a21a481be) (ReplayFast.packedGroup 3 0x553894a06d94f206f89b63c6907641e9026418a14e50fa82a54e885e06c954235189d6578a0da22981be0de813646a89b64b184a2850818205da8221de877e90aa0de54f8e8e072a6d106cc13606f80ea06d94f2023954e25289b63c6907a418a14e50fa82a54e907641c8d6e21781be0de902640b813646991a20c189b627894a21b684a612d8b82058864e25d8df61f387ca2e686de815953e2ffa2f289481b2244870e1c4827e099464f0c1864d1b6c85e06f837a409813626d89e22e2811e19389761f3a1420589ea608f464f038a0fe1dea05654f40eb04d88960238136)) (ReplayFast.packedGroup 0 0x23c28e03a8dfe04d808e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,34422722620),(1,8310947625062949),(4,7154040715702963204),(8,105667),(11,10492578945065515),(13,17139791923348),(14,34138538044),(20,55399466),(29,16791891170437),(35,3265964134289929752),(42,50409489),(45,16934037426823),(47,66975412),(54,16455282546319),(55,18147316867081),(56,7516303142908367898),(57,16589227897489),(58,8878920418227736),(63,3843903184282652806),(66,14867744764549),(68,55673428),(74,3681702606172103184),(77,25951547489),(79,23123270281),(81,17209452206731),(82,26130479638588),(85,122539),(86,4511847916963993771),(92,529606906682960237564932),(94,7226147490568838),(99,14111831577733),(100,16588959996561),(102,33476152503),(103,8810965062721677),(104,27425327757),(105,4421847251198234789),(110,1892921763149646852),(111,24338575457),(113,54338187),(115,31998157454),(125,19095687185),(130,18826162193),(132,32140284627),(144,14313149501455),(154,14664814114449),(157,23931201683),(162,4511355061278941325),(163,17479080395323),(167,438449631027281303108873779),(171,45664479769),(172,1163845478589424568977553),(174,28501422229),(175,55404723),(176,14592727391364),(177,17074697111193),(179,10915478740161031),(181,16246439517901),(182,2292234987059063352),(186,17482446332527),(192,17075108172456),(194,14321484110980),(198,55388173),(211,32252174448),(213,39209685029),(214,7335878853892539431),(216,6414018142828056),(217,20218437193225),(218,33997777517),(219,20079522631717),(220,47270111824),(221,10280715587439108),(226,8494029630427793),(229,12392635386505),(230,20493315102218),(232,31856872077),(235,17626206412493),(236,4258587570662873732),(237,4620675451343701165),(238,10351840516657191),(239,1839195848674385926),(240,20217633197577),(241,8601768064565),(246,16036109568655),(250,9018628735259144),(251,8174203805136937),(252,4474338619714464297),(256,8310941580283401),(257,31182098473),(258,2021313869317673476),(264,39219120649),(268,6890379216408575023),(278,13378667734673980),(280,3849412841139204029499),(281,5660290128466959898),(282,20486200776202),(283,17626477992621),(284,17475181264913),(285,20492646372874),(286,5372203513187933706),(287,88235),(288,4474338759325839929),(289,34425133797),(290,2292234640508090388),(294,28507699805),(309,4439156313403248787),(310,4293419610724655663),(312,12515413874215),(313,55390856),(315,1173551973067065161242),(317,16588953952910),(320,6415260617046063),(325,1173569247700134419982),(328,17418430028441),(329,4349577111448945847),(333,32391897733),(334,1173624031762355088943),(335,10770410850248210),(336,10774259678341171),(337,14539888233554446),(338,10774259677816338),(340,34020880053),(348,13378805574179388),(349,6274108105978421),(351,32795871285),(352,9019439523588629),(354,12254117392437),(355,3465177982206503440),(356,12251946052133),(360,8953906156915894),(361,17612088571957),(363,32792193077),(365,4475091667938863),(367,8326480686645),(380,4476028297991479353),(382,5588725114964827689),(383,10915478740159513),(389,17143546860149),(392,4602480794249285775),(394,8455807071182353),(399,16590036113049),(405,3534590991695882244622),(408,34426185883),(409,33073504965),(411,31182900369),(423,16524002283173),(428,5590769863935942185),(429,67207863),(430,14592735259277),(433,615326652820746256414720536),(435,17625670078677),(436,4548364609753737752),(440,22278552193540),(441,22278554290692),(446,8600133712832664),(447,4548476777151961780),(448,28642194053),(449,31865277069),(452,35154629630594017426971280175883065234436),(453,852284662664673407862349336),(456,64596615),(457,16592452526734),(462,33078748369),(466,33078748357),(469,11970669802986004),(474,16590036097681),(477,52260007),(482,25854790888985),(485,7710687120911),(486,17488065918584),(488,34154317454),(491,2347212525655331993112),(495,8318039591262733),(503,8738942860153369),(504,8738942892453945),(507,50691630),(510,2236207099459112884876),(512,16592860961444),(514,4476813820862029),(515,17142340225160),(516,4476193597595150),(517,2201175560589974042),(518,600867454822469225690126),(519,4546041892792461840),(522,4512023838823888015),(523,16592453607631),(524,1197032073554855144809645),(525,16383207119502),(526,8495816743920270),(540,1201254572417338547664400),(549,25809723489),(552,33341648985),(554,24754071555621),(557,6890454128028348432),(558,8950037551543855),(564,11969020535539732),(565,11970670340647444),(568,66439893),(569,17142342847684),(570,17418832654996),(571,3372498558468),(577,4257672150975017525),(578,32406596269),(581,307449897880500185847493582360),(582,33483497156),(584,17548075938449),(588,4349578143049024695),(595,1777383969531477828612112),(603,4494080492489235113),(606,7570346339377648666),(618,620167088609873187894277258),(620,20438893114),(622,2292092597885236783),(625,1154960022196118910490),(635,1579044036009686687062552),(636,24202299093072),(637,5660993815908733978),(638,13457771907046462),(639,10773365787747858),(640,2272450765368905503364),(641,884326968397144079),(643,7011619336587609122),(647,22588497960),(655,2217325610672278772248),(661,6767926818684985),(663,2292093696853433897),(665,13218338613781),(666,2291727934576021056168),(667,2255782325351905339),(669,27686410889),(670,16315023723140),(672,16864779537037),(677,16317701770281),(679,34142519312),(680,3483157817789313595),(681,13218611249191),(682,2292093695781527081),(683,17475185998945),(684,14388849351306),(685,31333396690),(687,8953906156134070),(691,31061025959),(695,4476191179568687),(700,4584540201666772028),(701,4620181701080718985),(702,3465179622076604967),(703,24755147166248),(704,213845),(705,17625669553880),(711,4602449119008883892),(712,28491950096),(714,4406377164338744),(715,2300987368115119936166),(716,16661581497513),(721,6697560206506022),(723,14182003284497),(729,16318114931866),(730,1006394290253691112966),(731,13218604958262),(732,16455553885338),(733,9059459271852223),(735,4406377152540185),(736,104107),(739,5444822201351819793),(741,2256064901048203323),(745,34013014675),(747,8989433314516674),(748,2338025325771463683765),(751,17626206423733),(756,49882766),(758,8530935485400237),(761,40183941),(764,34426185931),(769,12885191690591278),(780,34154340046),(781,62740106),(800,4348976843323691665),(804,4638266805221413540),(810,2365605300280283996354),(812,4405822435391023),(815,4474338621886853684),(816,2787497856710645404174),(817,12531281242258),(819,8564948941235866),(820,17142344150709),(822,12529537153071),(825,6413468395929147),(826,17694120313015),(831,17488214831761),(832,974692347343962345073688),(834,44911245),(835,17557489050306),(844,2347066368949045215288),(852,17350524261044),(853,17350658468020),(856,17143950299793),(865,17137238618670),(869,15903245311671),(874,8812479994764970),(875,33860679705),(876,2183901135422660664),(877,8670225553190926),(879,17144094237833),(882,16518482026593),(884,34425137384),(888,9059734283714751),(899,8744166256178),(904,13484220849641564),(905,26130208839740),(908,4472477098725913),(915,3473576614477994679849),(916,34426185964),(920,199475),(922,2346020475817933680656),(923,26267917806654),(924,26267917802558),(925,26267916753982),(926,13449173917031486),(928,4259152931316128401),(932,1173497822252667522062),(933,24199113351),(935,34426707155),(936,17626476936372),(937,33470901913),(938,4602414281461956798),(956,3718156912039335953),(957,203559),(958,204595),(960,208749),(961,524607676662008246438916),(963,203529),(964,17068237844577),(966,3250091077289603280920),(968,16313001791653),(969,572496579138410235064342),(970,6146009968129091592),(971,215833),(972,219929),(973,34426678926),(974,213789),(975,4617537900775753737),(976,219933),(977,27961664140),(978,204577),(980,201509),(981,203557),(983,2788038397518522637865),(984,16315023723145),(985,10382140695120900),(987,17693851636392),(989,217897),(990,199467),(991,201515),(994,17144223191207),(996,217903),(997,221999),(999,8918789696095385),(1001,2292093692961116697),(1002,34013014676),(1003,201523),(1004,203571),(1005,10770410850248213),(1006,213813),(1007,17556546639550),(1008,211767),(1010,215863),(1012,196407),(1014,8774195845542421),(1015,6777679272675922457),(1016,211771),(1017,8742152990261),(1018,6765853272731160),(1020,4493199716432832664),(1023,208745),(1024,28635902600),(1026,3699591022661129),(1027,203589),(1028,25951547988),(1029,8953967477587041),(1030,8668986189621897),(1031,7516303143849202714),(1032,2292234987857016367),(1033,213837),(1034,217933),(1035,211791),(1041,8883532701166138),(1043,219989),(1046,32125832838),(1047,199535),(1048,215929),(1049,23125368929),(1050,28642208409),(1056,220001),(1057,34288803530),(1059,7155734524663464994),(1060,11840188891672),(1061,17418833472196),(1062,8989158429780633),(1063,13413989948366383),(1064,1172828140012783178905658),(1065,203625),(1066,3912690120793609),(1067,32400810636),(1069,2301041589711654978714),(1070,8317819975393809),(1071,4492423455844142212),(1072,6415108660026918),(1073,3509375631167682033724),(1074,17488635093185),(1077,217969),(1079,55623764),(1080,203637),(1081,16588953958033),(1082,33480354509),(1085,1182753860203731029666436),(1086,15971964000964),(1089,17143959761079),(1090,17139118461576),(1092,26267915415087),(1093,27836910737),(1095,55652436),(1097,17413864512145),(1098,17475185998944),(1099,6633704478085505041),(1104,924811587988485458278512175),(1108,99886),(1115,8458288513458712),(1116,31182112809),(1117,130753),(1118,9059527703480361),(1121,17418427929796),(1123,24199110708),(1124,20493046666767),(1126,42783704916103744572449102852074003992),(1127,8671391780516489),(1132,8606334626357),(1133,33349019732),(1134,34141465646),(1135,10218655781),(1136,5858521494303561229),(1138,11498338459785),(1139,17142207842449),(1140,5660993678332417050),(1141,45174824),(1143,17143558150849),(1146,4477016614663733),(1147,8882981866363488),(1148,3535818191886141652027),(1150,1672551306634309172283),(1151,24606219399),(1153,14594338744853),(1154,8882981871606368),(1155,26130200688181),(1158,16588953962641),(1159,17488627730074),(1162,2183901960995908116),(1163,1324406188633362905707030),(1171,7590440330579176985),(1173,66164829),(1174,43517250069),(1175,31320001161),(1176,8742249091669160),(1177,13628774617223),(1178,66940558),(1179,63297231),(1180,28103220877),(1181,17349582608037),(1183,16178660071066),(1184,4330646470907697201),(1186,28367202957),(1188,4406374602403381),(1189,45656344601),(1190,53813893),(1191,34022482645),(1195,12392769592971),(1201,17211736564907),(1203,16452050296461),(1207,66446017),(1215,33330098216),(1220,98476),(1226,66148476),(1228,34426181787),(1232,14592593963652),(1233,4477020376692279),(1236,2374991083310519007424),(1237,4406377427793464),(1238,34291970743),(1243,17478946177048),(1245,16516871413812),(1251,1192337413392952388069556),(1253,32260022326),(1259,33470115506),(1267,14327750141200424),(1274,33471167641),(1277,17625670832793),(1278,1126334332071501910554),(1279,3908425618297865),(1280,17479207796799),(1281,34154340069),(1291,7613176523859089),(1292,17614481939983),(1298,12530208809605),(1308,26078940292),(1311,31998188177),(1315,13449172698823739),(1322,8457466027229233),(1325,26130208037435),(1333,32677945038),(1343,8319483106091580),(1345,7434091261878297),(1367,28507678796),(1373,4620675176463976642),(1379,17556950051481),(1380,8636413162902696),(1394,2183724730905022996),(1395,4477021453315637),(1397,4477021459884569),(1398,78481),(1399,5588725115503012374),(1402,2256065243030253097),(1404,8388388432139815),(1406,15971281869448),(1407,4474338759325807144),(1409,7433265167522312),(1423,8989089587626167),(1428,66940582),(1429,7634448818185),(1432,10703691084751406),(1434,13285988573751),(1435,14519709497369),(1436,33074285715),(1438,45698296345),(1441,16245767637147),(1443,12531137281588),(1444,34154076905),(1445,9023853842954290),(1446,28357499529),(1447,16518488309809),(1448,10351840919839271),(1449,16590036112557),(1450,8883532701198453),(1453,17552106155673),(1454,20217631886863),(1457,4294123298166959667),(1458,98862),(1459,8460704181212815),(1460,4620675443809351718),(1463,8742242760060977),(1465,9292046858457604),(1466,7190141424670759),(1468,34288803470),(1470,17551704288921),(1475,4638583196686066380),(1476,30913940105),(1477,8737284881150504),(1478,13357530555012),(1479,2337267382308718059142),(1480,6133842786036793429),(1482,4582073167068590649),(1483,17343125158452),(1489,16589215046794),(1490,16035841395341),(1507,5480325431005552137),(1508,16795905088048),(1512,17693038444175),(1526,1034930895607344943143),(1537,6131276118674681941),(1539,13351211568260),(1547,4439156108712022660),(1555,6767788294432781),(1556,8918441256901265),(1557,8670227174614184),(1558,65352213),(1572,32122949799),(1583,8177296429310505),(1595,55409806),(1598,16524814699726),(1606,8319551822711436),(1610,9018614753812011),(1618,4403690527253647421),(1619,4403831274281687125),(1620,14523743890992),(1629,108174),(1630,3732916477632009),(1631,16246155302925),(1633,28369841842),(1635,1681901443488703082037),(1636,6803113887477905),(1639,7612353879236646),(1640,4403268670215770277),(1675,17139118999688),(1682,4619298923970853926),(1683,28501420679),(1688,17616115626549),(1702,4294862994614285867),(1703,31316582025),(1704,15965241806889),(1705,8949360036986919),(1706,14179207291023),(1707,16592589135556),(1709,17416687291012),(1711,8810758510844570),(1712,8917891906114700),(1726,8777915307479705),(1749,14179201261190),(1751,11704628443183),(1753,12462161474181),(1754,43515152909),(1755,16860340898436),(1757,16452051345033),(1762,4620675452686684840),(1763,13216725910056),(1764,50409616),(1770,16656067552914),(1778,6695212604225561),(1782,34290919665),(1786,4512023838823906458),(1787,8599577370372740),(1789,50672686),(1791,13706939178176551),(1792,17557487739565),(1794,2291985805800398353),(1797,72843),(1798,50405422),(1799,8989220301000346),(1801,17614509209641),(1802,16455675758730),(1803,61429391),(1807,6345098033178252),(1813,8742249091649701),(1815,6274233596401190),(1818,16590977704581),(1824,32400822937),(1828,4329376527436501007),(1832,8599512944781884),(1833,16524813638827),(1837,27419025549),(1838,54361233),(1840,10316724192169999),(1841,11970670340647477),(1842,1173568825486730616337),(1843,10351839843208710),(1845,17413593717393),(1850,17143954774724),(1854,8390129521842232),(1856,17623506569257),(1875,13975830168358406),(1884,4620604807452413122),(1885,4256331290099589641),(1886,28358809660),(1888,9291425161417222),(1892,8386134933010487),(1894,16248989606456),(1897,8313696806793753),(1900,17626477200055),(1901,17624190739000),(1907,8390129546748476),(1920,4295746327935242320),(1921,8352806940514442),(1927,9023586195264049),(1928,14038809517709),(1929,20079519484420),(1931,12390349482628),(1932,25549164711),(1933,16455141249700),(1934,25854794034713),(1935,15969545179801),(1936,34022482615),(1937,34291942071),(1938,8918308121838765),(1939,12815647716460587),(1940,8457466027237425),(1941,65352328),(1942,24069098133),(1944,31998451342),(1945,54368910),(1946,11759150178277958),(1947,17419646114477),(1948,31998184587),(1949,5984022775561750540),(1950,195425),(1951,181077),(1952,78472),(1953,40183944),(1954,32936921749),(1955,33612207251),(1956,13357117148292),(1957,3947871805906959),(1958,12531014640778),(1959,16524812852395),(1960,62215818),(1962,17557486938818),(1963,9023585660496494),(1965,17075369240229),(1966,2021313869860851215),(1967,32930621074),(1969,26486067365),(1970,15970887873160),(1971,5844736600204848),(1972,9059458332065983),(1973,34155127023),(1974,4620459319175228041),(1976,32928516757),(1977,26488164517),(1978,199463),(1979,62740111),(1980,2021134442903642116),(1981,30914203279),(1983,14871636823689),(1984,14181751398025),(1985,15696548432516),(1987,8918509842419877),(1991,10699422553873933),(1993,25814452364),(1996,32125832847),(1997,24474904231),(1998,32931145907),(1999,26757124263),(2000,16862759955090),(2001,64596678),(2002,25682597543),(2003,75406),(2004,34291970773),(2005,26747671684),(2006,12815647311435819),(2007,15973979627656),(2008,151333),(2009,33484826793),(2011,3970782157911961746),(2012,64317077),(2014,17343115753569),(2015,8742248285556901),(2016,40026002959),(2018,33460398216),(2019,33467740819),(2020,8742592823282856),(2021,9059457927827623),(2022,30914203273),(2023,4602590134737422517),(2024,2292234987869616190),(2026,55941780),(2027,97419),(2031,13378805574973500),(2032,34275421874),(2033,193377),(2034,17557489052401),(2037,8606197249556),(2038,65352340),(2040,16860475116169),(2041,51304494647),(2043,4477021460659260),(2044,215893),(2046,213885),(2047,15971964264072),(2049,17625670315673),(2050,211839),(2052,4477021452532756),(2053,34022485233),(2054,74379),(2056,17137235473041),(2057,50687642),(2058,28501420683),(2060,8777776389260469),(2061,66970305),(2062,66974401),(2063,33074291847),(2064,24474904213),(2065,16797136956100),(2066,64072397),(2067,16797136956052),(2068,17139791915668),(2069,54367377),(2070,2365677322208635611817),(2071,2356363947584030861464),(2072,17139118461585),(2074,27833757329),(2075,51035564091),(2076,17144362944706),(2078,10915890115400217),(2079,23380216818196),(2080,113342),(2083,54368913),(2084,34013014681),(2085,11056284949048885),(2087,17556679805122),(2088,1173551972789899779625),(2089,213819),(2090,16929599869575),(2091,66684561),(2092,295535712162958065967576086),(2093,78484),(2094,14869495901849),(2096,55929497),(2097,13378666921752117),(2098,13378667592840757),(2099,4566490692343406274),(2100,5848379133022758),(2101,8811239547181722),(2102,17419644021429),(2103,7507627165947014),(2104,2183901959383445524),(2108,32408968846),(2109,6147068119103343638),(2110,8918789697165520),(2113,62496401),(2115,45665790517),(2116,2338025255403793246893),(2117,1173551973891829162031),(2118,5848379135122985),(2119,8600679170529448),(2122,7588217796536585238),(2123,23110646325),(2124,2347209142995315878416),(2127,17557486935697),(2128,3065281999803544279626),(2129,34426713271),(2130,17418840021700),(2131,13237654151786025),(2132,17625667169945),(2133,8777844836624021),(2134,2292129433137478712),(2135,34291966669),(2136,40183953),(2137,8918308660563138),(2138,34021169307),(2139,17419776673986),(2140,56701461),(2141,13237654554439209),(2142,2291818251895484534920),(2143,13351212359300),(2145,9018614755384873),(2146,2787442124183145030158),(2148,8599498025885717),(2149,16936320738441),(2150,34141727886),(2152,33074291919),(2153,26267918594622),(2155,20965222272527),(2156,347214264061383060446128124438),(2157,66960055),(2158,4477021452532792),(2159,34402799657),(2160,15971963970184),(2161,33078227154),(2162,33484826865),(2164,16524806543015),(2167,33474564753),(2168,28642194065),(2169,27836097166),(2170,26267917808190),(2171,26267917515835),(2172,12529537196684),(2174,26267918594670),(2176,4477021452532795),(2177,4186954591854203012),(2178,17350251357876),(2179,8916310952596113),(2182,11704902686760),(2183,9023577350764591),(2184,17556950058174),(2185,34291178679),(2186,8918441256901260),(2187,66940594),(2188,32400839822),(2189,34022458039),(2190,1173569881637981285913),(2191,2291988142534986814),(2193,66940570),(2194,4331633287439130760),(2195,56709785),(2196,11759152459979334),(2198,28507736741),(2199,26267918564407),(2200,29035410065),(2201,2328765960813729651892),(2203,22722979985),(2204,17557489045720),(2205,17556950077656),(2207,17625670345385),(2208,17556950045337),(2210,33078748313),(2211,31998451402),(2212,17004905996424),(2213,13237654554439221),(2214,17556010557156),(2215,27560059528),(2218,2183901960995908164),(2219,8317901749967524),(2220,106123),(2221,3735818718447733892),(2222,8988677133934274),(2223,17144227410085),(2224,4402984784685772932),(2225,27295073995268),(2227,17556950855873),(2228,17616657270825),(2229,131244),(2230,26267915417135),(2231,45685713433),(2233,17556950080692),(2234,6637505352747212305),(2235,8671805038219407),(2236,11759356201950734),(2238,26267916727855),(2239,8744173873717),(2240,295536007888346133676176406),(2241,6837538849098884),(2242,6633774846025162257),(2243,13449173378825263),(2244,12529670623366),(2246,33483489975),(2248,8882986311865036),(2249,86681),(2250,16592589135496),(2251,16593398635181),(2252,24609370771),(2253,1155105404916419293237),(2254,50633406007),(2257,20486201562639),(2258,17479206497888),(2259,47526533),(2260,24467546166),(2261,2183901960056381496),(2262,26195163918416),(2264,31182899239),(2265,8949356814462480),(2266,8175235813952648),(2270,4548369295581459087),(2273,32397939345),(2281,23262731916),(2283,8918858411901613),(2286,12527383658550),(2287,11759150178277902),(2289,14038137640073),(2290,8460701361315983),(2292,17061146165),(2294,4546042442127009304),(2296,17626208770733),(2298,46737555),(2300,1465024077460194977409558),(2301,97427),(2303,97295),(2304,14321487258247),(2305,8847524773337796),(2306,1173497366922792041531),(2307,10316731723073576),(2310,14175577119366),(2311,13378666921752635),(2312,6837401410671753),(2314,26088120964),(2316,15971561606280),(2317,14183630446221),(2320,14871640493702),(2322,8425036893200008),(2323,4530356617359754420),(2326,4403268670215762066),(2327,4403268670215775896),(2328,2365749697011784975533),(2329,8988745981852851),(2331,16590036095633),(2332,32927468181),(2333,16524812864206),(2334,15147331832453),(2337,55941749),(2338,14038138165892),(2340,14251008269956),(2341,24204447887437),(2342,17549555475076),(2346,4548364609746659864),(2347,8953906156130998),(2349,2254473557982238286980),(2350,66976449),(2352,20438892590),(2361,12392092166184),(2362,4417793067936160312),(2363,28494080647),(2364,28494080651),(2365,16800080816804),(2371,17139786148505),(2372,31736813220),(2373,50687630),(2374,8599649847908376),(2375,8495820645179025),(2376,34022468292),(2377,8882986581084364),(2378,27417975433),(2379,13449173906783279),(2383,2021204811648344079),(2389,20079519484425),(2390,3948284123828237),(2391,32122162831),(2394,17343122012712),(2396,2021521471400058895),(2399,20910195366952),(2401,20218434833935),(2406,10316724192170000),(2407,32122162822),(2412,31316856454),(2413,31316856457),(2414,24471752329),(2415,24471752335),(2416,32125833383),(2419,15829951401609),(2420,31320526473),(2421,16036109831814),(2422,16448426692230),(2424,31317904009),(2425,153353),(2426,31320527015),(2430,8390129283606186),(2431,4548368743010462248),(2432,4476744286105113),(2435,16791892482729),(2437,17557489019545),(2441,33471426201),(2443,17626207216301),(2447,31736814244),(2452,2183831385149828661),(2460,65397441),(2463,34290894489),(2465,55390868),(2466,28360124552),(2468,6837676288580230),(2470,12461489343624),(2475,33073505487),(2477,15967257449126),(2479,16936996032166),(2482,64596687),(2483,17626478008540),(2490,27955371143),(2493,24202298039885),(2494,15971964227719),(2496,17349986081484),(2497,5921439236297348),(2498,26267914632247),(2500,15971961098887),(2502,17349582638796),(2503,16310719302276),(2504,16242135356044),(2507,14871640494247),(2508,4584540758821137588),(2509,8918651709779629),(2510,32527967893),(2513,34291966647),(2515,3284962043658266665),(2517,17488089810614),(2519,7614279933054598),(2520,16455154094728),(2521,7297070828166278),(2522,1155014416064719907354),(2523,16860475116173),(2526,174927),(2527,2365748992360926512301),(2531,13237654560991785),(2532,8918513877615797),(2534,44380820),(2535,4548370948487479412),(2536,4331069504783176261),(2537,4584569398563481652),(2538,31061025975),(2539,3465180458405622288),(2540,78357),(2543,25871467737656),(2544,24337789573),(2546,8176888432632456),(2549,25809699386),(2551,14588969297037),(2554,4477021453314601),(2557,9024613790091908),(2560,141381939357543657493976585222),(2561,29583815301),(2563,1033992172847954141190),(2564,20080730591269),(2566,6767791535354425),(2568,32806906516),(2569,27560071825),(2572,8458431308800589),(2573,7614144636588165),(2574,4476031120337096869),(2577,16262655541),(2578,34288803533),(2579,62496461),(2581,3471452994019823497271),(2584,3465143418608461840),(2586,13378805574976060),(2588,16662521303746),(2591,4494115953346693256),(2595,13378805572876348),(2597,6345098306590852),(2599,15973979627716),(2601,8494579525966476),(2603,34022468301),(2604,8812479994763946),(2605,9024343486090968),(2611,8315758391094823),(2612,98999),(2613,28367202948),(2618,29041982617),(2619,6344891878938756),(2620,15973836477092),(2622,3898088975819411588),(2626,7612355522146952),(2627,27687461007),(2629,17614476954121),(2630,25817063476),(2637,3898442472828771981),(2638,17142342847624),(2640,10281059184822788),(2643,11565311006345),(2644,20493049026058),(2645,31316856463),(2646,17693180533951),(2648,7226151114709638),(2650,78471),(2652,67239607),(2653,17419511098029),(2654,33484809423),(2655,21594709194290),(2656,66450113),(2658,27555340933),(2659,17137228129425),(2662,17139118985864),(2663,14818745019035174),(2664,26267914632251),(2665,66968759),(2667,4403127721062910612),(2668,3970782157911961717),(2669,33464595089),(2674,23123247129),(2676,9024756726190247),(2677,4620675173498572967),(2679,8318657665507980),(2682,65360537),(2684,8777846447252633),(2685,4186954599775147144),(2686,54338190),(2687,9024342812893353)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29357,get4 s29357 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29357 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55495160d894f214c830619f895a54f8d7a26d86c654e89d2145853a14c86863a3a76aa6c9d6514ed51653ca3f61558fea755451714c830619f80be3ab86869da94a23358bfe9179d5d136c3620dc819a023954224f82ba550920654586720f195523ac9bd509ac34609a837254584da0dc954e0d8894a26d819a9d1954a3c690762c0a10e550907240b808e02fa2261a98d920ce91aa2fb89ee8bba20e54e44db0dc91aa06686a602380be85183623bb955237b91b2550a42a86d9c6909ac346066935a1a983620dc808e55481b65458dee46c9542256826a074833e2f493ae2629f6d09ac19a0dc83624d6955237b91b2550830602380be8518ebe55291aa54f86c654e826a89143630dc808e0d84373066a0360d1819a1a89cba023819a1a8a4ba12a84da0dca3f6155851617989b614e857218585b61b3952a54ba4aa99446cf136808e06686a212aa4ba26d830619c86ce56c929256d46cf25586a212aa3f692e86c656f862e35ba356335a08291646c727188f229b46174e5950e54294ee19f8b95179c19a1a89cba0088372136808e12aa3f692e8556145826a0cd45b754795864a49581145c9b604482ba1938d560a486d27fc9bc26f79bb2446856e179a3da90794ed0dcc4da023819a1a884aa92ea24686da9a681a8996145853a0dc89561bea7aa8994573546956a55b894a8d6a0c90dcc1121939e7e0dc453b14e885e28f453b5598852556451781a8022a629719136c08e06684da80d94dd136c08e066a4ba53986a212a94e2252919692684da5318a6e4a694cd12acec23a843630d194c9099c6725ed419b0d18362099808e532951619c955637c830606685b654f94a2300869239c880a44c953a8298bc64749312117818a06484aaa099ee50d8c266555951637c808e532819a55491b2550951637c85b654f94a2300880a54e876a4c442670d18516023819a16da0ae14e92de26d82660d895c654d95121b68dee0c1868a4a493fa9da95c2185945d0d8d2de0d8857253b953254b894a57345b7074a01a5d145733b582664b785720d894ee54c85b637a91b254681122238b3681286ea1b391ce32a4363099857230089b60d88df23f989fa340950e44c91b27fe8112921a0c515cd4fa8f4951d14ee0ae145819a4b789b681aa31a14e95c654d95c2562971a252a0ca79e871514ee31a81a92de14e85721b1953292a952e19f909ea1a46c78c6869a82092de37c869294b91322c0864e71a9719193c9b604488a21b49cc515cd2de1a6a08252e971a37a91b271a811114ed4a6561951e14e9581145c08e53a89b6066949614594c24b794e61a5a25e44c9ffa37a84da7ef8cd65198572538845a044864e53481d242b81765d1464f53a94c216da04a533457302394ea26d819a525851653092de539869689791321369ffaa238b8a3b58572534888242ba9fe32b974a740943515cd4ea53085b647794cd145d2de5398dea945a06a80994c606a94d214594ce4399465066c34606641bf276911624aa0d5066c1be555808e532819a53ca3d2545419b06f819a9f594a2552955626d87ae8b68d8244f90823c6893e550a8ae9b2953a2b7953d066c1be555808e532955237a91b2550951615c819a1eb457306f808e532955219f8ee655295565288bfa77d8c32209a05506fc346a34808e15ca8d206f808e193951253a86c607486de3b39f4e570972a35ba84604489d6799895655ca4ea91646df02381bea34864e1b1953653a867254485328419ed65a546c754d94ea19c9512099868a26d8c325628bfe2149df63b395c2252972a35ba84627ca35604490723358fc240b95de81289128949571193c64e1adc1d2a7e464f023a8d209981be26da9821ad89168f494fa19395091add49653194d2538864f21489b906fc3461ad808e06f8573193939506fc6b606f808e26d826615c95c654d951253a86da0c18dee4a486c69da93fa5708cd65178b42374457302386b609989b61bd86de8f4911254c913237a867e7fe91b215c8e2a044a48654646df09994ee0d886dd099c26652646f702394c252594c6539968e2fe91124d1913a51994ce3e4818a222a8260928f5e50d46b706f86b514eccf219f902106fc346023a8d21ab86861fb86de19381be1b684da8f4867e54c44db531867a53941bf02381bea3486ae1a187ee1b784da571953653a8dee0c193fa825945e3f8910e52da82655c44db023a8d21ab86861fb86de26d8bfa14e855a1559f3628b9ed67d39c2e1369d0d14ecbfa3b686f6336a1de2d08c327439d5e7788c5e14ea3da53946f77648c32074a0562e09b5d1b7d50e53b939654494c28b691ea44c81127fe94b681ba48653d46db571867e53a46c71a5868a54d464f53795ba8f495290a3cbfa1a596c675a426752594be8f4949d06fcedaa3486c652141b7545867a55441b35ec867a60a41375da867a5e040eb59c803d023c1369f5834604d889603a81360a381be023954a2f28eb6242a62e347a29a2248ca5) (ReplayFast.packedGroup 6 0xd28a9d0b0c96a0bf9fda01a9f8e9898d82441982e42fa5b229d9b5618685c27c9428f02380220b0a9ea7f68ee60a3896a1aa83621a38af26929c1a0eaa5690d8c96a484a8e90b0c022405428f25a82fe360a0068549f72467402345d8021059c06e0cea4927c04023023a32600892de0b085160d28022a34808e054816613a84aa0d888a625782f601aa0420a6a5ba0a3803e0c4a2b20cc8a766d5a896a3b91728a28d5215f930d0a3c95e0bd829a22980ae02d83329cc898a811828e1d491710d8e8d2044834a0d8847e4ef90a24f0447f0d2847e124853a4e0937a880937d11fc34a339847e14e93a112ac4ea25a9fda3b59eda12a42c3023a326008808e1af8ed68308ed21ab87ee1a18112145834aa3489b696e81520b0849215c80f6043896682da7560a58aa200f93020c4a2b20ea86360cca41a6c183227214573509942222d913211893250b0c34a0b093be4f0831e42844934e7939a88093a10c0cc92353a4f50b0d3ba4f0a0124ef40230d2808e8c98021059c2c24554023145808ea348492054802213a816696e80f604389660bda8d60c091722a59ee67f8839e425a16a2848a1a80a8332366a1a207743030c0a4ae8a2453ba11a13113ad2e64bb92ea8f49305124c08e8c9802205489b6023a8d2059a0c2044851614e84ea50793b64e59fe644d8fca44c8b0224f868e50692fa96e934e0ea863617e9c8614b865a0c8980671484926c144eb8c9a5ba1ab86861fb84ea4c193a2509850a0ea863671844eb24f84ea03d810e82d827a0a585b615c980d16dc8b68d9a30d15cc1aa204893e44c913e2c0908223489f292586d6210a4925c793e514ec08e8c981524c881520238516830811224f8022a34857214e932d15cc4ea0cc9f4e0c4a0b60a880f600f453b023853a82d45570c89b4914ec152453808e0a88296054a0c204481aa92488124c544eb454918a456915e1a384e9145de8202344eb462917e45691828289149136cc4274844ab0e5a2d10d8c3624df867a4d8436319f836111fd68e4e0439796f99769cb428f91c9ee6020a4b5059c022432413f22b84d9008e9820239fda795806a008856aa35a8d2810896a05482c20d8867e05981120a68d8604f83320c4803e03c80b202d856a6d786be1238dba285839e15f413f023a8d200881520d88166044a9ea25a9fda795806a15aa8d602ba75e0a682c2810828e04f416724f81650d8c81e50a42c3462915a8f4915d0a3d2ae00f413f15a847e04f839615fa21a36f9171054d5da0234023a6080220239fda795806aa3495da4d793824dd91564d8937e4d1868e7f98d864da913244e8bfa7fe8f92a7aa06e9398cd6330a04a06a82c1008e9820239fda795806a00887a203d90bd008c08ea7a808e79580aea34a0c233f9fda7e3806a0f3828e1fb832e054836228a921e00889dd0d8c03e924814e04e8c3288783226d29b1a13a9b15054c08ea349f8e7f69e5601a80ae0f381aa830811225a815225f89de13685660dc802200fa492053813a1458bda0d8402328c802230aa84d0dccd7e87143630dc8dc67b883610dce4f629fa11d054c08ea349f8e7f69e5601a828e0cb87ee02b81aa8308112487803e924814e054813aa568372145853a12a93c24ed88124ea453b26984da2d98e11145c4ae4c5932e2049321136c96a3458d76a7c44ab01484aa0c8865a63144ab57c995d0dcdbaa22b8ccd0a3d3ea28a8a3628c9152462917e456856630a828d0d8d17288641670f1a2fe4f0408f05988960d1808d09ac3a617f40bf2299abd023c16626c80be02383621a884aa92e826a059834a4b592d24a492b102fc16626c808e0d880be76c8ec6364816609aa4ba1a884aa0dc88a626d834a0d392d64b4a0ca252912242089f2214a6ae4b04373044864e7fc911a0d289b248392d50d8c16626c826a05984da0d281660d88372275a02626885160d881660dc89d64b68956229a7aa451808e1a686fa346a026268834e4249e4a396919a4aa45178eb9065136c34a39a43730dc834a09a867205992d64b692d233c9fee1a492a90dcc362256826a059808e0d28aae8f48ff24ac4363044816626c893e09a81660f1834a2ab92d68f492b288d92d235aa10e40fa00a8be92a909ac166023918d066cc163039d71059c3460dc836209a94f2136954ea11954225291aa023819a26d95164a495522758166074a13e5528f1a41e906225588e2073a8568ae8cd681741670dc836209a94f2136954ea119542545929255489d614c88a602387e206680be54f81665528eb675485567ce80320c389a9059c3720d8826a53c84da553a846550929255489d614c830635b894a46991a202387e226d8f1a214907241d8db28d590262558a422b68cd63389096917a45a94686d667482561df88161f2816605b8711136c346066826a0d8837253c851652884da7d49552545867e0c18dee4fea1de50f4517066837202391aa136853a145954914ec95a2c745170dc808e09a819a1369f52)) (q (ReplayFast.packedGroup 6 0x4bf808e584964a19e89ce1ab86861a886fe593416702386f65e697965db867a05986861a8979e00ea2024044167485976e8fda8ea24e895e0449fd60f1827a5c982ee0598cc51bdc08e1bd986e5f2830637b867a27397021a283aa4fe975e2d186a21c0d87247c9fe51bdc636023870e1c486f61fb85060ea87011bdd4121bd86a219e811283080391c4c68602397ce1a897d216da1ba404470f18d8d6e02387120cd833a1c581124d5853a5c183aa1c34717262a3791c4d222259a8e91c3de327224703259999d1bfd1fa00e46fb27391f9190c6429d346f74e4941235b95e91bbc28e6684517513851656946df2b09f451b6cbb6792a072a2d4383285838220046d319c80391b3c08e16d44ef33596020b2830627092961b5922e614887e5ba84ee58e46c700e86725d7447f5f297d2549976e11f96c1195cfc243ba14d193c03a19c976518fc03a19c9371185c67a0d09525179d3b219e941116ec69650045b715c8039163ce1e71b457315797ce19c9761157c67e19e973114ed7ce5c1868a5e645230d095a5145d5a256b8a5e54043d30f4934a14496fd0fac3ea145a9163cf42db25082d9145dadaa459c1112ac7d28ab43d3141850a50243cf0f483ce289802a157449336b95a9122e07a1a58fd2897447f81e86963f29136869446719f80390b3d11244d90623f2a3f278e42c317785da170a9ad0a8e70293d42931baa04a473888a34487f90a3e4727f882ed09fcaee18d9dad02fc0be1ca9471076c656444419f41a819d05bd3f66bea27d023c34a008808e05b95da4e941d725a8b368ca810e03d803e075879e88c416f0d2816e05481da09f828e008916a4d9829211993890a4c152008808e05b81da367827e0a3819e4f1916a229896626da7aa0a493de238a74624c93ca21188710a4c152008828e4d9827e22981da252808e26da0ca44890828c9a6f64bc93ca9fa871a5be93e1067c966148888627486ea812863e1fa86fe5a9819d0a3c27e02382aa259829109fc34a0a8828e076815205b8306008808e26d8b2211f93c60768152008938a35b816e02389b68c992f218d827e3ad933e0ea96d24c4831e7008cd6838427f4e2863635b889e4589166252830626d89e24f882c237c868e44c9136407a40a8568b024188fca1e087861ea8aea2b8a1760b388d2337827ea00447f227938a45a894a25989e222189da2f1a15e4f882c237c913244d901e2c090621dea3261fc91864bc86d61bba1762348cd609ea16a39782f20cca0ce29d42a30a381da023815205b830600889b60d2a74625289662788b224f8889e37c8d6a4cf88728be91322c0901e0bd827a81f88d233586d61eaa14a4f1428f0d281da023896605480222c893de85c9fd5076c34a054816e008808e4f681da2c8847e4e282a20a3a86234e82aa4f885da14b8e0d11fc08e94384a9076c15200893da122893e45a816e02381da4d9847e0f18d0e4f741db45a89660a381d9122c93e05b8b3602389660548022360a276376a0164f88cd64f7867a6168489119e3d24a493e27aa93dd0a8d3664f6938a19ca3d24f8a2823af8d7a4cf8f8a86192f10a4c2f6023428f45a909a4f641db1aaa8e905bc02205b8152372416f0d280220c1828e054829214589b6252808e36781da27c90763ce907a418849219c853a7fea0ca3ee90723f882a245991624f1a7ae4e293de14c8d6e853a29636c8cd633d8ce22b688ea09e832a16e816e7898f4e4cf8a0e1a2846514ec94a8128cd68a58b6d145c29205482a20a38d9e00891b60d29366a1193890a4c08e8c989b60a3894a023802236781520a491b607689f241e906241d9ffa25988a69ea8492832834a4bc93de2bb86429e389d64cf8db23358a6a811850a7468d66199449300881520a8834a4d941db21a812a7ea87020a681d90a4c34a05482a20a3802202393660a495ca8c992f10b1ceee00042a30088152372808e8c9808e14e82960a8828e3678152252802226d834a07682c627c9fc625342c7023853a0a582a20a38d9e1458152252802226d92f22bb81da27c907e435849221c41db214812a0b193ca0769e650b1c84221a885204a82c64f2803e0759e65145c1520a38d9e008808e14e827a0aa851646d412b21a812914ee0b602345177f59f79124c6a6364963e7f0861e957833e26283122fb8dfe31a93122e28e5e1719c290a3c0220548f1205484920a344eb21597f5124c4ea124808e25a80220d2a91aa7a92f219c938a4f58306706839614293fa0ea9c7a37b8eb24f744eb124808e99fa61602380220d29fdaa7aa96a4f593de4e282a24bc90be19ea5be8469c19124c08e99f896a1a9a8e90a3c152008828e124847d12acd8225a82fe7f6a326043901aa35873e8559855124c08e360896a008834a0bf9fda8c9810e40692f2a35871e1cf9f9a6159e5a45c447f0d2a91a16393e10a3c1520a343b3370a1950d8c3b212d42c34f89fe64e2428f023896a008828e34ba9eaa5a82c2008808e1aaa8ea) (ReplayFast.packedGroup 6 0x189d8365f4986a32c9846074887e09245930de82a29c8450303a86ae1a884aa1fb8502054986661d97ce60c8ade1ad9841140c0ea1ab86a21a686861af8eda12a858e05d86ce1fb86421408dea16091320d3925611897c65ef976e2e7848a1699612335837a16ea4f61759e9a9c084a50d3c13e0d395264d19561140c64203a86ae1a8869a1a186be3b684aa16386ce05887ee09f98365f4986a18f92560c18dee19e8cb244391226118fe23d081d219a832a1178fda0de8501163c0ea1ab86a282b9e56193a98e94a9f4d12ac0ea1af86ae1a88eda1a187ee1a6818a19385921b384aa0de808e61995aa61d979a163964912ac18a12aa052189459303a86be1ab86a23b6818a19386861fb869a19086ce1bba05212a837a87c89ce16446ef03a86ae1a8869a1af8eda062864e19086ce1a187ee044862626f837a87c859316486ee160913244d84623f2976e81e96111bbd7d261a964e6a9867a834464f03a86ae1a8a0ae7f6a98e808a9b670f464305480e918fd8365f494b661a459354995ae47c8591189c5fa00ca4f2331460b1ba888a81844ab062a3a617e824a93c84aa34e9ce917ede0612d45a72738e221604593568a2da52b44d722c84d5160cdea8978e724e58bfa5ac4077044967a01d456f1628592165856e6e14523275a77d13ec9922ada16d11cc5a6698858110de16e91843d319397d10f1c95e1bb436b1b497250d3c08e5404023008979d09fc02256b413f00895a103ac13ea6080e9080c9523f7410f0f88eba6e2827d03ac63e04f92de03a986203a863e189852203a813e92e863e18997ca1b1a8d28248112043a326591410f92e98725e58d725c0a2da44e90d63e491363f291322c086921438bfa07683aa06a84fa0cc845e06a83aa0f8850e140865a18288fe270831e08088d60da8c7103ac10e03a813e4b7834d043c0ea04f863e189a8d292e92de61a8d6a5bf97c68be913a3e491363f290621a493968f4975a8248112250810e8c99641043d27a17e8b8e85d852e60f8cd6a5a85da6d9a2b503ae8d203a863e8ee813e4b7862618f80ea04383d21ab86861fb86be92e834235aa30e44d90621438bfa51395268f494da0de84360f18ad6368a8f278d9d3e2888e4298f43c735aa30e44e90d61438bfa8458c6e216916e2e2957a79983c6129443773f9ed678da7be93d43d30d08571043c0ea04fa4ba18f847218940eba34813e92e863e18992de10d80ea043a326580410f04f92de189863e92e843603a86ae1fba34a1a1a30e44c8b028c9813e1ab87ee58491da7a08966a5aa3d204382f657d827a8248296044803e25089c223483128ac88d61b5833258ea41a3358ade88a963503acaee03a915246e96b25b0a8ea0f4863637c893a85640eb05992165db86922aa885a2199e82259a96a5e29786043a84e1c6a2b27b58abe03a443792e97d25e7970a193856a9e9894210da32659344371438aee18da14e0ea90fe3dd84360329e810b5c86e0b5463f0d28627a348642008940e4ec934a1a4a1ee44d8fca418862604f863e4b7940a4e48e4e4bd837a8c992ca980867717f8ad68d846431898022505462792e813d124ccf2191867676143831a59c090c0c42a6bd429f190975e189979504fc08e04f829e124413f04fa9eaa34870e1af838204f83021bf470f0a7808e12446ff45d8ed91bdca262c58d7e4e3462b49f848d01dc37a17785ba93c9bee9f780767a8a721160c5826f146176a29a5e2329945179c5966f9455f03ea6f903cc0f20bf429fa34813e0a7a03a157837a023a6721ab86861fba9ea0d38b42a3c8a22289a63e93d8b8a3358d3a04485e6389910e448a00a41384325c845e718585e5157c6ae023855e1a880390a7e8d2023813e0e0837a45d862a5e5879a61c97ca383867a0a7462b18a8382023917604f86be1ab8eda1a183021be912918ad176023838204f93b202383421af95260c08ed90e0d1761b343030dea0c21af83820c045bb177826e17541a7069a63d0dcc9620dc458f81e8fd210c457352b95a205995010f1deeea13413fa34813d0a3d5261be95a5059c6360ea91121a58a5ea67913504fc13e287813e8d4808e059813e0f1828d0f4d40216e868e5b043c70f1a4c10a3d5ae56a95261a3a3d22739fe647c94d9076c6962fe81d9059e03a04fa35204f917602386ae0599872569986e12287ed059c6ae1a185b61fb81660a383c736b834212294150a3d5ae1be95a9059c47e5f3413f0598ea604f816625aa6721ab86be3b083961fb808e580961259292f6593867a383862a7b39ced04fc1663a983c605980225e6941299c9866144828e80e987635c9f8e25a97060ea8bfa1a583965f3813e37c856639e913a3e49c5e13e43c7023816699c89ce0a3a03a0f196b24e5979e5db869247ca2d90f1c166023828e80e9f8e99c83d225a9fda0e5813e15986ae46e83aa1af9c660f1832291c9b0271d849e163428f16d896a8b38ec2a7585720a39c250f1d17a1754167a348166))) (q (q (ReplayFast.packedGroup 6 0x2fc2aa02f47130aaa9611c3c2aa92441d70aa81d5066c2aa06647030aa8a01149c2aa14946ff0aa88311bec2aa55d46ef0aaa0590acc2aa0ac40ff0aa80fd1b3c2aa84446cb0aa942d1b1c2aa2f643b70aa83b505ec2aa05e46bf0aa8f9d1acc2aa88846af0aaa071039c2aa03946a30aaa1651a6c2aa908468f0aa9ea919dc2aa9e4466f0aaa02119ac2aa2cb46570aaa871193c2aaa1f46430aa8bb118fc2aa88346270aa8bad175c2aa9cd45b70aaa691169c2aa91345930aaa429163c2aa2cc45830aaa16d15dc2aa80c45730aaa0dd15bc2aa42d453b0aaa09d145c2aa7a445030aa9e4913fc2aa28e403f0aa803d13be1a63f485fd136c2e275f44b73a3940512cc4b600a402347b802248244af6e394a912ae81a58b44a725a8dd9124d9b6864991d11fc08e536446301aa83510ccbca00a43d315b85750e2c4a600a438335c83810daca1291d434f261a4050cac2aa8c142cf6b19c961069bf90b0c1ea5cf42ab07a808e48e42a3a5d802907ac02200a414b12b8029043c4b200ad31200aa9824ca834e273808e07a931e05282aa00e968a043802a0b3965e7f98e0e44c852e7fea41e33585d67b18342a7a948107ac02a4c481ea023966600a814a0aa803a4c4a67259f810e1b2a02252082a2a34965d0a8c08e052968a04386d67f9934644c96762c092961ba82a10aac08e00a9312599867a07ae9824ca410f043814b4c4a03a00a410f023810e0b0802a4c48ece8b5410f00a9312043808e5a291e20a889c20aaa0224fa9e563a99fda36196664c78686a60965e09e83067f9932a44c913a19e8e0e3ce9ffa3e4832a052852e08581ea33585d673ba5e217a8dd213f8ed62fe967d0aad312a349312043808e00a94820d0931e99c967e5a282a259799925b2911244c826b2c082ae3358d61043c02a4c4895a948932a023968a0b08d3a8119cea2629676809965e99c967e4d1966500ac08e04393120aa802a597965a791826900ac08e04382c20aa808e043965a4ca808e04393121a8965e5a08cf2599a06e448904e84382a200aa3f652084927afa22d0aac08e5a082aa4ca9312043808e17882c2596867e18b86a28fd998e59942c34ca846659642ab023810e4c4965a92e826b84b8039043c10e0239681043c2c20b3808e597810e520a9ca4c4a4ba5a2966a4b782aa59f8696444966644d826a98042c30b3808e597810e520863a35b93124ca82aa1ab86861a8968a599a2fa0c1867a44c913673ba0a63f291d212e85fd0aad6ca4c4410f0b3810e023965d043c34e023a32647586364c4810e0a8895e82482aa4ca82c2273867a335a41e7628b2a4438aee802967e7f98ec65a2410f475863635b931225093564ca836a59f810e853a33a5a2436b35b91d618d93564ca93120daa4ba5a2436b4c48d6e47586364d5932a3b48bbe2509fe61a391364188fca85d8cd6198a11e1ac9bf50d3c08e59942cfa3493110a8c1124c441ef07b821d0a4c7361d389350a3d73e19c97ad09fc27e7469d2a3119d2d09fc27e3168c4e74d427f1369d1d087de023158c6278441ef3148c6678340eb03a81ee0819b2503adb720879afd01dcc661e5402b25796b682e402300aa672a34808e00880ea00a92de14e97ce61b979a35b970601da03661d914244d8fca0d395aa98085fe81e8ad60e9a6b65924023a34802a99c89ce023807600aa0361ab868600897ca1c09795008c0761ab868600aa03609f82d2023802237a86fa87a976e11f913658490623f28291008c08e00aa0368d280761ab87ee1a180225f482ca18e8dee0c1867a2dfa0b2335852e175837a6a990c109fc08e01d802a80d86ae1a1834e0a3827d0a4c37a19d8789080c37a4868c820e24077023802a4b7a03616d402b01da982a34808e0d382025e595a65f2829261c9fe644d8fca1ab91ba00aa07a59142030d3808e0a4802a080986a5f195a24e596fe38c964100ac2a201d837a00a88a62758d46983a4f62898ccaa3c89561d2a04500ac2a20de80ea00a811e8c4420302380760a4a34a0d382a203a83d2351836a0b389521ab87ee1a1a30e44d90623cb820258496020b2863a980924e2b5827a255a04a0b996360328ade87096390dad5ae50089520da43d31ab81120d38076228808e0a4a34a03a868646e85160daa30e44c91362c090623cb8fca0ab8202584960218ea60217f8ad613b436b0089aa6593865617f402b00aa4ee33142cf15c944d0a8e8d201d808e0a897ca92e86c50a8c34e02380ea0a4936e00e83d20a8a34a18e8d320b397327f98fa61a3a60244d95f609acad63f2826a19b42cf18e82ca1ab87ee1a182cd0d3d5da03a42a30da976d0a4e4ba01d415306289d20a4407703a86be1ab86861fb869a1a88eda12a858e140834e1b3815261995aa61d979a10c913244d8b023f2a07a592837a01da72234e82a10d3c50203a86be1ab86a23b684aa16386861fb869a19086ce1898dea160834e44c925611897c65ef976e2e7848a16996123358591) (ReplayFast.packedGroup 6 0x10dc112497899624a891e1d8806e10d833208da70510dc0c605289962478112497806e22ca7120ca8331044c1ea247892a1db8a7222b88a625f843627c80c69a288a60448596532973a0a1832262d44378828d5a3718b1210d459718599421659a0d185c59a16c9925044c8a6728966e04443a30c998c105dcc8a2c2a5f9031d28a07a83a201e818e264898e22b892a24787f61db8766a3e8b3e29c858e10f8b423428b86185823205d80c5185e48a22988ae356899225f8e5e9a289fa229861644749fb21d8edd1fdc92a247925e1d8823a1fd81226e447f724a891e497876208e818e01e81969a1a94d1f9cb52265897e4648f8e3c08ba225d81f20ff9eb904fe68a68c99b259b9a36312813d063c18e27c898e25f89fa1fd818e07a891e05e82f22f981229c7418f263897e27e87f612587a207a87e6221818e0de8a122809fda05e4a1322988b224b891e0ad85ce0bf875a1298eee6739a426859a76282c42a95a4a033bb831a63949fb22c8712a5a87eb07a81791f9c98e25f87e612787e905ec996264898e25f9b92222a01a0cc81ca05e4113044954127cc082a3545df70c9c4a3689c4516bc5ae16e826e15f878d16bc5de16b878d27be3f61c38339278c5c29ce49df6d08da26d1412767d971668e40b702d8125031c92a22c80c50ebc91a2cd887a2589ffe01c929e0eba7f51a8ca2228b86a1274c4322ce8eca327446f3ac846d149d26e22989569b28d9636285261959aad1e4c6ea81291862388d1a1e484fd271df4e1a641030408591188cdfe18849bfa3b84a126ee5120e2490f013890d26dc11a9f249b307aa19926bc3fe5f646ff1eb86fd1a8c6a21608e5924cc0ba09347df05d8571192c77a038448324c8c3906dc4821f795fd06ce56a06d864a06c47df1f7954d119c56a11940c7031803d0dcc372204497765b9972387995d07cc99226389766529a2903ac0ea6c79b6207c9cf114fc0ae0ca437f0df84b10fcc3f232f400f3de8e6214f85420038a0a11d447b2d5813211e49ab04e80ba00f49a70268f660d9498b62189a525dda6e269496f14d8591253c08e5de44ab02393d10fcc56a0fc84a9252c08e605493f02396d5183dcf63109cfd0f3c60e0f3484f5578b22218884e60e493b02ea441219cc56956412b04a885f21793d22198795217c86221793d504ac93a13aa84e04a97e513ac85a13a93d524ec7965f8a84e216488f30f888d216c93a5fc885a4f4493b21a88524f2488fa0c88525f7480b1e5a8325f9429b0a6803d1e3c08e0b047872248f45188e7461e141bf07a95e5061cc7e7294157499803d00dc08e15580360558e8e1e881860ce4157155846e00dc1be06480365b5815649d8b6230b89022b19d1264a9ce1055c03606486220558902000822e0524623064803606f880a874818a05241870708c36061814900dc1921558e7e3a3888e06f94d624e8082022837e007838e1588eee13d8036188878d24ece8e164488f15588773a383391e3d77a5b5890a5eb97fe551868a19e9bc906fc55621d81d21e3a40206f893a39f8e8e0cf898a223493b0748f369d98809240d7ae19e9819202d6d6242880a5eb41bf1e3887690085562768dfe06f888f0c48179202c67a50c9b81155e08e155819230c455707a8372064879a023981e2029df60628555202cbee2fd947e5fc46cb2949f590dcc1ea0dc44f725a86c90dcc1923b98eea22289da06487a220c88462408a8a1e6898e1e486ae0dc874a30981ed09fc2320cc421f02397fd07bc27e07b8c5e087428f023828e00e419313d87ca062814a70b818a05281922238b7a328875220249332c3a761245c29689b417b7a3803e05e808a1fa490f2918409242c08e606413f04f95491b6cd7635f8643160850239744fb43a8d3a25688a633484fa2ad864100ac6da00a49033a08029069c1a600a48ff5128029148c52200a4153054802917ec5fa00a4203080802923ee8a600a47131c480290d8c36200a48f3700802914dc53600a48eb2428029233cc8200a46ff1bf802911bc46e00a44f713d802922de2c200a48a38da8029225e32e00a46cf1b3802921cc96e00a46c71b180290edc3b600a486f5648029215e3e200a418f0638029211d12600a48337358029209d6a600a41930648029207e14200a481788a802919ac66a00a48134868029202e29e00a45d71758029200e69a00a45b716d80291fee62e00a450314080291fbcbba00a47cf2ed8029127c49e00a437f0df80290e3c38e00a4497125802905fc17e00a437b0de80291f2cbce00a47af2f580290e4c39200a44a3128802905dc17600a418306080291eade6e00a47a32f780291b6ce0238f86d910dc43600a479f8b79109062c18a00a46db2f586d91e6c08e1e5c1ea604478788986a68fd833a07494d61589fc11e0c84e702890e732476b705803d1cac6ae376471f2ae9f7d061c18616447177ba9bfd0aac2aa85f44fb0aa84f9148c2aa14844370aa8435054c2aa05446db0aa86d9)) (q (ReplayFast.packedGroup 6 0xd6413707a88a622c865a16597b65ea800e1268fd60ad82d21948d9e33b9fa269c9a825ee82127e58e9d034c0c60e4837a07a801217085ce229813601480d21279a326a099c268199ea196859641197b65da9a6e2c485ea97ea5c225d4137031837a07a801217084966709a0667a81362be996d04dc92a247a5ea96e876d034c0c60de81ea00485c2173818e04d80d267d99d6196a5ea05dc17668340d306380c600485ce170837a04d845e05281ea24a892e24780d297a876e1d88dda973a71a0c58c9610a9a750d6d89a63d842665e41e768898ce6289a3663f805604b84260e6a5e65b940d306380c600485ce170837a04d845e052856a67299b666c99a66308cb6015865a0d682120f6a5d697499c663c809262581e611e8f823ec8f0e1509d8218c80d10d6c0c666c801217099a619685ce67281ea05dc8a624b891e376904504dc1ea24b891e05d8dda0b7832604d99b10c9d8be0c5c8a695aa5fe68e42df24b891e37688a667d99aa6839a02675995a19683fe583961a33b961505dc45e05281ea084809e1d6817663299aa67e9a0e675995a682812e1b08a5a32d8b560d68f8e0e64177029813605d82de62e413765481350b7c1766559962096d96619687ba5e941770fda569029d9b267d98ce6579a3668983f6219409f04c809e66c98ce65798a20299a3504cd8ca66a995a6279a0a029c12e0fe93fd027c1ea029809e63140a7196960a5da995217a8426623409f669989a65599ee083965501ed82a97f86365e0401305d99b203181ea01e80127a18176171809e213805266a99a6541865a545409f05d805d004c176004991e66c849e0e8401305d99b20048052213805f0e8991d004c0c601e817666c85c615a889a0d782de5a699aa647987e66d99a667098f2096805e1b0865a2948132a548f823ec900e0048fb615286e61b880a602785ee32e88c622f87b20c5a3010b7c2de0e3832664c438f27c8a521f091c26da4177031807a171856a22c81760e38052124969a127837a28584c21d686ca64b9a2263f9a32689805e29491921eda2c63e046cb031805207a85c606386ca19699de67a98f667887b608193c51b2c0c60de81ea58293a614196bd130c49e07a969a13086ca64e9926648865a16546cb5a68a1a18599de67999ea6558a462d48c5e26b461707a892a24b891e1968616641859636d461719681ea8d18f823ec8ef63ed861616596ba656461768085ea65a459710a9609130da2a67d98fe68c8c5e10a84c24648f7a3e68519124c0c601e85c60e3805205d831a229892e63198ca75e98b619681ea0de97aa5828286185842a545861a63680f696c438f0c6884e75e82df0c798b505dc0c60c68996264898e25f9e8605d884e63298b626284260b781ea0de943d05dc0c601e891e24a87661db838e0c698ce2a1837a127817604f8f6e690438f2648996031807a17180527a1831a263897e0de838e63198ca62d898a19684260b794390e3c0c6014838e0de81ea01e85c67a1891e24a87661db8a8606388b224b849e05d849265d813a26a803e186809216587e610986ca50f82de64f47e707a995a67583fa19696091b2c42606d962a4a08d2e2e78511165d89a62a989e623865a12e83f617a8b69124c99609f407b01e99ca031837a07a994212498ae7a19a0e10982de50f449301e9a5a165884e01499ca1279a822949942017969a64384c24648f823de900e3e686e21ed9a661d69a723179a0e10a851901ec59601e849207a99b226488a625f849e39799c2387980901ec596213805201e80c6264897e1b29a2207a849e0de8e5e6958a4e3878a1e1449e4e42c8f7a46487e664045134f7851258c47e722c969a26a98a628999611b2c59626586ca64b9ca249690063de8a12229892a2478b221f98766689969a08198fd1f9c8a62c8884e01480c6229892a24781ea127837a0e49a3227e919205d98fe5a6876d1b2ca5a165884e014807a031899225f81ea127837a1f98e5e65388ca3878b522878a2a5a698ea4648f8e3c086ca2e887b631799361d6993928ac8b262293de07e98ea26a9916289c3fa58c4a1f2658a1322c892a2478a1609f8765213c18e06847e716580c6063898e22988b207a849e342837a0e48a125a68a162c889fa88c884e1d687e6286e68647247e7014892a24b87e62b4a5f91f9cc3e3239a861f99911213c99226388ae229892a24787621958b86321884e69a4a1703b85b5284c1ea26588a624a891e1db876605d89fa09f8b2127ed6221449801185c31a632842a0fd98da97498b9165c61616588a6087c1ea08745970c6859527cd97e63747f71fd87c26968e1e68847f76338e1e638459762d88ca6344437265898e22c80ee08d815e00f411307a9b91031c1ea04480c67f881220479b91031c0c627c81ea044806e06388a610da71e048811e4479ca21659736299984e62d443703189f225f81ea247811201b8992229892e3978436048839e185a2be5aa461765098e20c99a39) (ReplayFast.packedGroup 6 0x3487a221580523718d5a7ad85ce0de9e863dba5fa2c28aba04f861a06d989e1f999a900bc012003808a229a25a26388b224a892e24781261dc802e07a87a26b0969a342871205f805202c855e03da76e91c9b6e15a8d2e1c081b667d9926675861666a402f00388a624a891e049877289688b207a802e1c4813703d817900bc0120038a8a22b88a635785ce896812607a898e25f88fa75e9826017831a00b98d9049c012229800e896874604985ce7a187e9049c00e22c9f4200381ea229a25a1d19e8605e40c77e2817900bc31a31998d5004c8a6003a25a264898e24b897e2478126376801239781ea00b95fa03188fa3bb9a766a19a8a6738da2317987900bc02e049892e2478dda004899225f8e5e07a88a6003a25a26388b21d187f25a6871247f80b203d861e04d98262258de232b4137264897e397892e2478dda76681b253f401300481360de82bd04dc8a6003a25a1f289921ea81ea24781261c1892e37680127b985c22804127003891e00488ae229875227882fa049412f22981271faa259034cd0a125991901ec8a6003817a896402f22c88ae1598013229800e896899200487aa00b87d212587ca01480d204b807a68099f667599fe1968c665f5407b24a891e00388a6896802e1f48012034812e1dc892e37689921f288ae1b187aa07a812605781362b1807a04a9a65057c1ea0de81221f8413724b891e376832504bc49601488a6003a25a22b86c61fb87061d482121638aba027412724a892e2478dda1dc89b604781b5034c8a6003a25a00b87ca22b86c626487aa07a801202288b224a892e1868aba0f29ee617680d226d82b5034c512794402f229800e89689921ea81ea004898e24b897e24780d200b8126646a9de23e8dda5b78eee69d8da26a2412724b81ea22c818a1c4a0aa5b893de1419631034c8a6003a25a26487aa07a99f6675812e031c1ea229800e896898e24b897e247991a23e8dda3bb9a1500bc8a6003a25a26487aa07a8012263892e25f891e00b991aa7787f223e8dda1d18eee62c98e608393dd00bc8a6003a25a26487aa07a80121f58d0a062805200b93de5ed865a08a99e100bc8a6003a25a1f589921ea81ea004892e68e99da68c9a2615e8c62609878e872837a01e40130038012229a25a26481ea1ea99b266999c212580d1004d9aa2e281ea264897e397800e66c99a6004812e6464013672892e2478dda66f8da260a400f06380c600485ce17081ea003802e04999b666c99a65e497ea1f098c204bcd0a034c0d2014412706380c600485ce170800e00b812e2e2899625f812604d842a10983f607c89762ae971258198ad04dc126003802e031837a07a801217085ce06388a624b961e2e787f658a8d0a872805297f960a68e865a67c412706380c600485ce170837a003802e04b81ea04d8d0a014963207a842a10997ea057812667799e662687b61d699e1057da220c598a21ed875a68941372e297ea58c842a10981366349a52629875a1ef41371ed87c263598da1d6988504bc1ea67d99fa68399d638781260148d0a63287c25fa412707a80d319697b5003c0c600485c2173856a26488ae226897e3858e5e14084961278a8e014835e03499f666a99fa683988267598ca1b08a5a32d865a04b80561a08ffa3fd8fb240390e24238f7a003854a1b98d062d78b5a11a825e09888c235b897a12f84ba84a40d30318012173899225f8e5e12580520d788ae1408a8e385837a170856a03499ca66d99b26698cb61b08a5a19686823fe8ff6423800e2d585e2654a5c267140d326480c600485c2173897e3978496014849e22b850210c837a07a80820638126034842a10983f6623995e62e9956658996a1d68259034c92e186805207a80d20848b1202781b604684ad034c1ea24a892e247876e1d88dda10d92f24a0962e05a80d236898e1049c992031801217085ce25f8e5e125805212788ae14084320de81ea24b891e2ae8ac637680d210a962a0498c526a68595034da2a0c898d900bc0c60de81ea00485c217388a624b80d2186802e01484966a099c26818136872a5fe10a842669ba5b662a413700b805212599c2031801268185ce6a0892e17080d2186837a07a88a66249a7a04da5fe10a871e69b413700b805212599c2031801268185c2034892e186837a07a85ce2478dda2c4a9565c4990a62a84de10995e500bc0c600485c203485e20e481ea173856a063815e04d99f66839a066758cb6196817615082123be9a0a3e1802d057d9ca66d99b266999c232d8a5a196849e003854263090063be812e01586e23e187ba11d99ce66e8b4a5c341370318012170892e034837a173808215a818e247813668c849e0578dda68a842a049415f117892e186899626388b20848aba7bd815e1c081e50c5da3a229892e2478dda0d69a2904dd9861a1892e18685e207a8082229891e04d99f267a849e0c58dda679835b10aa5fd0c5c45e24b861a265898e22c82122ae99ee7bd8b560578702)))) (q (q (q (ReplayFast.packedGroup 6 0xfe81bd024c0426de9d0a0139dea137800a68c8aba7e6869e6bb9c3a10481bd01fc38a12c814201089c5018c0426de9d0a0139dea137a5867ba8f9a3429f1e6cb405707a9629013c07a0139caa2b197120028042093887e30c887677c404f74280426de804e0159c3a23b804a0189aee01dc75277140570109b7a74284ce07880566bb823e0fe8d0a2819cd9015c04e0029a32111875e71583b277c404f7779d0a0109b7a5ae9eea3e683fe133a57d010c00a0789d0a015823608c9aee0529df201096ce03697a2208a1d22a39dde76f9caa10b809a13283bd010c05608d9aee08c9b2e01084b2742800a0789a3277a804e063869e72a84da0fe809a1348f05015ddd201381767779d0a3159dea77c81ea00280567b481d2164813649840577428b429579d7e72a83f6031404f1e6800b224804e002807696ca59e328404f0159dc60139aee00280ba6de80d60379df27778c8e0979d09015c04e6bb81727779d0a10b8056002807606481e268c9d7e01f8092030889202781ba70e409f90ca25901fc07e9768892328407f01f81a20e2814200f85ae7a28a82027a162224895623681ea15382720fc8ca22b3856d068dee689685b6224825a25584d505cc00a01da5b203780d7013893200240b31099d7d015c04e00280762248056777a95609140572b5800a01d80566dea55e3284057090804f224804e00280b201da5b2328404f00280b201da59d00cc42a75f400b30f81e272a80326bb800a77187527779d0a015822e013405772a80326bb800a77187521d18ca27779d0a0ff8a9a30f81e2052a53e7bb9b79002dcaa0029dde00c9aee01d819274283fe0159b7a08b82366cb9dd21ee81ea58740570ff8a462a68c3e5ae93ce3dc400b72a80326bb8c3e078800a70e9d0a12c83e608b9b7a133a59a0d5400b0379caa00c9aee30f81e2742800a6cb822e3429b7a6d79cda75f83f686b8519002ddd230f87ba0159df23219dea00280470fd9d7d002c4d205c851e0029d4e3e8403310080760648c3e078804600c404f7a59b79011c09a013804a01180427719c3a6f39b2e7b985c20689d7e7569cda74285ea12ea80d00cc09a01d8c3e07880d63c58ffe0a69dde24388aa10280327719c3a290808a77b9b6ea33429b0789df23219dea2699d09037cc9a77c40771e18b3e7428c3e07883e214a8fa23c390a60a6837a1e39dde01d9aee2bf80de1919d7d01dc23a08b843a01d429b74283e230f81e270e838a12c81422cf9dde2929ef20129aee1a6822e7d3425f42a9de904ec25e5cb407701d9dd1019c1ea252402f019813a00b426707a84a9098cc9e1e682627869e163129d31098de1e74e8c423179d41097c67e09941bb01281b9096c9268a440130048149084ddba16c9bc5083ceb639441f3a5e898e87941e702397e106ccd1a34f84fd01ddd0a7779b7a01d9ca9063dd0a7778c5277a41773168c6674240f305d895e03c41871238c363ef410313a885a1e540bf07a817d017d6d622e97ad00cc09a3d983c1009c1020dea9b635e805e01e802602f80327d48d2e4d688fe22d40bf3af8c121bb4033017a5268c8a71a12184b60aca8f1009c37a01e805ea6d818a12885fa009801a00c818e594844e19a8cc60618e0a93c80be445418f41686a614541030409eee7cc837a112822e12841031a9a22e16486b28fd81020ce81d291985620e1805e193418322189561e486ea2c2a89d05fc08e551417b0238aa505dc2a60a6415f10f871d04fc1ea3bb4137060837d04cc14e04e810d00ace5200a8e5504bc4a24b184b104adb3e6cd8c426ce41271c28f25027c09e174878d03ecb4e5f840d32588dce9af8575031c08e58940a7777900a771409f0f4858901ec9ba017cb7a2d88389014c08e4b2402f02b803d004cb7a327400f0048e16003808a229a25a22b892e247807a7b981ea00b87d23c887ca1b180520278752017a4721708dda02982de3bb832667340a722988b22b182b60468eee04a9a69017c00e0278752229807a00b870607a80123859d7a017831a6328a0a636409f01e800e00b8f2201488a689688ae1b187d21c19ee607a8012385892a24787720848aba2c48132029809e7a181b1027c92e170861a027402f00381ea229a25a05e800e00b8752139402f003802e229a25a22c871207a813657e402f003807a07a801238588a68968a8a263892e25f891e64687f223e874600ba4723768eee03480c600040d322b88a6353a79d01ec0d207a807a0048e1600388a68968a8a22b892e0de8d5e7d980fa115874213996aa6729a826839a663188b3e17c40fb26388b225f874603e87121fc40d307a807a0048e1600388a68968a8a26388ae25f891e1c187d20de88fa1fb86c6357858e1bd845604896aa6729a726839a6631985f1031ce1e6a1407b07a800e10e808a01ea68a0dea8d500bc91e0bc812e0034013229800e8968a8a22b801200b875207a80d23578d4e17380c5034c00e22987528968a8a26488ae24b81ea) (ReplayFast.packedGroup 6 0x7a9ed1088c1ea4d4421b07a8ce9085c1ea2dd421307a9625083c1ea48d420707a923107fc1ea5f941fb07a97e1079c1ea4f141e307a97f106fc1ea55141bb07a97ad069c1ea3b841a307a8ee5067c1ea3ba419b07a86a9064c1ea607418f07a977903dc456101805902adaa21148059004c0f60448eca10c8e520a8933212c814a0049fe21118af60cc401310c8eca0a880aa01b818e2ce89d20048481063c43212c8eca0a88e5234a80f60ae8d261e3839e0079ebe11c40f7064819a10c82a20638eca394806e7f8810e0eb9e4203d9b5626c419b063896a3b284323948d2a0a88b0601682ee91c9a4e0f583e9064c18e3b284323948d260a884b291c839e00784f5063c4323b28b3a00486bd05fc1ea023981d05dc57644141737e788f1053c9822668e5904ecdba1ab8a8a16b4133878819d03ec89e0b2a0f64a540db07a80d903ccc1aa6940df07a82d26e440db253863a05f40d7026867a03140cf07a809e37fa146016a9d205e850a71e404b07a8049031c1ea02397ad030ca7e2f840bb14c9c7d02cc92218840af1df881d02ac8823b28432066a0f9029c1ea0b140a3563806d027c1ea24f409b07a8909025c1ea66ca72e05e9c65024c1ea02a407f084859a179406f01b8ebe35ea2e6302a2763758b3a31f81a501dc1ea03e88623bc406f01b878e3af895a25a81ea0ae813a4819bd501bc4327f2820d01adbda3048c0a15d40632e284b1016c1ea03140571d48742094405307a81e5013de9e043404b02397f1011c9622c49f5d010d1b6270922900cc7a20e2400b023894e5b5868a5eb400707a804e74280460019dea0129df2323800a8f287a60149c3a0e284b200c80da6dd87d60fb8041014c04a742800677a80526dd9aee3429d75014c04a002800677a9df2323a3ca05287d64b39caa74297a276f9cda12f87a601480a601a40530129d0a1d682226bb404b42e9d09011c1fe6de404346f9dc500ccac64b396ce04340070119dd20019b2e08681ea01340070119dd201080063429d0a7368c5600c9b7a081a57100cc0067428d0a73684c60119dd231580422fb804a6bb80327778ca2015843a75f805272a403300180461118031012c0067428d0a73684c60119dd20898049011c04607a9aee7428222013404707a8045014c7163e69661011c05272a9d0a0119cda2d58bee1d68746777818e7718a4626b4047014804672a4053001800a68c843a47289667bf40470018d0a6cb9d0a134800a085933d010dd0a0f880426bb9d7e10a83f6777a5b672a404302c9d0900cc006002806e9c1802e2598bee68c8a725d2873e1d48ab60a58936a4d96860d38276a2c8cca13f400770e805201080326bb875a0019ddd010c4b20e29d0a01480420029a3207a804672a805a00b9aee08884a9016e3f67d2805a8fa87da788404701180626bb4047742805270e83667d88045018c04274284b20189dbe04c838a014800a68c805a1f6a3c5018c686018806b6bba3f600b40630889655016c14e0cb8629014dc3a75f80521039d09014c0420149aee75f807e70e80626f3805a01a80920dd8a6201d40937748f5a3d29da6023835208a9d0901adc3a0189bce01680420149aee75f807e2fb9dde7738a4a2a4a40ea50406375f809677780623d3838a0149aee01a804201f80ae6a7832a72a825609b9d5a17a9d0a0ee8f6a0248fae27f40630259dde0149aee0109d7e01f9eea6a79caa1e3806a75f804201885ca75696a2742406302b85ba018409701080526bb9d7e01f9dd270e8a4a2a48c4e90380930db9c3901fc0ae70e89061679bce01a826e018c32a00b810d014dd0a07a9dd2089804f00284a9012c1ea002933d010dc3a6de9d0a13780426bb84120129dd22018c565e38fa23e68f564178c06955404b6de9d0a0109aee07e9c3a104804a025804e0b480ce3c28f52011404f6de9d0a0109aee07e800a1368051011c4220d59dde1d09dc5010c0460108c3e12c838a0509b7a74284de70e800a0379dde1058ab20189dc5011c4b20e29d0a6de8bee0029dd20818806011883607a93c9011c142002a3c5010c4b20e281427429b7a2fb800a0109dd2081880631593f220da3c5010dd0a2fb8042011844206381ea01340637308355013db7a00281fe4f5404701083e212c838a0509d0a6de9c3a0029caa0289cce3da8f520d58ab277140437429b7a70e8bee002875a777818e1059c9100cc41a75f400b00c800a010844a010807e00c404300c83e20109b7a0139dea0029caa9618f6a3df80627e09cd9002c1ea01180426de9d0a0139dea137800a5b640470109b7a0119aee02580320f89d0a0139dea13781e2315818e774843e70e838a12c9d7e01281421d081ea77182e229894a2033a26e3c280f23d4837615a86ba241404700c843a01f40330109b7a742804e77a84de0028046777818e00c95ed011dd0a0249caa011809a6bb80426de9d0a0139dea137800a57b8c56774823a12c8062052409b0109b7a742804e77a84de)) (q (ReplayFast.packedGroup 6 0x6f821218c801a25881ba32ca272026401702381be4378286270828e0b28016084817a18c801e009801b97a8019009c962a4e876203286d6050401f05e808e7cf801b7268eb20969c85005c28e02380b60788bfe00581be437828625189e60478b42a66910a011870a1dd86d64a580fa40f8fe240b801a009a3ea007852e17d9f4e06a81ba8bca97e014846e02640272d0896235e82ba4d08dde0099d923ac8259007cc3e6e79ba66e68c5a63e9ba1006c11e8068155005c08e06f90de0a180b6078896230f801a007810603b870a0058b42442a9f61b5805207d92969de9e69005c01601183de007808e06f90de0a1821205e86326e5a7de02082ce63e804d03bc01601183de02381e2258a99a1189a2e05e9b9a1bc825d02dcd7a022c1d207c40573358cee02689da1e881e900ae25a2558a8a00380ee1cc802a7c38d1a34a8d462cf8b1a14084fe16985220158d0a24d808a2678b863a1819d022c08a03b802a7c38b3e10f8b1a8968d1a1408a8a13f8d4634a85a614880563429ab602d87421cc895600389362dc8daa03d81460868559051cd0a184825205181f61e641471849c8e7349d4a1389d8d03de25a2558732003821624d4057896802a34a80ee7c38b3e2a28b1a1488d460229ab6169800e01c873202d895624d819e36482528968956015818500ac0ee0228a8a6ada25a00a9ee62d08b3e2c685221608e5e1f38172003874900ae25a0228a8a6ada82203b895600385c200a8e5e03d86da2c486fd03dce5e10c837aa0e402b00a80ee2a28e0637f8e0216086562c4819d00ac37a896895601680ee1d0808a2a29ab600a8bf21fe815e715879a8a381f67499da20fd9cbd03be25a255808a2a29ab601c80ee03d85220518e5210c814a0de879a019805a2bb9dae0799d31052e25a255800e7b98ace11541472a2a25a03d85220229ab625580ee02d80727c38d4611583ca2b18252098843276d879903dca8a896808a6ad895603b80b6003807203d8d463908e3605b9f5e06c814a051a20606d9d9a0708ca21e641b7255814688181b6070c30e2dc41b732881ee095414b0528b7a328820105bc07203d9f0e8968a8a0229ab625580b6003872e24d84563908d4625580ee2b281b205b868e3a18d92094879a73e860e3128c5e76a4187099828a082416f1158e363908956067926e224828a0619aaa05240f72a2a25a0229ab625580ee01c816e06d8e5e1608aca03d41b71f3843205cc53a067416f01c808a8968a8a6ad80b6a08816e05c89567d786fe170a45d05cc666896416f25580ee3978dfe1609f5e067889204440ef34a86da37640eb0938799030cd8e24d40b789689560bf807301c80b60308a8a8969ab682481220f140c302d80c27a2874e0bd40c302d875203087ce1eb84323d888a6257811a048874601680ea019806e03b85de768841e78240ef05b819d030c0b601c811a0d840b703b80b608b817102dc0b603084b103bc0c202d80720d840c33d880c21cd87461d4824a25587ae1f380ea0198faa10c811204780ee1e6805a06d85722bb81c607d9d95030c0721eb9ab63d887ce02d80c23909e8a34a81b209b8252070426f25588a69ea41c37629c326f185aa1e340c3255a45e15f847e0d182c102dc75201c8a8a003a25a1d19ab6255873609b87ce10c81c202d80c203a8252092c5d67d140eb34a8729030c26612780ea10c879a0309d967689cf238e8e42314a8227679e2e20a40c310c806d02dc266127837a02da70603080e9070c26e125849e89680722a29ab61d1811e03b9f0e26fa82215c81c2092426f8968a8a01c826e044811e03b839e2e985b509be25a01c8a8a1d1814a044811e0e78ba614f8249097c272214884a07e423f2779b2908edb2274a87c2745416f14e8291050c9463ca88d1004c0123b284324cc823e050816e09fa9fd05bc0123b28d2e9db805a86f807a08ea0f9050c01210c823e34b8eca09789da05b886e9db805a050a3c686f416f3b2816e044425f3b2823e34986a21af811108fceca1fe42230888e8a1ce420307b8799055df5605541ff24a88ae163877107dc25e07e884a07841eb37f8e5d079c4260c0418708f81f609940c31ab80c217581b505cc0ee7d385b5034df4e1da40c7360a97901bc26e07e81e621a81fd01ac0c61e6828e023806a080878e01b806635b85be18b90de576868e91b81be0269256254a33501ac79a0238186027828e224817a03495da01a81b605c825a43041733ad8bbe05c40d3016878e01b829e19c853272183ce751406b2cd8ebe6f68d7a258a9d601a8d360348a221be41733ad843205c8ca5061c96e1e6403336486a608a803689189a20c4a146061803204f400b07a8009017c1ea017417b07a81790a3c1ea25341b707a81b509dc1ea0a3403707a803509cc1ea202426f07a885d097c1ea223410307a8101096c1ea240425707a85f1094c1ea1f8424f07a82e9091c1ea295424307a969d08dc1ea2a9423307a8ea908ac1ea58f4227) (ReplayFast.packedGroup 6 0xd09e3a1e285fe0998cd62b583a639483728e1811e00a80a9005c55620440070008e661e6800602384661e386963008d7239d91363f2a07a01680160149c0a2338265005e46e04440070238dea1a58c0235c8e7644d8fca81e805a44c8b020018b3a437889e251929688e86d61c2801601488862394017702a3860994007019911e18e82d9000c28e30f808e0058066006800200180265768021009ccd6015a04a437402302381be0b2806625480da2229e3a43c91022c08f320ab90de2559faa1baa04a09e82e603281ba85e8b7e18f8099001c11202381ba259a24e001401f06a81ae7998049001c2661438002006828e005806635b808e30f82122bb8096096867237f87a20b087aa8368cd60c78041000c016019808e0a3800243390d23f0906200180de02f800a8c98e4e084400700080160a3801e1ad8bee4349062433902e014806602381e207d9e6a24488f6853805a00195da02f400704790d241890ce3f0878a2b5808e06e800a57785fe00182c1007c0024349062433902e3f080520058066023828e84181e207d8bfe79a891223da14e06e800a01695de04782c257681be1e285fe2b580070e988a1000c0022fb8bfe012a1060008bfe012801a005808e30f826601b850e00181120198c3e007802231e8aee096805a04880a5007e6ca22989561c680c223889d6148a8063a289ed001c052099816a1438c3e01b80022fb8bfe012871a79c8016019808e0a390dea1182c2044801e0018021007c96631e8ad62bb805a78f810a9e68a7a0659e8a08f4007099808e0098c422e2808e4378052099816a1438bee0068bfe012871a79c89ca0a380160198d6e259801e00180728f18239007cdfe0238066437a8460b0871a30f801e20f9e62260898e267814e088833d007c9661c6801e24d88b200ee34e1c3401f0198d6e30f8d8e0078cd67e4804209ea799007e16a3948e8a0cd40073108b8a37f871a2fb876e7ff86d68aa8cd63948e5e25f898224d883e3a2893a49c812a13c9b11000cc3e000826601b850e31d834201180bd000c00243c8b02006808e0018cd657681be0ab801e43781d21c69cba22989560738e9a24d400700090ee40b8052005808e30f86b607881f68ef9e6a06a870a001801e02f8332259899624d82160ce401f07d800243b902e014808e0789e6a244a3be3f0828e005806635b863a007800a181401f0e9817a133811e31d8ad6115400706a808e06e8cb202686620cc400330f800201b86b607d40030068016019808e0a38c3e0078ad62bb805a00e8002001a6ce39489d633590de78ea84602f82c2259812204295da3509f06892400730f80220968005000c016019801e2bb805a2b5801a023828e30f8b8a31c850e099811e00095da06f9e3a335804e228825a0ed8bf22b1a05663e404f33580661e3807e7ab84563a5905900ec016019801e2bb805a2b5801a0a38c3e00e8b8a31c850e09995da047813e1eb87ce14e8e4a3908dfe019808e06f80da78e804e43788a62559096813a1c280f808600a90f61f7812d013c11e04f87ce3928dfe01489ca019808ea1182860b0837a22883a61dd82ca019895235b800a1818fc63f390262c08f3223486d648b876e21f891e078815a02b403b0068c3e005813e37f80660078aee0168ad6014828e35b808e00e837a83690de0138c72001850e0e2826604795da22881be03683a60b29e3a3358e5e85a8982707a0561a182267d281e218181ba69f9d6e1df8fc60c1865e038404f023801a37fa0da43780160198aee016837a15a8ae62b68ad6014820e081828e30f8b92317804606f9e3a3358cde3978a0e2608f4ea04811204788a2815838a8749c0d011c0160198aee8c9805900ec13e37f8066023878ea1190de25589d63978cd678e80be04895da89288de82d401f0058066023828e30f878a31d80be1438242259a262099401b0068052272828e05f911244e90d644d8fca41891322c08016019816601686962fe8c3e0078966048827657690029e6826601b821e09e850e31d89429e888d1007c06635b808e06f80da0b285fe78e878a18083a62b5801e1e3858600e401f044811e228401b0a3817e444913641891322c080160198166016808e8c981be78e8cd6812821e575929602681121b58831005c08e0a3801605f801a084801e076401b0a3801605f911244c869635c8019009c34206f401f06a89b1006cb02409817e023801aa6d811e06f801e014860a222879e087401f87781e20478b4230f87a6272884a88f877e1c2880e1b59e761f181622e2802200a84b1006c01e09940170058266006801fa7a8091006c016099850e258808e025825a3ac80cd005c962023828e005811aa6d866e0e581baa42817a1e3867202e401702d80167d48152026808e078805232c81b9005c08e06f80b60788bfe4378016210888a014801a0478b42007880e1c29e6a09a9031007c77e27086d68969296412902a79d87c60588061006c08e078805205e828e))) (q (q (ReplayFast.packedGroup 6 0x88c401b023800200181e2005801e09d400f09d8022006817e1e6808e00081ba8b6913a4358016099850e2fe80060789e6601ba30a31c8b8a044a3260168aee01e806600380c5008c08e000801600181e2007c1128cc8039006c17e1e6808e0008bfa005826614380060789d42671819e086a979005c00602381e28418002002808e00181e207481ba0068552005879a1c98c0e23a84fd006c08e1b4878d005c08e000800607881d201781ba05f8beea68913200280160198d8207c40170748c3e05f808e06e8df20c1884607e89ea367819e00585d69b2a05619290dd005d3320cc400b023800202689ce005879a006806604f801e05f8bfa87e91328299ffa002826606e825a017830652d9df627da88e01480361178b8a062810d002c002001808e0788016006801e05f8066026879a2fea1fa44e90d637a9132002850e44b80520b5a84e25586ea5a490f9007c13ea5c401b0008d82001808e078808a023825a0008d82005879a00181e2099850e25899b28684017026808e00181e200080f2119878e05f8dea149801644c801a019805e87a401b21e926e36089622cd817620ba1a1005c09a37a89ce0239ffa002825a009400b7fe808e437809a019825a11640070008006099800a005801a0078686023817e30081ba37ca9a21e091320148b027fe87ca008809a09689ce0098066044813211690dd009cd82431402300489da39781820198cd643789420ab89c2235a7b206f401f0ce801600187fe05f8c02023800a09983367eb899e06e805e0778df2a68878244c80522c087ca22188265a190de1b59296a5a81bd006c9a22668de62618016002800609987fe0cd86860cca90e023817e94b878244c80522c087ca22188fa209834e00b90de1b592967a081bd002c0021ff8006040801603a8c32099879a1439d42086819e00281ae0d2809206482761518d2e12990ce8ba40170008d9200182661ff80161a9a2467eb8996077a03e2598091005d26a000400b00187fe000808e1e68bfe096800a364a9721a9a24604f9fae0ce8996258a03e077400702380061e68016006809a06e801e064819e2b781fa1e889da062814ea77401f06e801a026801601980061ff80023648dfe00c86a602c822a02f836a535801e1e3828219c802246d82ba3568cfa6f4402322989d61c89f462559bea2b083120c39e9e63e803e16da47a043401f1ff8006000801608a94d6006809a37f8d9200791b61b786cd007c0021a9a3fe006809a00080b202f8286005806625487fe001822a535836a00c81fa1e6a2f240c8b021d58cd686d86422b19651006c1ba3858016001879a2ff87fe000867a32c800a00c81f9005c0061e68bfe1ff800206e8016026825a32c800a07e86a6891a98a1644017000935a06495da02f80061e68ade1a4948e09d81fa44c84fa34b818a2c090de8b78815002cc320689df5001c00600086a625b4007023817e224801607e89ca14d81ba017830637c881a06aa6ea0344003023828e006800600081921a5802244e8f92002805a2e395da099400b00080060a3800a099a9b604589b2806806607280fe437a8461e389169f082a9002c01a0a38002064801e001838201488860488b3e7b287761154003001828e00780a20198966000813222180264378c0aa11878e00281222cf81fe157a442200400b001801e02880660008132437a15e026828e35b8041000c02a006800201a826606b828e1ff800601480768ef903a3e5a326016800a862402b0018bee8c9800201a8266001801e0a38026014816a00681ae1ff823600a8eb6a749b1690d9b5900ac00201a82660168236001801e0a38026014816a00687fe06b89660288066026802a43788a69cb825a6d4a4366c2402b18d8d6e00a4027028806635ba15e04c809a4378026010c05a18d802b4d581b9009cb3e2254023300a709007c0021e6401b000879a006804a0a38006720805a0ea871a21e926e259817e0398d721a58266141801e014802205a80662cd891aa4e81d696e88b272d893604e9b15007e84e0078bee3a440233678006720805a0398266141817e02383aa1c6887a49b8966014816a008802a195a5ea22ba1a2009a9366c0402b6ab80728ca402710ca0f288c8c16260899a1688e5d008c05a18d8d9e14186960ea809a069a1ba43788a69cb9c79006c0062598002012887a1c6a84a5bc90867208982263805a9cb828e0ea806a0148266a4d862605a80d66c24007001800205f806a0444007023800227a879a001828e02f804a0b28d721a5809209981d2006809a00484320198246254802244d8e7639b8bee25ca51e20e8ad604940230008e661e6843222081d23f2a07a01681360668309006c006012809209981d20008e661e687260a3869635c80be0b2808e119a25e122878e44d805a4188f2e3f28872019824613b895278e878a18083a63358ad686c400702f808e0638c020008e661e68d721a58e7644d90623f2a07a016800602684320048066) (ReplayFast.packedGroup 2 0x4d6879a9b2871a72e823201990de30780121e3a10e33e8b0243ca78e01681125be896604888ae63b858e912401303c8d924d686a608c8c22307855219d850285aa245003c00a001808e078817e27a801600380120198d6a09d81ba0c18df28be9132006811282490de22789c2407877a)) (ReplayFast.packedGroup 0 0x27808e0008006078800a00380f236486a6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z657:=zu 12 1 [14,8,44] (by decide)
  have Z659:=zu 12 1 [14,4,44] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1815:=zu 34 1 [35,38,42] (by decide)
  have Z1818:=zu 34 1 [35,42,50] (by decide)
  have Z1819:=zu 34 1 [35,42,2] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2270:=zu 43 1 [42,41,35] (by decide)
  have Z2276:=zu 43 1 [42,35,59] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  intro h14 h16 h22 h32 h64 h75 h78 h79 h81 h87 h88 h92 h93 h94 h100 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u15 := (R u79 (m.sepC 14 (by decide)) 79)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u36 := (R u100 (m.sepC 35 (by decide)) 100)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u109 (R u107 (R u79 (zu 46 1 [44,42,14] (by decide)) 79) 107) 109)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29357 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z997,(zp true [7,41,61] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z2000,(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),Z2000,Z2000⟩,⟨Z2807,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z179,(zb 59 4 (by decide)),Z179,Z179⟩,⟨Z1174,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1174,Z1174⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,33] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2965,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1383,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1383,Z1383⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [39,51,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(zp true [7,19,61] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1775,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Z1775,Z1775⟩,⟨(R Z2654 u36 36),(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),(R Z2654 u36 36),(R Z2654 u36 36)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1025,(zp true [11,19,37] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2049,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z2049,Z2049⟩,⟨Z2841,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1276,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z1276,Z1276⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2990,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [31,55] [32] 0 0 (by decide)) u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1428,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1428,Z1428⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u100 Z1875 100),(R (zp true [25,31,55] [] 0 0 (by decide)) u32 32),(R u100 Z1875 100),(R u100 Z1875 100)⟩,⟨(R u100 Z2674 100),(zp false [5,51,53] [] 0 0 (by decide)),(R u100 Z2674 100),(R u100 Z2674 100)⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2085,(R (zp false [27] [40,46] 1 0 (by decide)) u92 92),Z2085,Z2085⟩,⟨Z2869,(zp false [18,24,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z285,(zp true [7,59] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1313,(zp true [11,38,59] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk109.1.2.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u14 Z471 14),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨bk113.2.1.1.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z922,(zp true [7,25,62] [] 0 0 (by decide)),Z922,Z922⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 53 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1151,(zp true [11,25,26] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2172,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z2172,Z2172⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u79 Z328 79),(zp true [11,59] [32] 0 1 (by decide)),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(zp true [11,59,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3083,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3083,Z3083⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,11,38] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z960,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z960,Z960⟩,⟨Z1962,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1962,Z1962⟩,⟨Z2773,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2773,Z2773⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z2020,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u112 112),Z2020,Z2020⟩,⟨Z2818,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u100 Z183 100),(zb 61 1 (by decide)),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1220,(zp true [11,26,62] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2975,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z366,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),Z366,Z366⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [27,63] [40] 0 0 (by decide)) u64 64) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3153 u93 93),(zp false [51,53,54] [] 0 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u100 Z2662 100),(zp false [5,18,51] [] 0 0 (by decide)),(R u100 Z2662 100),(R u100 Z2662 100)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1038 u88 88),(zp true [11,19,55] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2057,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z2057,Z2057⟩,⟨Z2847,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1284,(R (zp true [11,31,61] [] 0 0 (by decide)) u32 32),Z1284,Z1284⟩,⟨bk43.2.2.1.1.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2994,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [37,55] [32] 0 1 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1436 u32 32),(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u87 87) u112 112),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk49.1.2.2.1.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨(R (R u16 (R Z802 u15 15) 16) u32 32),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨(R u100 Z1879 100),(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 48 4 (by decide)),Z88,Z88⟩,⟨Z1127,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),Z1127,Z1127⟩,⟨(R u100 Z2094 100),(zp false [3,20] [40] 1 0 (by decide)),(R u100 Z2094 100),(R u100 Z2094 100)⟩,⟨Z2877,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1318,(zp true [11,41,55] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk109.1.2.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u14 Z478 14),(zp true [55,62] [32] 0 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1587,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u93 93),Z1587,Z1587⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z927,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z927,Z927⟩,⟨bk109.1.1.2.2.1,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2737,(zp false [9,17,57] [] 0 0 (by decide)),Z2737,Z2737⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u36 36),(zb 55 2 (by decide)),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1155,(zp true [11,25,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2177,(zp false [5,33] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2942,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z335 79),(zp true [11,62] [32] 0 1 (by decide)),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3100 u92 92),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z565,(zp true [7,11,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2626,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2626,Z2626⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1981,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1981,Z1981⟩,⟨Z2777,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 36 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1005,(zp true [7,59,61] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z2032,(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),Z2032,Z2032⟩,⟨Z2830,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u100 Z187 100),(zb 61 4 (by decide)),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1225 u22 22) u32 32),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2982,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1412 u75 75),(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u100 Z2666 100),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 44 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1056,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u87 87),Z1056,Z1056⟩,⟨Z2064,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z2064,Z2064⟩,⟨Z2856,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z247,(R (zp true [7,31] [16] 0 0 (by decide)) u32 32),Z247,Z247⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u107 (R u100 Z2276 100) 107),(zp false [18,33] [40] 1 0 (by decide)),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z2998,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2998,Z2998⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [41,47] [16] 0 0 (by decide)) u112 112),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1477,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z1477,Z1477⟩,⟨bk49.1.2.1.1.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u100 Z1884 100),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u100 Z1884 100),(R u100 Z1884 100)⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R Z2889 u88 88),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [11,31] [16] 0 0 (by decide)) u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1322,Z1322⟩,⟨bk109.2.1.2.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3067,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z499,(zp true [7,11,19] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R u79 Z1608 79),(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨bk49.2.1.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R Z934 u81 81),(zp true [7,26,62] [] 0 0 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1939,(zp true [26,61,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2756 u22 22),(zp false [9,18,53] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨(R Z167 u36 36),(zb 57 2 (by decide)),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1159,(zp true [11,25,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2202,(zp false [5,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2950,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2950,Z2950⟩⟩,⟨⟨Z353,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),Z353,Z353⟩,⟨Z1360,(R (zp true [19,21,62] [] 0 0 (by decide)) u22 22),Z1360,Z1360⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3104 u92 92),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1754 u36 36),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u87 87),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2637,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2637,Z2637⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩,⟨⟨Z989,(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),Z989,Z989⟩,⟨Z1988,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z1988,Z1988⟩,⟨Z2781,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2781,Z2781⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1009,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨(R Z2044 u111 111),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2837 u87 87),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1255,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),Z1255,Z1255⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2986,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z383,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u112 112),Z383,Z383⟩,⟨Z1421,(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),Z1421,Z1421⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨(R u100 Z1866 100),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2670 100),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u100 Z2670 100),(R u100 Z2670 100)⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2078,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z2078,Z2078⟩,⟨(R Z2864 u64 64),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z270 u22 22),(zp true [7,38] [32] 0 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1309,(zp true [11,37,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk45.1.2.2.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [41,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u14 Z1525 14),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk113.1.2.1.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z906 u22 22),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u100 Z1888 100),(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),(R u100 Z1888 100),(R u100 Z1888 100)⟩,⟨bk113.2.2.2.1.1,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1146 u94 94),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2893,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z316,(zp true [11,38] [32] 0 1 (by decide)),Z316,Z316⟩,⟨Z1326,(zp true [11,55,59] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3077 u64 64),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,11,26] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨Z945,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z945,Z945⟩,⟨Z1949,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u93 93),Z1949,Z1949⟩,⟨Z2768,(zp false [9,24,57] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 59 1 (by decide)),Z175,Z175⟩,⟨Z1166,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z1166,Z1166⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2959,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z357,(R (R (zp true [22,47] [16] 0 0 (by decide)) u87 87) u112 112),Z357,Z357⟩,⟨Z1371,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1371,Z1371⟩,⟨(R Z2456 u64 64),(zp false [24,57] [40] 1 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,⟨(R u100 Z1770 100),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨Z2650,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2650,Z2650⟩,(zb 0 2 (by decide))⟩,⟨⟨Z993,(zp true [7,38,55] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1993,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z1993,Z1993⟩,⟨Z2792,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2792,Z2792⟩,(zb 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z998,(zp true [7,41,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z2006,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z2006,Z2006⟩,⟨Z2810,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u100 Z180 100),(m.conC 0 (by decide)),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1207,(zp true [11,26,55] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,51] [40] 1 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2968,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z363,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),Z363,Z363⟩,⟨Z1385,(zp true [19,26,61] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [39,51,54] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [7,19,62] [] 0 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1782,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),Z1782,Z1782⟩,⟨Z2659,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2659,Z2659⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1031,(zp true [11,19,38] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2051,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨Z2843,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1278,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1278,Z1278⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2991,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [31,55] [32] 0 1 (by decide)) u32 32),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1429,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1429,Z1429⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u100 Z1876 100),(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),(R u100 Z1876 100),(R u100 Z1876 100)⟩,⟨Z2676,(zp false [5,53,57] [] 0 0 (by decide)),Z2676,Z2676⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 10 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z1091 u81 81) u87 87),(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u100 Z2087 100),(zp false [3,5] [40] 1 0 (by decide)),(R u100 Z2087 100),(R u100 Z2087 100)⟩,⟨Z2871,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z286,(zp true [7,61] [32] 0 1 (by decide)),Z286,Z286⟩,⟨Z1314,(zp true [11,38,61] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk109.2.1.1.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u14 Z472 14),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1572,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z1572,Z1572⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z923,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z923,Z923⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2731,(zp false [9,17,24] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨(R Z139 u75 75),(zb 54 0 (by decide)),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1152,(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),Z1152,Z1152⟩,⟨Z2173,(zp false [5,24] [40] 1 0 (by decide)),Z2173,Z2173⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z330,(zp true [11,61] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1342,(zp true [11,61,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3089,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,11,41] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z970,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),Z970,Z970⟩,⟨Z1964,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z1964,Z1964⟩,⟨Z2774,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2774,Z2774⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1002,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1002,Z1002⟩,⟨Z2021,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z2021,Z2021⟩,⟨Z2819,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z184,(m.conC 7 (by decide)),Z184,Z184⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,18] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2976,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3158,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z677 14),(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨bk43.1.2.1.1.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨Z2663,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z2663,Z2663⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 42 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [11,19,59] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2058,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z2058,Z2058⟩,⟨Z2850,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,25] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1301 u81 81) u93 93),(R (zp true [11,31,62] [] 0 0 (by decide)) u32 32),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u107 (R u100 Z2270 100) 107),(zp false [18,24] [40] 1 0 (by decide)),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z2995,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z406,(zp true [37,59] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R Z1439 u32 32),(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk49.1.2.2.1.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u100 Z1880 100),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u100 Z1880 100),(R u100 Z1880 100)⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1128,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),Z1128,Z1128⟩,⟨(R Z2099 u112 112),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2880,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R Z295 u78 78),(zp true [11,25] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1319,(zp true [11,41,59] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z488,(zp true [59,61] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1590,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87),Z1590,Z1590⟩,⟨bk49.2.1.2.1.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R Z930 u81 81),(zp true [7,26,55] [] 0 0 (by decide)),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨bk109.1.1.2.1.2,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2745,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2745,Z2745⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u36 36),(zb 55 3 (by decide)),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1156,(zp true [11,25,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2178,(zp false [5,39] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2946,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z341 79),(R (zp true [19,21] [32] 0 1 (by decide)) u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R Z3101 u92 92),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,11,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1731,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87) u112 112),Z1731,Z1731⟩,⟨Z2628,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩,(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (zp true [7,31,55] [] 0 0 (by decide)) u32 32),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1982,(R (zp true [28,55,61] [] 0 0 (by decide)) u93 93),Z1982,Z1982⟩,⟨Z2778,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2778,Z2778⟩,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1006,(zp true [7,59,62] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z2034,(R (zp true [31,55,61] [] 0 0 (by decide)) u32 32),Z2034,Z2034⟩,⟨Z2834,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2834,Z2834⟩⟩,⟨⟨Z188,(zb 61 5 (by decide)),Z188,Z188⟩,⟨(R Z1226 u32 32),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2983,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z372,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z372,Z372⟩,⟨Z1415,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1415,Z1415⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u14 Z688 14),(R (zp true [7,21,59] [] 0 0 (by decide)) u22 22),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2667,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2667,Z2667⟩,(zb 8 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 44 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1057,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),Z1057,Z1057⟩,⟨Z2065,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z2065,Z2065⟩,⟨Z2859,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z256 14),(R (zp true [7,31] [32] 0 0 (by decide)) u32 32),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1306 u81 81) u93 93),(zp true [11,37,55] [] 0 0 (by decide)),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u107 (R u100 Z2277 100) 107),(zp false [18,39] [40] 1 0 (by decide)),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z2999,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z429,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),Z429,Z429⟩,⟨Z1489,(R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u93 93) u112 112),Z1489,Z1489⟩,⟨bk113.1.2.2.1.1,(zp false [39,57] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z883,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),Z883,Z883⟩,⟨(R u100 Z1885 100),(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),(R u100 Z1885 100),(R u100 Z1885 100)⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 51 2 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2890 u88 88),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [11,31] [32] 0 0 (by decide)) u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1323,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1323,Z1323⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3073 u64 64),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z500,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),Z500,Z500⟩,⟨(R u79 Z1617 79),(R (zp true [22,25,61] [] 0 0 (by decide)) u87 87),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z936,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z936,Z936⟩,⟨Z1943,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u93 93),Z1943,Z1943⟩,⟨(R Z2757 u22 22),(zp false [9,18,54] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 57 3 (by decide)),Z172,Z172⟩,⟨Z1160,(zp true [11,25,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2203,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z2203,Z2203⟩,⟨Z2952,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z354,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),Z354,Z354⟩,⟨Z1361,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z1361,Z1361⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [24,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3105,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z589,(zp true [7,19,25] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R Z1755 u36 36),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u87 87),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨Z2639,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2639,Z2639⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨Z990,(zp true [7,37,38] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1990,(R (zp true [31,37,55] [] 0 0 (by decide)) u32 32),Z1990,Z1990⟩,⟨Z2782,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2782,Z2782⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1014,(zp true [11,19,25] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨(R Z2046 u111 111),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2838 u87 87),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 62 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1266,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1266,Z1266⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(zp false [9,39] [40] 1 0 (by decide)),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2987,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z386,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u112 112),Z386,Z386⟩,⟨Z1422,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1422,Z1422⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨(R u100 Z1867 100),(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2671 100),(zp false [5,30,51] [] 0 0 (by decide)),(R u100 Z2671 100),(R u100 Z2671 100)⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1067 u22 22),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2079,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨(R Z2865 u64 64),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z276,(zp true [7,41] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1310,(zp true [11,38,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z455 u75 75),(zp true [41,62] [32] 0 1 (by decide)),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1526,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),Z1526,Z1526⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z907,(zp true [7,25,55] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u100 Z1889 100),(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),(R u100 Z1889 100),(R u100 Z1889 100)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1147 u88 88) u94 94),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2155,(zp false [5,9] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk49.2.2.2.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z319,(zp true [11,41] [32] 0 1 (by decide)),Z319,Z319⟩,⟨Z1327,(zp true [11,55,61] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3078 u64 64),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z957,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z957,Z957⟩,⟨Z1955,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u93 93),Z1955,Z1955⟩,⟨Z2769,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨(R u100 Z176 100),(zb 59 2 (by decide)),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1167,(zp true [11,26,37] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,24] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2961,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [22,47] [32] 0 0 (by decide)) u87 87) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1378,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1378,Z1378⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨bk45.2.2.1.2.2.2,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R u100 Z1771 100),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R Z2651 u36 36),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R Z2651 u36 36),(R Z2651 u36 36)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z994,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z994,Z994⟩,⟨Z1994,(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),Z1994,Z1994⟩,⟨Z2795,(zp false [17,18,51] [] 0 0 (by decide)),Z2795,Z2795⟩,(zb 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z999,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z999,Z999⟩,⟨Z2017,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z2017,Z2017⟩,⟨Z2815,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z181,(m.conC 1 (by decide)),Z181,Z181⟩,⟨Z1208,(zp true [11,26,59] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨bk43.1.2.2.1.1,(zp false [6,53] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2970,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),Z2970,Z2970⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1386,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1386,Z1386⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u22 22) u87 87),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1784,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),Z1784,Z1784⟩,⟨(R u100 Z2660 100),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u100 Z2660 100),(R u100 Z2660 100)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,19,41] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2052,(zp true [38,61,62] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2844,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2844,Z2844⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,19] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1279,(R (zp true [11,31,55] [] 0 0 (by decide)) u32 32),Z1279,Z1279⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2992,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1433,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z1433,Z1433⟩,⟨bk49.1.2.1.2.1,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u100 Z1877 100),(R (zp true [25,31,61] [] 0 0 (by decide)) u32 32),(R u100 Z1877 100),(R u100 Z1877 100)⟩,⟨Z2681,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1093 u81 81) u93 93),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u100 Z2088 100),(zp false [3,9] [40] 1 0 (by decide)),(R u100 Z2088 100),(R u100 Z2088 100)⟩,⟨Z2872,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z289,(zp true [7,62] [32] 0 1 (by decide)),Z289,Z289⟩,⟨Z1315,(zp true [11,38,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk109.1.2.2.1.2,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z475,(zp true [55,59] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1583,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),Z1583,Z1583⟩,⟨bk113.1.2.1.2.1,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z924,(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),Z924,Z924⟩,⟨Z1913,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1913,Z1913⟩,⟨Z2734,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 3 (by decide)),Z141,Z141⟩,⟨Z1153,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z1153,Z1153⟩,⟨Z2175,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z2175,Z2175⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,24,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u79 Z331 79),(zp true [11,62] [16] 0 0 (by decide)),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),Z1343,Z1343⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3092,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3092,Z3092⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨Z971,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z971,Z971⟩,⟨Z1965,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1965,Z1965⟩,⟨Z2775,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2775,Z2775⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1003,(zp true [7,55,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z2022,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),Z2022,Z2022⟩,⟨Z2821,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u100 Z185 100),(zb 61 2 (by decide)),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1223 u22 22) u32 32),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨(R u43 Z2225 43),(zp false [9,20] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2978,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (zp true [19,28,61] [] 0 0 (by decide)) u93 93),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3163,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3163,Z3163⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [7,21,41] [] 0 0 (by decide)) u22 22),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u100 Z2664 100),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R u100 Z2664 100),(R u100 Z2664 100)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 42 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [11,19,61] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2059,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z2059,Z2059⟩,⟨Z2852,(zp false [18,20,54] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,26] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1302 u81 81) u93 93),(zp true [11,37,38] [] 0 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2996,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2996,Z2996⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [37,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1471,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),Z1471,Z1471⟩,⟨bk49.1.2.2.2.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u100 Z1882 100),(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),(R u100 Z1882 100),(R u100 Z1882 100)⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 50 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1131,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z1131,Z1131⟩,⟨Z2102,(zp false [3,24] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2883,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨Z296,(zp true [11,26] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1320,(zp true [11,41,61] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨bk109.1.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3047,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z489,(zp true [59,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u79 Z1604 79),(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R Z932 u81 81),(zp true [7,26,59] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2746,(zp false [9,18,39] [] 0 0 (by decide)),Z2746,Z2746⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u36 36),(m.conC 9 (by decide)),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1157,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1157,Z1157⟩,⟨Z2198,(zp false [5,51] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨Z2947,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u79 Z344 79),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk109.2.1.2.1.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R Z3102 u92 92),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [7,11,62] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1748,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87),Z1748,Z1748⟩,⟨Z2633,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2633,Z2633⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112)⟩,⟨⟨(R Z986 u81 81),(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1984,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1984,Z1984⟩,⟨Z2779,(zp false [9,30,54] [] 0 0 (by decide)),Z2779,Z2779⟩,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1007,(zp true [7,61,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z2038,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),Z2038,Z2038⟩,⟨(R Z2835 u87 87),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1227 u22 22) u32 32),(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,29] [40] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2984,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [28,61] [32] 0 1 (by decide)) u93 93),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1416,(R (zp true [19,31,55] [] 0 0 (by decide)) u32 32),Z1416,Z1416⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u14 Z696 14),(R (zp true [7,21,61] [] 0 0 (by decide)) u22 22),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨bk107.1.1.2.2.2.1,(zp true [25,26,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u100 Z2668 100),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u100 Z2668 100),(R u100 Z2668 100)⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 44 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1063 u22 22),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2069,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2069,Z2069⟩,⟨(R Z2861 u64 64),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z262 14),(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,(zp true [11,37,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.2.2.1.1.1,(zp false [18,51] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [24,30,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1490,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u93 93),Z1490,Z1490⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R Z904 u22 22),(zp true [7,25,37] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u100 Z1886 100),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R u100 Z1886 100),(R u100 Z1886 100)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 51 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z1144 u88 88),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2891 u88 88),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z300,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),Z300,Z300⟩,⟨Z1324,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z1324,Z1324⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3074 u64 64),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z501,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z501,Z501⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2600,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2600,Z2600⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z941,(R (zp true [7,28,38] [] 0 0 (by decide)) u93 93),Z941,Z941⟩,⟨Z1944,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93),Z1944,Z1944⟩,⟨(R Z2759 u22 22),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 2 (by decide)),Z173,Z173⟩,⟨Z1161,(zp true [11,25,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2204,(zp false [6,9] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2957,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1362,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1362,Z1362⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [24,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z606,(zp true [7,19,26] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R u100 Z1768 100),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨Z2643,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2643,Z2643⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112)⟩,⟨⟨Z991,(zp true [7,37,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1991,(R (zp true [31,37,61] [] 0 0 (by decide)) u32 32),Z1991,Z1991⟩,⟨Z2783,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2783,Z2783⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 38 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1018,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1018,Z1018⟩,⟨(R Z2047 u111 111),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2839 u87 87),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 62 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1267,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),Z1267,Z1267⟩,⟨Z2242,(zp false [9,51] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z2988,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z392,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),Z392,Z392⟩,⟨Z1423,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1423,Z1423⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨(R u100 Z1869 100),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2672,(zp false [5,30,53] [] 0 0 (by decide)),Z2672,Z2672⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1068,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),Z1068,Z1068⟩,⟨(R u100 Z2081 100),(zp true [55,59,61] [] 0 0 (by decide)),(R u100 Z2081 100),(R u100 Z2081 100)⟩,⟨(R Z2866 u64 64),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z277,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z277,Z277⟩,⟨Z1311,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1311,Z1311⟩,⟨(R u45 Z2312 45),(zp false [20,24] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z459,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z459,Z459⟩,⟨(R u14 Z1529 14),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk113.1.2.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z920,(zp true [7,25,59] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1890,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1149,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1149,Z1149⟩,⟨Z2169,(zp false [5,18] [40] 1 0 (by decide)),Z2169,Z2169⟩,⟨bk49.2.2.2.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨(R Z321 u15 15),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1328,(zp true [11,55,62] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨bk45.2.1.2.2.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3079,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z958,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z958,Z958⟩,⟨Z1956,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u93 93),Z1956,Z1956⟩,⟨Z2770,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2770,Z2770⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨(R u100 Z177 100),(m.conC 8 (by decide)),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1170,(zp true [11,26,38] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2962,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z359,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),Z359,Z359⟩,⟨Z1381,(zp true [19,25,59] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk49.1.1.1.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨bk45.2.2.1.2.2.1,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),(zp true [7,19,55] [] 0 0 (by decide)),(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨(R u100 Z1772 100),(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R Z2652 u36 36),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R Z2652 u36 36),(R Z2652 u36 36)⟩,(m.conC 3 (by decide))⟩,⟨⟨Z995,(zp true [7,41,55] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1995,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z1995,Z1995⟩,⟨Z2796,(zp false [17,18,54] [] 0 0 (by decide)),Z2796,Z2796⟩,(zb 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 33 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1000,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1000,Z1000⟩,⟨Z2018,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z2018,Z2018⟩,⟨Z2816,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u100 Z182 100),(zb 61 0 (by decide)),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1211,(zp true [11,26,61] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2973,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z365,(zp true [25,55] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1397,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨(R u49 Z2505 49),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨bk109.2.2.2.2.2.1,(zp false [39,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2661,(zp false [5,18,30] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2053,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨Z2846,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2846,Z2846⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,21] [32] 0 1 (by decide)) u22 22),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1283,(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),Z1283,Z1283⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2993,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2993,Z2993⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1434 u32 32),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk49.1.2.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u100 Z1878 100),(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),(R u100 Z1878 100),(R u100 Z1878 100)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 48 2 (by decide)),Z87,Z87⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2091,(zp false [3,18] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2874,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z292,(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),Z292,Z292⟩,⟨Z1316,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u14 Z477 14),(zp true [55,61] [32] 0 1 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1585,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),Z1585,Z1585⟩,⟨Z2575,(zp false [3,5,6] [] 0 0 (by decide)),Z2575,Z2575⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z926,(zp true [7,26,41] [] 0 0 (by decide)),Z926,Z926⟩,⟨bk109.1.1.2.1.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2736,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2736,Z2736⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 55 0 (by decide)),Z162,Z162⟩,⟨Z1154,(zp true [11,25,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2176,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z333,(zp true [11,62] [32] 0 0 (by decide)),Z333,Z333⟩,⟨Z1353,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z1353,Z1353⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3099,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,11,55] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1967,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z1967,Z1967⟩,⟨Z2776,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2776,Z2776⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 36 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1004,(zp true [7,55,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z2028,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112),Z2028,Z2028⟩,⟨Z2827,(zp false [17,24,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u100 Z186 100),(zb 61 3 (by decide)),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1224 u22 22),(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2979,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z369,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z369,Z369⟩,⟨(R (R Z1411 u75 75) u92 92),(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,33] [40] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3176,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u107 (R u100 Z1818 100) 107),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨Z2665,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2665,Z2665⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1042,(zp true [11,19,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z2063,(zp true [41,61,62] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2853,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z244,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),Z244,Z244⟩,⟨(R Z1304 u81 81),(zp true [11,37,41] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨bk107.2.1.2.1.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2997,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z2997,Z2997⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1473,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),Z1473,Z1473⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,25,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u100 Z1883 100),(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),(R u100 Z1883 100),(R u100 Z1883 100)⟩,⟨bk49.2.1.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 51 0 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨Z1140,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1140,Z1140⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2888 u88 88),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,(zp true [11,41,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk109.1.2.1.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3052,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z495,(zp true [61,62] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1605,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u112 112),Z1605,Z1605⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨(R Z933 u81 81),(zp true [7,26,61] [] 0 0 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2748,(zp false [9,18,51] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u36 36),(zb 57 0 (by decide)),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1158,(zp true [11,25,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2201,(zp false [5,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2949,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z349 u87 87),(zp true [19,55] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [24,33] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3103 u92 92),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z579,(R (zp true [7,19,21] [] 0 0 (by decide)) u22 22),Z579,Z579⟩,⟨Z1749,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u87 87),Z1749,Z1749⟩,⟨Z2635,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2635,Z2635⟩,(zl 63 1 [62,61,59,55,31] (by decide))⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1985,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),Z1985,Z1985⟩,⟨Z2780,(zp false [9,30,57] [] 0 0 (by decide)),Z2780,Z2780⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1008,(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),Z1008,Z1008⟩,⟨(R Z2043 u111 111),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2836 u87 87),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 6 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1254,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2985,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2985,Z2985⟩⟩,⟨⟨Z380,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z380,Z380⟩,⟨Z1417,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1417,Z1417⟩,⟨bk113.1.2.1.1.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u79 Z764 79),(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u100 Z1864 100),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2669,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1064 u22 22),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u100 Z2076 100),(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),(R u100 Z2076 100),(R u100 Z2076 100)⟩,⟨(R Z2862 u64 64),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z265 14),(zp true [7,37] [32] 0 1 (by decide)),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1308,(zp true [11,37,61] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk45.2.1.1.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [24,53,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,55] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1492,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1492,Z1492⟩,⟨bk113.1.2.1.2.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z905 u22 22),(zp true [7,25,41] [] 0 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u100 Z1887 100),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨bk113.2.2.1.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2892 u88 88),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z310,(zp true [11,37] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1325,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1325,Z1325⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [23,29] [40] 0 0 (by decide)) u88 88) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3075 u64 64),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z505,(zp true [7,11,25] [] 0 0 (by decide)),Z505,Z505⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z944,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z944,Z944⟩,⟨Z1946,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u93 93) u112 112),Z1946,Z1946⟩,⟨Z2762,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2762,Z2762⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨(R u100 Z174 100),(zb 59 0 (by decide)),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1164,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1164,Z1164⟩,⟨Z2205,(zp false [6,20] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2958,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z356,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87),Z356,Z356⟩,⟨Z1364,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1364,Z1364⟩,⟨(R u16 Z2453 16),(zp false [24,54] [40] 1 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨bk45.2.2.2.1.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R u100 Z1769 100),(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨Z2646,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2646,Z2646⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112)⟩,⟨⟨Z992,(zp true [7,38,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1992,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),Z1992,Z1992⟩,⟨Z2787,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 41 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1019,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z1019,Z1019⟩,⟨(R Z2048 u111 111),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2840,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 62 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1275,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z1275,Z1275⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2989,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [31,55] [16] 0 0 (by decide)) u32 32),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1427,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1427,Z1427⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨(R u100 Z1873 100),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R u100 Z2673 100),(zp false [5,30,54] [] 0 0 (by decide)),(R u100 Z2673 100),(R u100 Z2673 100)⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨(R u100 Z2082 100),(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),(R u100 Z2082 100),(R u100 Z2082 100)⟩,⟨Z2867,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z283,(zp true [7,55] [32] 0 1 (by decide)),Z283,Z283⟩,⟨Z1312,(zp true [11,38,55] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u14 Z466 14),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u14 Z1538 14),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u112 112),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk113.1.2.2.1.2.2,(zp false [53,54] [46] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z921,(zp true [7,25,61] [] 0 0 (by decide)),Z921,Z921⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 53 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1150,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1150,Z1150⟩,⟨Z2170,(zp false [5,20] [40] 1 0 (by decide)),Z2170,Z2170⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z323,(zp true [11,55] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1330,(zp true [11,59,61] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3080,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z509,(zp true [7,11,37] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87) u93 93),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z959,(R (zp true [7,28,61] [] 0 0 (by decide)) u93 93),Z959,Z959⟩,⟨Z1959,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1959,Z1959⟩,⟨Z2771,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z2771,Z2771⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 59 3 (by decide)),Z178,Z178⟩,⟨Z1173,(zp true [11,26,41] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2963,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1382,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1382,Z1382⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),(zp true [7,19,59] [] 0 0 (by decide)),(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨Z1774,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1774,Z1774⟩,⟨(R Z2653 u36 36),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R Z2653 u36 36),(R Z2653 u36 36)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z996,(zp true [7,41,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1996,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1996,Z1996⟩,⟨Z2797,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2797,Z2797⟩,(m.conC 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
