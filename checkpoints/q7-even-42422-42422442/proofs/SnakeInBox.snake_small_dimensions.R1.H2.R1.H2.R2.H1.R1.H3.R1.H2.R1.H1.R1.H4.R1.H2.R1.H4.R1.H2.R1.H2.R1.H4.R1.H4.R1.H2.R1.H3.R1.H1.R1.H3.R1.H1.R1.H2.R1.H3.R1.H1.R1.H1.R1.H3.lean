import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 9298239960631389061144) (lf 123708011454623) (lf 123708011454623)) (node (lf 114362699792580) (lf 7527136375461634375738) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941613) (lf 747672308155727880) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454791) (lf 878300893987373086) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919873962120) (lf 1135012667535654940) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523156041) (lf 1004392885984198664) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056435) (lf 103364025516052) (lf 2056435) (lf 2056435))) (node (node (lf 113809185431687) (lf 1144052856904466556) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 7527172388865490616350) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 14161281080) (lf 1826967) (lf 1826967)) (node (lf 2072769) (lf 90163711967268) (lf 2072769) (lf 2072769))) (node (node (lf 2080563207) (lf 927853683088670796) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 109963242962996) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 122607492284464) (lf 15101305041) (lf 15101305041)) (node (lf 3211569) (lf 1071954575231877170) (lf 3211569) (lf 3211569)))) (node (node (node (lf 873778601320824964) (lf 3482023) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10773348921001831055364) (lf 11274616860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 882808890184990728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379454317793297612932) (lf 138551552737404) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460059301) (lf 1144027563506122780) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858284177) (lf 1004393985764278284) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523800691) (lf 90170691354660) (lf 8523800691) (lf 8523800691))) (node (node (lf 114909770817679) (lf 113259361976348) (lf 114909770817679) (lf 114909770817679)) (node (lf 846776247694688404) (lf 9372080983420424912926) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 104576584825608356753915930) (lf 950350791846445092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 91263223595046) (lf 3547567) (lf 3547567))) (node (node (lf 88520954912905) (lf 1008889885857382424) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624304800) (lf 9298167918430513791028) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990887) (lf 950373882530496562) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 1062953978281427006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368224616482) (lf 12080021532) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130305886871693) (lf 8855365002464456196160) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 103364831576076) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 14227767363) (lf 13624500363) (lf 13624500363)) (node (lf 11476983951) (lf 11544018974) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609772716176) (lf 122605076414478) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2072701) (lf 114359947362352) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 1144001176435408926) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 7379562412976084877352) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 122606553202724) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 103366038798384) (lf 3408153) (lf 3408153))) (node (node (lf 12550660251) (lf 11543969816) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 123158187999296) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876165) (lf 116012436914256) (lf 1876165) (lf 1876165)) (node (lf 3424585) (lf 1062963868517335120) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134610055) (lf 13087637532) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 15033171996) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898083468) (lf 8855365009061525962828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 882808890587643918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835717) (lf 954870336271843392) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155863667154984) (lf 131951999451166) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 990909030104334484) (lf 950357387842568212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544365527102) (lf 114361827065936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99516071190675) (lf 12886081600) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100906021037) (lf 1144013272942362676) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232471756) (lf 122606955397162) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3260709) (lf 882809985133166640) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572064459407374) (lf 9297996766251510611992) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503777927) (lf 139651667968076) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 130856044576872) (lf 1925227) (lf 1925227)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 10603446300) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114362699776136) (lf 9298023806540972556346) (lf 114362699776136) (lf 114362699776136)) (node (lf 13429788193594314408036) (lf 747672311913824264) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 110512261111943) (lf 918841536971112478) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342104577679573002) (lf 954873077803057180) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62127843434569) (lf 116007603994632) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990869) (lf 846774596413046804) (lf 1990869) (lf 1990869))) (node (node (lf 10671480971) (lf 837753103238774808) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 9371846796239801221150) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 14966816928) (lf 5973385289) (lf 5973385289)) (node (lf 1843393) (lf 846774597486788644) (lf 1843393) (lf 1843393))) (node (node (lf 10671546515) (lf 1144027564714475598) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 123157382692916) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 122608297689136) (lf 843877) (lf 843877)) (node (lf 3162419) (lf 114361826410552) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 927833887449874460) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551710733) (lf 7600959383852160712768) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 1071960074534895624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5033271307) (lf 878307492533633076) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884139) (lf 1080987063388209180) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178579145) (lf 122608164110348) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389615731) (lf 90170691747876) (lf 8389615731) (lf 8389615731))) (node (node (lf 114909770817673) (lf 139647641436188) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 122606552743972) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 103365233541158) (lf 3326217) (lf 3326217))) (node (node (lf 87971199107208) (lf 6862900447727854010392) (lf 87971199107208) (lf 87971199107208)) (node (lf 1630403) (lf 109963645616186) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 14966816824) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 1062957276816310340) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 1597584) (lf 13221666949) (lf 13221666949)) (node (lf 15503532199) (lf 918833285130780700) (lf 15503532199) (lf 15503532199)) (node (lf 130306960662733) (lf 9298113881832055013440) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718443) (lf 855787292689154060) (lf 17114718443) (lf 17114718443))) (node (node (lf 1206980094170578948) (lf 16107044931) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040419471) (lf 6862999530218191224862) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 116008007041038) (lf 1728707) (lf 1728707)) (node (lf 1711436586065690716) (lf 97867272749106) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15944596496403) (lf 864783497096069160) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393267) (lf 8265006128515753967656) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321693) (lf 1071979317867429924) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 1071954575231434800) (lf 3391773) (lf 3391773))) (node (node (lf 51129237020685) (lf 102264782405656) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 112163608428616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 129756533588076) (lf 7449944167) (lf 7449944167)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 107214866432028) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 864793387331960860) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 8855392031758801862734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 747685509006147604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918828891447050372) (lf 918844288233209928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 116008409694228) (lf 729111) (lf 729111)) (node (lf 17114718399) (lf 936856485370658884) (lf 17114718399) (lf 17114718399))) (node (node (lf 117108257235077) (lf 14228258900) (lf 117108257235077) (lf 117108257235077)) (node (lf 9298023808194401697964) (lf 13691617356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1040479) (lf 122608164356138) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 1062963868517138480) (lf 3211559) (lf 3211559))) (node (node (lf 88521357582479) (lf 7822284261949826400280) (lf 88521357582479) (lf 88521357582479)) (node (lf 48933703852101) (lf 138552290541646) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960491) (lf 846754804398145544) (lf 7449960491) (lf 7449960491)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 1008911880453030032) (lf 918821190502694940) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302214667) (lf 9371864826031473524794) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 855758700152225800) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92919001325701) (lf 1008913530189774888) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550774955) (lf 927853678659469340) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192781) (lf 122608164077576) (lf 62128917192781) (lf 62128917192781)) (node (lf 2072789) (lf 855787293226024980) (lf 2072789) (lf 2072789))) (node (node (lf 13892706439) (lf 92368640737308) (lf 13892706439) (lf 13892706439)) (node (lf 12685058227) (lf 9371864810638310735902) (lf 12685058227) (lf 12685058227)) (node (lf 5973286937) (lf 114359947386960) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 90166933258276) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 711652306021744664) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 8855274923874838855732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 122609505796144) (lf 942183) (lf 942183)) (node (lf 3309875) (lf 114356189265976) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 1144006672784883740) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 9371846814931498893376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 1144021519816441908) (lf 5033517067) (lf 5033517067)) (node (lf 130303739076749) (lf 1144046255204073500) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 116009215311886) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114833147) (lf 91270202982438) (lf 17114833147) (lf 17114833147))) (node (node (lf 936836693155233932) (lf 837756401773658142) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 34638576115755) (lf 116559507521576) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 116011094540324) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1062952877293404198) (lf 3293453) (lf 3293453))) (node (node (lf 1946378259) (lf 7600770210677578252312) (lf 1946378259) (lf 1946378259)) (node (lf 55530505183301) (lf 123157785346106) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 14160822328) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 1071971073140834384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 878300893584719896) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 1135006070465789980) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 9298239982621621616704) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 7674728317161321299980) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474035109892) (lf 16913031292) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040583311) (lf 8264952079822667284510) (lf 16040583311) (lf 16040583311)) (node (lf 12544200349672429731908) (lf 1071979316391034894) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980598973) (lf 97867273142322) (lf 16980598973) (lf 16980598973))) (node (node (lf 29139004497941) (lf 1409168) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 7600959370658021179432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 122606687027238) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 129749620293680) (lf 3359007) (lf 3359007))) (node (node (lf 1279072873654468620) (lf 113259898847256) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302198343) (lf 131954818023496) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 122608298033214) (lf 16040911015) (lf 16040911015)) (lf 3408207))) (node (node (node (lf 40133852209159) (lf 123158389325852) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112224777) (lf 1135009369000722460) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 8855446078252865290324) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 87970862792724) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43432789794823) (lf 927853686511222860) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816485367955) (lf 9371783745845017919518) (lf 102816485367955) (lf 102816485367955)) (node (lf 778263) (lf 116009618112550) (lf 778263) (lf 778263)) (node (lf 17114833121) (lf 129753110380648) (lf 17114833121) (lf 17114833121))) (node (node (lf 954846693886673028) (lf 17046831230) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 16107536496) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1004410480452206634) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 1071986461069115440) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627843104910) (lf 9371810764144247308312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 138552693194836) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 87970057486344) (lf 15906726091) (lf 15906726091)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 1080950779503951900) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 9371873833230728282170) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091597) (lf 103363220275208) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110512261177481) (lf 112163273670732) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167038635) (lf 1144026463994478620) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595533) (lf 1062972116733624328) (lf 132505178595533) (lf 132505178595533)) (node (lf 1745077) (lf 8781713109969049321492) (lf 1745077) (lf 1745077))) (node (node (lf 88520417992845) (lf 102264245534748) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 9371900839435329765406) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 14966587496) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1062952877159186468) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988168) (lf 900803493189877784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 8265006135112823734324) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 130856849883184) (lf 1925349) (lf 1925349)) (node (lf 3227961) (lf 1071986461069115448) (lf 3227961) (lf 3227961)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284316102788) (lf 113261241024540) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912724082885) (lf 9298077853035035983936) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 8781587002582412951560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624254603) (lf 13423370312) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 7084306415907579953182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966728) (lf 950350790370050062) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114816699) (lf 936842191719497770) (lf 17114816699) (lf 17114816699))) (node (node (lf 3422724115) (lf 927828394321231902) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 139649252048936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056395) (lf 950367284521107492) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 936852087995236394) (lf 3178773) (lf 3178773))) (node (node (lf 2080595979) (lf 6641584554839210524696) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 122608298721342) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 7674728344649111994430) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 13422362652) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 8855365006862502707272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 7674584203072756809742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 1008913531397734458) (lf 112711552835723) (lf 112711552835723)) (node (lf 130854635782286) (lf 112160789856286) (lf 130854635782286) (lf 130854635782286)) (node (lf 14832804037) (lf 1004392886789505044) (lf 14832804037) (lf 14832804037)) (node (lf 16980484285) (lf 10738270264) (lf 16980484285) (lf 16980484285))) (node (node (lf 46732801187861) (lf 139649520631934) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557187765) (lf 9372080988917983051816) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101305037) (lf 116009617653798) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 114361826410544) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 138548666662936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 116561923440716) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 1062963868517163088) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391829))) (node (node (node (lf 9740205152082650513412) (lf 138551552344092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 927847081589604380) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 9372081028500401651824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 1062937482922655764) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731956875) (lf 1135030264486920288) (lf 9731956875) (lf 9731956875)) (node (lf 133053390684339) (lf 8265006123018195828766) (lf 133053390684339) (lf 133053390684339)) (node (lf 103367511432038938879508502) (lf 14161281072) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089153) (lf 747687701855387684) (lf 2089153) (lf 2089153))) (node (node (lf 1237015) (lf 1080969473349779520) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 1144030865128407124) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 122606955855914) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 936852088532107314) (lf 3260715) (lf 3260715))) (node (node (lf 106113677910169) (lf 9298086838244058185752) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877768) (lf 139653010145376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 738665108900970504) (lf 16040943787) (lf 16040943787)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 9372080980121890029592) (lf 106113677861009) (lf 106113677861009)) (node (lf 936859236700815496) (lf 7600923351756606799930) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930661) (lf 747672308692598792) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110510650499207) (lf 10603487262) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342758024) (lf 1144019866924613660) (lf 11342758024) (lf 11342758024)) (node (lf 53331750412365) (lf 950352988990685192) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990835) (lf 81370840170516) (lf 1990835) (lf 1990835))) (node (node (lf 10671497359) (lf 83572547616792) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579237) (lf 7600959365160463040542) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 14966587448) (lf 1630359) (lf 1630359)) (node (lf 16980517057) (lf 103365099257892) (lf 16980517057) (lf 16980517057))) (node (node (lf 10268893331) (lf 1008918476381487180) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 112162266251316) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 14965735472) (lf 15101304993) (lf 15101304993)) (node (lf 3244337) (lf 8781713126461723738162) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 837761893560287260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162635) (lf 9372026955618059157562) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 936852085713534984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1138699) (lf 12080021539) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1008922871206674460) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573265) (lf 950352989259120652) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800679) (lf 103365100175396) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520417976457) (lf 123154966773788) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953542185) (lf 11544100904) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1004393987374891044) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 103365233475622) (lf 3178761) (lf 3178761))) (node (node (lf 720660063086346376) (lf 1134990677302804504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1062965522482430002) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 1071961177536184382) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 837768490630152220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301381) (lf 9298086860234290741312) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 1062937482385784844) (lf 17114734831) (lf 17114734831))) (node (node (lf 7453250302387237781643) (lf 14228676692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419495) (lf 837764099294576670) (lf 16040419495) (lf 16040419495)) (node (lf 1728595) (lf 116011094360078) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690716) (lf 10738270256) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12013723795) (lf 810740301567524904) (lf 12013723795) (lf 12013723795)) (node (lf 138001528627387) (lf 7527136365566029725736) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321749) (lf 1062965521542905892) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 936846584397054000) (lf 3424537) (lf 3424537))) (node (node (lf 12550627475) (lf 98966247473176) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 131954281152576) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876133) (lf 122609506680912) (lf 1876133) (lf 1876133)) (node (lf 3490121) (lf 1071971067906293840) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208351879) (lf 107214463729692) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 16107044892) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 9298167931624653324364) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 103363623321614) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774698310208405636) (lf 1008913531800387648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 167133284016168) (lf 138549069316126) (lf 167133284016168) (lf 167133284016168)) (node (lf 729171) (lf 116008409301012) (lf 729171) (lf 729171)) (node (lf 14093884494345342271550) (lf 12617777256) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108257235091) (lf 13422952520) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115557138605) (lf 12483657786) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826911) (lf 950357389318963242) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 936853181466918960) (lf 3309861) (lf 3309861))) (node (node (lf 88521357615255) (lf 9371783742546483036184) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486430125394151096454) (lf 116562057658446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 1071986467847127148) (lf 7449976939) (lf 7449976939)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 837756396002066460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 9371810782835944980538) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 7674611221371986198536) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 84122371432581) (lf 1008913529518686238) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342130966965346338) (lf 1008916274136809500) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 62128917192783) (lf 122604673761288) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990837) (lf 7674647256766074994708) (lf 1990837) (lf 1990837))) (node (node (lf 113810124955787) (lf 1134990678645768216) (lf 113810124955787) (lf 113810124955787)) (node (lf 1387139475112755220) (lf 7600977379558972555294) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5973385241) (lf 104464342736958) (lf 5973385241) (lf 5973385241)) (node (lf 1144052859925168320) (lf 7674647265562168016932) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 10671546503) (lf 1135023663994601556) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287689374) (lf 131953475846196) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 876645) (lf 116011630624816) (lf 876645) (lf 876645)) (node (lf 3195187) (lf 12617318456) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 954855485616750620) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162629) (lf 7822320312737077985344) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 7231979435594699227144) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2885804043) (lf 954870335466537012) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 1135030259721961500) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 1004410478438940684) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389615723) (lf 1062939682751217700) (lf 8389615723) (lf 8389615723))) (node (node (lf 720655664502898824) (lf 756691608480841758) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1405154423310975000) (lf 109962437656616) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810587) (lf 950357388916310052) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 91266444886054) (lf 3178765) (lf 3178765))) (node (node (lf 87971199090824) (lf 7084261376612771282968) (lf 87971199090824) (lf 87971199090824)) (node (lf 1663171) (lf 112162668904506) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 116011227922488) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3408193) (lf 1071964476071067716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 139651064135806) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 927840484519739420) (lf 127004935774343) (lf 127004935774343)) (node (lf 121510062301325) (lf 9371900858127027437632) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943823) (lf 103363489103884) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 16107724912) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819161231) (lf 7084360459103108497438) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 122605076807694) (lf 1990867) (lf 1990867)) (node (lf 1711436586065690716) (lf 103366039699506) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 29139004465171) (lf 1008898685172187176) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 9298023796645367906344) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 950352991003951142) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 12616925232) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 105563317338136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 113263120072776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 129757338894444) (lf 7047274535) (lf 7047274535)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 107215269134364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 918836583665713180) (lf 57727649128485) (lf 57727649128485)) (node (lf 100948774286038799349235726) (lf 9298113889528636407886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129454063665) (lf 765699907515662356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401540) (lf 927851487487967304) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289668610479358230546) (lf 7822257243650597011486) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 680007) (lf 122605479460884) (lf 680007) (lf 680007)) (node (lf 1148555359906676926) (lf 114359947558992) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117110136316053) (lf 15033565280) (lf 117110136316053) (lf 117110136316053)) (node (lf 1135012671898730676) (lf 13825835086) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 778271) (lf 950363986388828202) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 1071971067906097200) (lf 3227943) (lf 3227943))) (node (node (lf 105014166282383) (lf 8265006119719660945432) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 139651802185806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 7674485120582419595272) (lf 7181262891) (lf 7181262891)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 927828389891653660) (lf 303139) (lf 303139)) (node (lf 13893214411) (lf 7822347331036307374138) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 936823494652854280) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110511187370117) (lf 1135014319756378152) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 954875276826345500) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 950373879711924232) (lf 62128917192777) (lf 62128917192777)) (node (lf 2072757) (lf 1062952876085444628) (lf 2072757) (lf 2072757))) (node (node (lf 13892837519) (lf 11543904284) (lf 13892837519) (lf 13892837519)) (node (lf 99517816152213) (lf 8265069173412979130398) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 116012436684880) (lf 761931) (lf 761931)) (node (lf 3252619) (lf 855787294299766820) (lf 3252619) (lf 3252619))) (node (node (lf 10330428896601853558792) (lf 10200776728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 9297996781644673400884) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942187) (lf 14966128688) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 1062963868517138488) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 98967589650460) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947140) (lf 7600977398250670227520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574827) (lf 7674728314962298044424) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9597722763) (lf 13087752250) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 1144052852273938460) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085524113) (lf 122606285078542) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980598971) (lf 103365234393126) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155233928) (lf 864777999537930270) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 67624193450027) (lf 123156577386536) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728715) (lf 122608164306980) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 936839988938145830) (lf 3162383) (lf 3162383))) (node (node (lf 1946378251) (lf 8855148807692109463576) (lf 1946378251) (lf 1946378251)) (node (lf 42336097181701) (lf 131953878499386) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 14966128696) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 129754989428840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 1144013269854748700) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 9372081002112122585152) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 720657313769357326) (lf 17114718415) (lf 17114718415))) (node (node (lf 1207006483456303108) (lf 17046683683) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 104465014505614) (lf 102265185058846) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762089264516544363790356) (lf 116009215361044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072813) (lf 12617777208) (lf 2072813) (lf 2072813))) (node (node (lf 46731190542357) (lf 102266125287482) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 8265042157312772997160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 116011094556710) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 130849266139184) (lf 3408159) (lf 3408159))) (node (node (lf 10478164980977407000588) (lf 116558433779736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912860231) (lf 138551887888456) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 1062965523287736382) (lf 15503777959) (lf 15503777959)) (lf 3440975))) (node (node (node (lf 40133852209157) (lf 131954482479132) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339370061833) (lf 1144016568389681180) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532684431) (lf 9371954912317672259668) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312604388730732592) (lf 103364831641620) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1215988393071165446) (lf 1008922877850550356) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 133603213615283) (lf 7527136360068471586846) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 122606687879206) (lf 974919) (lf 974919)) (node (lf 17114833089) (lf 130852622024808) (lf 17114833089) (lf 17114833089))) (node (node (lf 954862087250813074) (lf 900825488254632000) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244511) (lf 16912842876) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 950373881993625642) (lf 1826975) (lf 1826975)) (node (lf 3162411) (lf 103366038847538) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843072142) (lf 8265042148516679974936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874249) (lf 139652204838996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 103364831543304) (lf 15906726059) (lf 15906726059)) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1134993975837704220) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 9298113878533520130106) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 936823494652919816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 110512261243017) (lf 116561320181844) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550758539) (lf 954876376337989660) (lf 12550758539) (lf 12550758539)) (node (lf 114912858316945) (lf 1004380791624548364) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980287669) (lf 765702107344224292) (lf 16980287669) (lf 16980287669))) (node (node (lf 114908697059469) (lf 105562780467228) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685058213) (lf 9298167906335885885470) (lf 12685058213) (lf 12685058213)) (node (lf 1007691) (lf 129756533358700) (lf 1007691) (lf 1007691)) (node (lf 3318163) (lf 1071960076413943844) (lf 3318163) (lf 3318163))) (node (node (lf 10330573028832560971784) (lf 918817891967795224) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926222979120) (lf 9371846808334429126708) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990885) (lf 116010422566962) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 882809993186279486) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682362613892) (lf 116559775957020) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130306155323595) (lf 9371864829330008408128) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584177088541573222) (lf 846754804666581004) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10403045515) (lf 13691805772) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763674252) (lf 8264898036627138740254) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8265082710607389065360) (lf 950352989393338382) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846315707) (lf 97867272699952) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 1008893187614048286) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 7084387486198430908456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1663131) (lf 950373881590972452) (lf 1663131) (lf 1663131)) (node (lf 3227925) (lf 103365502369834) (lf 3227925) (lf 3227925))) (node (node (lf 3959676955) (lf 92369177608216) (lf 3959676955) (lf 3959676955)) (node (lf 117111747322053) (lf 112163071557696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941733) (lf 116011631607876) (lf 1941733) (lf 1941733)) (node (lf 3342661) (lf 882809987549134910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 13690830876) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707800064226900869260) (lf 8855392028460266979400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 103363622862862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95117487743109) (lf 1080971125435793466) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635749518) (lf 113260301500446) (lf 130854635749518) (lf 130854635749518)) (node (lf 121510330671253) (lf 950352989795991572) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 129753110380600) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122309) (lf 12080775220) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115557187757) (lf 12081004596) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980386013) (lf 1062965521677123622) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 12617318448) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 139648178307096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 123158993305676) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 1062972121565462608) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597))) (node (node (node (lf 9740205152083657170950) (lf 139651063988252) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 954868679756480540) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 116009483362340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177937) (lf 1071944682177413140) (lf 16175177937) (lf 16175177937))) (node (node (lf 113809185431691) (lf 1144037463741677664) (lf 113809185431691) (lf 113809185431691)) (node (lf 133052988022930) (lf 8855301933377975222302) (lf 133052988022930) (lf 133052988022930)) (node (lf 1728711) (lf 14966587440) (lf 1728711) (lf 1728711)) (node (lf 17114734817) (lf 7674593222366639472676) (lf 17114734817) (lf 17114734817))) (node (node (lf 2080579607) (lf 918844284810657864) (lf 2080579607) (lf 2080579607)) (node (lf 1432213955031851066) (lf 1144046258291196016) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1585320401457348696) (lf 1062965521945559082) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 103366039240754) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954585) (lf 9371873814539030609944) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 138554572243056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 846766899026231304) (lf 16846250155) (lf 16846250155)) (lf 3539297))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 756691601501437980) (lf 123705863905425) (lf 123705863905425)) (node (lf 110514207752328) (lf 7822284280641524072506) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722662989) (lf 846767998537875464) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 92919001325703) (lf 10603749406) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342741640) (lf 918844280247222300) (lf 11342741640) (lf 11342741640)) (node (lf 62127843434573) (lf 1004396184519131144) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 1062930883168043028) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124972175) (lf 711652313672171544) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579221) (lf 8265042151815214858270) (lf 31339638579221) (lf 31339638579221)) (node (lf 122059885166742) (lf 12617777235) (lf 122059885166742) (lf 122059885166742)) (node (lf 1974497) (lf 936838887815643172) (lf 1974497) (lf 1974497))) (node (node (lf 10671562903) (lf 1080976070419546188) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 113261777895476) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 14161510448) (lf 15101206689) (lf 15101206689)) (node (lf 3309873) (lf 104466221613112) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 864783491727163420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921869) (lf 9372080998813587701818) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368016167116) (lf 103363220668424) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 12080144436) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 1135023662652096540) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595473) (lf 122604942131212) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056315) (lf 882795697656070180) (lf 2056315) (lf 2056315))) (node (node (lf 114908697043081) (lf 131951059927068) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953542169) (lf 98967321215016) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 950352990869733412) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 936839987327270950) (lf 3227913) (lf 3227913))) (node (node (lf 87971199107220) (lf 1143997876691763224) (lf 87971199107220) (lf 87971199107220)) (node (lf 614467) (lf 9372080995515052818484) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1071972721737187378) (lf 1990891) (lf 1990891)) (node (lf 3162431) (lf 936856487249707076) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 1179683) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 864790088797028380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323589) (lf 9371873836529263165504) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 7674584201973245181964) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 12819193999) (lf 1144008873956327454) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 122608164126734) (lf 696403) (lf 696403)) (node (lf 208915598884972) (lf 129753110380592) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7748434236364146507923) (lf 11275468840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 7600923341861002149928) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 1062972118612672548) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 97863514603568) (lf 3522841) (lf 3522841))) (node (node (lf 12550627467) (lf 8855247886883911794712) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172896167502018) (lf 138551351017536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 14161510504) (lf 15369543845) (lf 15369543845)) (node (lf 3539273) (lf 8781713142954398154832) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 286748) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 16912449564) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 9372081008709192351820) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 1062952875682791438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 1135014321366990912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369155863667154984) (lf 139648580960286) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 729159) (lf 116011094409236) (lf 729159) (lf 729159)) (node (lf 17114816751) (lf 129754989854828) (lf 17114816751) (lf 17114816751))) (node (node (lf 117110136283283) (lf 13691387980) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472885) (lf 12886310976) (lf 139101174472885) (lf 139101174472885)) (node (lf 794719) (lf 116009885696042) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 104460584468528) (lf 3326245) (lf 3326245))) (node (node (lf 88521357615247) (lf 7527136356769936703512) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 123159127523406) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 7010393326728413020168) (lf 7315742795) (lf 7315742795)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 864777994168942620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 9298059835337991585850) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091627) (lf 74770549178376) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92918464454789) (lf 1080971123556745246) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342130965958639626) (lf 1135017065582231580) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750395977) (lf 103363220496392) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309199029) (lf 103364025581588) (lf 16309199029) (lf 16309199029))) (node (node (lf 13892706443) (lf 1143997877900525592) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995749) (lf 8265060166213724373022) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288969) (lf 122608298491966) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 103365099323428) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 1135039057157390448) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 138550545711156) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 122608700391472) (lf 942181) (lf 942181)) (node (lf 3227955) (lf 129754989428792) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 1008898681950502940) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 7674701293364533772296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5033287691) (lf 1008913530995081268) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353741) (lf 122604942589964) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389615675) (lf 91270202916902) (lf 8389615675) (lf 8389615675))) (node (node (lf 7674566190327676371080) (lf 94568604368926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511056563710483300376) (lf 112161460944936) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827019) (lf 116009483042852) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 882808892198256678) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 122608297689144) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 114361826607184) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 107212584484888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 954862082686615580) (lf 15503515783) (lf 15503515783)) (node (lf 130306155323533) (lf 8855446067257749012544) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452495) (lf 1062952875548573708) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1207006482449645572) (lf 16912449571) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040583335) (lf 7379508364282998194206) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 1062965520066510862) (lf 1728659) (lf 1728659)) (node (lf 208915598770268) (lf 882803394237464626) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 46731190509587) (lf 1134999474738790440) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 9371810772940340330536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 122606686961702) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 114354578456624) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 109961363914776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 116561655005256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 130856045215854) (lf 7449927719) (lf 7449927719)) (lf 3490125))) (node (node (node (lf 1122313) (lf 109964249595932) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 1008908577555300380) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 8855446074954330406990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 87970862727188) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 1135017070347386952) (lf 1171471) (lf 1171471)) (node (lf 11289920812058490978322) (lf 8855274911780210950174) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974931) (lf 116009483894820) (lf 974931) (lf 974931)) (node (lf 2089213) (lf 1062963872007028816) (lf 2089213) (lf 2089213))) (node (node (lf 117110136283269) (lf 16107307120) (lf 117110136283269) (lf 117110136283269)) (node (lf 1135012671898730668) (lf 14228488276) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1843423) (lf 1004407181917274154) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 129749620686896) (lf 3260711) (lf 3260711))) (node (node (lf 8191075032088930599054) (lf 8855301930079440338968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 7674512142180183867400) (lf 16040960235) (lf 16040960235)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 954849988058529820) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 8855364999165921312826) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 74773770403848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001391241) (lf 1144021519011135528) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772000427) (lf 1008918473160097820) (lf 15772000427) (lf 15772000427)) (node (lf 114912858317001) (lf 1004417075240370184) (lf 114912858317001) (lf 114912858317001)) (node (lf 1876181) (lf 1062930883168501780) (lf 1876181) (lf 1876181))) (node (node (lf 7600770206283894702214) (lf 98965710602268) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170917) (lf 9298086841542593069086) (lf 12148170917) (lf 12148170917)) (node (lf 1007709) (lf 122609506451536) (lf 1007709) (lf 1007709)) (node (lf 3260675) (lf 936852087592583204) (lf 3260675) (lf 3260675))) (node (node (lf 10330573011789929414664) (lf 837753097467166744) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028280) (lf 9371783757939645825076) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 129756532932656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178809) (lf 129749620686904) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 810742502202318980) (lf 1409052) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 100344237589254090412032012) (lf 8265060184905422045248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 936823496263729160) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403029131) (lf 12885426211) (lf 10403029131) (lf 10403029131)) (node (lf 846771849111306380) (lf 92369580261406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132505178546321) (lf 950349690858405902) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114816755) (lf 93469226237994) (lf 17114816755) (lf 17114816755))) (node (node (lf 936836693155217544) (lf 900806796556959774) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 32439015923739) (lf 131952670539816) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056403) (lf 950363985986175012) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 103365501911082) (lf 3244303) (lf 3244303))) (node (node (lf 3959660571) (lf 9297870665461944008728) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 138550948364346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 130856044576824) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 130854501073000) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 837753097467224088) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174565) (lf 12482723868) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629901) (lf 7600977402648716738632) (lf 130306960629901) (lf 130306960629901)) (node (lf 9372026984762366017742) (lf 738678309348737038) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95117487743115) (lf 17046683715) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635782310) (lf 105563719991326) (lf 130854635782310) (lf 130854635782310)) (node (lf 12544200349672429731860) (lf 122606285127700) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2072765) (lf 107762877497400) (lf 2072765) (lf 2072765))) (node (node (lf 46732801155093) (lf 123156846215264) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 9371846801737359360040) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369885) (lf 122608164323366) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 104466221613104) (lf 3440927) (lf 3440927))) (node (node (lf 1279072873654419468) (lf 123155503644696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302181895) (lf 139651399532616) (lf 5302181895) (lf 5302181895)) (node (lf 130857387475110) (lf 1062972120357503038) (lf 130857387475110) (lf 130857387475110)) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 138546786885660) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728186064937) (lf 900825483422728220) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297862) (lf 9372026969911710318676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194349) (lf 855771900063236116) (lf 16175194349) (lf 16175194349))) (node (node (lf 1216014781350232070) (lf 1080980471888609364) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 133603213598867) (lf 7600923336363444011038) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 116009886548010) (lf 581655) (lf 581655)) (node (lf 2089201) (lf 1071986464424575084) (lf 2089201) (lf 2089201))) (node (node (lf 954862087049461892) (lf 927847086018904128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 17047060606) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1004417077522071594) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 936846584397103154) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140077751713934) (lf 9371846792941266337816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877828) (lf 131956428636256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 87970057879560) (lf 16846282987) (lf 16846282987)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 10773132748219717271556) (lf 1144001175226662940) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15772246155) (lf 9371900854828492554298) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 74773770469384) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6198790635083801870468) (lf 123158389948512) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772115115) (lf 1008919572671741980) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573321) (lf 122606285062156) (lf 123709085573321) (lf 123709085573321)) (node (lf 15369674933) (lf 90170691289124) (lf 15369674933) (lf 15369674933))) (node (node (lf 88520417992841) (lf 109960827043868) (lf 88520417992841) (lf 88520417992841)) (node (lf 12685058197) (lf 9371954882630858309662) (lf 12685058197) (lf 12685058197)) (node (lf 614427) (lf 129757338665068) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 7674701308757696561188) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929301) (lf 927825091356753944) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575585) (lf 9371864822732938641460) (lf 12953575585) (lf 12953575585)) (node (lf 1876163) (lf 116011094655026) (lf 1876163) (lf 1876163)) (node (lf 3309881) (lf 936853188714823742) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682631049348) (lf 131952938975260) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886871749) (lf 7822347334334842257472) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 747685508469276684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 9371702681051725103134) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8855446076609906966672) (lf 122605076348942) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846250171) (lf 10737877040) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 1080950781652107294) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 9297996775047603634216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056347) (lf 1004417077119418404) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 1062952877561839658) (lf 3277077) (lf 3277077))) (node (node (lf 10671579283) (lf 7084306412609045069848) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 113262583201856) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 122608701374532) (lf 15906676933) (lf 15906676933)) (node (lf 3375433) (lf 936853183077679166) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 1144021517937393688) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 13825064988) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 9371900862525073948744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946225) (lf 936826793187737614) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112709673787525) (lf 1135014320964337722) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446953) (lf 116558836432926) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803989) (lf 1004396185324437524) (lf 14832803989) (lf 14832803989)) (node (lf 14093884496544902529118) (lf 104466222415934) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83417800140907063963435012) (lf 837768496401563700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399665325) (lf 918833291573428276) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832804045) (lf 1071972720931880998) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 129754989428784) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399822) (lf 7600896311467144855576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 131955086458956) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960348811304) (lf 129756532932712) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473749))) (node (node (node (lf 9740205152083657170948) (lf 878294296917508126) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92919873962120) (lf 1008911876090232860) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092016033906830) (lf 1004379691844468744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990160) (lf 846766899831537684) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 87420906365063) (lf 1135039060579942512) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376486105234) (lf 9298023791147809767454) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1728663) (lf 116010423418930) (lf 1728663) (lf 1728663)) (node (lf 2072817) (lf 747687705076613156) (lf 2072817) (lf 2072817))) (node (node (lf 1677910023) (lf 1080973871396290632) (lf 1677910023) (lf 1677910023)) (node (lf 12953575611) (lf 102266661453876) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348688) (lf 1062972119015325738) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326251) (lf 1071960077353467954) (lf 3326251) (lf 3326251))) (node (node (lf 106113677910161) (lf 9298167903037351002136) (lf 106113677910161) (lf 106113677910161)) (node (lf 110514274869385) (lf 139654083887216) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 7674584199774221926408) (lf 15772246187) (lf 15772246187)) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 810734797835190300) (lf 123708011454609) (lf 123708011454609)) (node (lf 114362699792520) (lf 8855301948771138011194) (lf 114362699792520) (lf 114362699792520)) (node (lf 68727060930637) (lf 7674593206973476683784) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187370119) (lf 13087522846) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 927851479636181020) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 122604673695752) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072819) (lf 1071938082557001748) (lf 2072819) (lf 2072819))) (node (node (lf 13892722831) (lf 10201727000) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 8855337962174994251806) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 14161510560) (lf 6510288981) (lf 6510288981)) (node (lf 1974465) (lf 90166933192740) (lf 1974465) (lf 1974465))) (node (node (lf 10268893319) (lf 1135019265948090444) (lf 10268893319) (lf 10268893319)) (node (lf 140200551866527) (lf 116560312827956) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714698912) (lf 14966816816) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326257) (lf 107764756545592) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 918826688060915740) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 7527172407557188288576) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167084) (lf 1062952875280138248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2885787659) (lf 13087703092) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 1144030862041055260) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 116011094343692) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523849851) (lf 936838893184614436) (lf 8523849851) (lf 8523849851))) (node (node (lf 114909770817677) (lf 138548129792028) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638497305) (lf 102265856147496) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 1004396186398179364) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 91266444820518) (lf 3293449) (lf 3293449))) (node (node (lf 84122707067016) (lf 86871619387416) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 14161510456) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 107764756840516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 1179715) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 900818886352863260) (lf 11342766215) (lf 11342766215)) (node (lf 114912724033677) (lf 8265096213702441074752) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 103363488645132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42333143932939) (lf 16107044899) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583339) (lf 98966650126366) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 1004417075643023374) (lf 1745107) (lf 1745107)) (node (lf 208915598884956) (lf 130852622024752) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 1220629) (lf 837761899331797032) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 7822284270745919422504) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402717) (lf 1071972720797663268) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 1062947375842476080) (lf 3375389) (lf 3375389))) (node (node (lf 837756402512576650) (lf 9371756720948718764056) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 139650862661696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 14966816872) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 1071986461069115496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 1597468) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 17046683676) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028197556239) (lf 8265096221399022469198) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695729) (lf 738678309751390228) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 918828891648401546) (lf 1144021520621748288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369155863667154984) (lf 7084387480700872769566) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 974937) (lf 1004417076045676564) (lf 974937) (lf 974937)) (node (lf 17114816703) (lf 130854501482606) (lf 17114816703) (lf 17114816703))) (node (node (lf 99516071190661) (lf 13825605710) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100905971885) (lf 13423181896) (lf 139100905971885) (lf 139100905971885)) (node (lf 778319) (lf 116011094589482) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 114356189265968) (lf 3162407) (lf 3162407))) (node (node (lf 105014166282395) (lf 7600923333064909127704) (lf 105014166282395) (lf 105014166282395)) (node (lf 40136939708425) (lf 131955220676686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 7674476113383164837896) (lf 7315742763) (lf 7315742763)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 900806791724777500) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7181295691) (lf 9298077849736501100602) (lf 7181295691) (lf 7181295691)) (node (lf 132507057873069) (lf 103363220209672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110510650499205) (lf 13087604776) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736881380117200906) (lf 1144024264971190300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843418185) (lf 116011094310920) (lf 62127843418185) (lf 62127843418185)) (node (lf 2072805) (lf 936830091722686484) (lf 2072805) (lf 2072805))) (node (node (lf 10671480967) (lf 86871082516508) (lf 10671480967) (lf 10671480967)) (node (lf 103915996995733) (lf 8855355976573503766558) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 116011631378500) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 936838887815708708) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1144052853481914492) (lf 1253401) (lf 1253401)) (node (lf 35738356228145) (lf 139650057355316) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 116012436029488) (lf 876647) (lf 876647)) (node (lf 3277107) (lf 130854501072952) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 1134999473395925020) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162573) (lf 8855337980866691924032) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 855758702970912776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885902347) (lf 1135014320561684532) (lf 2885902347) (lf 2885902347)) (node (lf 130304812884133) (lf 1135039055815114780) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556881) (lf 1071979316256817164) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523833403) (lf 801732003874881574) (lf 8523833403) (lf 8523833403))) (node (node (lf 936828446616682632) (lf 10604380190) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1531963) (lf 113260972589096) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 122606552809508) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 103365233934374) (lf 3244301) (lf 3244301))) (node (node (lf 2080612379) (lf 7526983234382605828120) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 116560715481146) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 122609505796152) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 1062963873886077008) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 107213927677976) (lf 1105927) (lf 1105927)) (node (lf 126455112851590) (lf 1008905279020367900) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306960629957) (lf 9371954901322555981888) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 855760901994168332) (lf 17114718439) (lf 17114718439))) (node (node (lf 1207006483456303114) (lf 16912449603) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 16040386703) (lf 7527082316872943042590) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 1062972117136277518) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 936846589766008882) (lf 2072827) (lf 2072827))) (node (node (lf 15944596496389) (lf 1144006673993547816) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029098) (lf 7527172394363048755240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 116009617260582) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 6979780656) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873654468628) (lf 112160387203096) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 130856850522222) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 22541666164743) (lf 116561319460892) (lf 22541666164743) (lf 22541666164743)) (node (lf 57728185999397) (lf 1080966172666970140) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510795824) (lf 801728704534691860) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43432789794827) (lf 1144024269602144328) (lf 43432789794827) (lf 43432789794827)) (node (lf 92487031319405306755432466) (lf 9297996769550045495326) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 679959) (lf 122606553661476) (lf 679959) (lf 679959)) (node (lf 17114833137) (lf 1071971071261786192) (lf 17114833137) (lf 17114833137))) (node (node (lf 810731505810817156) (lf 16912613500) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1135012671898681516) (lf 15033794656) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827023) (lf 950367284923760682) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 130849266532400) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 9298023787849274884120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745221) (lf 131955623329876) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 87970057420808) (lf 16846266603) (lf 16846266603)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1008893184392282140) (lf 352291) (lf 352291)) (node (lf 13758980235) (lf 9298086856935755857978) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 7674647250169005228040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187435657) (lf 1597612) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 1135019264605519900) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709085573325) (lf 116007604387848) (lf 123709085573325) (lf 123709085573325)) (node (lf 1876149) (lf 1071938082557460500) (lf 1876149) (lf 1876149))) (node (node (lf 79724190736521) (lf 1179676) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170901) (lf 9371873817837565493278) (lf 12148170901) (lf 12148170901)) (node (lf 761883) (lf 14161281128) (lf 761883) (lf 761883)) (node (lf 3285391) (lf 103365099716644) (lf 3285391) (lf 3285391))) (node (node (lf 10330573028832560988180) (lf 864774695634042904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028272) (lf 7822284277342989189172) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 129757338239024) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 130849266532408) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631073957) (lf 112161729380380) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 100344827939109294114947084) (lf 8855355995265201438784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324303) (lf 8707800026287440527368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 6862945487022662680606) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132506252353681) (lf 1004392886386851854) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114816747) (lf 103365502828586) (lf 17114816747) (lf 17114816747))) (node (node (lf 1543675923) (lf 918821195066474526) (lf 1543675923) (lf 1543675923)) (node (lf 67623924949035) (lf 138549740404776) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728667) (lf 1004407181514620964) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 936842186350526506) (lf 3293455) (lf 3293455))) (node (node (lf 2080595987) (lf 9371657641756916432920) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 116011228954686) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 1071986466303623276) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 12885426204) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 8855355999663247949896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 801728704132038670) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 17047249022) (lf 112709673787531) (lf 112709673787531)) (node (lf 130853293572238) (lf 109961766567966) (lf 130853293572238) (lf 130853293572238)) (node (lf 12544200348022960848916) (lf 950349691261059092) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980484285) (lf 114359947362360) (lf 16980484285) (lf 16980484285))) (node (node (lf 46731190509573) (lf 138550009004156) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 9298167911833444024360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 1004417077253636134) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 107764756545584) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 131951596797976) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 113263388508236) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 1071972722542493758) (lf 62129453998121) (lf 62129453998121)) (lf 3490127))) (node (node (node (lf 9740061028098481635332) (lf 138546787147804) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 918839882200645660) (lf 57727649128457) (lf 57727649128457)) (node (lf 8191291231262545068174) (lf 9372081019704308629600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 87970863185940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87420906365067) (lf 1144030866671910996) (lf 87420906365067) (lf 87420906365067)) (node (lf 102266662445202) (lf 7822284265248361283614) (lf 102266662445202) (lf 102266662445202)) (node (lf 974871) (lf 122606956314666) (lf 974871) (lf 974871)) (node (lf 2089185) (lf 747687701318516772) (lf 2089185) (lf 2089185))) (node (node (lf 954862087250813060) (lf 1008911879311720512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956063) (lf 1144026467081896012) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 116009886089258) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 855787295239290930) (lf 3244331) (lf 3244331))) (node (node (lf 88521357598865) (lf 9298077831044803428376) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135164195684672269221896) (lf 138553498501216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819)) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 10773348927599102173218) (lf 810740295393411100) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8634004080183119200394) (lf 9298167921729048674362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590573) (lf 855787292420718600) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379382255801213173892) (lf 131954482970736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578930204810) (lf 1135020364117164060) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 132505178595529) (lf 1004392886252634124) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135040162306883764) (lf 801730904363253796) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 114908697059465) (lf 112159850332188) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148056213) (lf 9372026940224896368670) (lf 12148056213) (lf 12148056213)) (node (lf 1007643) (lf 130856850292846) (lf 1007643) (lf 1007643)) (node (lf 3514795) (lf 936838889426518052) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929289) (lf 954846689523630104) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559201) (lf 9371873829932193398836) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 950367285460631602) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 104466221957182) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 1324080283297005574) (lf 138550008840220) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 112713566560397) (lf 8265069192104676802624) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 87970325921804) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 14227767331) (lf 11476885643) (lf 11476885643)) (node (lf 12819194023) (lf 810742501530304542) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906933904) (lf 116008006647822) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372081034555501134010) (lf 12617777200) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12013707411) (lf 1134993977180651550) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 9371783751342576058408) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956932425629850) (lf 116009483436068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 7674728333653995716650) (lf 3375385) (lf 3375385))) (node (node (lf 10671579275) (lf 9371702677753190219800) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 116561118134336) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 114361826435152) (lf 15906676901) (lf 15906676901)) (node (lf 3408201) (lf 1071961172301643838) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355786375) (lf 107213658325020) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 14227767324) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 103363622928398) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552868493) (lf 1144021520219095098) (lf 112711552868493) (lf 112711552868493)) (node (lf 167130062790696) (lf 123155906297886) (lf 167130062790696) (lf 167130062790696)) (node (lf 14295802005) (lf 122605479002132) (lf 14295802005) (lf 14295802005)) (node (lf 14093884496544902398014) (lf 107764757299268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83418980840614172431630340) (lf 12483428410) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100906021045) (lf 954862088592457780) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 116009885630506) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 130854501072944) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777367054) (lf 8855274908481676066840) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 138552156323916) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960214593576) (lf 129757338239080) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 107213927727134) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342758052) (lf 1080969471201902620) (lf 11342758052) (lf 11342758052)) (node (lf 1712209) (lf 950349690455752712) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 7674584206371291693076) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 1144046259834699888) (lf 9731956871) (lf 9731956871)) (node (lf 133053390676114) (lf 9371810767442782191646) (lf 133053390676114) (lf 133053390676114)) (node (lf 1827015) (lf 122607493185586) (lf 1827015) (lf 1827015)) (node (lf 2072801) (lf 7674611236765148987428) (lf 2072801) (lf 2072801))) (node (node (lf 2080563219) (lf 1135017066924834888) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 105565196386356) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 1071972721200316458) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 1062947375842918450) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954577) (lf 9371954879332323426328) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912455598217) (lf 139654889193596) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 738665112659066888) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p31376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c414875b01d6385c0688dfd0f1f09043b9c3031c3509060688dfd0426087410f8023006e00cc01785b71c6637b46f38e3708a63fea075cc931c0e03ac84090830eb620a43b987671c3603446fe8e1304ce084c8258241047e382c2c7878e9927324c71680eb2102420c3ad88290ee603446fe8213057e0b34165907b1c15324e075908121061d7441587811c3603446fe8e1304ce0d1e1c782de868b0d143ae40eba03e388c0758e2d1c2603446fe8e1b071e0cbc1338349068e324c84190698eba20ac3c082de9927384c0688dfd1c36099c1098c93192a0c041848ded20d24214110875b10521dcc82190450516379c71b85e108820acc36c85bb0c5942160688dfd1926325484250839c46386c0688dfd1c26099c188908281d70cfc71140e781ce003c07550858b7216dc7198e370092113c7fd508381a237f410990690439420670d80d11bfa0c2483e8deca0f738e46f587758bd241ea121c05704261dd412185890b1e087c83b907a8eeb084c3b38769105220ac3ad8775043e162c83d507f80c2141283ec13f062e409a83dc0ab051941e621080cca0ef1e2c3ad47b98fda1ee222ac8110eb5110622084550a7d41d609f9073808205ba838c4510a7d419e32c9066a0df0f6c010506d842602ac1448777104a1d7c112506b86e62b1a834c0d11bfa008c01b80331c6637b426f813f02e9418671c85cd0bd24182833c5e30c11413e05280c89c6b012426f81748b3301a4127423580923fea068ce23046a034471a85991c16085c1288e13055e0ab471b8de70bce199c053828d0e1f1dcc387904e81a3388c18d80d0900b20944025065838a070c0105063809e0082830c2170ece1dcc121878f800a0a32396c82b0e591c36386800a8b331e3c2cc80d181a22d6a82fc1c306a141762df8626a0970854120823f0b9a015c71c82c91bd541262e487898cc217621e6c3a708a60f32227c44f087a14fa3a2c8290f111c863908744a07714e422e501b8f1a20943bb4813874e0f32405c0690a091ede1a2880c8e27179c10b87b6846b170c11a8e2306360a8411b434590561e0211ac5c32076388c705904b1c6e179c389821706360ab438d8de71c66029c21885b5101503461a28235209603423dbc0a70862202a11ac345060208dc2df8234868b0d143db832f0602204c70d90612036385a409c8131c2e0d143db832f0602411e34182f89027386c1828ded068a16647058e23055a379c05382af1c6e179c1148e1320be38d42d786671017182c405870f0ee60a3238ec71d102520464148766868b085c70585990432385c10b83451c151ede18090470f6e16fc82582368f6f411c0684731814e10c480e828e8e37012c2e2823a846b38dc1809025046a38cc02190631bcd034671b83010b8608dc11d80230086012c0238de71c6637b438980d10bce4122389d0651c6d034671b85b508620e8c305880f10221c4c38d87b70e620ee40ac80d1014e41262cc8e0aa08f411c70b8e1b060a41748308e231bda382c11482ad055e41246f38e370ee6179c387880b20be419430585af1c69419670986671c6941368268766a0c7116c2188b688ed71c4c3b5506186020c1482d8deca0bf10842188ffb1c65417618083051c4637b4150905b808e41662e1823ca0af0ea403284730b9e0f8a80fd01f1c15415631290538bde17c429f50518ece20a43bf5047a08e382c1a285998542388a1a2c30120a216642cd8e23068a0bf400d829ea0a30c0411e800f0022407c17e85a5053d411e18090472081413e3bf82e2a09b1c3c40085d8a0970abc7115049a0860a2c6f385e7056238da823c2511c26388c15682af1bce38dc05385e7051e1dcc3878801101638d42d786670c1610842188e33206e0f942ee50458bce0a2a821c0a70511410634185c3047a004417d503f8ed240f64158774a07708dc3c7c31b1c450bae09c82ea8e2f1c5c3c750398f161caa81bc3a7009617141e45035874e012c2e283caa0670854120478b90521dca230c82b0f15116e230852708b540c620b845ca05f2044816c7ed0e6140ae3979029904a1eda813c68305f9409602585c50471408e412875ea04316dc0198224a03f0d1471147fd8e261ff42ca501d8c161dcc414880aa0370bdc17c80110b3608f280cc5570b0d18be159862b8c561664317501790761d427fec0531ff94056060853ea02702f429f50118ada12cc2c3500f898e14126ffc25f04a637fa806c56d092e104c23b500b8ade3f7a6c5cd8d1b161412804d0090cd619a47ca50099e9e19947a850078bea1952802c35520071af435d85aaa0033f5c0fa8fff837e00827fec5cb04893fee1d384df0b820f322fac5f70bea14fa7fcc7f10bbf20c43ec45dd8bbe16242ee4ff7837e030a7fac7db104e1d2a7f9c549039a15e47f8c7491fdf20c43f84fed881a10d27f5c41b08f91f5e2b885048e3f1c7c3eb4fe982d6069a278c4f709e21b7a7f3c56f07ae104c24a84769fcb0a4416c4fe38d660a441b083529fc315b424e8fdf87ae11ea7eec3d70ada127423b4fdb9c0238341318e149fb31b7c3abc7570ff221021a7c1b506710d361a7853d06993f5e0c481bd03e9187e308861f0b553f560e081ee9fa7197c32d8fb29fa3159428385430af53f3e2878576817302d405c853e9f9b04fc17d4fcb842608827e4c04101c9) (ReplayFast.packedGroup 6 0x1c36414870c8fcf20a440a47a590521e92399c8290e6516563ff85948a431fac29047e58fd214823f1c7e50a411c563f3852089f31f8c27c400b8e2a002a388c711001545a62e58245842a09122bbc5650aed076e2b581daa2cf143c2bcc5650af144f60c281ee8dc715a437150e38ada438a24fc49f22791dd610b8774a0830c548204feb8ade3faa1e2c3a707890f2e1d383ca828b13340a245878ada161a270c4c709c1107e1d5841e878f0e9c1e343c9874e0f2223bc56f08ed0f8e1d483e288f315bc23c44758ade11d223dc56f08f511f62b7847c8dd715c437541f38ae607ca0f6c57303d907be2b981ee83e315cc0f84fd78ae63f5a8b2c1830345458e0868020a2c300fc22c41f58ae607d28afc3d90a0945761eb84a1080d3f3e2878565033243747e7515b882611728acc56f07ae14128abc1a50352058c87c50ad8ae642b28aac56d0ab2129c2c351258aaa43123e0c671224a1f023e6c7f90f99424626285552121454e3e78834a2a306bc0e7514f8d4e15543634fef8aca3fba848c6c702b242423ecc7d907e942762b2909c81fb03dc07e8020a29b190c869514b8aaa407a7eac1851fa915ee2b2857aa29315ac0bd81daa28f153c0a990c4a28b121c89351438e8606628a0c8270f81444e86e819287230e4430ad1130331183630a860ca27f139c84d474f8f661d3a306c60d0b5544f63228fde907320ec2b488390dbd1e36412878ca27715243579139836a0de4825d04b226f13a42738fd8a26b07dc899c1850ae6040c09981ed00fe022c0de8ffea26307dc0c28573020a12940f6853b0c8a11e2866c66d08d21804866512f875e0fea896c19b0f793f7e2b98fdea25703740104fdf82263f7a269c4c509a544a62a7910aa24f0f441fc5125904e2072891c2052021448616e8398a23f05640e7501f82b2407a38cc00b0fda1c6288ec549035e43962b590e4a23705ec0cb511986ee0e527eec097026a04cc05980e9008a0104201850303451f7e0838fdc8f9f1fe43ef419b90761f3a0c9c19b09d2064a6fec56d03f637f288bc51f0a2a073a88ac19722271d0c3d64deb898e37aa40fc821103d44460a381ad039d43be28590eea21f06142b981f703da06a40d280f7221d3f6e79382791fb5443e0b090f8a21b1ec41cc510b82a6073a719c56b1c65386e1b9817b072a386c8495109a12a1eaa883c55502a243a4882d0c3032d3f662b48fd8a13715a484d416d8d1a1a742d5416582da05940105103836a43a2880c4130a7d42962b285470d4e429287fc74d0ff220d27eccfd903b543f670b8396a19703b486550fb812e06a287cc08b00fe008287bc6ad21191e8641887a0a1eb13141d784d08f631ecc3d850f3907e1f5641087d4a1e314740e850ef82a6065a852c6df214a15ea7eac573070e3f522bbc50d092615da876c4cb0a7d43ae252847aa1d305440e7437f8ae60dfa85dc1bd00410dfe1bf8fd49fcf041c7f3509d8a9242723fbc10304211d463d487af10761fe43a887f72176076a873c3750675439684e817b0ff6076c3acc7b30eb1438e2ac84af0b0d43862a4850f213a437e0cb90dd8fe61d0e4138742905f20c441786c8a1b71ea43d7883b0ff21d443fb81db0a2e15ea719ce3303b5385e70b8838a1b315cc1c18fd4a18f15a42a490c6a1af15cc6fec3831bf942be8578750a1ab1adc35a85aaa1a715c435c83870dd5434624d841308b1433e2a385650f521fbc41683970afa19a436450cd8816117a865c0c5025543263fc87f6a18f143c854857aa18b06d40e750c38e921d02705c1af02f6382c0ed50c182f6424a85fc751107642f63d48396a17713a42bd50b98d121a5485bc6490c9e16aa85ac68b0d2e16aa859c153203f131480f50b18d5a1b1a825c569209542be41d87eea09715ec3f7883b0ea220e482550978ad2425a830c55520c142b60df80f703d9420628584c5210142ae7e890a9872a429e3fb87f90f5d42862a190a0a14b1fbc851c83b107142860aa9084a13f1fbc7e8506186ee418284ec50f0af5426e36f883910761ea41ca509986ee15ac84bc5471c26420c41784e710621fc42bd5095906220ba849c56b06e606ec0ed509190661f6c26a508f8fe23f42846c7df0ff220d4363508b87f61f663ec88310f7d42263638e391fa11f6e41387daa10f153c842c4c50a0e13547fc8fd0a10715a43538e130dbe20bc418883ca10313540cb907b8fb220c43a050618ad21a9c709882f10621d4c41e904b83b613dc36f50458fb220c43a9501f89aa1f6c413874b039d40660fc8ffb830a06927f7c6c70af638e67f7882e8beb131c34a85f50b551a1e343868f0b5538de7f881ce8e9320c43a44e33872a386e3a88e1790761ea2709c6a70d8d382e0e78e078ea220ec3a34dfd830a3f526f6c56d2031088601b82209bd715741dd84e09bcf106c7ee476780f21d9c41487229927174c28245998ba616623c7c5b70c151d7e14a85aa81a3384c3af8e2d01a20e3c70d434585220dba120c7450eb5034670d8e1301d6385c0688dfd0606099c16f834504811dce109833120891d7e3af80d11bfa384c1338e1a8ebf03ac70b80d11bfa084c3b98e07057e0b341658e0b1c7237ac3ba8777104a1d7c3c7477381d6385c0688dfd0ee6324c70580d11bfa0904121875b1bd620a4168906099270b1c71c85cd2066)) (q (ReplayFast.packedGroup 6 0x1142704fff81fe04aa07ed29f01fa07c694f81f303e2062c7ff52ad81f203fc01052ab811a020401052678086499a954c50f0af54a9e2ed92a58f4e1d92941c1fd25054a8e0e081f0a543140c202529f837a06240f7518f8a86463a94ec64d076945c60de9170a53706241bf529985220aea94bc5db00f2201e3938806a52b1fc484e510582a215248825293837a14fa882d10522054a4601c80e4a51f120c946c40d08d942060aa9080a5170a441a6528983860bea943c68505f546160c59184a043123c20683d120414a1608181f0a5070e04940c10303e549fe1c081f2a4fb0d6c931527b835e452293cc6070d5a1b2293bc6070d9149d63f28834a1031534840508da11a1352939c6b70dd549c6811872ea1ef142c2a690f7237d49be30d82bca4db0124409526b8a2a15ea934c54309a927ce283850b0a1227ca857d0af0af1499e2df82b1047949961d784d2a2a7454c709526386fa49861488352a4bf0a4415a525d85220d5292dc2990b55496681e8780a4af06d42aa81d0a2a315248a85255904e0e52929c151105149460da81d0a1df1d0c87750af90721fba847d0af245518663a4908e82ef157c30c845682e705dc0088172a49f054c414524da3a611ba91ac54f246a3f42925c4b1025d492684a8752a4372d94384921aa48f1f8c3a3518d8a124632922c04301c5490e0448020a483044c23e523f8d4e424290dd23f16ca486c4a8505d8be6417291fcb6d146a48cc4e0523d82a6153c71b523ba24a48e67f8909ca46f054c2a7909d246b1fc43a49150a467054c2a781af16de38de71b909ca4630bcc2d5522f875614fa916c3ad08b148ae2a18578a45306ec1bc86af2095489e123827ca44b16ec2f685aaa44716543dc83b4a44340ac1da521f853a0d4a8e3c1bb238d48763038a36a43707f4560464d8f761d92323c64d0c8e16aa90cc5bd07911f660ac87d8821706fc08581eca42f18d435390a323961b84076837103e548560d781daa4270f8c2824dff9bfe10da908c1bf021207b2907c601075a117a8e7d0170336473c0ec520d87be0444806520b8b820f12904c339240f1e8c41b5205882e117a901d15124033fc42bd51ffa19215ea878c6b90dd510d68788434a3fb0f5c23a51fb8fe246063a49095230147e641a90c90af947de0428187034d47d620687e2a3e701141e351f18a7611728f7c5c1079547b61e890e0a3d7150c283848d075e462a8f4c1010041463e8c784d4a3cf07d48f2c109021e00828cac499082646522f2c5e50fc5478e32287fea3c3091c03551dfa15e15e28eec0950355476e04a81a8a3b3140c0d351d7896a1024142804923ab171440951d38faa1fd28e8c1850351473e27a846aa39b120c87051cba146066c35386350dba13cc237519fa33e069a3f3c05d04fd18ee40087e70c7547261d68434a1170ebc2a5908b09a5471e1bc9148a38b454c36150f388d243cc36e51c38fe645041fd51c1a2820fe28b5c15522d646fa8cfc503233e10128dfc54d02aa13528dec0c508bd46ee00b816ea3731a9c36e507ba0f6064a8dbc51b0db946d628f86dea3670a6c1a951b18782100a8d7c1c103e946b600d816ea357194c23c51a987ae11da8d3c41708b146961e8846aa34700fc1e351a1871207d2313c5bb0c4d467e1d684d0a33b105429f519b820e11e28ccc1070265465e0bd81af03b1465632284789ff33fe426851938a9215ec0d787ef202e07628aec09922b94646269918f8bbe1fc42bd518d875e134c21987cb0fb9462e26985df0fe215e23ecc54b075e1f64269518988d219b438fc71f1045461e23590cb086d46160c48020a3071a9c36f5181a22e1b1a8bfc103025545f641986c6a2f717041e451798c62104c23a5177881a11aa8bac5b31f9545ce2bc8ff909a945c60c48144a2df1c642ca516d8aaa42c28b5d07b032943ae303866c8e731c3439c50e98096171411e50e1881a11a286dc749101143362a49166a16710cc28d86c8a113407c0665085882611da833c60108b9410e21d853ea04318d4234501f8e221cba800c03b007e13827fec05f0a093fce30086c29c171214303843308d237fe0cd87c69077159c86645f58d1217d2398c5b50e6120c62a7901e9057151c84448298aca4382413c56521b520962b58e0a9043153c85947518aca1d4240bc573200120562b28ff2901b150c84248098aaa43a23ffc56f21d508862dc82208ff316bc83342eb84ba37fa10cc21905d51fb61328ffc8fd7085c82147b3842640820eec56b03b908fe10a823e8aff15942bf42ed84320bb2177c21905dd0a3610b828c8513085c144428f842e0a3a145c21705150ed61d183b4876f0e8c1db43b987460ee210fc213043d0896109822488d7159c23544d5898a1352268c4c509a1135e26284d68afb15942be46df8ad21b7a0f0c56b03c107662b581d883bf15ac0ef46e18ad21b8236ec5690db911be2b3846e88d3159c234446d8ace11b2111c21304450876109821c8f471ecc3d147e58ff21f923a6c7f90e991f0e3fc87c28e232094388473b904a1cea392c8250e491e6641287988ebb20ac3ae47e9905620323e5c8210f9513e641384f88f27209c3c9471590621c523e4c8310f911f8e41d87e28f3f20ec3cf47a78f4e20223ddc7a70f751cde3f687368e4f1fb4393479b902e1e6a39ec8170e79) (ReplayFast.packedGroup 6 0x15c42b6804e885715c42b682df05c60e3432b804f8d261c2a004c0091b0e2d3c2158301009e0adc15a80af1b9d0a2e2b78573051502be6e38c910b66087c3ae87810ade15cc05784bd0b5a0a2e059828a897b15bc2b6844d0cee049425e45ad8b66087c3ae878105c619ac6ba8cc70486355a057c5ed0ade15c42e885630ca9013e0048b4f0602013c1558caf195a16cc10f875b102202bc1618ca0815f172c12280570592326a027c0091b0e2d3c18080af0eba1e0402740af843e16dc6e5404f809e0b846e586671b8d013e1998dcf058e36e2004cd87169e0c042b78573195216b400482ab016e013c057878f022a0164648478f86022d3c6c38ca90b5a0024155878f05c21f1c1998c999aaa0afc6dc40af815e0b8c32e8c98993f16dc6ef47c79b9633142db8b3f08aa087a057c125015d1e3e32e86611bbd0cce1c78da8809f0aac18085ad009e02be17186630cba376a027c301005208743b2871d0ec61c9c05b82ab0b5a02bc1f2804f0666046c17180790cba014466743338ade15b42b184bc809f00a42b7857301be0b8c03c865d009e014408a8cce815f15bc2b685730f8e108406f84bf0cae0b841c6820f1a3a178c3c7400986022d3c6c38ca90b5a10ac15b8cdd0eb61d8c408878b0f721c9c0048dbd0b7200dc0578333193e0fb46e1844d0f8d327e1da84210f8e0b8c03c8663000a35d464ac5e905191f1e2b7856d0972158e32b82e2866701b427f8404815f36f401b85b90c0216b405782e30cc60ccc22680df0ade15cc6ba8c950bd21dd41468cc701464bea199c56f0ada15cc32b8663097235d464a85e90eea0a3466380a30517045c97d40af9b7a0f941db83b5098a152c2b18d690bd21dd4145828d000a02c40578c9f05c6198c21b87c70fc60ccc6dc8cc505963552004ccdd0602011422985bd07920f94953800899bb0c0410e8cdd043d00262de80451af217a41e683010ada15cc3ad87610f161cf41468003001233ac0b582df071a083468c52a78b6619842e492a7043d4c4633085c90bb5002602283cd099e35e42b68573051a00240af818f05be0e341068d0899bb16cc2dc80331b7a114c11a8cea8b5b084c3c1877f20461e2c110821d043e000c01985ad0b1616cc2db8ddf05560a346b88cdd08a6137c936530f843e16cc6565309a612366416682d11a9a090c65e53098bd21dd41468cbd000a0b2c983cc9f1a994c163ad8811058a0afc1638cbd1a9a366459fc057193d2ade59d8ab706ee2cfa6a2c057048935063ad8811047d327e2e68244969f35042158c9f169e33ba6a0c42b0ada15cc6a0930906c634ca6a0c42b193e4c1c0c78d411a4e34a46a285e70cce0b8c3c1877f0e4a1e2c1468003000a02ac03b9305196d4c362f492f8969f15b42b98b4f04164c2e091828496a7195c9704b518c2616aa5a7cd410ade13fc2b6857319de082c06f8127024634f42038c8107e62d4c5a88483169d35162158c9f1a8a0acc6995309841e33ba983c42b193e0a9c699516980ae45a2982c117190110ae21582a1054632a297bc5cd0cba1eea215c42b063632a292cc1af0a920732597c1a7041910ae1568d8725ee089c21592590ade2514597812701be04645968483198d4966113922b8ada2cca5a2c507245510ae5a292f70856048c92c53038ada15cc1075259855a0ac42b6857324b2083a215d2f7168a10ac15682b124b14c060c7832ca4b30e3405592590bce372a215c56d0ae6083c15682b1044e08cc2b68573024e037c10684ff0a02069c0b5926d0806372c6488dc31b7a0fb42158b4e968b0ab46b44b4396922d142418b42a5ff1c943c152fd848a176c3d38770a5f7016408a52f98156496692c82dea5ef32741568d08a5eb0d9c97892eaa5e700bc10e52f18ae215b4977c6570e1540ae83b828c9b6740ac6d98d8304d634ba815d02b1b2609bc694502b84ce09d46a040cb80620ed481580caa5db172497452eb814e4b92974c5b3254e00bc7e552e787fe40da972c5e925c70b8c92cd25905194b2602b85cb0f770b8c82882448b1316242c7860a8e531eec3945285814e0a32747c3811d1d3dd610290e29e170f44243846a9d1f07f49424e8b84060e8273fc68305f5318673f8e8f1e1e0c1c7ba4c598072045c9644c5798b2315c2438c609cff39fc74583091e1539fe18183051cfd3156248848b0926315262cc483091a3162970c5ed0c494b7e017826b22e94b7628684870af102ee09e80bb00414b0e28692c2a5ab14342bf4f93894a19f27c8c48b0c6a210436e84e709e615e477ad1d308d1210641f88410faa432423484e50af13bce2a490a90af53b1e2868493215d38067c98f4d0cce3e426fccef51d8e199c779481f8546010c07447f5903e1fd26fbcdf904d6097c13b8df69bf337e413882591c0137e696a8df8a5b716fc11c51738a0e45ca96cc1f903dd423e283908e906306d441852d7813612fa96ac2651ded4b4e91c9102a20b143c88252d1803605d211bc5bf046d075602081748397072c28b81d4a59f15142bc52cd8a8a12442bc52cb808a4b2605980e4a58f02dc072423d852208f2962c04700961382961c5470af14b0641f87d520414afe0e0820aa57b3b8c3308ee6a57714a42958352a57312d420352b78492175295ac503031611dc959c41b00414ac623d84790a0614ec0fa52af8082))) (q (q (ReplayFast.packedGroup 6 0x348c1338d509923096c1298d2e8e2716d43894c6da0360bb262bcc57063634da62bc0091b1209ac6e84c4980ba093a618c5e705192d2e8a09126967f33cc12d8d02957b346413a8d02937f15b42b9820c88ab19f409481a6885700cc836421f80a201da004c9bf043e0024062842b08aa0ad4113852f0a62498c59f8db8937f087c215839d1a1111564df842b043e00241808abd08aa34a46c4930525e511561c6830116960e7422a4b4b969634da22ac3a119de0b1415f82c725e632cc67984551a3d2af64df821f08560a946dc82c5057e0b1c1ce8cfb196634746798d1f00ae4bda42fc85f21f224424dfc9bf0ae62ad461889bf157930c6215821f0a5e14c493189bf164d2cfe2b98b27156a2af62b88379167126fe1b88293043e10ac11383a1157a26fc6994abd8ade15cc160827d023a4bea4dfc30100124bcc3ae87810ec640b43b0879b005e087c21583a1044e031415e838d04fe0b0c14289bf05be360c6cc8d93157a4c0459f4abd9b26172432b861d0c2e19ec9748abd07ca00fc1e44b3f814a15bc2b68573019a108410580990252364432f8c5708ca31b24dfccbd1996334433082e0897b0f9425c442b843e0024062842b097a0ad44df8291167526fe215821f0012031418082b5137e0b1c1628dcf1a66331464c92f308ab115459f49bf843e36e2199c3331b0d12f625e89bf0856087c00480c5060215b42b982b505220a4c6189303041a140404a81a704fa04fc0b3824705fe16a40104c3199de33ec5a5d06925e512f6215821f0012031415a8291097926fe5a589bf043e14c4297925d097926fe5a5842b043e002406282bd056a17cc4df856d11c642d45a6c24904fd26fe10f8009018a10ac4df9303057a2d2c2b78571169a31146248c530c4630ec2a28c3098932d2c2b8856f169a311410f842b137e4c0c2a38c318642051c34c8c4b22e60a14243809918612d3610f8009018a10ac4df9303057a18045a58b4d0d4e151c142869901321b0c41a90c90af63f44615c50d18552d3610f8009018a10ac15e8b4b0ade31245a686d3188531265a585430d262d3e34c8c48969b087c00480c508560af45a58321028e1a4c55b8699189218748b9848318712d2e215821f0012031418085310a5e253c1a882bd167634dc6c492f30eba1e041718657156d2cee2b98b3b167b0ddc1ba8ad2967715c42b98bb706e62b92064d27101912af66948d911b2636341f592ec956f15c42b686d30e1526fe10f8d08929f14c429785710ae649741c5442b8856089c118821f00120314298852f129e0d5418982f11a1214c4296856d0a0215cc106820f1296069c08e80c3111f223c010494f852210aa4a5c56d0a0215cc106820f00fe069a4a3c0190b551e16353904a897b2cec2b68b490ae22d342b98ab922762892215c2270856087c2b88573071636e2215c5710ae62adc2b8857308562ae41bc8b4c885715c42b984bc843f00242b8857306c60d741b3821f044e0a84157878508562c9c25ec37306ea2af2215c42b1b1210ac6b68dd525e2029c2f392e2885715c42b9838a843f10ac10f8363001234a425e8d3705a20b146a492f51a4d12f610f8d29097a0d8c1ae8367043e10ac69480090f0a251c69392f51a920b3c13f494785820b246918d4925e217341708783112b1dac819442b8012087c44a842b005a0c7466c489586ce0d741b18009018a14c4296822705420c3418c80c30f0a15c42b9922b112a28145118a31145e06ec1b986af0a8e412a44ac573156a1e142808531028a2254495c373164d22560d78549223a1e3c825913b0d4e2cf23c7c5710a02253c4df889521f2069a3c2c5710ada15cc5a58ab9169a2d2459d8a250b5b15543569138885710ac10f835d06c600242b68573196e34a464080a50b5a0b7c3c0872d19de08341078129012e025469e8b411692123406645ad8ae215cc1c58d37097b0e3c697442b843e0d9c1b185710ada01b42d6842b0e4e1e1418d84bd1a5116b610f83630ada14042b98cb70632069c1068cb2885701b410f836706ba0d8c00480c50ae215b42b9805100ee063c106812b19de089c4888949125625344a5894f128e06bc1b985550d5a412a10fc21f06020024979875d0f020d9c1b1842b00da15b42808573063a2cbc67d421f86020024979836706c616b4004802f06024bcc3b1902d043e1e3c3ad88110ade13fc2b68501190e35845a780cd084210bc2188d911b160ffc25d812919f52d3e00280a5197a0b2416093071b311e3e979830f8eb61e2c2f39284843f087c6cb8009043e0c3c053830125e61d8c816802f06c613fc2b685010ae6321c066842119f60834107808b012e04a46c8842d2432362a187cd970552358210fc30100124bcc3ae87810f1d00261808b4f00120d8c1b3830f19220acc1538301043e1d743c0842b1941087e10f85b3193d32866438d971ac20a2c2db85e7197a087c83b877299234c3c3ae8781085632923e3c75d0f020b8a3b9c0ab05190c3e3e38ca50f8e0c045a78029043a1d6c3c5881100120acc1538d971ac24c246c485e7060200a410e87630e4e1d6c3c5828d000a1dcc6c0830f19be360c0c880768f8f0c045a78029043a1d743c080090f1f0d9c1b1842a8b5b1d743c0842a897b4bbc171442ba5e20b8a004cb4f1b0e00241808029043a1d743c0842a809f) (ReplayFast.packedGroup 6 0x228444c8607113d255e1d583a90946041c23b4955874e0eac2ac84af08ad252e2558820925b1afc29f42eb9f823d9c32e8fc284af37dc12b82eb1dfa09a470448f1874e0ea420248eba54206a2474c379113b1b7c44ac4f703b505de2588176911f11fc3f6817710ff21fc241848d11d521fe478848711d105de1d383ab02ed20861d383a9012e100a12bcdf71c2a3c1c12b8f268fdb0e9c1d484008f1f06d414546cda19a3fc488146c5a11e076a31fc227050914c67be8f8f06063c6a291c0fb083611da232c54d238a135222ac55709c110ae26f83ca873b0d74148823305690a2e285882081c71b1428a86cc8147028c00483cd0742080c4a840a38fda028c00485310a5e0c541a8856d01c611544e0846516dd038e2b88b74815f026c14240a39b0e028c0278db306020b7c3c190231a664bcc98740a3801236cc59185710ada15cc21583710c7e02bc14580a312b2038c4aa428b88560e741e640e3922624b44ab8549035e1e12057c009079a18fc381869b085636cc591852d0a02148c1ce80a3034a06a443f80410136039c05791ef08ad02be1e6842b073a18fc0048db31646028c28081a50082038c05b81a9051601b4027830119de33ec057878e90ff15bc2b6850101464b5c0d447ed80121fb243ec75910861b823c7ccfb196633dc9868d1e8c7f0024215837113821e3c31f87ed8ae62b023c7c56d16dd18fe0048465a23a28d2215c0091b662c8c1e683a108ca10ac1424465879a0e840048db316464c2c232460d96ea1154560446586421a0c1e683a1001214c4297856d0a0215cc10581a70072038c00d80b706a60bfa22ac37916c510ae0d08cd0879b013c0048b6486bf01142de83cc8667020491340e98c8218fc2d540a38a02476a027c0a31a12002422a804f112a2c8a027c0a3066611543c78123024e370c0278dcf059a0a0a027c0a306660e3402782bf19d60a0a027c04f0c6211fc33e80a310fa1154298852f06aa0bcc074801d0166331416b84650492183422a856f0ada0c54142812306be10ac5f4909917c910ae2b7857312710d7e2b78571131103a643e852f014614c41aa82f108aa03a43c7812302320a1459f8abc81d315bc2b9801901d2046408a40e98ade331423288bc809f0e3402740a38146002418d8db31645028e1c6845510fa0c7444789bf06360cbc18082850516028c3f6834119de347466a8cb319ee16dc21540a3871a21f41af856d0ae20c6c13f828500ba115401c831d111e26fc28085310622051434b86990e1613fc33d83cd0802027c05180d7004203a41a087ed9a0633ec1c78d0c81d30e3422a887d0ada0c744478311001214c4297857306ae0dc4430884f10fe447444e40a3871a115443e835f0ada15c418e888f06360a1401c870b0d2e252c4df82510cae002431680e90be6028c67d8d1f25ca33da3ddc0570f75085610a87ec967f13fc28091e0848309041774b3b80ba027243ec38d0ae215cc1c5887c965f17b416b4abd8086008255bc5452451252e33a8ab6912b36cc02185c30471224e02192da90fb349c43e488f8ada14042b98ca103491736091820e86670ccc6dc445588aa223c4498cb3193a34342e682cb167d173616282d1059633dc68f8cf30bd2173494288950eed224e4498455071a252c65e8cc10012332c69182751645252e1c680090ada14042b9820d041e04740d383191959224e4478455071a33146548b2f1b7214c4297894b0626224a4a5cca90012315c59182cb04f9223e4a58371111d252e681838f19f521f61c6887c912715c42b9838b058a0d52448c26b164521f659d8db88f1f0e34981445588aa1e3c18d8db28f1f03b455e894b08aa0e342b68573041a063c1078d230a6214b42808d27067e0d041af80c3063a069c0a2878f1122224c84c887d21f1224e44990f89123224487c4d27871a002436a836c9a470c6c1428ceb8ada15cc66f820e88ab2af44a5838d08aa33ac2df9303001215b42b98d23007a337c11c4d23863e2cbe2b685010ae62cba675cabd1b520e3498180090ada15cc6998d8704ce33aa648c095050911561c68c91009e4c0c2b8856d0a0215cc18a831f07160834691845499230e340279303001232b40948c91059a19f2648cc9104fe2c8a691c52f0a620b1c1aa4cad98ae0a14591494b995a223e199838d0a6214bc2b685010ae60c4418d831d028a2cec6d98357041e08344a581a7012a022c14d888e995b0e34004856d0ae636246dc9303063632b4675cb23050a337e04a820c957b03b466f813119f632741c680090ae215cc6818d09071e343455e835f07152af62b8856d06da1c2c1a086570cf233dc68f8abd25d5337e68480090ae215b42b9892d12b2244c4aa81af06ee152489d904b12a61a9c1af895699bb14c42979260928f0a54149824d128e093a66cc2d30ba21952668c56d0ae6048c1054ccf85260082663c5d1049d322e20686a71f21320697082d898af315c6408d2904da321a640c27304ce320262bcd831a5e09a4645400998ae00246c38da904ea371a65bc52f0a5a18fc2ff4cad9b5a099c69b4ca9823a4c0a650c20f0246069a59fcb3f19f509362d1824d0041327e02e805905ad315e1b1835d18ae2cee59d85710ae6326656a8bc706f22e9a62bc35d06c615c42b9838b18ad32466488d831a5209546a64c919922)) (q (ReplayFast.packedGroup 6 0x4e963009298a7471a9c364537b899a132c17d508f8ca64e2a14dc29b01853106209908e985f4dec6208c2ea6f7124c9bd53a1a55a04ba9cfc17b03bd4e76287930ca737429c2bf4d558942355231cc5bf044e18a2077c0ef0c7245ba7e0c4a11f814e663c382e2a72f105c061522f899248ba9cac5470d914e4e0d08282a4e349c43f7497992f225ca9c8c45f08b6104c25f4979892625e29c7c5471c254e3604381a6a717041c24d9389882611e29c3c4df08b54e1635693838a8e4c349c0ce390d9113462a184d0a6ff133426582fe9b2f091c6cb537d895219f2880c56f22010f0e1e184e0892b104c24a91fca1db16ac80190ec9883124c62052018a92480492c537b891630a2901c54924053fe62488ff8a36741948d98020a6f318d453c537782a613529bac15322a14d76062935c9883121c62053738b7a204a9b8d09b26b74d6c1ca442b809210aa9b7c751072d4db6249857ea0a30b8c828823ea2f745ec270536b87a24b543f7819b23994da68ff87aea6cf0dcc1bb8a72a6cb157c06f8623264d36b60b08daca6c70ddc533536185220b4a9afc16900994d76095813501da11fc235535b8f561d2488b5359a452299a6a4c3771a914d5e3a88394a6ab06bc719535382ae45ba9a8c23105694d3e1c78ebea69b405c8494d5587ae355298cc4ab26314d2e0aa8a46a3c7041c8f153498c3a0af29a3c7f10e9245421fbc3d109020fda080c1011b71018e16c8063049d4d160a39150a6870ebc2478ee8a683181c5dd533f83220fe299ec22705220d7415b50858936421299dcdb90569472620691c8a67303b40985337812a04d2916d0c90f9e15e4268847f24594cd6956812aa5cb153497250e589560eec22c507f80ca41fa60dc835219215da607c54721c9016602c8020981b05ec4ec498b954a2a341d78a96930f303460d8c0e92ff262c4bf83af130d36b60e18daca66700846dc80f902554cc60488167035547ce22391f2a65f12bc6f6532d80fe36e4098532b8962116a994c38525f70d7497d53278826126c22e5325a5de1fc2991c60716e116361c2931e85df0bbc2c68224a6430dcc98b531f86ba4a2a026c3c120024abc962804ca17f42fc0ed51ed890247b298ec3bb20de020c20150678826126c83380e2a6371534858531981be04d298bc6ad1bba1b1a98ac4970b0d4c4e2598deca61f105414e85fea61b151c2bd4ef587a2121c77a501b85da406c146530b86e62ed2984c17b03b142ce2a890b2a60f43fc0e8530585220ae2980c2dd07354bee14892baa2ef120c8bb52f786e62df25c8c3731721382e705853ea5eb16f41e24e0b8d72382c1a985fd8bfa107a6fbc3731bed206e143833a8ce7206c33952f184660ada837c3a920dd4bbe84a80e298370ebc60d52ed8c8a19f2974c4a31bd94b960aa908ca5c71a9c3568c0a8a9710342a552db86ee2fe296cc21500a61d9a96bc3951c661eac28f882ea0171284805406b87be01aa964c40d03361f8c27590e0a567185c2e182b8a54f010c89c4f739e1a3dcc1838e8ca413482485852a39926093a903c597240d24b62d485a7075624b267bc2a319ed49e623e867908ed49ce04d8282a4e3428c37151d58096475211dc047047546662509198a4db45ec22a526587fe40041e4526397620de45fc525d849216aa921c227056948d62de85f10c4948ae2df823aa43317cc31252078b3e18927ccc3db0112101204ec05901393e567a88f950cc23e628f4c5c1008a204a610c6ad0d4e30828f0c59b0b4a18928ebc3db080d471624192cea37f02648eb51a9820e402a8c5c0fb23d145ce14b8352a2d7180415d51658e36102289cc5c30475423e1ef847ca1170a4416a409f813e0a12836ce392161418611882bc8fcf183c2d5409f8fce027a82dd20706753fe62418c409fd7232c0104fc38b7a49b27e0c3d70a453e3e24683af1ff215e278dd2e124e61892705c5710d7240541a9497d891a25f2700d001034535261b98bb6967b2cf46a48af09bef154493c8ddda2120e5a6edcedd0b0a3e726eac2dd164537461bb8e330a3e426a6e7cec50b0a3da26decdbd1dc9127624e83d70802101c01f92429b8f181c0714dc38b0a3d626dec5851f5d36566ca8ddd0cc2378a6dcc0d501b600826d9c16322c936b61788da9830605126ccc24d049d365e0c3806a9b23499c1424d8d894a46626a4c3731a9136263d083388a9713142a5871490df21bc0104d8790ce008238fc71f0ce101f60b591dc80f701ec000807c8c0b123c30283b10865360e190868305fd36060868fea9aeb221c0104d6d86e6257a6b4c3832545358608384a12351355e1ba8a669aab041c329847a9aa3128c2c34d4d8a9649926a4c37515c934de13592a69a67097c9644d2fa0123802694c55124f1349e285916a9a4714248454d1f835e418268ec571131110ae2e0842a9a1b061496c481f816e207a110c50b237d084e10982209a13141c2a1918a86ff06141bf4cf7863e416a675c1592469335635383772095334685f81dc998b11ec23c83df25650dfe0fc837e9983121c1e88468995b405c2b586ad212606ec27787e29953017c1fe83e2994310342a88e0a993b452c28f909098af07042b986b30abe14fa59fc1c103d92af60fb8185035242b487c49bf881a3c2a4c4c4c907521412450c6af1f21227e1be83a09133) (ReplayFast.packedGroup 6 0x124956541382062b828acc18503ee42b4465915921f206f4a2d81eca2b307dc0d543c1830a07dca0940fb87822ecc07d8fd512d90f061e08a630dee2fd407d818522b251169fb87f0a2b34c3470d8fd10a1a2fbc5e884c722b22f9c241946112d903ee07d86f717e903ee37c8a6315c215240d78bc301f6051ca2f8371288a43c43298be712da073c3a487f11fa215f496e8bef09062f44a30d1a717b9517e0a38a630a9206bc0e787470e92405c3f8921509d24c341e040fb81f60f063768bfa81f72f0c5318ae1035e232c07d850722962e2c1e08371288a43c439cc64f0e1b192485a43c1918e298c2a48bc3035e3f443f88749039e055c0e887ef202e077405288c9029a48540c0870d0f2a1c4439a872f02f21fec3d8839721561fcc8a08507229603d44b6818f0656069c1398097019a2f441d783f681f72f0c570896d17de517c5f78a630a9206bc39c8753202e1d243f781d127a2386c062850d08fe2f448d3809717ba47640d3812f0906100c0c3818317ce0f0407d8fea8e73298c2a481af0ea20e540c788c9118e48540ee817909d205fc0c0930d034e1fc404a8749166a073c0e88323005a029439c815ea8bf232c1b89445217243c2a2ec095034d516e081896ca8b3040c6b454578376303a9efc7f10bbe088298ec18303490efe06e853b0a5612ac6f590e5234e04f49ef80d7263a059206ec53b0a5612ac1df80dd08b151561df808f080508ee2e1823aa8a7070435c838706a541368268244a8a315741dd8456a89f0e2408986eb0a7214f423e850303e9513604d81a8a897060c0b081a4a8934794162929ea0f70ca40a9807520f5444e889857aa15342a484e40b5816a03921fac4330cb20fd2a23c18503d951161b98bb2a8870fc4065502b8bce40ac3d9544186ee06bc353909b09ee38ca7e9d4411fa63eb432c8faea8833ec47da86651f6d50fe0df81eca87b41948b95165896a459412b534d835e452c88f84e9269a1d1a88fc54f223d3f560fb8fd4a8771a2c2d554398336428c870943789e61b7298ac55926294b3e248857c9c7338e4967523b82a248ea9f4c55527d138de0a88e36869f1ab41a74fe383823f8a9b4d369072d47fe27391fea86b20f436f5433844e09faa18d19d0b553f8e1c18fe2a85f125c9c4520986464c028dac6ad241144de23687ee904f1ea441387512146139c8da47a3830e021c0d44137a26e23a43f740c786e610342a981af0ad61f8c29087150e8e1d643d187d103a243149de9093067647b401680c7026e03c43ba87198e321deaa16c377276642f2a15d00122f549b62ab900124d950a606c80e10041509e24192cf27c21fba3fbc1ef0fee07d2911c3a324454d3e76e934f1da509062c58593048208923b9c5e70ee51e3676e83311d6d0bbe3bb90230f1a0bbaa12c61d08b5508e2cc824f00ce1412a10c37d263d507e09c815ea83b02ac3ba80f50e6e1deaa0dc5b304451df612a82228ee31dc43be8245000a0a32a0cc1132561505e1bb8824a82b06140d49413957a047ca08c1bd03d920be30385550d4e408441787d0a0f741ec6a64d51894635428d3c0970aba0eec6f584ab26be100c0b1906f01ae469a0aec13902b90c5e18b8fcca81f106423e540d827a071a9f2c37d27c92a4e2a185450a922a4aa05c599080920c6283883098c7154c2aa8c62a813080c04b81aaa7db07fc8084ea9a7da3aa2394c5b107e201ec39483b49fe33fc48925407906a43245a25405899a131c0ba527f830a07e493f4e0182d23802a01c185250550060c290ad03da04cc0de90f884770c7c11d53ff80a2009403c4e0b870e070435c85711c154ff627484f507f1345612d90329a27344c68a853e90731a9c1bb81af217e0e5c27b883888db066c851846ca7f70ddc35386e10eae45229fcc54d279d42061929080a7ef15549fad09521614fce416916ca7e3138434f4f11814a0332780cf011e22097c77c4ea99d3a3a8413a8ea8a7db4fb49f7c26b04ce3b629f6cec304de3af29f5cc9324254fa60a88824a7cf0d8494c53e586b60e829f1c8191046066c864857d0afe144c2728468a7c3159c2a291f4a7bf04f40b753dd898e4f6e265869ea36f040c0fa812f1fae062c6dc446d88de11b427991b6a7b342743fd87b10fe21d243f790a30f3e152428786af06ea06d4370833b1de60e5c0e8832925d535460828d5103fe149c295847727af140c0f653d5830a07ec0f9510fa21e06f455e508389ce420a9e9c377064a0e529e8c5490af54f3e0a98824a77b06ec1b981dca56b0ddc95a4c418222310289bc1bb0d5e44dc2bf52b5a146405c9de4c07981618d46034e1b8a8e15f26a4c3251c352cf66a48b3c9aa307fc6a852698a0e49a2268c50709a148d621e92349a9b14246a64cd58a8e33523ecc18925691cc628487d8842f085c39853cd882a17fa9e5c54720da4c329e4c315278f1a0c34f53c58a8e4e02474c1bb2146405c35788e8a7870ddc31a93b2a7830ddc5f953bf8ca64eda8f7c03f23dd4ef60ee81df0a3e13c29ddc3d908014ee61928bc4a76f0e1487853b5891615f241cc8390f514ece80b90a30dc21b8c28f8894a7631b849c5c631271549ae2e1869e904f0ddc3d487af104e428c864926b09e14ebe15d922b056942362a3850721194eb63f7857ca757092414153a9a1ba06529d3c5bb0d3d)))) (q (q (q (ReplayFast.packedGroup 6 0x156e5b3855b12a245542598fdc96d7121430386a7274618d4a1c882c947f49d46944a39830a040c0f64959a42e20b22adcb670ab627022c0d0fd0dc1156e2ad901112a1156e465855b16e628e432b91550ab618ac2ab85410b0228fc0738b690c0e3bb47218969085a142c21a87db0dee20cc9d18958947f45545b485810cae45542ad862b0a4e181c77684850fbe2daa51cc65722aa156c3158527147e28dc303858112263bb424287df1471232e38288ca96bf49d43644a3396be28ca962c32502aa446a51dca3b234606aa82cd2c520b14bf640593eaa4e306bc1454e07835e454470381da862f1a0c18b50c3a18606528c6c0b31f91063600c801f031a26228accf2b04d63c8289bc4ab08b928ee02483c6946728ec5195107803a007c0e3922e9a4701d40a98d2296bf05445af50bd835e441a83dc54f279d2d7e0a98b5ea09b06bc0bd9106947705540a88a3a9fb301441f88079100e177217fc32f05fd3bce12c85cb00ae4bf2685c5cb00ae41325fec31b20b12fee192925297eb06bc2a4936e97df40b40664be7a856069a5eec377276513be27784ed1fb11b8ea1786310dc52f4641e87530d5e13c48494bc386ea3bca5d9c5b9076e19363268212971708441078185235d20962a7815306e620925b8d1850a092cd61bb88e921792b8604a812a94c744dc5a249d78cba199c6f0496d835e42fc1cb84f70f521eac8518749222e1b7a21ac15309a5031e21a80fb14c6031c4eb81531a15232e37f80fa886b03ec21a945a919305e41b887f6918f0ddc88e443581f610d468547dda472431221ac0c713ae298c21a87f321391f2e938909c886b1f6c93440fb92da031c4eb8a631192231c5fd855511962fbc0a9850b01f62fd498687ef0fe21fcc0cd87490bbe42543a1911722a2073c0e584d30d9214740d881b3018a00c41d6860108622f7422d849b09562f9c5e88f0b02fa1c4439a80f282fb01440be819481f72dc45fd88cb17de10d42ac8bdd0f961bdc5fe80c713ae298c0a9855512da505c5708d5117ce103407d94608f97160c21acbfb12da1c245e1843503fe456221aca6317f625b43848bc3018e275c4658bef0a1632745c581530aaa1bdc808858721c62ff45e8847f09462f7483d8be71a9a0ebc2068b350fba1f843ed80fb231a1f2c3a7883317664c8c11384349197517c5fd896d1196081c0ff8bc322b32b848ac8a630aaa031c4eb9441282e0c949a28b8a9197517c5fd87090dee2f0c5fe896d21c62f746f684a317ce1034353856914c6155406389d7119613b4a1a8bb328b22b840d783770a421d648a454358aaa06d43f193f291971a9c2ab896d018e275c53188cb28ea2b84a2c92af17660dc49fb9434a8eb05ec0d783771fb14abe08180fd255e400409550b383fa0e8221ac55521661804991835d057a031421a54738d4a1b1aa37c1c10a7d51b6113925ea8bf1a64a2f5463a12a1b1aa2fc0c713ae2fd42878a6317f615545c5815123f64c329bbc54f26ed45f63ed851f22f94d1606389d714c6054c34c8beea48f0d8c1d041cd8a9e054c0e651598dee2ff25b8c709178503ee2b4854f098a06d48a386af248d031e07d9345071a2dc4063870aa10f06bc66a40c7818e08144b640c796e22fec9a280fb17fa298c0638d1f15c1031e53180fb17fa4d140638b8b16e22fec843837527e64fdc3cf87ab069e0e54182912521ff43fc8a74b7196e225b2843d0d717652dc653180c717161bfc5fa8b7103ee421a5b8ca630dfe2fd40638b8b16e2421e5708ceb1a171a445f74b7194c64d1437f8bf501f62ff42a49459176606d41ba86af22b2051c0e787470e92428c3f886df09ce15ea063c96d1196443c9a280fb17fa421c5fa945f12da128c5f384b317a23dd45ee820514c62dc45d986af06ea0e3446488c715c20e2c68580c696e32dc44b6545b8dfe2fd25b8ca63268a516c57081af210e2fd4a2f80fb17fa15a47ba820509462f745f38553081a1bfc5fd86a7282603145b8835d1a0a1f8c94c882d0c024e8aa2dd0871bfa2fd2843c0fb17fa517c23f934514c615242be87ef210e03b495a945b15c1421e531934501f62ff44b69463176651b45708377035e421c66a8bfaa8c703ec5fe8a630a92517c23f857d0fde232c4749462a10f1a6c5f7896d14c61524a2f847f0afa1fbc80b946d15c206bc0ed817928de04a48439471828e069aa37ca63034a051c843546d830a07dc59f546b8aea1c2aa34c185070646baa2fd45f12d9519e31886e08f331ddc3cc832aa8bf232ca2f9463a21e2b82a30d4591765517e53181af268a517c5fa80fb17fa33543498bfaa8bf4d1407d8bfd14c6232c4b68f75040a2f742c385530ab62feca25910f15c2504c0628131026a022c9565413835e0ddc0e88747202e428c90a84f723054d165e1837f0e122fd21bfd3451786518c3a4896d0406298c2a4945f01f62ff4a098bb306fe2b845b8835b07421c041b8878517f5504ea309412a8cb02440d3546392da080c3f88a630a9215ec2be850d08fe2f4404b8132a8c303ec5fe8a63224a44ec0a3901915c1517e53181af036a2b841bf8bb2a68b2f0c9a2896ca8271c045fd5345a8be03b4a098a630a9215f453181af04061fbc3f890170e9207640bc93450349517e23f945f17a2121c0838be6a8bf080c465809721f606ac28181830806) (ReplayFast.packedGroup 6 0xd74a364851874e004c00f9435109f157427048298026007c00e80191b0e1fb42b8818d035e15d443888bd0dda1bd4414857d0fe21fbc0cd93b70c620e1435c884e909b0a441c286b90ae20eac2d484c9003e213429f484f884216a400f88d11296330444b851b052239ec295884da5f640e2414c48b018d1fb6a2c83ab0992315c0e0857503ee07f43f686b9070e48bc2ae87f702f2215c4688013003e007400c8829109a21bc84088612652218a414c82910b6141c64e884f26522142414c85d1052225c1929329114d21760a9815111364ca4455485790d6215c47288e10a1e327445492fb16c91fb63f683ab0992315c0fe946a8fdb1bd41d381f70aea21c41d584c918ae22f4473932b0c0221cc3f687f10e92425446893a30d92217445891168fdb42743f648738aea21c443c887310f6386c353938091cf07dc009801f003a006406288531b0e42743f887490396054c0a888a70d32230a458c15111ce22c286dc0df0c464f9a825d0db0fe140e617d8356a0370de40ee4fdd8a92442a7c7c14713193b263a691249cf715541d383ab0e9242540e88fdd0d9134761b8924691ff07dc0c288fe981f07dc0c290fa947f48e48a3498d8aaa44943a78837216123fe1c4928091f307dc94043f589162d143f991410fe21f242a1850d07a210341d783f526d523d635688f891e71ab42b3840d147d23be25880df2849238e0ff932e90971c04468429f8a0e3e3a027c8f311ea22f414f8871009e217442588fb10f606d447190cd0d9a1fc44588749039e239e0a9869911ed238e243848b11de209447f4873890e122c436882510e5013e37c829f009e239c479804f10ae23d4471886b213a1fc484a916d0dda239214fc04f053e22da447c7ef23890a7e68e888f1cf61b6c47a88bd0b4e168c3838655109221c419780130b4e007c00e8019131a23f40fe8d87018e040c24582d90d9a0a7c92388a6931b004c00f801d00322632447ce7b11ea23141bc81bb0a1e303c8a490170eb21fbc42188bd095a3f442bf888f111539ee479885291e3026c478498d870235d2479c04f116e26344794d0da3be4852479c707018d23b61848ec890e323b443885550a9e23ca4c6c8bd1a1a1fbc68e848b1cf62d144c64e7b9a1a1fbc9da88bc929722e44a588ba931b151c4c64d0d91ea34344624d1d91ea2312686c8bd009e22dc2458d1d1a1923b62a388ec9a3b428c256863506f211b40768013003e007400c927f1ae9343602788b70df2235a480c3811a1923d60278709116d216687188ba89df07fc871404f89de013c37f88d089df013c47a88fd117a0cbc009801f003a00640e38d870aaa1bdc35686c10ada06ec1978567099224b446b855909de103445d48218d5a155492b91250d9200b405380cd207230c2027c04f11891bbe0fb9344809f23d4009801f003a00640278d748bd30dd4256404f917a23d402788591202235c68e81792126405c3f78fd1131a20842be86910dde17a24c6c549260124061b988bd11ea216409b92290916223c2a1888a90b31ab42a3885911fa0dcc0dd904b11ad23f6009801f003a00646ba48599a3a05e4009801f003a00646ba854721264fd43a947eda5ba1fb42be404f809e214a3f6c85908fe1fb247cc48327c21fbc70d48ed8a92150c9804821917a4b74476857d08fe122c4478821131923d602788530ae606144c448ad830a3472447c8bd090e11fc44787ed11d9222e47a869111f9013e456804f117913be1ba8bd109de1c52412c4b50fd917a624588f4895b1abc31a86e0809f063c02781d706e6517c412911d095a23cc2b6818c895b20940c790df1a3e516c47b404fa8be013c0da878f0bd21abc25688f30a1e2f0c84e8549064a1fc43a490c503a2052419c45e991ee1a4448043398fde428c3cf81b506ea0ce419d86e10dbe029c2f486a1203522262859376809f013c25688c511ae1f761ba9096895b063ca2d88c2809f004c00f801d0032361c009818f003e133c0b886ad25ca153426285a9065e169c36086bf0ace06d48a381530e8e1d243a790a30fc61fc441b840d213a1b24300804f0fba1ab42b986c1065e0e9c1d584c91176235c2ac845706ea1b8449684ad0c6250ac0f180c711ae18d473d404f91022224445804f0ab2441a479c8f90d2223ca980c013003e007400c886f0d2221e286fc1bb06e6303c8608753212a45b443848ad915a1bdca2f81530a9e1f72456c8ad118522be1949300915b15c41c683a70d2226240bc86f728c21384a2f85410d3222bc85890df106a0544864909d115922be45793b924a623e2a30c18f0026007ca1a47dd8026007c00e8019118a1f746c350df918a229c287832521be4c32a2fc013003e007400c8d86a8b70e9c009801f08aa50d634c816ea5cb142c972522f8ae60704917542b8ada26228a5c509229514be29a852f0a094516286914481cf049c07347e78c2e1f9aa03c5bb0b5500068168737019a00040794ca187a20ebc65051fba13a05448fd53c98b864f229f5c547280e42c2896c3d1075e10341fb912d08d54f3e8648e1aa76705ac0d25355a61a139c8c15345830a476a531c48b0c6a298a991c1ff28b146f637f8b728e630f4439850fd84aa3d3a84fc32526a916063578580a0230a1c19e4fdd8c0246f2776cbdd213d390e0c281f721b12d9e2bd84e92125)) (q (ReplayFast.packedGroup 6 0x209a33fc02b0e5104de1b98136806f00dc33f421f804a087a1eac50707a922e62aa93a2916302146cb48ab806e2eca454c20315c110d62858434853f151414f43b98b720ee244dc2a520b9224e2a48c628c6f255c02745fd8562224a060c0c10bf903be31b80ee9133141c916488f8ace4b22445c4c91259085e2f3821690ff037c9a448798a1a4db2430c50f223520a604c92b88f23157487243b9806e0ee239ec5491a191b360dd854726dd19fe2dc929d04250f0e2ae83c284b319fc12c8f0504be3c7a12cc25904a63d9a33fcf331e4a09ac77d426184c219fc7ed827504e6382233fc2611c063c8413b8f2a84c3098433f825d04be387233fc2611c1a09947a7426184b6098c1308e1484df09bc33f8f0104b6098c783426f8d9a4564133826f1e4d1b3677c8ef704ea3bf233fc25304b243f228ccdf90a3219743308ef08a333b1432c8ec28783015c6a0821c82bf0c1c47640fb8e661caa02ac3e507c5002e3768bf10dee2fb437c8bbf00162ebc4b48fd515ba03ec52f400b94be0006000800b12d1000684e87ef202e430456e85490fe21d2488181b503a243140a4805517e61bb40008bf08017274c28c8bf3036a152445f88c10cfe2b741b98751072a0f043f787f1202e1d2484993bd218a07440bc817f030202940a3802d00161cf40af832328ba2cc21e0c5490afa0f04437467f8a3223fc5f9451991861abc1ba913b15ba443c3778b8716620c8c89f8bc280032db42a389690206230c0008bbf070207f4a01928314be3f5c4e9818b1b7204c423f86cd248e2e1a000c9690206230c00087af2192386c986847f0a1e274c0fb9400800325a408188c300022fcc1ba83950a322e1c19289d303ee5054a00451992d200045f983750d5a230c88789d314be06d484e93d90fde1fc427cc79f0e9242540ecc33b1a522082000cb6d14be0e240bb89d3213a1fc484a86f9177e15243a481b503a203143fd87b102063f5c43781031a5200045ec81d9082e0a4c7fb446788be117425f83ff034d0f06245849112d22f8c8478bd88673194ca27400188fe15242be81b50fe21d240e890c5212a1b340a4800117c6126c5ec8d2917e2218402ac6af0671000623f85490afa1fc43a490c502921b340da81d1005a11fc2be87ef214617a45f987f1212a21fc23f857d0fde405c8608add214617a45f9838902062e1c28780c503361e7c3f988bf1182108425583c1179a04ac000887908ce3c2c05280cd0e5e1c4402a80511c1e20a470f446788ce10446f480cd00e2407a000c3d10aca3304237851b0a3202b42078001019a1dec3c8872f051a1c4419e805505da19fc27c487f97b234a43768bf090f307dc4e98a5f03fe2fb423f90cd0fe242545b6836722da2fc2437c6f5018d21863768bf28783297c0949459175e230c1e089d300da126c5f184ab179a0f442578bed0a1a11fc86687ef0fe6428c8a083f90bae2cc404680fd06e20e242568bf283b3230c098812f03fa4aac5df88af1661052e30e84b10cf903ee5b6908717e606bc2aa88bf1182230c360838521e21bd4329864f0c9203ec5f1848b10de15f44b48bd90fde1fc43fd80df202e1d243d881cf03a2051c0168861170e2024904814b13a62cc404a81a702f20764439c0a510e303c484448618b1a0e7491841f983f2474242ccadd158e212e2839090904b05d4010818722ad1f2e2a491fa88670c7c27043d582a6463a0bbc18511f1013e02788fd02ee0f5445b41778e1205da1eac177117a004c00f801d00321c147f5843311ae1bfc46888670aaa0ddc31a86a70dc220f484a93a316d618044248955117507760d781dc809f013c424417782ee2312027c177009e22f41ea882510961f2c37f870528b2236c46e884d8aa22daa3e5c84b009e05dc3e5484b82ee212a412c825109707fc462482590b21f2ea2c88d88b4f43bc3d643d587aa10ce0bb86f711890f560bb804f11f64c8c46f417782ee20943e583d50dea235a1eac8bb0b4e070445e84830a8a10340eb857511ae1bb486986b9109a18c4917889926d64f8c2b0857d099e1fbc3f8819b0f92425494691cd086610dc1ea80a5006203cc39a9029076e16c433680e311151f2e02788b302ee212441288bb117a21c472183830206214c433886110961f2a438c37109061514721810310a6219c8b387f10e922184420851f0d4e3f7446886911185218631888609097120c2a284e709e615e48e990e0904b05dc45d8825018e212c45e86ed11a221be30384830a8a4c942be484b818e22f447e884b090615142be87ef116e4f0c46b486b812e069a425c8d7117a1fb442548258026007c00e80191aea1c1c37a88b711ae05dc424882511720ddc412887f25aa1fbc851886b09ee460c37e88d090d74b543f790170026007c00e8019242a361a431c50d23da066c44748418a8a103442094390dba1fbc273857890bb2e2c6b44829871e3f3a3f6c545191505de0bb884887a70f4c91145a7809e22ca0bbc04f02ee22ca2d1c5d7224d05de009801f003a00646c387ed105222f42d188d711a205dc06388d1109618d434888b71dda230a2d1c7ed0aea21c441488bd0b4e168c42e865511ae421c06388b709160df42be87ef239603b4430c2d90522225a42ec8d7210e1c1c45b47ed8fda23f2414c7ed0026007c00e8019105235d242dc0df10af) (ReplayFast.packedGroup 6 0x24a120c0930482369c1868d2c85ff0c44049424181260c440498139050e0c0429b853504821ddc81192f304a64dfc1a982cd1aa5090604980a7099613341204243805e00b466b42258f4e4e62049c139012633846ce802d014e0c6c69582ff0ec640b426384fb044a090c6d080cd084210bc6d1937325ea00fc20342ff86021d846cd4243844a029c18d83010cf2090c17f85ed0b7a4b841b3862885ff34ac8158da2848734ac01680a7084211146d187b317de1d8a112c0a7063634ac01683011b3e16e41128763205a0334210842d0862368c6d085bb0db219dc970424185fe0a2209cc09302720c0418a8311014e37346d38d31192a41dc3b041c9873e2d9209cc0a7060236946ce8c950eee408c6cd8761063634aa049c093005e029c1808139039232543bb9023043a08661358db0839304e40498219039236d419882411b560b4465f42418482094c6a742418602090c6a741c9848204e6049802f0436086419882e9014e0c04133876106421d6c3b187650eba20443c5902d0f4e1e0464a813918620a342f0858b0b1e07241668de30b761b646f085d90cae41e431241c99bae374c2e88191899613249124139814e3254618828d0b1e34546ae8d5b0b761b6405380cd05c610845a9409386020edc2308cd70272024c690876d0e2e0bb42c98591250a40fc68a409388c2335c01683b704320cc469a80a70602131c1668d47192a1ddc3bd87250e7640b40498c7f04e6064403d80cd283e0f9421083af241634e2049c02d014e32543bd902d19da0cc469a8c7b1a620cd419b8287018a14dc29984c90986131c266805d0596030c65a8021209e00fc06681c91a7210842188427085a350c3f28d3b0db220d409486cb12d225fc14580931215118610c83310f36118418d877c8ef307ac1064461876e1e6c230867e8edb1db43bc8d150b1e4a12230c46104b608641988335050e031429b85330992131c26684fb0f720c6c6db82bb146a2c8c5b6828b045a0b444e080c311620082230c301099613242df87b90bda16ac2e38d150ed2118481e92850b260bb409c831b19c91ee618d8dcc8f370edc18d8dc504ea1984975477d9b6e0b346e6424184320cc46d582cd1b69086610c8241076f34b4177c31b1b4d090610c80a7060200bc120813919c5090612082ef051d08660538301076e1df410c43b78602029c3cd875b076d1e6e3c582888efb1c5c3bc82888ec300bc133821c8cff354c18d8d20876f3394674827525e60c6c66b4005800a34946b3832d8996131c2e1831b0daa1a7a156c4310cfd09b602182ad17f9039e21091d4813f054c4f04033898e13ec2028407088e4752011c03f26e500166b28d6719ea357c00280230efa336c019826711be08743b2875d0f4e1e040738d7704ce027c6b982238cd60b8a04fc09f1af6199c2ee40e78efa336c01988df04ce08743b287a70e3a048c02c83e51aee16cc1db8d6f07d635cc04f88e51af610841964023800a357c2638c831aee008c1f283f107e635bc8f98d72804700a446f8267043a1d8c39380231a9634dc03c8d7f059e32ea03cc05100f1027e159844d01cd0016651802f11be357c133821d0ec61c9c816809f043614dc29a85330a4a35dc136839f000a088c6b787610f3600dc1f583110daa35cc0948585041e1ee415c845f06da23940f583568f73161429a85330996132427d867b0b7612fc385864708fa07ac375479b884210b42188d731af604a42c2867b09811d866b78d7709f60f942008d37006e35fc21084310cf235ec36c85bb25c1088e0118d4b00ba16cc651802f11be099c10e87650f4e1c7429b85330992133401f80210186088c1dbc03f098e468c1e584210b7a35ec196c6670b121762002cd771abe328c017821b098e320c142889100ee01ec15c800507ca0fc40668d6f08424bd2136cd771abe027c1368c8303220c7466d426d9946008c6a585370a66132426384cd00ba09b41968d6f007e0084061811d12d10cb613384c711560fac6b9812912d109b63be8cdb0b6600bc46f8267043a1d943d38763205a008c6a58153209e32ec16790491afd088e1f28d37059e35fa04fc22319b600cc1968cf51abe099c46f821b0046352c1368c831aee506c3b187b90b6623840c7805d0992131c26687610072048c010809f14660f9406c879b23d20edc6b7479b82a624523b0c8bd05722372196c2231abe099c66d803311be008c6a58d770b66506c3b087650f361e9c6af8d77117a35ec333832d0bb20e3c2e48d6b059a35fa472c53309f6161425d9279098123866af826711be008c6a5826d1906017410d84c9099a22f459182b91b72250a136c8df044613f403681a719b6064413689b904ab086c03682848447237c2638173031e13f42668175007606a4641826d009235bc2dc88db194600bc11187630e4e40b410f8cbb098e01dc03d800507da03346b983af04a9237645e8d7b194614cc29286d527ba17046b7845f08622d7246dc041280922f636c88bc8efb131c266803b11b5095609089688047008c2d98d76804709543b4875d11be1df401180290066320c66d88dd19e9237e180830326f6358a12ac2552066172c6bb40598072132426680b300b1237626384cd11b706840b848d98a16119245ec5bb27b922ee28490f487330e6470b86e0904f4f142bf472986ee))) (q (q (ReplayFast.packedGroup 6 0x5dc358838d06d61b947d183b707822b1c35c86a516fa2e24366886f219e198c32e9017104e13a490a43c182ee29021dbc6b902ee1ac41c6836b0dca3e8c35286fb1bb629042aa80c70cb6198c6ee86c886d31bdc0bb8b891482270c19bd09d061e1fc2186d06b25ee2b22129c5af0bc618ec2ec41778d621ae41c6836b02ee094a17cd0f903450bbe0aa89a084cf173c1f141ef940a07ec516417782ee0bbc35281ef04ce1bdc1868555066a1d3c41b931b05f10cd60da911f2206274a133c1ef02ee0bbc35286f7061a0be417786a502ee07bc37b830d02b2099a186ca611056297a17cc00117d9099e005931b101a20d47648a6083df1bdc34a85290d621ae41c6836b02ee1ad417c826705de0dc40f7833721aa14f419a90b70fee0c34281818909be05bc023803b0baa4a8412483691f163e1c7868e1904e20fc4595430d8d2a14a419b90d50d721ad417c86b1071a0dac35b853d216e1fdc28185d504920c341b4c323068f0c944dd4337803e004c1d3816f09c107be0f788ad110d07be34a86f706e21adc358853d21aa0cd40c281ef03ee14bc0fa85cf07b20f741f086f5018e12fc7e986010c4a038c41a874d02120cdc0a3816302d244946c343379b520f0c8f243358d6a14e45048adf216e155418786f50fe2031c2be857708fe122c56b91fd15b50c6e0c281fb03dd0c362708f730b82497438d42ff82f2494a177c6b906e2099c56986b902ee295417789c90aaa1bdc8fd8bb085df1ae429e818503de07dc4af426782ee1ad435b86b90d4a0dcc4598a550aaa099c19183251256272437b8bb110561b1c5d78835061a1a548648ba90b5615f404d83d908fe101a133c6b906e629540bb82ef13920bfc5d4830d04cd0c3e2aa86a528c50c362aa86a50a1a3fba17fc6b906e622cc35a86b70d4a14d429482ff176220ac5d7935f0d2a42dc2d583d90dea1f5c2ea80c7030e060c1248d99125636049048bad0f5e122c9e742ff8d7214a48918d6c85df1ae41b98a55209a143c133c6f7176105de35886b904ce4c2c0bb42678d721ac41c6836b04a71bd437286e71f3e3e8c06386611ea9091638d85c327e105de358817715c5090e11582b5056e188407241778712090c0bb86b10a7a094c13386f717ee0e342ba82450fed099e35881f712dd094e35c86b11769090e35c86b1176a14f40bb86b10486091437381ee848b05e40c289d9064a4412121c6b10dee2fda0bbc6b114c901f637b8951040a46f403e8b75146a347c5b19459158101f64a88243237a01f498b932106e20dd40bb8ac484873dd48de85550aa228da03ed1bd12a21c14858882d00fa23a41218dd5018d090e3778ac080fb46f485888350f9e0cbc3608f750c5608142ad838d16ee2dec303848f117637546de8b7900fa0da2120c1b511e508e644a9182844b08148ee421b88360a6a0e4c65d117106461c191e681cf1abc1ba8093872a426c8ff87ae805b064418080e70486072410e875d0f020b8c01680931b2a00b44eb4093844a0c040c880e70486072410e875d0f02024c00285f30552158c10d4225847206440738093000a133411282491b060a445914239805a13ec2ea8225844a024c00285f30992132ca0342259b92064407383010486072410e875d0f0200b44eb82e284371b6431341c981ce00b469f8191012600140e48d311a8e19842e482a91a8616bc112878884330ffc8d141c981ce34c40c88b2301ce00b40498005043233b41cf8d471a7e19846a181c906da1b0410d87f8845f0b0413f41c983920d0469a838f1a5908662f984cb09922d34a0340e784320c6c0c8802d0126001427d822f01cd086618d8191005a024c0028b23054a039e2638dc91b9a37144eb85e30b9216bc2ec88030fd2086430580e71b7508be95b822e84371c749cc41918322097c12d8db08323064411c821b0cfd08e60c88d2104ce353a10cc65d0bc610c43054191832208e41338218847334fc13a8d2c832309440c88c490636323c1398da6845f132c26485f30b7e16aa0c8c19104e609dc6d841918322325c13a8c888323165c1288093000a1324266803d00ba333c11c402d81260014164802c8273097c8b4402d8272090c0168301032234b465f8253078106460168093000a0b0c6a7413985de00b609c831b012600141618139012600142fc84cb099200b42d5822f04660904591402d9aa6064412085c70272024c00285f905fe0b245918ce5005a330c12280a51a8a19d43b486390e5a41e217fc093052200120c8c093000a0b1c0c84245998637141868dc88323024c00282c90b8e165c09c85370996132427e81f50322089c85b860d1b6d06461208093000a2c8c1188d531646132426681910526418a120c25b04ea35620c8c24510221dfc1a38db68273031409c8241057a06442e385d106020bfc3b08d3085ff1d6c4088d151aa50906049800502720d74164836306ce0aa41218301048209fc13782ff196a34846a18d3f061b199c69942ff800a0b243b087630eca40b43d382ff014a413c0668553164e06d45938b29166e0e3c356905b21610bfe65c8ccd199216dc33385cb0bb1090604982c3000904e6049800505860cd2049c1390126174412082ff061a06441808d31061e3722049c093062a031417f8287056a0cd613f826f16450c461ae8b64861f0c3c3b0430d862a) (ReplayFast.packedGroup 6 0x2bae96382b68de7061c0d4437f8e0e0dfa317c1670ec10dfe4b4837f2806275a1bfcbaf15ba0dfc384913b17d90dfe379870912d22fc44eb820316ee0dfc5e68bd9175e154c3178aea979b025c8cc4aeb8df231d2317c6f918e6317460d8d2886ff2f641bf8c6718d2304c2f08c6a86ff2fc45758bd90c5e025c5f78bcd0406154c1c6837f081a181c69488f3105a20d4275819b0f9a461a1bfc37f18e118be1018aeb097218bc5f7c6f9183918be5ec8bcd0aa61ab43178c7118b6143468894268c5f10343038d2911e620b42758dbf1bb2066c317933908d52f36241848518e12f0e0769017232d1bce3798bf293af1c244eb4aeb835e06d457549d794be1c044e9870716ee2f645f68bf113ae1a9c84e87f1212a154c93b80c69767089c199933a96ef1c245bb4b8b8a7214ec93e4b7b8cbe3d6a5bbc42117da002c52f4b67812e4c625aec6e91dcd0a6e04d81b08017002c14d8000969b14a429c8458917f1d1c3a490170fe22d9a14dc6f9001622fc4b49403053522fe45f8001001522fe00586f913a62fcc84e87f1212a152435787010d8e2fc214dcadd22762fca000c001177d002e52f800b175d052606b8417038a03e414d400b8292002c45f4b239fc62db258cc113009e47941ae861d01c2418245fc8bf15b92b1613d82b8917f390c4b4400b97b2052445f8bbf158a002c570cbf3210e2fc2562c96921b62db245fc8bf029126e623e804e92971d2484a81d10d9203148b5458d8f224cf42c686210c2648c2325c94b0ca2192c2d5862125e1252e620916305b123060709350917f25a4430c20327ca2db23ffd3cf1069053e3098295057505265ec88610ffe274c4dc8baf0aea2fc452f909d0fe242540a4814f0e1624b45b6487181be4a620a7d14d17e2453c5f9414994be42743f88749177e151c45f88c10a1e2b74463817b035e464c8a88bf312960744052814f02921ae4375865310e22f8a51bc103249628ce06b912a92970dc41c2894a93732ebc4e989b903823a3c4b449d78df22fca4dccadd02f6143c52f919301da15d41be88c306b22db4a10829105e60b6416985d10742082c4bfc0df073a2d4494c49578a0646ba4aac4470579252e88e8b18925b0d7414894528fff297c4e988610a9242743f88749212a2fc45c38baf0ffe20240a8851f03961b24062860116da23e61ad929890c31a4c52f870113a61ffe84e87f30e861fc43a485490aea2efc5c3832502a2494c8548861039e05e41b88add035a1fda3cdc39721361eb427b84e722851b0e2a88607287220b4361464d86f212b22d1c51100ea168a2c8c55922010ee632683b8846f15cc17d82f726f61a14a37406b80d604142c887e9094a4aac6c8812e80d71644476913111f219142528105046e07f43f487ff0b3201ac4968b25068e39fc7b9423782de1e6c020812e80d748ac11b803d00d524b61378261007a48aa2c8c4a525d913262c884c9132d245624692d491fb04cc01c813091f3041425288f911f70e0c47d4347868e2ca2035c105025e036c6dc87d900d523ee32292b091f323e437e836a91f307f4476c645020a129423c87ff0a764f5a473c52b06a9239666382d291c3014c2e5929691bf00ac7ec47e987561fa246ec5270a56030a31cc3f10c7122ee42582d491570ea41d58475009d2256178905e9123498c56f47e987521fa4027484b8c8a013c074454b8ace152a3fccf4b1d020c147a047e9894a11da006c017001a05d23f2d1e503e11f5e101892e8f730de483d47b3801e4b423cdc1a1007605ba3c8c64f276d1e362eb912e8f1315642c345938efa164c83e87688b27164c3beced31d960c0c1828ea3047639ca3b6c34d250e0d4a3b4ced31d460c2473947679d4e3b5c1818ece8b27409c00885928ecb3e147898765061241f474847659f0a3c4c1818f768ec70bb459b47618406022c0d54745830e4e3238bc4ab0c46116a373c6230abe4e4230cd019028e186489242ed85da2ad22f0c5471a5212448fc442988522082176c2ed14422ccc59385ad0df22ce2176c5e114422ccc5938b290aaa06bc356837324522ce435a911d0dea031c86790170f3e32b40ed834f067602c40bf82ec8bc32ccc5108547164e2ca435683730d6a178436cc4e927951b362ae92048bcb124487541b38d56179436441b1834e06ac0c2820e80df1ae41ab40258396073c0c98025036606c403790888d97199c38946b7a57a3afa35ac1bb06e64d5a358c555230119fe0fd8ffa8cef056488f8ff51a99164e18a913885db0cac3ca878b0e8a0bb42c9828c8c73099431c463b8abe117231cc02525b118a62ae91008c4f15748ad421580a608541f980270ecd183638787728be7128c8cd45e1836a48547038753060a36222eac1b50aaa4c1c8b645c78f1a3b2a2b1c6f902ed156e00691ba8783037c22e43b7892238e469441778dea1bdc2b186b10ab60f040bb86b70d4a2f044258bbf018e155429c830f0fe215f42bb847f09222ee44b083b71775091611d82448b6f180c365459182b205444f4458f8b7618922c5c00f2359158e0bb8b7e8ab705dc37c8a568993055453d44c3a3821fca1e0c6f9078111862a492950e92440c5da43c182ee1ac45e243b78f22514406f862686d3152496941778d6205dc5c683b706d214f4373913d03ee05dc4ad43b78d7205dc18686e70d72)) (q (ReplayFast.packedGroup 6 0x2ec463dd14706ea1d1c3a784f90393428c41b81c90dc12fbe0bb89db07aa2fe25c2c73701e528ee5c18b6b17091f7e2a79083247d1b768a984d488cb11940bb8c830c6e2ffc36e8f7517be031c102932315c606bc3ef8b8d223e19dc3a38bd327862f345f447dfa6462b8c06382050fbe21ce59b82dd06ee06bc439896c8fbf2fbc03e46dd82ee320c2328bff13b2054c2a79323282e2b8a232cc8302ee4c8c2328159193a1ac427385090f5620f43ef86a71a3e1b740638ad70c6a482456d915d15691f7e64e850b13b63dd457281af223e031c3e98be088cb320c63d8d1f018e11941028f752646153c2678ad916d62b6c25185870a4e1f7c56b8a3b268511962a7846506ee20e4a09907b018e0b7406289c31376215c4e04465a6462b1c06393230a9e220c4d3888502a6119455a832905ba0e6c56087ab0f5a0d743a485df0e863afc0e58435004a10b46e14465a646269c28581530d4e2b0499e860108c931ee64181771916031c5c78f7517c2181c63d835d00f931ee1028f750c6e3b94315833318f63afa645d32302ee2b94644c17724e2276a641c17718e1307614881c10206390c1c18c6b1fae0b4c1a982d9031630742e8900298ff05e45fd4c5b971e2e248438c5a98f70b7459c4c7598ea48dc4ed4c75a5b641ec4ff4c71871a1c2a635c1c107061fda5a8c62116a1018e031908a98d3059ca324c639fae0bea62ec38905b130c61c381c106ad2cae1918ab4929b005c0c1921291470adc95382ba8b1b133c0b9838d041a269c0a98e71064a2b1a0bbc6f50dee05da0ecc653009e42da0bbc0c7114607641c68177041e16344a1c92f19d6256a2c6cb2b070a4d3c233c35d12a105de45181d90b1a119c0bb464993ae256a0bbc1770a0e153c2bd87f10e921924452c1b5223e256a324c9d712b905de1c6817707121bac37685070a9e15ec3fd87b10ae2070442e82c906ae2294324920912b519264a68c9d1285119e2c688a303b2141c2a7857b0c920e2419c86ed115a06143f887490aca13144af896712de06d48629251091623cc3568715104e051c062873912ca102c30086eb0a52119a595c6ed0a0e153c2bd87f1212a257c98d896e8c9322b432490d2925737046e286651b912296167818526f614149399056914707644b54873a17e051c0bc81a48f2f092485a41d983b2031a0eec52b03d9076637681d90b1a0e342a781dd0a0e15ec3f787f10ff6066c3a485df0f620e5c1b88797035e45441b981d1028e05340ab892b02ee1bac318865319d6141c2a78c5b114622945c288731702025c8cf492b8a0e153c2bd87f10ff61ec41cb8371212a1c34376854f176a24aca3986ea925722cc39c47978f2e23fc62b47978dda23fc57185070a9e15ec38687f1212a23fc8588ad28f2b512c04a81a92662135e0c3933283bb07642c681dd0dda2fdc26b872d97620dcc27c44d7835e153c3868b8902b2447c8a5874b179e1f4c3ed809717b6135c25583ad081113e635681b5072e1ea427c87aa87eb451407a41dd91fe2b7a0ecc58d18621bb447f854f1256077462b81af18b60fd4283857b19d61fbc3f88b7d0f3e1d2484a81d887eb2e249a68bb083bb1634618892b05ba063c2a7830118c606bc62e85070af642ac3f787f10656405c3a487950f2e48540ee915103a21ccc3968179030202940a38157019a21ac07a945d07ea2caa62ec2dd16de31745994c6785da2d5a495c8ff12560c3462b837319d62ec2495c2dd18c624ac1b98c5d16c5318e16e88ff15822ad462ec227192121ce65083d1091221cc2374c31a76e194c1c286b90dda0b7447f838d0e1a315c6188b3319d62c92618c04f099e30c262dcbf719d62e3262bcadf1883275c5634c31812a0a0c648824705864f241ab834d20ca08a41b749d782b22032386d3b70ca6013c324c6490f2242d22c6c6f70e1a1634483470d8b1a1c3242cd3f917ed1c36386896b246e24ba386c70d228e1d243f8909d12d51c3638686b912bd1c361c6821102a6133c1c486eb0672013c39c81731cea39b41c78e708b1b1bdc42c858d13ae1c3437689d90a0e153c2bd87f1212a4c6c4e44c1d9b720e72386c80d02b21c344e149d790b216344ea47d38e9e20dc6e3458d8b1a0f543e986ed17ed1f4e0a9898d176116361ea80c70dda2fdc60e858c8b470414842458d870e434c2858c9d0c62054c1c6854f0672013c5ed89d7009e2e245f28bcf09120f442d181cf0a3a11a42c687d28b4712243a5858da282168c599858d16dd30763768bf70dda0e1c28584cf193a2e2460e84fd0842158419c8e0b06ba2dba60ec1c1071a1fda568c4890b45216637686f710b2269c0638ad113aa33ac4e14ad1835e275428393d10fde1fc43cf8749212a27643868ad113911c3642987910e1a4eda4bfc35d12fd2b461b981d98d5a076242cc6f724e2054c28584cf183a2b4484e87f10e92445c42c8ae2983b054c2a78adf213a1fc43a49095228e2b4c571911703961b240628ac10c020d7494c4ad1963632745684c1ba12a371a609c491018d26ce2f089b297fb153c4e48ba9075e10d2199c227040a089404a8333266205849994bef852236b41ae8bb2975f0e1c42e49d7895607043fb81490a0651548c24001975e00045f6486186fe2efa06ec0dd20c9106620c85fe86ff297c4b4837f10c2275a5bbc37d1d15) (q (ReplayFast.packedGroup 6 0x21642ba8fd10fe2163484a88a515c6269c9d18601267a22222c6c5750b1a229684388c713b10cce2ba833290b305dc03e81910fbe01f40c88705114a2b7c42c89d4914b0ddc56f481ba5b62c7463b93f913fd1f7e3828332832301f437e81908f430c8c59c464996660c8c5c4442986ea2ec210bc84b07564904027419180fa1c140bb8191042e19242148fd10fe21d245da81b5223e2e32214c507261a1fc484a87490fde1e7c4eb85650a9e13145c786a711722df40da837524a21f8c214833a8c932fdc5fc8bb106ea1f7c5c44335836a1e8440d894a842f0cd410b807d11923f443f887490a9e2294324896e92871fc484a914e919325ac0c281f7020642b4a2591d10fd243e219ac177066a2ffc283930d0fe21d2410b81770a9e25c4324c18503ee040c0f6911103490cd60bb8bf883230cd43248335042e01f40bb89710e62013c0c888c916de3f443f89095229e2dca464d469021e0e0c6d681850ae60d7498f82910f2a0bcc29a91e525460d1641085bb117506466d681c1030a31a40c843359c86085a03dc5dd100e01ea10bc07d0e0a01f437e8177042e0cd41a28c8b114b3f443f890950a9e384a1a2c217068a27f43c78c1e868b0a2c4ea433597a2276a10bc07d02ee22944a1821713b207045fb838d171a0cd419288c924a5085e10b89d513ae270a10bc9430d4e133c0b9832f0cae153c1c681530a164b945c4930d0fe21d242ef9095039610d445c80c5075a10c43008217138e084473983451cd5271e9958b8292872ffc4a189c713ae27fa4a1c50b193a2e3a452c07d071a0e0c4a18211114a0d749a74943871a040c3f485a7114b270414583d517ed2086148835d04620ada2d3c35d18390cd6192815326e20e5427b85a686570c941cd40a98b9e401a03ec0c700fa1bfc0548177066a2c9c4a18fd10fe21d2419588a512bd0cae0bb894310423f443f8874906562edc0da911f171d0cae0c78c5719d60caa4a1c96b1042153c5d88bf918ae23a45c4874702b24312410c4cf030a07dc08181ed037a07dc0c28821034a004c0ba479d86ea257a195cfd10fe21d243f790170a0e153c0d7837727864ad40e893692156485405282dd03020cac07a87370f3919de0c3807f0351086e083808b024643e4832821a866b05dc03e80a9066a2c9c33b894312d519de0bb854f16b2315c0d783770cee141c7768ceb26d2198c16e880d0d8a2c944fcc147147d19de0d78b8913f2447c16e874716662dbc9e190db17ca2f6c8ae8677179d2d665728b8f19d62fe2593c69300f928fe0bc945c866b390ca3480ed02262c9c4b840a980fa1bfc054807d147e153c26789d51fa21fc43a489c9066a2d6251fcbad12d628fc4af4bad82ee054c2a78bd117de3f443f887490bbe451c88b81cf039610d428e80c5075a3e445d68c5f17562ff425083d70801317e2af90d097df1e3c5d84bd197f228fc5db40a980fa05dc0544889a4662b02054c6ff111202a2593c96b14c6259a4b6c37712d92226444838d041a2c9c5ac89a719d627525acc69313852c9e2a784cf02a6505c593830102e62b041b08e72964f1a4c5634889871a3f8c635817913822dbc9278693064a2d6a054c3331fc62dd203ec0c7015225bc593888900fa320c054895f06ea153c27c8d1f039243140a3867f125d072635387470e9e0722593c88900fa02a44af8c7b120d28060a381a480fb01f4054896e93f30ddc0ac896c80fb031c4fc8c83015222242a7807d1bfa24bc1bb87df12b501f66fe8a0105ba01f44a24a01907224ba03ec07d06ba0a4411382b5018a504c497428b8a9e0a2a4fcc0a912de02a44448ca3120d27de318863512ce125ca0c4889815205dc4b8428b851645f4444487386ea2df23cac1c107064982398c11328d11926324896a88cb25ac843892e866731d457240a982ee11940548c830f2a081431b838d0e620e2c59e8bff06662b8c43980c6866708141c68edd06d60ccc1b647319eea354439880c7176a06d43578be917be32e42f44821a82a44ca398c799030a1bbc6a882051eea31946378b5918f22e94242810303da14ac8918c5f0bae1cc23ccc637221d1e56410817708ca02a464189f706ea1e641028637071a0e2c76e836b06da031c1ba84f905ba347c3ca8ab493ef1e641028637071a0e2c59e8edd06d60db40638ad310720b743ca8b26904305dc23280a919061e645db80c71eea05dc5728be1131a37dc0a382dd044a2ce23ccc6370f32031c2a78d5110420dd43ef8f75221e28ea410cc97018d1e661028d511eea18dc2a784c5071a1e640da80c717c223cc5f547998dde443c1b58593172902a65f78569104211942a784c5196a32ec50089e1036a0dd435789f7136a23a45e887a90e8e1e8438a8397072a494488f833b05ba02a42f58799051927de3578d5103fe27e487185e9197227da65dc78f08ca20845f78bb5196b328c65a80c69973152c41e4cb58a9e347c4d38d5103fe438c4e78b6b13a1328e2a781530a161b72650cad3192f35440ff8bad21c62dac5d54bef82ee2ffc2328821018e05dc4ed81770a9e13149388ae51aa207fc8718be1176e09061208bea904311945f7882119172fdc7e887f10e9227648a38bb4904320840634c7b8d4e31ea410c6a7191627547e887ef0fe21e7c3a49095117227243038821036a439a645c6a707aa) (ReplayFast.packedGroup 6 0x31c248857d0fe242546e3896e82af25ac2a490d30c6207041c68baf01da1bd42638573085206144568505079e11cc2e7815704822612214c42912c91b7e0b1816923c911ae2a4857d0fde1fc40cd830f08d517d624188cd251d0c3e263840b061e14fa214d0d310a242e2120c981091649342be41578aba17d2000c0250482000438286ff09de4c8c214815703fe37b498986371aa2075c06388710aaa32841ba93f7107a12b4a0a89d082af0094120800109de354437f870502ad10a699184ef03fe354437f870503ae10a49898ded08fe031c36f8871976a2fa45ef8bd306ea4b0425646df8aaa1a9c650837527ee13e43d587bf107a07241ca86df0dc212b486284e709e6198499f8bca885335440abcbd90aa6031c5f88b6b17c5000612080250002055c34884288b4f42b48ab4429800210a44388873030a07dc85688c30b4e23448ab45a7830a07dc85685a71166455a461c38d06d607dc3778593171121ce4ec800113aa10a42d389c890e30004214873913aa27244ec85a786ea51149aa93f7107910a634885a708520e3408183831c8631ac4e189d910e626ec3448695229e20dc3d89209018e212c438487393b2140c2a489430af615f4286847f139a026420348719fca27022d3c38d0e72214c2d389c08853390c4ea4157804a09040ab80010d2210a4461909d0fe21d242a4887302a20c940e790c7035a21c2439cb7d0fba2e32438c18f071a0dc44398c7f0fed10a6461842917622e24357887082af0094120815700021a44461909d0fe242540c7838d18d605e45fd938f1719230e34c80008a47048433e4157804a09040ab800080d7148c0354157831e055a444d35b0b45055e1c68c6b0d22062c1c181031fae23140e08b6f052236e416c82d3198e055c33c8675158a46da0abc6db18e100061c68157000121c60a883250b47426c1ca84f709ce44520abc5a302ae07041c389d282af063c1c68bed02ae2e1a2d1c38d1186169c5b6438783ee28e2120c38d0b460e1c38286ff1aa207fc37b8be1264621c41b58d0517fe154c5db8241018d21c634c88708a3314640634883898e16ec82a4871870e009437b8bf2870f00941c388710d222fca438c3870b4600941c68871111223241b5888317f207dc68286ef147206b44768593172a2e945ce88f5173d220e444888291930e1c01285a310e2222434c87109113222472188c8919b474c2be48c997f22f841c68103070631ac0bc85030316276c5fd8b6105220b641698cc710522d845cd8fe50c6219144318b9e91131a641c688f70b4e2de2438c5a3070e2fe45f0887111111fa624887e90af9055e19281569113276c5ff80c7213a1fa660d87f0870f1bb41c386990ac60e2419c881b0dd511862308b8c8e7306140fb93b28d1711dc02743878b461f7c3458561071a1ae41c38fd5038215cc081833918d63f5c27e853f018239fc618468ba1a61ae42b0922f0e71168e27780250b46108437a87e90d1522167c78dea8fd3216425881030fd244d434c888397f2276c5db8369171d21662ae810302920e0c3f491af1fae062c0109001146d168e01285a310e223fc210885890e30e34435c8ff0e15168e01285a308421bb442cc6910d151c662ae869510a2131c1dd87190b560efc8ce471989564eea2d1c5a30e32276c2d18719004a10843458bf90a9242743f8874910b2054434c8b8e90b343145db47198e321f7a40dc04f21711f7e01287108e6b42e437547198712423c02790b90dd61a642b14711871a00022d1c025071a168c385468b801631ca2d1c38d18d6140c2d1804f0842434c85c800b17d906061d6818083bb07742c3458d8a1212048964465a146460a1fac6a725c90cce1ae817685ff013c95641918ace47d20c0c40b08ad05fea08806a82af0bfc63540b199d62df203ec0972571009603e8705016201f40c88157004905de07f92ad1b7208c492f415782ee1bf40ab846512dd055e1bb81af0dfa153c1c68d1f0b1a141c7e890ab26d2233446787ef0fe21fcc80b92b50e92450490a915103a205e40c0817f028e055c0528333034e21ac3888b3700da2f4c39a827507e9163637e8bf682ef2b7c7e887f1212a1bf40bb421ba12e2b8a0bbd14f15c502c603e86fd00fa1c140bb807d032200942c6821b167a2fe40d7854f1fa21fbc3f88bb717fe235446990170f3e32b43a490950d5a424c9de833b01624494364818102fe1dcc0ab87188b1b06440bb8ae484371bf4572821b0e0a2fe44eb8c5a84371c145ff8dad15ca06bc2a784cf0b1a2fe4283930d0fde1fc43f990170e9245048a888d71672051c3458bf52156076c139827502f225c40d281a710d601fc10d8bd517d6121c9fe468b835e4c343f8874903a203141b88b7506ba0a4498f93c9056916360d7854f071a235c5fc8fd10a0e1fbc3f890170e92177c84a915103a2051c19981792326485434b868b01da0dc436380e309a21a94300843110962f84987879705b50ccea2e820f03490a2e30e8870804b01f437e807d004a0a2c199858d0e0a322c84389d48b1b153c0a9941686673224145c191134e06441458ae2804b01f437e807d032205dc2c6833310b23f443f987430fe242542ef87490a9e229457189a71106221455a93a302a610d419481cb08620092199c33315ca1c1440d458d82ee01f40c887df0a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10761288095050a387c7cf807b07e60fc41f28f9d1f3612c481b40e9871a08f434a8689053a0dc40748bff1672190427a8bd50a1a4f443f8909501c6180433e8b7502423f9214ec549035e1072074c29d11ae03a220ec751072a1e845c7429d86e2018c5ba423d898e025414282830d2a091c1248689109608f480185ab053a13e411487e7196e19f47c985ff096a10744a6802089f30dbc82088e720b108f602784a51155086e37a8bf8812700042438157061a0cd437a8adf012613e410d8ae30a922ad427a8ad70a1a250c2bd421b812a47740d482850a02140c2e1807d043602546d98371167a363411e44f980022b9227ac09700fa16648b2409389ea2b9427c8ae30a922b1c3538b2b012513e657284f50a920dc459e8ae30d121a548a7884b106a43242bd850d15ae2b0403e85992115018e148806289eb2b9410d809505060a141c68371167a092444386890d2a212c80185ab053a11f416c836f055e148a19ac6f50669127675e8ed91d5209dc89c803d1be111be0bd83251c6510a624091a4866b0cd438884f8866b0e341068adf15c6152456389a70a1e0544192909d17f6444c3f787f109ea01b40cd87491b1a20240e58adb0a3a4d72186c38d0e16031c0008157090e10a4237830d0a92127419a8b8d166e0c8c90486b50f622ed43fd93b70afa194c2458be8866b152439683351aaa1adc39a92090f561ebc3a490c922a215f40a3848b1bd62f5a39ad1a716591ade8d38b82866b152436f87630ff20c8c90486b5066a2ea224ec00102ae121c214846f061a06bc2a4838d0dbe0dac24e930b0ea20e541cb86b711e242e48238b8d176a22fc8a883051efa19847bd46b7a61615245da8bd3117e1434249915113f21cf224ec0950ac61524000872d093a23c48d38c91097242e437586b7057e1e748ec8147131a2eaa24ec0950ac615c424e86950aba441c34490b90dd632441418249057e1cd224ecbab093a2f223fccb7d093a2e02186c38d061a1c2a3f4cfe715ad1f7e87c93348e5b15243f4430d818e0c3457143c382d20f0a25cc095050511f61a6928906a50cd68538878861b0c342a4838d0dbe0dac23e876324121ebc864857d10f212442458335211e3554580447d8ac6152404a86890d2a411c0ec86eb19221adc1418249057e0b2c396814723b21fe43ce84b908fa503c1d585aa8973013c25c87358e6a16aa3cec407080a11fc09390e90afa0aec3f8860125dd12e662a84b91f6219847d647358aba4f345a890588e5b263456943359606469c585423d812a013c2638169255a0cd497e827d047a0b4a19ac38d033a061c095934f1b720dba186c549071a1cb49db836b15920c3435685e1159e469c55f8acd066a1fc443c472d910242e2237c00108de2b7c5fb8d1f17f111be063800102ae2b7c36f8487085200045fb8bb1131a051c5fb8bb10d5a0dcc2aa838d06d611bc3b1945d16de05e419a875321251c66329881a88530e34214870a8e231c4438c88a514051c66463817b17f62e92388d08713b6421c0bd8bfb171d13e64ea817b09f231dc5d0867f86ee427a27ccb8925b64fa2214c001090e055c39687350e2210a44ec817b223a2fec1b98b928853121c00081570e5a1cd438881af0a9213e433f89c513be0dcc35a88bf0852431233fc17b223a2fec5c844f98002055c243872d0e6a1c44344879d0ac615c427c867f0e32273a3cec17b223a2fec97b473f8d1211b239ac72d15c61c444d38ad324762b1a396cadf0e2227545c48d4917611c462b8818d21724eda36fc6890d2a11b233fc5e1139113e64e489cd093b511443c44878d32055a237c2dd0e5911b60ec93b682af0004012815708d9065e56e819713a511b6012829a861f051ca2e429b97da002c5f885550fd2031a0cbc17b17f62e1a0abc6f517da2b8456e400182ae1bfc0ab8001004a0c3c4b78969032e0a6c37b87050aaa25c43ce895f27e64fdc3cf87ab069e256c1cb8395060a031c0e490c4861f00044b78157061e0094000819702ae1c140ab86f7000211b434c890702a2256a236c97112be1e740639125039213e2187c025000225a20cbcdfd032d0a6e0b5867e832f25bc382829b12d21a642aa945b120e256c0638151064a22241b8830f12ca2dac30389672746044c41b8fd7032e1ec428888af12c625146f3849c861f241c4ad815128b6155c0e08573048227dc4b18511032e03b4089896709120f441874197a35e05e40cb86b10e810c3e353846f08da1f4439f830f032e13dc87944738706044c4ab84768483129c1dd86892776090214dc6f712e1055e012829b02ae1a44388446b8dfa031a0abc29b02ae0004239896f0f3a425a214c30523690a6e012829b0d222c8a14dc001004a25a4214896b12de51a40768731009e043c1c181850a92131c2b9838d0dbe11ac4b389650bea120c3188e1b0fde066c4df895112c60a6c951908a88d71574a3480ed0e62013c0c284c7038215cc36f89671bd614144b183cf090e11aa214c001004a25a44b5838d18d605e44838bfb0d32256a0abc0010852055a19bc6ed17f1055e000815712e2000423983370d32158c1c486eb115a42e219bc339009e0e244b78907066e1cd2239c00112d5055e3ef800102ae10a6376897082af0094000896902ae25c2120c4c70d2a1574801943082af1bd44b581570a92) (ReplayFast.packedGroup 6 0x222628592c4910f384c88493d2813b00e404e4881a6f22a0a439ca571aae2952438ca99075e2a3a428d36714d20de454148419a524924860483d8aa24e8a41ccaf30c0e2bf2419c83318760dcc608483386ee0de4600481b8c0e296a3fcca3d243a46f22fdc5fb0d7d154e00085530aaa30e23e9cd5109de310c61c87cf881a18d4242879c892f300c24b84852871148669488e9105906062628419030214820e9c153098a06d42aa8d29105a20d43f1874d0f9e074c21384188f4313142aa87470e961d3c3f187db106e102c20c920f0d911e762b487150fa220f4a1b84688f27000459447418292058c3ef471f8306455a186c13f03a9080606b91570306061c519410b82161c7c3848b888217042c38f87090e022fda085c10b04021d040d7830c8e831c7c3848bf88e3f042c10080010c7a2f0438f80010e6b1bfc5e2471f835e00045bf830da1fe2022100c30d16de1c7c100830d02161c0439a8bf88e7b0a4c47282d88e6b2fdc35a8bb08e3f08041ad830d0e3e2ddc4b5472da0ca008480191728e3f0c344ea420184020c3637f810b0e121b8c0008bc50c7a1c1418686488d6b23a49f9430d835e00042aa86a712c2031c7ba8bbb0c0e1b2441a874d040a3dd4000911f039e2efc0a393130619042e08587010d6a042a388c94900ea25ca24bcc071805042e24b870902162e2226bd00309ad042e24b870917ee042c24b870915be1c445fc4717870242ca388c96b0d4e4b941bf838103fa4a7c0c7871102de010401d917e8e2307f4747852b255e0e9c27044978216080411b84970dc700045bf4497892e00045e2863d0d4e4b9435bc001177d125e33f863d0aae00043828497018e1adc9f689608d6f000435b8973184e35444268c288d6f000435b8d5112c11ade0008bbd000220bc5dd44978002238c4b04465892e45e2085c10b0dfe2754232810b0d6b1bfc10046b180022e9a085c10b16de042c000870916c9042e085820113aa119656f81f9a032240493f81f90226043c01d804f01750c6e2e7908a840300045e0410b8e1208043248237030a07ec31e867f021611941b893d50636044c29587050b0e031c23f80010d622efc5de895926351ac60008c03242e20b48a7446580022dfc0008ba708ca2efa33fc0011789042e38280c703f637b423f81850aae3804263856d00022e9c9f988b7242e2ef4089810b0a0a07b41ef90ba840308043848dfd046f000456a4201852219245c5837d06b64aec1a689a704024a6c11b4465a47e4c6c27384651059192600089ca8c7b00045e345ff831206f43fb45238bc2031a080c4a5266e04042784345a63e0bcc148834489f318749be4435894a10d227ac54f0aa62f62278d32d0265135e92d8352893b120c42044879156331212ac0d704a910d608988fa8853037c38b41578752055a20ec6b9186110662a78434877f0dfc53d40ef81e203ba1cbc25122c90cd62a18898861f16cc779430da4da06aa185d06f080d05de98f835d05220bc40bb82d885f3324c45d429d86ba1e5214dc7570c990a6631a871f2041064e192819284ab12c481842418c7a0a6420c4225a79e1eba10bc40d0851065e0c281f7215a0be20abc59d0b52085a049c3a9075626e2000c0930e0a0002012c5851f59000604980250002065c0ab80c704821bdc0d785570dfe2ffc1bb8225285a25b485f839719a218c431a814702f213dc3d480ed17d2428c7f086e317cd089646882dd166e25bc8de8095044a08146d982550351090637b82411a3e25c2120c6f70aaa1a647ba82050c6e07241208d1f05360c8c16e8ebc85372ce45ba809523ba476c6d9825582d2135a120ca3b171d055e06381570dfe2b8a0abc6f715ca24bc10281571bd9072610292e8832f024c012819703921bfc06386f7048230345ff8b8d0cfe2762120c1af0482347c5c789db17c21f4c4044241a8b615b468f8b8f13b60c940bd8d49217a25c45db851117aa08f61df8240832f024c37f80c700020724049819715c6269c563855502a20c9470986b110661eac3a08793115e064c18582551569086e04c840882af128c25984af02ad072634c8024832f1bdc572415795ae2b6c4178ad8804b024c37f8093000200940ab8add0dee4f040d78bf1018e2fcc2aa88390392073c16e8969028e08945984157812600940ab86f7278206bc5f880c713a62fcc8a4883927f61d4c32e90951171055e000802515b9024e04986fd0002024c01286910d261bb45f6854900162b740d793c1032e031c3a884910afa1fbc3f8901721461d2490a8b8717e605e42789209222e25a41878b308127024c000815712d624bc37a823c82af00940008093090e0e34107829b125e055c10d8c70847b25c4843896e8437158c2a4838d018e25bc42490b90dd64edc1b8836b12be2fd477394450cc615f20abc09312d503a688e89068127024c0008157061a121c07483350dea08f410d86f5047a2e3c59c8323093908f61c6823d06d60e2c9a7421b86ee06bc10d8549210e1d4427a40e9812603a41bb830d0002055c24383350dea0e3414e836b07163e1420e87630c920c8c8438b8c883b063c32b841c853b0e3411e8377053a1524843872909eb2e341ca8323166d0a761c6823d04371924a208bf681d300040ab830d090e0cd4049821b0dea0e34074836b07162cf40c78657053a)) (q (ReplayFast.packedGroup 6 0x443a479992ae1e3627386db8e1225b452b44e789ce06e427387348c571bfc54044e789ce1c2437b894b178d139e34c89330c6e1b6c1ae910f040a3dd40038097012a195c384806d12e61fe452b89010c56161c2a093a3105a20d485187c32306288452c8a5f14b6139c247878c8c57001c04a87091eea25cc52b8dd50d82195c3fc862b08fe373a36dc20528961e6438486c106da001c102807f0116025436d86370716271431b811f0e7b1cf401049c5a55a13c24c0c70912922d924b9c00116c914862908a7692c7000452a49338e1217ca48ecaf7000228523e9c957174d1b0e4c089328be7245c2b5c00112c113ae4b98001123911e631885f283c3312c3538c4b17b230f431a86c2800f11e43848a570dfe001a0c0ca3308b5001e37b870908f215d408583110aea042c3848705138a13ac0ff85830b0a001c23c81810aa607ec0f089ed08f24b8c465927713a107860d7882d106a405c3a6927b039e054c34c89d3189506062ba810b030227b457e418186da15d4085818115fe1a640f04181a5c615d4085856b0302258c3e9869918091f4e8e393f70ea513ae38484790aea1bdc0858311138a438c37f86f7000e1c2423c8705138e354451b8c5118a6302461c8c430fa61abc31a840d090a13aa51bc9c50e12001c4e386f708f21c1446590e30aea125c08549c78dfe438c2ba86f7021611e438281fb138e27b662987b998121ee45a749c7835e1bfc87185530dee11e497188cb13a2181c364882d106a405c3a69197219607420fdc57502162bec57f8afd138e2b9a003c709138a11e438286f70dfe001c0ff91d109de27b40fd89ee800f27143848479146e001c2ba86f7021611e418ec7090621001e4e290e30aea1bdc08586ff0e1211e4382836d063a26ac4f689f113de279443b882d202e1e7c8518006863b1bdc2ba810b063a06aa51bc205139527f638489608f83175c3e08ad093f3142c0a990c3224927de0d78ae693b71afc22749d395ee0de4602423d8ada08f24b6c57510a31bdc08547e586f22952276d29f0fc913ae27584ed21e51f4e2778553036a1abc3e947358e121cd23d0c4ef15a913de34c8c4a85370a6c8e341e18d4e15a45738af7036a15540a9912503c20acc3d0434f95061a9c5348851238e1d64421864d0dc24e2c53c41e192da442a003c30106ba2e9c35381af06f219341a791830dc20cec27b86a103c250743ba800718d9274661d86b5180107ee0fd8d5113e2279442689e6938f2bcc353856903a61a6457b449797761a649718d510aaa181c364882d138e125c60549c79aa215540da89c7188a312c26288f2938f15a40e986b6938b1c2423c8960937f1c2452b49bb800229624d3c001148111e60dc80010e0a1bdc23c895714ce13bc7ba8001134e264c237c001148211bc50449b98c6a26724d3c4ef095e3dd400080c7134e1b04000838d06da037c09781071326249e0008a0914aa249c52e4913800224a2480c0011201244600089128f9b000416e891088f31bdc0dc86c100020e34382895708f20dac063932314ce1d2c0008877109a20dc3d88a09148229749e984a3020e264c102813288f3031c3e6894b0002296c353800110ee213441690a31372264c5048a5d040a0ddc251810728ce11e24dcc0011412210452a89a786ba28d23e6c0c7000235440ff89a715322a84206848526460004303855114e634a441a87cd086e03148bf49a7818e268e3a58d510002213452e498586ba25224c0c001121d250e0008a99142211bc52449278376221e31a93fa88df0ddc23748778c0e20f2237c8870a2e11ba43acdfd143518ce00089268c0b0e1403741b98dfe250a013c37702f6000443b88751ba238cc1ca84e70d421a8c28b851d0a3e06dc0dc87a90f561eb42d1901727862f743e48743273e2a7c3188633033203b402880271fc250bc8b78a8d0c0a2a5a4bec6ff13451d2e0008a5a825b040c096418182a615540d781cf0e961d3c3ed88371fe606020fdc1fb23a125ee17a835692db1d2c3a787db0301258e5418c5306da302c06f93f3178604ba4acc00114111b762a686dc92af000448b494b8002299a4a4c00114692516000899292870004532490186ee282223cc4790a4e161a469c2a520491a2e0bd850f232518b6469868a8b7f16fc158862c8d173eb471183f11f490eae0c4941087530ea41d5868a805b00b46c248c784b6097c7c548c38cce031a13cc8c71eb63d2c13c8e0e84e3230c7818e0f04e23d6a47dc0311e2123de00691f691eb083477248f182464a4205bc0b705464912476c05b1ff9239e01e913891cb048c77248d78a5240ea46ac52b23e110fe21f907091a7234c7d383f31c41234e1f583ed1c4923464688f09060a39f2468c30306123a22456c0a51159233e0cf85048c4f40dc3139034919b15cc5b848c9a30a07d2176c03d1675034e1768a2e819f033c00180d2805b00b465348c7918e38941398f8a918f09dc13a8e189187230c6fd82771e2d230e13582691c4922fe1f283c88ee30fc43b848b9824e3b92459c663018d201e2e1884a8f6f017413d8cc68b1319a43dd82e30f6e162211fc25d047d1dc601585b100f2201c98845db8b96176c3d38770885b00c4216922101a52296452849112f9032e1f5842d0b62032a456c5af0862510a452c985092625ea44cc2dd144d) (ReplayFast.packedGroup 6 0x12ec0758df5033237bc13a8b428fbb15d41b3870a8f8719fc3ea83670aea1f0c1c18c6b0206055c2ff829d0522062c35d82d91b720e7442547c38cfe07043ea83670ae615d41c18c6b28b2040c14892fb09fa062c9b082d9198e092442b900701b6049c3e1467f8d260d9c00087d9174e42743f8909506ce45b433f47d986ce19223eac00106ce2d9231bc1fd070218dc74747d3a12a384a26ac55509a90096003802484a717241294219a4ca08623e1c3a90fb1125e000849688f3000423c47718622042a35ec2770ee1090635e82408f7f0c4492147b986222302394c0011aad1b861bf891c85db09ec176409d822e0272190c31106410dbe188836e86d70c441b546db862222f230cc31111b5028e18880a282df20940b74299890a0a622fac4cd1299099613288e084a7196412945e1800e376a2c9c5450be9085613282148b030c042c9457b84be342a1b3c36506cd1456089804f23c90e2635e921e81fb0ea447e80fc86cf241c1c081fd06220e821b2c69907aa0dfa188c36506220d9c4a4436586220d941b38b64839f1b840fb81b5030a15242bd87f10e9228040e7436d86ee14521aed13b17690c461ae8001062229921aec3110e522f1204fc09f14e10d6630e80df0962235219cc36d17810c46003831114c20c442c0862a863328740008afe86230c641ae894906210c6618c896306230d64383831106b21c1c5d3831986320ce44a583390e522f1c18cc3190a8e0e242f043198f7217844ab818503ee512c0d28167063247440c280010dde42b430c807f1b3209ba2f0c72914ae1b6c39485e08db71ee43948961030a07dc6078699034a1b8436d47b98f7e0ce44a587b88f7f1f743dcc7290c2a272a3d6c2d10cf91ca638383588a43141c3d6451795f2000450b436395be49ec4ea435986b217a41ac862b06c60d6429045158f521ca480b90a30a2e145444e435986b21ee433f8a648f730d641b18b728f5b054c36c47a18d320dfc3ccc50727951e363a493748c33061437790ad10bd0e26914895886b318641c4836306b22d8a39ac0070e151c560d792a90fe21d248948699001518661c487150c320d8c1b9461986c61cd434c861914691cd61b18a3506c6270434c878f06fd1c5619c836316e9186630c837e8db7051c36ccff12619185628793ca8bc32b5489d8a568713001c19c870a86e728d489d8ac086730ce4319861486db000453043398dea18544a4861500020ce4532835d000229544ac80c706e61ab486790170db2424a19cc3390c2a23fc4ab43398c2a0e3419c870d06d90ce630a895706ba18540008a550c2a0004532810307120ce47eb86f50d5a013c0008993018e297428785e109164c344138a5b0ff6180406f87b1115e288411382b905264aac14246158df218541888bc50d321b6c9e58ba68dc3141c61546db8a0e2efa339c5471fdd18de29592ae8c6700042f4454d898a153438a462b800218560038bc08aa3154447945e9800e29822c0c3630a43001c5b744e7875e120477444d58d5a06d43f14497932611e61928a4088df1a9c3578a7088cf06ec53443fb80020b7a1c9cc5100022aba1bacafd0002286a0e4c7bd0f7e066c2ef81c908d10d3e59e8c98863b0dd42c0423d835e05ec1c941fb910229fa0e4c51309a906e666c82d8804f194495b400791961bfc37b81fb0372009c0e48007047a00044be8ab3143635442778a9f152e0c749918a70863b121431a800106ea1abc2f49439107e1ea43ea9021151a02645178329224108f60dc823d0002299c27789a2847b06e40008027141107ee4ab81b98e6a26fc2ba8851063a27f40dc80270dee1b0432b8709047a125c0fd423d8e121e82104c50b02a606520dcc1c907f5009e37b834f0372119c013846709ce05ec1a7846f037200040eb800700da082452983251a4e2a9c11e89430c0e154423c423d8002294c192817b0c6e08f49b18a8f072a144430a4479a6c64b5a237c1b9069e072423c846f004f1bfc0008a5115660c9401344e783721c2437f836a88df0d3c489820983ae11ba0dcc34f0412119c0dc84e7130a000452a884114b506e60dc834e89cf0d3c4c2834f0002299c1a78007095e15642c3811d0002075c4938a55285e06ec31893fa88cf07244a2834e84130d3c0e486ff08f20824319834f0e12119c27344f790ee29aa273c0010fa6210448f4209869e1c240e481d70dfe082423c931509ce0d7448844e789ee139c31944f780022482273c00109ce06ec48c44e78002221c49444798002240a1fdc70913950d3e37f86db063a0d3a1c9c50b2252054c861434f83921c241c989970c5629a448d86f715060d3c29043938dee1c241b581c9000e01b41c98c5313e2302c0bd89f909ed0e4e384836b03920e4c3dc89ee87271c2435a8ba683931bfc273870906d61e34003806d0f32025404b86f71eea000423c8a5115662a5c3e18a2f151a0ddc19182dd091e175c1c982990f5a2a7c8a081c9154a262c28483fa88f33dd400093230dc211e45028a0f0ce62842370c001153228c454786738c0e0b7424785d7183619ca23cc2051eea1a9c1bb87f90946161c293854110ea21dc41690a308f21b8243ac0011492289c19182dd0726442470947f98d4e00043fc884d10ee292c514883706460b7488647f9800229245488a270c6a0c8c16e83988f87))) (q (q (ReplayFast.packedGroup 6 0x412c84e419580d62b0c035837282fb469c497414d857a0aec119875e81f708b4048828481d344ec5ff40b186223fcc15b409fa2762722018c37f016233ac018809f12b500c6058837f19d600c404f80e904064f945ad40e986fe02c404f8fd10fe21e344e140cd80d62b1a058c09f06fe01ac620409d82220272056c3111129028e0358ae2813f1c1c05180c7013e1c044b7409f86fe00c405186f912e2027c2a48fd1015a36b43f890950d4e2544a10829105e602c493b896481633f444a887ef214606bc80b823906e221244238845062210843dc80b10c96259a058c1af0a923f443f78565098a1a9c3f187f1212a16dc2ef90a30a0e104431a8a63081e46e407880cc815b03a41b8857500d6082c9238950814700c41888b7700620c441be83a10002028c90d942105220bc4056817706662ecc9b08cc70b32019c282852f0a6e49f2056c36510a5027e035892e80631c1c37c8031013e02b4058837e815b027c018837f0a0e01ac5648af1247e1c04577409f80620dfc04f913b10622e3a04fc37f00d620c4563403186fe00c4056809f12bd033635186a10ffa0534397920111f6134a04fc70106222edc1bd81af1fa21fbc8519017176a027c11c40ad8e0202b41bf8fd10fe242548b68bfe815b00c41bf806b22763f443f787f121464254056916d127d02b610180ad019a1fc484a913b00d615247098ae2819b19dc317944b22760dfc283806b0a9215e423f80cd111a462c0108fc1160e12345878a33026103362a485070af244ec03592cd09261fa456c40ad818e44ec188806b15b612b404fc3711d1500c6380837f0a0e01ac06680ad053a3f443f787f10fe6405c2ef874300622bbc4f0809f02f6465c20c9201032a03b4062806d025e126c250898680630dfc03580ad053a3f443f987430fe2177c3a487ef202e033428384c50a9215940188af113c606bc0bd919702a610640e6819501da445c062806d0fc604bc213849b182100c61bf80ad053a3f443f987430fe2177c3f7901708c6141c26285490aca1a9c4e4815308320dec0d7919724021f8c0be80a50062109c07d437b80d62b4a14ec06b0f423f443f88749093a0dea056c37f00d60a741d280ad07aa2bbc1ae8c2487ab01ac7e887f10e92141c26283d515e2278c0d78153222e509a1eac507098a01ac3f686a715da06bca1343a580d63f443f885df0a0e159421a89dd18322ba460b8c1502a610640d786a709222054213854c853b0dfc28384c500d606d414e80ad1fa2509c3f886af0d5a1d241bdcb2126ea280a066c06b0aea082c06689091262447468e8952819b01ac066890b127e263c1bc911c819b01ac29089050b5a2432056c37f00d615242b580cd015a169a066c06b1fa21fc42ef87490fde405c0008af113c606bc88e9197083207340188f110e561e941bd40ad815a0f544ef40ad8d4e3f443f890950e921fbc85185490c6a122c5318f91237202b428e83a5081e1a8c35085b7247a01ac42a89a901e21654816814d24b2342401880cc8b4f2bbc38a89e08ad701ac2a48fd10fe242548b6849d16421c54501449d80d644ec1ea89b4886b141c0358fd10fde1fc43f990170bbe1d0c14e89dd15d2054c20c9197240202940be803101f7033407d80f4853b3f443f7806b053a14844d888e913f50a7658a88e918dd09063f382410869055e0ac91ea813b0f7c458406b80d602740ab80011c8625820e7c695109501ae000815700d62e9a0a6c14d26a501ae0ab800112c20274607809d03ee0a740e7873900d6013c0c285a688c314345dc41cf82ae027400081ce870f00045de429d853a055c2b5438195d60af214ec29d000202740ab838103ee06148e881a50116118455e81bd070d118600f869102e90e0645b910e853b02740ab857510d507e632c8f6a82af07e404e40fda806027607e800112c21c0407e896f013a055c84e87f1212a1d2407e8549070205440e591170d92031430088f912a102760ab809d053a118221ac22b0b550e0607e809d12b50a760ab80fd013a0a7484e87f1212a45b44ae4345852e1db2147c5e7203a0a3a14ec36912bd0666263862882ff1ffc43b4157920e03f60bf815701fa000414e86ed0f962f120bfc09d02ae1b8a082c55109c60eda07ec0fd0dfa0d1207ec0fd068a0274000810502fe0664287863d178a48fc3538bbf086a2ef442c8bbb093a2d94318829106cf040c1c182d8833303f4324417f813a03f4371410580021b8c3248369174d03f604e834501fa07f43819459033103f604e834503fa01ac02783670702040c31b80fd06fe12d42588159139a47ac4e7406b894a0414281818900d5041608290ad02fd0d9e04e89c2868b0a740ab80010c7a031c1b38369068a2e9c5e28fe316c90d9e04e86e2868b42740a887f1212a177c3a485490002202411086a710ee14745df81cb27462eec7c880c50c0215749938bbc853b19240abc70103fa51640ab809d03333a3c0d6909d0fe21d242a48199220620245da4199914e2df45c686370a420dfa0abc1fd28b207f41c0810301fa11fc4ec89c910a64fac075c63706fd02763ea867f1fc61f5433f892d0fb242743f987430a1e19fc3ea8367062215d400087c304221f741c18c6b02ae17fc14e82911ad24c7c0bc84ed16321aec0898231068a20843f382b504920274965940b0e22) (ReplayFast.packedGroup 6 0x5a60698063813a037c42d837d02924a6492f928b04620bcc178806305fe4d8466385d1003225fa069c09d01be002410382030df205a423e80d3058a148424e8a6d155a2aa450b837f053623a42ae8a9d105a419a069c6f9013a00240b4847d0406034a0b4c1690df2042c0b4821b813a002410382030b2905ae1dd84ab043505a637c809d01be0024103820302d2293c55689a1155605ac0c6837e82d71a9c9d2824482d3027400482070406063404e800904060dfc7e887f10bbe264c532811784422902069ca650127109c2d380930fca282a049c42714e5013e4ca899124522692004c04f0d320e841be800906e21be4384837f0126027c256409387420df40048424809f00241d083710df21c241be847d0985002606986f9113e00240b5816302d211f404e867705fe013c06a8d86809f02741d088a9012604aa004c09d0df2227c08b809f0e12042c317944b0012034c17f846f003a013c1d4940d09361584445446f813a512c31786771b720084149831f05690bfe08382fe822f0dfc44f80d3028e1c2453086f9013a045c237908d14c9134e063849314b1045e2838543156249a42ef87f1259a15dc54c8b67151d034e37c80d3113e045c04f86990215130e2d38a60822f045c44f842587421c2453083710b4d0ede1db8a10822f034c34c811681a7034c1bf83a106e21be4384842514c212b62a784ad17ee0d8e3e9875306c512b61bf89ff20f612b2212c0d3113e1be438480e909a60e841b8859c81a7109444f837f013a0e841b886f90e12512ca04862f23ba06ac069806d09e213cc04e80e90a86141c26185070a862ac454788710bae15dc24991c289e306ac036809d0df2227c1d08709084a4774069862f2812512c1bf837109e213ce0638bcf0bae3b8a278c09d01d2150c28384f1098711bc06385ad09e629642eb85770926130a2d6d0af1d8e11fc43689c489e321ec5588a8f138a175c2bb849309361fcc5a58aa0884b227c1bf86f90e12045c16280e909a6264c2a1842489a70dfc2a180e914e2134c9148ab2884b10949ef92a8858b1274085852114da43dc5274117813a0e848ee8761035606940c18093024a045c1d484f081274ebc14982c5058e024c87c45a98a5e49ea2d3ca650b3b264c504945714a916560c68030813b1c0404e456b94a601ac5d1454d830639fa291c91f00d6260a290c10b1341135e4878919245224a221ac99300d62752122c15511b10276384824509ae10d4384809c89af0914532449d82162aaa1cfc5a10d3d0e263328f5a848b1c2412240898112475a1a8d00320ca00841a882f509ad021604286f284171a64105837e848b0e2448b809d01d209141cf8bb08713245c04e849c84871be4085420b97621e3c4ea409d8e0e02741ad824527ca0df45c5933d10ae148410592bf0712090a290c35b06fa4a2c17993e5001203ec29191f70d2e18fca19819f04921482291d3e5034218fa290c98920ca135a04ec09d0df2042c48b409d922e00c434c8707122e00c403586f906b609149f2837d013a06321cfc98d028e1ab40da822706420ba48b685d5105a03143cf90110f7d0d1633d867511561f9a18dc5211411090e121859d009e1894226847284871e5ca19409da5160a449bd834504861db417d853d0b4216a404e91b3073e0adc15a80e123c102762d285a1013a091c32a908a8487007c66e928b052200440e18183027e0bd412181a709ae0c6c467439f845608a439642458a460e7c384891712d603a4018837d0d321c1c122452194ce14842a38a648a5f05ec3aa8743041110962128a428a471c244b5891727ca03a2290d22914a9034e63380e901a5147628181a889a72c6c0188a1a895b2c740188a1c893b1be423ec0e9021510d60748bf6885f1ab44c992e506fe219c31b44279412151c9ac442594a648a4503441180d6042a207c53b0a56116415884568667041c0278332874b22944b540638522018c84592070f7209321bdc44512a90d160e2801b06890dce00e8015001e50f21aec48b12410c1e78983071eed091666e829125760d3418b86831cfe091445184e103860ad42298882831b0d6c1be93e519ba0a44105834d0d121a541ae82fb08fa06340a190030a5e0c6e124831a86bb0a4495d88a3048a497c06f811919010656287817b27524aa20bfc42f084a2d7a074c6f9013d028e24885e50fea386a04fc0a3176a027c051870701d2304461184910c0e4c9470d40e99756031c066c49102fd028e06680e901460336383809f019a44ec2918be0819b027c383806b06ca03341b480c7032a1f5c0da806b06ba2c444a08105076e2c5c2868bcd16110d760358ad9125e1fb41db8adb0a1a2f3456b419580d626cc4d7417d9d3e0c14750409f8df21c1c04f8bb70a9201ac018809f02fa06540748031110a4f2c2868bd4832b2c7c5788b211282469c2078b0882fb027c018817d035e065461289e304721a645ca419597fe00c4442861506e627d20bec06b15e22c8430a89b6813f06540be809f06ba44ec353895f04062d9c5d4850d0ce5027e0be835d02fa0d940d7913b16fa08e404f417d86f601ac1d28ae3006201ac0be80c700d6152456b840fa0da15da1eac5ed0ca90e960358ae3006201ac4428615135a0dce28693ca86cb1a64018419596ea065489d8b62853b1a9c28786728473)) (q (ReplayFast.packedGroup 6 0x187e47780308c3b4f9c018461ba11600c230bc87f0061185694c80308c27497c0184611a67a00c2307d2b300610e9e1d38030873b0e7401845e5929e00c22e8c947006116de93780308b5b3f940184327864e00c22d5c6130061169e3088030855f0abc01842b1856200c2114c229006108c6118803085670acc018436186c200c2151c2a300610a9e153803085570aac01840e181c200c2154c2a900610a96152803085430a840184295852a00c2149c2930061036606c8030844f089c018459d8c1e00c22cac61d00610ae615c80308a9b1884018422b845600c2290c617006108ce1198030856b0ad401840d581aa00c206dc0db00610a5e14b803089ef188c01840df81be00c20a6c14d006113ce7f1803089e350fc01043518212030a177c2ef149d004e0098350829b004c0a6424180260902276c0132851137600984ec8987004c39e44ad8026233224ec01311910406009810082ef004c0bb41978026065a23ec01316a105be009816e88df004c955442f80264612213c0132891109600991b287eb004ca1d43c380264e821dbc01321d90ea60099334874f004c6dc40bb802602ea1d0c01320c907c600981f08737004c323437d802642d21b7c01321f10db6009868682cb004c0b2416d802605b21b2c01321a90d8e009900286b7004c40b434780264012193c0130c3d0c6e00985aa8043004c01043098efa0c5c3b4418180260602162c0070dae1c2a15ec2bd00610a461488030848b0c040854243818e4d045e241c5868e0c8c19389ca82fb2bcc0008a1080c3004c28084fd00c24194809802081bb30bc6168c3f09123132005c2c5001500ee2a681a6801700241b782a906d60c44121830906220bac009831b048615c401d800906de0abc154836b0622001c36d93a70b4247840af820f048a01bc0e281c321f20a140d39423030e09bc06e800b1441057e1b1815f02f90c6e01d800906de0abc1888007063608341ad83630992057c24b8ea086c739bc73883031ccd0d6e18882ea8637090c004836f05520dac188830985d610720abc0090611002e003800100162d245a3815716810c263c98a2085d716ec9e3403b80260c44162800d028e00241b782af05520dac00382430ac616ec9d393c723c2107421082eb0dd601bc832803b050a331c137800b1456203451642eb870a0daa005c0070002002c5a442c580120dac003870b0b761cfa15dca570646288215bc97912ed002e000800b19d62ae2122c00906d60e14121c00704730024385422586222902110c2c10255086e26e8560841736bc1848ce6840f186c01842039fa243744444201856e00c20fece3f1daa3b6c3898eb483271a9c43e415587d638ba00fc155032500769df870a8027004c004c0090061006615d80308027004c00f801d003222dc0008d86819b2a4c2be409f896a102204ec36d223100c64c08b6f03fa027451a800116ca00c404f870116e61be41d38b7512a2080c38380c7019a2da410083c302921c7c3ef41fd83fa28d40008b650e022dcc035821a83fb28d4000836516c9027e51a800116ca1be4380809e813b027451a80010df22d9204ec09d146a00045b28031040d02761038a3500022d941b28b7512a22d6c3488b73146a00045b2809f00d607f444b809d0e0e031c0668b690402213c1e1874083fb1a445b98a3500022d944a881fd0406081c105821b96b60276560809d1381082e51a800116ca0d94103c98116dd07e62458225073503a607480ea831b30d40008a9482d30004548411781ae105c31d41059572000450240fd81fa3d9c7b6865b1edd03f607e86650cbe3dc207ec1f91ed103ae17586630cd23f1a074c6610cd63f12051c2c304c102760d7823880c7143c286899880131c1c38080a300c6027407e8a650012027403180fd0622290404e806301fa03a421780e900121be404e806301fa0d6c5398869132a0fd407540e9813a500c031c06301471be40048093800e1dc4530406380120d6c0748a6500121be41ad80e9012600241ad80e914aa031c03181bb1411018e04e820300121be41ad80e914ce018c2698a5925861fc484a938e80c7025c5b3919914b6041452e4009813a1c5c004404f94de1244535400981460274004820717ee045c0518063013a0024103804f04061be44498bf911220d8a08bc0a3013a00241038bf701460274004820715be031c02781af02d20df494582f117160a44004809d0406081c05189d500c6224c0c686a717b623145d98b33022e1a641bf4117898a045c3e78bcf1ac22f920c6c009013a081c05186f917f105a602780a30485045e24785d71a45034e31a879c8147013c0188699009e086c074404f809e0274004820714c1013e031809d0012080c05186f9009e29c450d8ab3156e2a5a027c547009e143c0698547009e143c98687f1212a1fbc08b88e909ee29ba08bc50f261a1fc484a8a99156234a453940d394160edc50c40a394ca027437c806301a60df45c58a6725160bc4148886714b6031c0bb8bb30fda18c45108a5d014635842eb8a5881a702740048207040606341bf8fd10fe2177c08b899280c702740048203040e034c110806302d2082a031c22101a6018c074422181a6027400482070406088455489a11556285c0318a6d0d5a1be455691c706f20a6c3ac8a9d10864ec2110c6f90636) (q (ReplayFast.packedGroup 6 0xaa400482070393001c1b583670a2d065e031800700120724616848f018e0c4400381968393018c027847f000e00240e480c7090a46a461f41c980c60c440038009032f1bd40858a7c80c70604154804f00121b5c1b5836708fe0acc003816b0906065c08391e300c6196c2cc4197870e29e404e8a1282d71654004817d013a2eea027c47f0566002431881c902d619140cb822d04aa0d8427b81ed04ce247c083804f025d099e000806b180230ec89d817c809f124c0278a8514ee2a6418e8099113109560b58645026d091649a8493127908b60cb8009039205ac23f8311044a042c003836b031a29f4209809d08e6145a112c007001213dc0c641978392024c0b58645182505ae0e4819702d6080e33a80c683f3000452e41ed840e031a0b5c00903da05a632b8491091605a40b541ed800e06343b884851539065e0e48595000e13dc11c4117800e065c04e8117091624e20e4c643030106660038abb013a2d220cbc977091625d20c0c6d7026f002c021412d825a121409b416b9ff2122c6194137800e2c4c04e8c3e825b001c586809d1869045e003893b12ee027609686ed0dfa18cc0968181022e00041c68043032e299c9148137013a151426982bb02d6296a0c0c12d0c66045c0008199030248a20ccc0010dda299a0cbc633022e0cbc0eb800109ae150c3488968825b045c197812c82b7001c49141178002072453281ed0dea258c00081c914ca07b435c8007071a0ce44328043018e045c1b886eb277e18c452e848b1c361fbc3f8819b0bbe1c6452f882b0c96203428d86ab0d52180c30384d102b6065a08bc0c712c600040e48a6503da1ae4003838d0672151c021811714420aec16e9209215607e49b4875114be297427481ad0332206c96b41178002031c003838d067207245328547122e258c08b81ed0dbe297c283882b0c9620349b4851f028e19a451f86c483db001c1c683390002426453341c986c2258a08bc1170002297c31980010086080c4c9411792c618cc08b894500860c9404e894a822f251408b83710e3243c20cbccc107a611a2096c38d06d5045e021850f02f60c9492a40fd80022692074c0950751018e16b834105b5010e00480630085037626f840480c70004112404386222dfa018c0290439007e24b8a56802b00240188043007a00540ff84af0259005608b801504aa00c402586910086317c02380110abe065c00f83110dae104422d845f08fe102c06380dd09de018c4d0822906b1018e20880630ff61ec42b580e913320cac52340e988221fbc3fd819b0f62330431a851281bb03f453e8a7914ea07ec77a8b44803f00c40088047002a065c08b825500961a440218c5f018e007c000806b01ba03f44f58c4f185a30fc4f9815307a218d40748b4903922b42074c001045a09145cc401f94ae03a400a82550062012c0218c5f0d22045c02380c7085200440cb84ef05de07b4349857718be099c23789a5133a267c31a801e8aef291c2eb8a1e88df099c23790a115362a2451586350f8107b6025804318be005406382670dde08b42bb8a4d133e07b4195457784ce2d143fd87b1003e144c31a856b933a0cac52545138ad60cac4d2401f968a1fcc3a187f10bbe1fbc0cd855f0cde180422f840b24d2134400f934b1331007e66083f1133a007c52542ef802a09540188691008e031c074811715462a2c2eb8a2d0dde08b44d082ef149e0c9474644ef85ba144c2bb40e9802a0954018804b0086317c3488117008e031c2148267002203a42778a7d05ba15de1148a2c89df012c0218c5f002a031c277842904ce157c28980fd14ea07ec5a283d123a620ea289c04b0086317c277855f05ba13dc114845f145628c430e840b0a86228451144ef94f20b741148a2881d30954063869118be19c40748693032e11bc31a8a4b133a428454d446f8ad626948508aa68853099c19c8823219220640cd8b45154e2a6c54486350aee144c660435984ce2a745458a2d01d21f02133c267153a122454542678926122c5434117802a0954018804b085103a65568635153900c600a825501d212ac2af80150ae613dc3118031022e031c2998415085e457c32a80d684ab13bc38540e981d215cc2af84f701be1a4c22f845b0a66105420b842f22720db4649828308de04a408f83aa80c7018c2bf41ed80c64e6a0dfc42f03d906062a18a5e81fb0efc0358c4681d706fc149939681d340d400a88e30d221c2a06bc0fd01d2199c07540158ae612c408185950c3e037c33f812f01ae00540408099085e189c81a814b04ce403a02fc05f201d035e2ca80df0c3e1c6c18880190526040c25880df0296165418880190cfe0d64163849c802b12c400a801b01ae09540c0812f0aba19da33fc043007a04ba33bc09920691996004836b054225ea32fc2930185196e0988cdf025d192e9928fd0878301940104031878200c2009c0130061103e20780308c934a2c0184241848200c2276c4ed00610e061c0803086f70dec01840b1816200c21b9c37300610d661ac80308987130c0184101820200c227cc4f90061191e9b080308c7f215c018463da60a00c20bbc177006118de3df803088fb11f4018462f8f2a00c2145c28b00610cce1998030829f053c01846298f7200c2311d365006110a621480308c431b9c018414b829600c21a2c3450061) (ReplayFast.packedGroup 6 0x45437e839f0bea34646798cfb1a6632ca027c56f0542060c266800b0a0a191433e847105ad01360238085001201bc04880930452008437e804f0099024e042800b001202ba048c101010a09b4276828501224a4405a804c80df011c188809304da0a140488e7f00dd02be14282b90122008437e829706d5024e37a8047010a195c00583110086001c00486fd06d60a4431e8e7f0c1e08a49ee8021074202bc0d581a5013609ec0bc8501012619e440386810d120d5c8f787ad03fa02e405e8e771cda34cc73440bd83d20c1475d8d331da102e672983051cad024e1b5867d05ae0b5423f80ed017a0dc41a1853f012615042be87ef0fe2405c84a81df06ea384c18c40af81d2021401081eb1c6a05d436686890976212c33e406f810a0c4401080090dfa0dac1d0804d0016010c00380d504da03640af80af097605d433e8689039d013600486fd06d60a5c003856f0c8a106c08685ad1b02030c8ca83430a0613ec05c821b03490076023800b001200741508229009a021428c800902921bb41b586e9074201ba026c5c3022605240f686910d1201320f6c0430392132473b8e79118639b20a4c6d50e69044e1888007019a05ca00ec047000e002400e8149019b1a44066836a803b010c023815f0622001c004808503d632440898767098212fc00e856f08261864276844b027a14fc2b186d10e1507aea26809b030638d4475401d808e010c0af800b000e0024215862108b60dac00e84be83d33ac41828eae8393010c0038001013a285c4c890a10dc106866808cfd060a334a0a4c043062205cc0af409f813e05247a88f47060a3a120a4c14902960c1474386591d05052e7a786591ea505267a486591e89027e04f865d0cce3a5c7c083051f2d027e7ca809f060a3a543308e98813f3dfc3308f82808f1b540048007013e0dac02380cd8dbe1c2a023c00906d60a44003820f041a025418888f7019a069c18b81490c0a0e84023828482930024003820d041e025418888f7019a069c0a38093101a052a066c00906d60a4404f8007041e0834005831103060e9c73f863d04520e84302870a813f0024003820f041a025402186f5050a0a8413682290dfa0dac04f8503030606740c3807d00420f0c17f814908fe23748bd814b01262a4c066880d0fe21fcc0ac87db212a13444c58e1310e1052e370809d177d027e1888009000e08341078095050a08a40d394050b860a8425c800b06d6052c71a8175013e1a240d08c9304824bf20d0d3ab196e0c6a0a5c00906d60cbc1888095050a08a40d394050b8609b415084b90cae063c128800b002e070c0b1869f073e1a0433282cd0596052c7c98235237e0f8c97e81c90342326c6578cab194a1af463e41c99bbe35e4665860d1b2506860d080a705121e2c3bf82e3197a321c46f8d8a834335f46b882ad1909065e003843481430f940504181834208420b5c3650dd5056e766813786063b5208bc3eb0b6210b2064c0c91f95044e00382b7013a091428b410f940a0274512400b801613dc2ca813680c71124821404f87420daa005c181040e00241b581810622002c33d82070a421a0c4258345278e013c1578043067e186c2e98fcd05f6050c807820b1a79002e0c0867b0302081c32b800b009e0aa415782b3000e00241b5832f00c608d40878113041a068406881171c8a3bfc78787eb04e61c3a08bc26905c61e0c3bf90230f16084c79f87eb1ca1044e157804f0ece010a087c0431e0a3d0c1818f4c80c70abc0278c6100850136236836a801f0264624400b809a002c36b8311000e002400780dd070617fc73f400f8012003a026c00b009e0aa415780430012044c1c181c100de0b1433d8766801f435c1b5400b8dae0aa4004800b001e018c1b583830099018e0e0836a809b01bc162400f801e07ac00781e503d2002c36b8573055200241b583570a6a1aec026400f8dae0aa4004836b0706045c8d7400b8dae00241b5831126f61b5c2b982a90086001c004838303820d24005859d022e31ac8d78731021e042420f853f0ac2003c031804c822f010c00581e90cea0b62089c6d701bb00241b540638b42484a007c4c700120dac0e083830ae60aa4188800f030a018c2948357009a0bd473f404d8a420be41a2400f8a421674004836b03820e0c1548311000e1fdc2ff85030316003c02685291cfe0d5a026c1c1070615cc1db864105b2145480080dd0099003e24f83830012107c00780bd098620a442e4063893e14842ce81c1070615cc154831128d20614084841f076e168445d8c930a6a4dec1ab404f82b607240cb809d00c600240278113022e24dc2ca893c8227072403180070a46013c0cb800100c60d740318595032e0004492404f80c6013c23f82a9000e00240b58fdf02260b649c48383074a081c1b5416b8392065c04e8063009e05ac1228495126d05ae0b581c9832e0274031804f08fe00240e481ed1fbe1b0a0f6c15b0906065c00080631241056e0cb800100c6056a0e4c063032e001c0e4800112450726004848d09d5065e031812d80122582031c04f0622001c0048063025a08940cb8a7d06d64edc085419780c604b4112804f0552002404e81c8825b018c0278007001210840cb8001013a07b40638485091e04b40818a9d20162a2a096c47f000e04b48d48b0483db065c04e8063009e))))) (q (q (q (ReplayFast.packedGroup 6 0x7a2087d1d31229032626f8172805f00bc0644015841a00541084105830a08bc0fa40dd841a1da2066cf5916f63d7a04ec705113501f603e8e2d1f720fc47de407d80fa38ac1f98fba80fb0fb40aa4043808619a41c440439f5a199c7ac40379eba3ecc3308fb6806747548aa9034803b28bc0358b56800f0024003807d0039002e160812e800f0c44003871b0015001e019807d006e001c1068ea880171b5406e8291006601f401b8007041a002c021826d1d51010e0038043006601f4106809c808700cc0e28042813b3af476c8edb1c7e3ad43658ed4806f06640878105013a00dc4de407d80661b5403e80dd03820c44208800718d60a441c181891cfe0d5c35281970bd2143c3398a6480fb03348a6807c819b1b5406e407d800e1b54385831100fa062406e8e7f0522107203ec0070daa00cc63580dc80671b54188800702ee000406e8033082201ac7ea8976806700cc36a817700022f140bb81ed00fa18ac066804319d61ada066c007019901f60bb8001000e2f040bb80010dea07ac188809700fa140c27d84ff07b600749518397165107ae0008bc7000207aa0f6c23702ef295c0bb86d501ba390c01641eb8d4e118433941df820600b20ecc67d018d06960d281b513ed06962338a0c834316d4218860b205e033a0c0c13d03a905de000809d1411024e06d809282e345c424e83c1095902fe05f901482bb109c1d5412d881a18d42428dff21c102f63448695201e0f8418d40b784f63122056c0c713ce12144f24089870a0c4435c80ad0f2215c4148864906a60bcc29b80b703b208cc04483330c260b4c1d382472845022618886b90c5e002404440b780120e1418881770d7218bc044c6f7041d021e02783210229016636786be809f23447b940479c1e391c7ae8f5b1cb622b47ab40358bf217b41004033925e02744b0402d92ae04b2002c02d04760014016871b098e00d4002802d008e131c8ea84cd09da037c223871b06220024210803300b20174043804f04221c1449580c6809f14dc29a85330a4a344c6788cb119f2346c680825b0b11011e002802d098e47542998525226e11741ff84a70476002427e81a7008d00b601686c1000a131c2e284cb044e1a7a023c211098e00148ea84fb080e12a42228cf91a2e230c68d402d800a012c26391d50a66132c26684fd0a4a00b4003831100860024136800b226e11741ff804706c20bf40ba81a704220682023c005098e00b418885c527b500b600284c723aa14cc266804f005a13dc31d84ed01121a4c953402d800a171426584c7009e4754004802d06be24ac0238392805b00142e284cb098e1a7c18f802c809f131c00285c50996013c05b869e809f013c05bc31f000a131c8ea84470059013e263800523aa0ffc223871b029e013a023c84b09f100d61af802c800b02dc18f800503be02da002c0b7062a0c4418083e5099a05c4023800503020694158805919ca36ec6e28da71b3a330c6e480350cce16bc13a87730bce02f43bb878b1aa61cec3bf82ed05c2063c000815c808f02dc023802c83d31dcc0288b850ef5077e1888d84808f011c40f41a581060e9a0c0c0b7005b0c4401640b7865a05c401e80b7099a170c9ee88e71f321b4c0108293003105c627d8404816f002427d840524ce13ec2008125254e08ac04d93dd0dfa031c37f82111a3633e43338d16808f14cc292804708be13dc26384cb274e05c400481df094e12ac1f284fb09fa0c7c0d280b7080905c600481df094e12ac27d8171030210120b8c1df0956129c2998525008e117c26582a509ee131c9d38009041e084429b8533099a18a43a283510041011e0ef84a7095610841f284cd09fa13b40b880870f46069c004820f0546001413682b1098e13340ea82271b9236ec2da8047101e40a41da802b191d011e2f380090c1636143e6804682e309b400481df094e12ac1088d06816f08446878421098e133401e81711a2e334c2d88035076a1ed43c581e9056202dc02c8d1b000a1dcc65841e98a66149422f800b1a0d077e299852508ae0ac422c41cf93722692088c3df022211da0e4c9a71489058e1bf8b9682b700e402081aa8293269c5bf4115934e1c1c5bf411382060eaa086c545259d040600485e481d304648c640d98d060c6a05ec25f0bb502e61a2814c816b038404940af858e19f2049c2290579024627b845a810b0e841aa404fa7560db2026cbc100d6295a023c97700d6246a01bc1af0a9238dc021401d8622011c01b804d003a39fc18b931c809b002402781c90d220dac36f804c809f001c004803700861b541b5870b009e265c53e90a10dbe0efa027c36b000e013c28b89eb24e21b7c623404f86d6010c02789ab19d61b7c4f4404f810a010a01bc043001200dc36a86f5009a013c3b8806f010b1f2c0a8909d268e0dd2037c0091395013e003899714fa2a0c14e8a80809b001c000809d0a2e264418c829d143500de023804d009e09fc26681830086069409f806f1926513421581470352476c00d86f50cae09440058311000e00242fa85050daa0dac1978085054e4a4421084990cfa1d9c82b809102b60ee401b880d07d2042c55686dd155502467558ea50b6a3a6c14780ab1ca90216005863c80df33bc681830319fd013e0268047030606940b181a923b6513400d80850cae0c442e1827b009e) (ReplayFast.packedGroup 6 0xdc10693dd01ba00ec02740dd833a0c5c080850481671c1405980dd01d2056c0d581a901ca060c0b740e98012046407481b081bb002438281050232084205ec0bd0dea0454004838b03a902f606e80bd022707dc01640bd803a037412282c5017a044c15586750416071416a826b0005044e0c292110332044c62c81031f92068a089c0290332061490883ab03e60afc13f815704ae0dbc94840dd8dea1bf406e8411003a1c1408a810502260664300800914ae2994439801f072a1ea43d587af214642548648137152a20f4556411380120844081841101b603542178113028e156c1ad837114ae299400f83950f521ebc85190c9026e2ab44d08c210b4504de9ce93551349044e823804e820b037408a80bd068e162c7e4811320e503760048705022a083406e82c5017a41d415d830300ad02f6162824503320a2433a81c505aa16cc13592df254a412200ec0090e0a0454210859506ba066401480e10522007410881c5048a0b1413580bd01ba05cc83a84cf05760ee426f813681bb002406e40bd82ba41cc17b815e803b0d742ca819901c200a414880bd0306133400b86fd0e0a1bd41078411037a057400e827f057e041200ec5732546002443981d704de0074518909703dd083e00486fd0e0a083c0e28245058a09ac3b180090dea045413f82bf03ab0d3c1a440bd822a0d742ca819900520a4414a84ed017a0d0c123827e817b00240c3930305ee02f40ea804e86eb002452b40038b66412440088030f161d7464a800322e90d2e161802885d70d2c9e482eb00510dce0048a7700d606321b5c00917750d9e0c3880a82c3060c0b081a68673002419c40cd9eca38441f88f60800f001c0664043800e010a06ec00701b9011e0038046810f001c0434035800e00d205ac007016902e600380b8810b001c042428b800e0a2a1b2c0070c5d0d8600385b686bb001c30b4359800e2d72009c00700250536003814c86af001c3244355800e0e021a9c00706f50d460038372869b001c4634279800e09e2138c00704e1053e003814e8693001c3b24347800e1da21a1c0070b010d0600385c6867f001c2124333800e1852196c007269d013e003804e8657001c2984101800e0402192c007068d0c7e0038dbe863b001c7254315800e3cba188c0071e2d0c3e0038f9e8613001c7304307800e3e1a182c0071f350bf60038f5685f7001c76f42f9800e3e9a177c0071e590bb60038faa85cf001c7d842e5800e3d7a170c0071c510b6e0038fb485ab001c77342c5800e3a8a15ec0071ce50aee0038eca8573001c7bc42b7800e3e7215ac0071a090ace0038c8c855f001c1a942ad800e387a154c0071c490a9e0038f5a8543001c7c5429d800e3c8a147c0071eb10a260038e4084db001c78a4265800e3aca12dc0071e5109560038e04848b001c75f4241800e37ca11bc0071f1108be0038e46845b001c707422b800e398a112c0071c75088e0038354843f001c1a64215800e3ce2105c0071d6d081e0038f3a8403001c79a41fd800e397a0fac0071e9507b60038e1883d7001c7c241d9800e392206bc0d703b104e600382b481e7001c7d64093800e3b8203dc007056a1134100402787ba009a03cc6b114a9019e00383071d21015e0038ed280a7001c6834037800e0c22015c00709ee0802005c009001617ca014c007040100661f2842a8017001c00c8037001500660038fb300523cc403d82c30032049c7d78f5d0cd6002e00580c68053001c0148e651eba3ecc09c825f10221dfc01580191dca049c029402b800e3b940038fb30056389c7ae80291cca04e4408877f04be04a4029c2231f5d00ae0038f5d0052399409c876f0e6e1c9c12f805700da3b940158e4d025e0af405293ff0c72087c07983e51f52063c0eb9037095e07b2015c007005239940938faf042a19ac1f98e93061e33dc78c4029800e07ac003807b023200647d78f5d00160b244598fb68017001c7ae80070126019c0fa80530052002c73280071c4e01447d48faf07da00ac32b8fb3081219f413b8079059a0b0c32187231f423cf45aa87330156081c1bb80f28017001c0fa809300a607f400541f5800e019c7d480931c4e3ecc33c8f5d1f6e1af473281eb82423b92033c0070126389c1058053005207d46e5822500d2019c115822d1e3207ac100422da01e4752115c0071172082a112c045198e093c33e8597096a0f22105c09300a6082c005c00700160062105c00703ea12d481b82bc8127001c04981291dc9024e33e800700a60b0c472801880a7001c79880531c4e3ecc7ae825f0b96195c3dd809280a7001c029825d1eb9014e32b800700a641447ae4029800e00a47d9407b800e3b92014c00700f60af447280071c4e001c03d8f1900523d7412886570f8e45d203dc0071eba195c03d8e2704f63cc47d98d330127399408e8ee480f7001c11580931eba09440fa865700f60b9c3c18805044a3eca03dc007012607d47c68007044e045411582510cae0c947d9820b00f508962ee820b800e0f941f883c91f51081e17292ff00f107f608c8ee483d7001c0148faf0cae3ecc33e83f30b6609940f541f5800e3ecc0038f5d01be006425886570cfa0b247328d3303d507b6003800911e907ae1618f3083d3001c31641c5800e3b8a0ccc0070579065e003801882ef113c9b941558156)) (q (ReplayFast.packedGroup 6 0x26405e4351877a02f2041c08301790c9e1ed80bc86170f6405e42ff8e960daa14ec94500dd09fe13f81ee85170d1c000899c85130dec0008a9881fb03f4147427d92960e020e9c37f000221920aec6ad03a5046e1488222801f1524000811b051200e413e81af10de031c01682ff0c621914320829d05160d14241859310c615f407680bd0fde12d40cd888f05d64384352829106e20f3c15783510c8e05740e1800f06150a2e08d80c7051600b217fc11b051209f443781af0072152400082ff04fa046c193829d005a031c2a4828b068a120c9d681af081a120c8e780ed0b590d16000836a864f00b408d828904fa21bc0d780390a92000408382eb06e216b217fc37105d71e141c0429d80020c92144c46b02371a4436f8657023509f62ba804c82fb00041b9817c84d302f4259802c809b000402683e0812b025401640438086002a131c84b018d052e7ca814b0cba199c7cb412f825e00b212fc291208d093e01f8221049e1a441e3825f052600a212fc35504be23c40cc425f81323aa40ab424f8d22008a110c69123a9086e02583a102ed079e37e85d7018d078e0f181e6840b08840ea41e783ca079c1ad41f986de122c14441bf80da04aa01cca65000200e20ddc2050059000e14a8002823715d411c41038792098c14e82a6815f0a94057408589be3f0a03ec1f90649010611985210051006e18d83630375000e09c802d000604941f44003803600d403e82d7005a167c2d28029068a031c09c847d0be2466c02081231892094437b81690005010603e802d026600d401485f12336006c62e82d70b3e16941a280c70272035406d847d0ae201040428169041a03440818021048e0d9c0ab8d8f04d234ea081c0170306517412740858dee006a03ec01b027200b401483eb0bde00d437582cb027209f412f401b805a006c01a813907da0e9a00dc0290b4a167c00b8011099a0c9c2ce801b074201f41fd905280fb00a42f7801b002e00441d082af010a0bc42cf85a5064e167411c855705d5006e01481390b3e1694193859d005a004400d8035043614ac0df810303d20d3c16c811b0472155c1af807c8207004400b8189020608e210dc4cd005217bc2f8821b03d215cc949421b805204e42ce859f0b4a0c9c016803505b2046c08c85870471010601680290bde00d42d2859f0272010417f80170036133409e813f010a086c0df83ab20a60d1419383fb8ada08e20dfc3eb02460b640df81e887571694014859f02720bfc193834507f6086c00b80410bde04fc042813b005a00d411c810303d20d3c16c811b00f9040e08181ff0755086e014813905fe04f42f784cd0be215c429f859f0b4a110419386f704350fee26d835e85ff00d409c8041005a0bfc16b83a7193e091c1f143ed993e0fa2001cec11dde3bac75c80031d4d0fae2d58c5887d30a141f1c27102ad0f86504800104d509fe0008990820b09fc082407d80fa06721efc54323210b96172800a87af1a2418d43d3864205221c9c39302f9063620280bc82d305a40c68485062f0c5c0008a9c85df1b9411c42ed8cce002a172c2ed05ca199c16d4241848207141f882fa845b08b417782a6879b0a0c0ab434d833216ec1e04131826200b2162c67b047109ce7ff802c825704ac0164221844200b212fc25f0246099613c815684bf055c122825f0bfa0b1212fc24502ae002c1398241024a024c33480c70cfa0714162825f0f6e0992139c24502ae09cc02b429d869a0c52131c27504c60a721e4c2a103ea097c12d42ef87e20bf2162d3ef05890bb632e8659054d0b8617082ed07e20b6a12ac25505de0fc418a43c3896a02f21d5c3ab09e100ce6f680328783066490c8138877f0f5c05e41eb869e07aa109c0c50c7d00be10985b90eba00bc3c083fa87730d0c0008a12802b266c00082ba8013002400a4149801205220d2c009034902b600480ac839300240e4417d801205f21dac0090a2d05a6004816884cf0024133401f8012007a121c00904850636004818c8633002418c41fb801207ea1a7c009069d078600481e0875300243bc43a5801220e21cfc0090aa50e5e004887287270024419438d801217fa1c5c00918d50e2600492e2870f00241e6420d801208321c0c009178d0dfe00488b486f7002461d437980122bca1b7c00914f10d760048c3c868f00244f3434380122bd2192c00917790c5e0048c3e8607002462542f7801227a215dc00913c90a3e00489f08513002453e428180122dfa135c00915a908460048af6841f002457f41f780122b2a0f7c009135507a6004838a83af00245e041d584ae0a040ab41bb85e602120d8c6410cf9001626380052069025e04b80bc834707a40cec4090179064e0dd901a810f050c09d80868137026c05e416fa2aa02f20afc74902a6445c2a5415d811e46c20add27b0b521d4c1f685df083104de2a88485063d04161378156820300242448481186d03a633d81e8809b00240264079801201e2072c607001502f64dd80bc81bb471c1bc8192817b00245dc403b844e0a1201cc009178900de147822d07da0bf200ec01d0e0a045405e8291027200a429086750b3a00ec64f8c5900720e8416b82d9070602cc06e8249006d037606c8324816700242e6403b801202f414880290cea148409c801d0e0a1bf408a8d9101660b5c16c85990706) (ReplayFast.packedGroup 6 0x2ac79b8291069e07a47b141678f061dfc8118733043a396407a80ab1dfe0a441a781e91e3900de000826d006e41a401841598df6003a0a8c00f0216003c0a883df068a003c0a883df079205642254161818e003c0008347105e1bdc14741598d82031c11380030b1e03920a8c1510076112a0a8c159011600e40a8800f1bda03ec036807f02c21c1406386070016481c158800306f9056601681590132112a0b0c00106f2005411e8bd882b300b4036813101da114c0a8800f1bda03ec0ac807f001e37b4000816117b20d74240809282c300040b081670a5e465a0b3c0010576139c1454161868616341bc4159884e0e9c06d802c82a31e2400740fb81f6003c1ef82ff001e05441e480c701ca042a0a8c00f01f60f7c0ff86ff073e00e41e480c70dee0f2c000832508fe18040ef8d6902a201e41c481b50d92078441684c503220bfa0a8c3c907be155c2dd815108661a6c001862482a309a41ef88bf0432106a085c6ff007103ee00781df03fe04c40ee80d501b610ba059c38306ad02c61b7845481171bfc00740898dee003a035c29100f10136382800f809a003c000808a809b054403580970166054400081d7009a06bc044870d001e153c08580391fa20bac1b883810d4e1fc484a85071b5a069c1488179030e464c05880ed080d02ce03c810b00720004007879903ad022e14089d703ad02260078147078e0eb40358151012e10440078507016501fe04a844a80d70004007810b0072142464e828108da01ac0078fd10fe21d24085803902b201fc0629257011101fe0a8807f01f60254045863680ff01ac06381570bae01fc13c40b382b2042c01c81470db2022603c80890471022e0a8816108da003c284810b00720a4c148802100f2061ca3886d880ff11b403580c70926003c2848fd102a205641c387f3228201b40cf807f011604741fc817f079e1412035c46d001e14240858039193a04540a8815902fa0474045806b016601fc0cf8167070e05fc0d482912546065c33a82d68353003c284810b00724f2c03c417d801e14240858039193a0454236815102c205a40be8021030e03fc0d3814723d60bfc06f83e5025d05a637a80f90526035409782c5032d059e0a88095007505660a8827502ce05640b4809502ad05fe26685330a6e197c010417d84620fa207dc0fb02a105a607c80d50255059e0c3807f03510566a25802102ce022c0d5410b8dda1a4c007800102160564140410b82162034007415182a20a720b1c4f300f1003e2368001001e000443081b50a9205a437a86fd00721ab40b181b324ae05f4a228565261a15f4271817e82fb05f489d828883671bf401c86ad036a0cbc2a4806b0aca00043a387490e9e1fc441b930d0afa4e5427184d5084605f41c982ea82d30654063832f0a92058c0d987490fe221e42be810d02d2099c329841c8367058c35680c7065e152489281470366138429386c7106a43242be810d08fe05a41338107235506ce0b186ad0d82031c2a481b300164e0c36485bd0a1a20d497090c90afa10740b441b38d820004121400f80f2003c4304163801e01e49e5850d06de3e3c4274151831e11b4035820d089611b484e87f10e9201ac2a4800102a201e40d2836903a203140b181b3044e0a020d9c50f033218049c281958d2200e20b1c46d00d642743f88749000205440d2912910c10546236818f00d6083484e87f10e92003c0a88153057a072c109817282a3065401c846d001e01ac2878001042206bc901815102c50656236818f00d60834148820b001e091415a8251213a1fc484a87ef0a9215940008195042206bc34581b325f1065684e87f10e92143c035800102a64dd464e81cb042607da0b1c46d213a1fc43a4818f00d60834000869303ee058c0a981cd018a1524345819501da06fa236c00103ad0c1e1b3830688cf0c2c05e433f808a0cfa230c445117d114e0838130889b00a42298138864f0c9c47680bc889709d40ab444191da02821ecc3d9018d09d612281c504ea015a21ac67b018d0d061a0821f00f110b62ca88d688570dfc12780bc87370e6c23a4135882604d2214c0df0121109e01f83a6883b041c20e44258616141220fc1e90bc110761df835b08f5106e0ff81df01b604aa208c3c3033910261e180c6880f08c411384c2860f037c016418d860e07b415083f1031910160dd83df0f11100e04a81a88803025c09943ff812a06aa1fec30b06fd0fee097802d03be08321f6c3db020e04ba1f5c3bf017904d61df8476805b04d40164133826600b21b3c36700590d6e1ad802c811f023c01643c3878600b204cc0990059020e041802c812f025c01640df81be00b21f2c4b100590f7e257802c87b7126c01643d9894a00b21e5c4a300590486090802c824f049c0164119823200b21e4c4b70059047e08f802c825304a40164125824a00b2046c08d0059041e083802c83ff07fc0164081810200b207fc0ff005903de07b802c81ab035401640db81b600b2091c123005901fe03f802c8117022c01640f981f200b208ec11d005902a627f80a8878f141c1ef40598d0201621e2c4f7270d0ef627b863a87770f941e243ab87ca0f2a1d3c3e5078d02f620380bc86ff100405e437b880602f21b9c3ff01790dbe1dd80bc86cf12ac05e435b894202f2047c08f01790d561fe80bc8133))) (q (q (ReplayFast.packedGroup 6 0x24183401b89ee10a405a83aa801b005c006868f0d22003c37688f7005614cc296853b0826105c018855f09ee08a40108183003500ae348855f09ee0ef422b80e109da0eac0c1809b034d003606f800c8037141405480d6801b003c1e28091077a1ecc0b9800d009214cc296841500420db400c81830849005e00081c9001e1bb42af84f702ae005c00d83c50122456c3d9800d0e360124010802b027e00d4005401b8002005c070940502ae0724376855f09ee1a4436792a7061a0604005802b220200d200bc0010392003c00b804d01221c6c00d404da54e00c600784f70056035c011c2c30209005e06f800f01221c6c027400f800213dc00780230392005c0ab86fd018e00c411d88e70146027a01ac03506560b0c13740358002031c0fd865906460a8200bc0170063037c27b8198802f00040e48023001e157c27b82a30b86005c114836707ca031c01886910756117c902852d082a0db414182c30496324c04f813b004100c604a8129004b000400f8056804713dc06f81968037097c01540178abe13dc299800508bd003e27b80df04be065a000c00112da003a00ac503033e02f2008c2c30205000634c800f0dfe00e437b8025002e03ec000804d018e0044107884d06f1004607d800f02a206ec00b80250dee004413486ff0072005402680230036031c27a856708c600040d7803105120c0c9fc815f02ba0dc43a9807926120a44076812f03720b64158803480631a9c1b58861098a1f3a011c0c709ea118c00081ef05760bdc07e80ad035e00c200dc00f0dee1bfc02680c70072009427a801708c605440dd80fb0002008c0d7801b05760bdc07e80ad0063103426286a701a5008e0638001074a002a00dc015001e00441348025017a0f3c37b86ff009a031c01c84f5002e000400d80e50511006e063829b00f20a440cb824306d603140964015801e00441348025002e118c0a88123002a06640cb91d50dee0ff414a87050caa035a00ac00f0dfe03ec0a8800f0376005c01280390046048c0088083011e047413480010dee0ff400d8079034a1c1406381370029006e148839d003604e405b8b2e802b00041bc801517b20e4c83d4011809a004406385d70002005c012810100b21804231800f02a206ec37b86ff007200c45689141103a19b431a838080b3003c3828151001e161401bc043018d00c60008161057500460ab8227004a003c0a8801102460204046819902720a4c018822702720a1c0cc86010c7e1b4c03a8038806316ec0b288bf08a900460ab8227004a003c01b80730022035406d80308023003c2ab84c7044e000c012801708c603ec2b681390c7e030414980310022071c34d834d0a7e056402c40738c02089c00b8025001e03ec0008073027218fc143807500720d8408086f1069e107a03ac00101f6069403c802509ea003c35686c9105a1e7c19d86f7069d01ce0a8812706be068a01bc157044e18440cc8079018a022c2ea803880631a7445f8455244e0592012c00f0dee005c01283d1001e1c14063848901be15641ef803100f20a4431f839d0c52055c2eb803700e31a641d5403781be0a440cb8601027218a40a78b4d08b2103c0b3840b082e046c8c482f10c62008412680ff05ad00c634c80df001e005c38280c700e2159c0128489006e0f7c01883ab007e04ba038c5970b3615340a64037836a0cbc007855907be0004214845908b600e420586010aaa0e24364831f24e900c607d8151001e06ec00b8705018e009424483df060203b408e803101a201c403a83ad02ae089c01b4031800207bc07e80310eae064a038c00f0e0a031c03886e102a610643f0874f0dfe449401c40718536465c8228070804b009400783df033a0d4406f814f08ce0fd2012c00f0e0a031c1ef8025008501c6000828f08320c0a012c4f7007215542d5854d0c02037c0a88083011e04740078017037603ec2b68025013a01c41d0801b272e0c2c01084cd05e2088c10f86a506e21b2441690170a0a05e490a83e080e313dc01c85550c02003c38280c7000201e40d286ad0d9220b441a90a30e9a44940a380b10dee00c4894830305360842018c00103de193407e402589ee00e42aa860101be03ec0008139050e0a4403c81a50d5a1b2441688350f3e1d3419e912505d2051c1904017801e05440dd829d0d3201f4044800f00020f2c3828107018e00c400b812f01be0fac03a8070802f041c00783cb02a2048c00b808f026a0efc1bf91d526e6066200bc151024609440078705018e041c1e581bb01f6175c055815b0142005c08884870a7214ec2fb865102ce01cc0124167873a046c179831a82b7003c38280c70bae144403680fb000208c409c829100f201cc0ad817b02ce11ec1e783f90f7a1f14474872104120c0a0b3c2c304b102ae2ac920d082645840504031801e1c141e5808902a2055c018806d011a048c04c80ab0ab2104c8ad84590a9a0eaa055c0c701f618fc03c815b069e02aa0adc00f0002083c37083790ad2057408540ab801e00042d483030dfe1ad401c40738002123c1bc8bd90726056a018c00f0e0a031c08383cb000204bc06f83eb006201c605580d08063003c1e58107025e037c38280c7011200040388073006202ae247836a8063055c1138107001e0f2c07d83010002059c16f8f051cba00c43ad873301ea) (ReplayFast.packedGroup 6 0x1141a48148808b0e1c0b681768067036403383d28057003c012800902ae0924123802b05960afc009813901aa011400480030636008426f868d00b500ae0078009006600ac01dc045007e00ea015c247005500ee09c82c1025d00ae26e81e3005500ce084829305b100ae0ef849c8053003c01283710052055c124816b009e0d8c1b24029805209240ab402986e2003c012800900060c6c0b58157048e0d3c148821f06c60bd419f8138804b16f406b401780760452009c02906be04e2007c00f02ae004c13a400f801e0dcc0048284802700240938199001e0f0c1b386d30025003e0048017024e0d4c0cc867b024e003a00bc009004a005c0228138802f005c014400f833216f40078691077500960048025008a00fc102402580120d4c2e088be803300240cc40178b7a118200ac2c303a9004e09381990b7a0f02007c8bf008a0f02004c5c500960064002800907be22fa004c00504d20062003c02b000e19ac33182da800b00640198005023a171402580090e36026445f800f201a1c140638015003e01f42448236801f171402580090e3600640028099075622fc0198123023a09ec2c18689002e0a9423e85cf05ad00162e2804b000a0fac45f80df07d9001600280d501f204ba002c01900121c6c2e2804b002a001405e88bf07561c14063801f0d124eac23e8d2e800b006438280c70066160c37b81ff00121714025856d001e00140098025025e0b4483f80d7246a01f40f483a120a60edc18584890055009601280c68027006438280c7006607fc004871b0b8a012c00a8005002604bc012c2b10085004e37b856d20fe4eac009801f03d5006600a8019004a015c004800f0472018433e83fb01be4754344880680c3002400780570472012c2e280250032005400282b10b2a1674016812f117e0214030846701b1015e00486f5018e009400c8015003e07b411b82a107e60ce41f5848b00f9009600a80090192002400a802500121c6c00a801900ae049c090828300b60024007871b0096091c01082931fee065c33d923480b706f40c481451fae0e0c8234057803e015a00cc009002a012c00c92e7088a111c0cb801f00b6015e106805680b70f94094811f018e07c4163814a8033002400a8019003e08da00cc009002a007c2e280090e3609ec00782510096026445f83ab0032031c11c84930912402418b843d0d120e6c1ee847c8033037c2108595032e035c005825b03ea162416481fc802b0024007871b00961714002801500b61114223844306ce02541d58019032e1a248fb81a70a02060c01080bf052e158c2fd405b8b8a012c004800f0e36001402d82b100ca0eac47b926b013602f4340812f09fe476405d817680cb005402d85ab0b8a002438d8689063602549d5405f8a5a037c22e405b802a012c2e2805b0756157434480df002d016e004871b002a012c007800506de026c93580bd0d0213fc28e91d902ea04f421f939301ae0b3c0974017802e117420a831a802b0054004871b0b8a012c45f8235013606ac02d81a6802b002438d85c5009622fc04d91d5001e00e4002805f00ca08d426c81a723ee05e4280818503060054010823908fe049c2b180bf032e180482a8f1b01c606b41b8882d106a405c86481db1c360ed2032c0090e36171402588bf00be026c0328235034d01961e1801480bf002438d85c5009622fc04d82350355003e007822080b7161400a400980121a648ea4011802201e2018c20d04e900461c1838b03be0e340c584c28013002438280c700b600c403c822700e200440ab86ff0dee00e402f82dd00d20ca413f8b3501f9017e382806f04d60e04032805e80d31c1406382dd03e9019606e83bf08c9017e037826b00e603741c0401187be07fc019400980b6017c10681df00b6017c10680df01d6012c002805b044e0e1c008844100be08340ab84ad0012078c03482608013012c02d805f041a10bc8d0800880c308341d481e501ee05c2008c05b00be083411381df06ce055c06f804b000a04bc041835503c612b420b80c311a6004406b405f844e112a02dc05b00e2025a02dc071044e08ec0d581a706ce0052018c06101be00c4113838700961714002805b06ce110c21c83df00be0eac29f81c107420194106827280cb061c7f4405b81be016c097406180620e1c0258005013e14ac0e183a100c20194282405f8252112a02dc089070e012c04f83a100b6017a04fc0df070e0014018844f0665022606f8031070e012c2e280050756020c10d83328063089c1c3804b0b8a0014352853d0d720d8c038836f0616037c04f836711ae0a94050816f080a055c28280bd064e05e4036811d272e403401082f1043e0dc404480a3006a00c4194829c80630e6407e80310a160e42051c157018e0b7401a4089818e022403982dd06520e443cd850b0061028635986b9013e08e2038c5c5009601c204fc0df07ca10b204ec261059a035a048c2ad07e20c12047c00b044a0c24045c5e30115000600081f8811700040d040478002011a044c001039d01d60008116803f000400f4073800207ea02cc0010195013e0008396809b000406740498002297a01bc001154500d6000837480630004553402b800e03cc33082e6803702cc03c4017836200da007c6fd001b003c37f86ed09ee005c348868f001a006c06f80990332)) (q (ReplayFast.packedGroup 6 0x4c4204812b00da14342ba89150fe645041fb83b30906449c2d883d1081a1fbc0cd84690b92004401881570bb2200440187a710221d743c391691f960b8c74e827b1d5900162418545000603140028409024a24543f887c91fda0eb40018240801b120c001800d00250046241854500060044076800d0812025c01680c5002a15e427291770fa201643e491c8802b003424185450fde1fc40cd87c922ee3fb41e783ad00550046241840d0a8a000c00a850d122a00343f787f10f3e1f240088019086e005c092801b07c20614a2381f3006606b41b880550d5a509c19d81550565006e0018015002200d424189150fde1fc43e4854500323fb42068437002e04941e8819b08d2178c1d983b107460034286818f01e209d400d801d04a6071200ec37719aa42940db86a103a603ba00dc00304ea1824407871d0e4a1e1c03b82e31bdd006600180c5002f01fc09540118262031400840158006102420040138812024a008c9150fe21f243f7819b091a151420691ed086e18c430080d6801b043c10b40058906024a001c00d060200140048575000611ac00b8157002608c4008805b0076008407f8187034e0c4c0278005000601ac00a8197024e027200ac001086a00a42df812e802300441064013800a0034180801707c50026465833880070014001800900320754101834a8013000c09384350331000e002800d044e055c1308013000a10d40938003004a065c15f800d044e055c004804d001600546f28e31011638aa00ac059019a09dc7278fbf01163eea009c0050012068a001c0030b4200240028059002a068c0938121000600940cb859b00260afc0b540158012006a001c005001a000c131804104660052001c005001a000c06b812700a6001401e40038006006e21a81a28033000c0d14013808e0b8412a83cd011e34cc12e82a8801b003400c801311960832009c01b00a21a140094019801a21bc465846b007200d400f83390a8e039c4a5400d800a044c00c886f003a002402c804d001a008a00cc00500d60074004801880ab11ac01c403da756099200cc05900aa068c09381968027077c00d801318c5001608e812302520014101803d0252048c0028203054a01ac08282bf10de01340018018800b048c094886f032e01ac0268199000a015c00c403d82720b5c13d800302720b5c64f803d245602dc2cc817f070e0ff4467844080bf195c1ea4017802e031a02ec6570979016e0b480c680b310440634057815e031a020c041018d015607480c6803b007406340538172031a028c36500f1013e1ab8078809b0cbc027404b8cae481a022cd6900f100fe86c8078807736b403c4033967e01e2014c59d018d009633c80c680270e0c03c400d865e07a2000c00107ca004c349800c80270094009800107ca031c014802f838a091433082d4805300a42b88039002600041f280c707be0d9c3188053038a09141ac82ef0cce002c222806304820bec040808d07de0e8403c9385065a075a014c00107ca0f7c11c402582ae09d4009c025002600041b383e5018e00bc2eb815707be089c0068238804b00ec009800106ce0f94063802f0bae055c09383df07b604a4090800f044e003401982a508761124300803900520094374864f05a6091c02a8719031a038c1c7883503ae0cd4430403b80020d9c094800f045900ce11682ed018d00be0098001001e049c090812907ca0d9c23f8421018e08b4154831d04560be41f3804d014a0144397872b0ed61e2c399802f032e081c300877501ea0a342f59188805f014406382a505ca0b0c11f83148027000400781210252049c1f280c706ce075403d82c3005208b4138831d04560c4400982f8805308b433082e0804b1ba4011c091061d00660ec830f056e01d4182400181be00642ca814f09ee15340638007005201e40118009054a009411c86e90ca6193c0008215056e0cc406c82b88003000401782a7061e0e3c150402f8cd60bf41178201014e0162012c0df003216540638029004600240d182a5081e00945a6814f0ab21bdc2c381ff0b2204740f481b88047001c0118138805300642ca80c7000e037c148813901be00641528009081e00a40128b4d09ee1654157822305a20e14097803d047215b42ac8591015223b42828143004100ae04b837a805303e49cb40258a4a14cc22c401981be006422d4013814a00ba001c00f001200a4001803f0076095a001c00f01ae00240258045000615b42b88387003a08e2001c029001209bc00780d700960114012802904a20024001805d0066015c2d08013254600ac09c844d0c4a021c06a802080570944009805d25460024001804505260a4415585d1095a060c0a080310e0a1bdc4ed802a80af00a41288c49009500ce28184fb0ba600ca025c029001209c2009c009099a131c2e88012808b13dc12740338a0a0d5465488bf020e4e22015c24f078100a60148157008a00ac007803301ad011600481d48067165400380c6805700fc0078025117e0262014c009001e00ec014815700120afc0018249001e002401283d7002500a60158029001e0094004800302ae0924123831b09961a04022804b05260a441558021006604f402b843f08a2017a02bc813069205940a4404b804a0b6408c80d906810116004800304920c6c265819902720a4c1488033281a) (q (ReplayFast.packedGroup 4 0x9f4009807c8053001c001869106720124004801d06b5009e3768003800600e2012c4790069007e4808034800b007c002402381ce00d2010cbdd0069007614f8004803747ac0024017875e001200ac5450009002e1ca80348013000c00580390012055c01185a7004e0db2006c0030329002e0018039077e0092004c005006a003400a80091ecd001e08580038016000c00386c10b76005a001c003003a161401440038d82006c00e80210796000a010c6f7003b001400e88352192008419c4033812e4742018c021000900660028545081a0062000c001012500460c28113007d002e008800a805f0034002402d802a00d2008c011000900ae34880488007017c0014029805e000a000c00300020172003c00700050096000842a8047010c0014021821a000a00fc299000500766e380028037000c000804a803322840014017800600045a9401585ba000a009c635000500463038002801b123c00140098bae000e43780030011001600082fe8007000417f8003000a0f64006813304ea024c0ab848d01310036083800580fa004400680ed00060014095806d0262102428689150fe645041fb8483224e00d402287290b6203b40018131081224543f8909508d600e435693950c0210c40cb822f03b20afc2bd8e3c802300340768003000a) (ReplayFast.packedGroup 3 0x383390006000400280310ff61ec40048025001a058c00f800a801b005401140098d26000a002c02704f9000614e8013000e000400883e0800300640068113030a000400483170006100c0ab802d03ce001419b4009822600040c28009001e000c201869102ae00dc016801705f9000600181130002006c0154001805e044c000401b8012003c00b801b02ae00b417e401b8036051c1ff400d80320ed4006801d0dc1006600180210dda00a400c83b48053044c0194019863200641dc402186b60022009c00700520ce401887ef004e004c010827c8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31376 : (runProg 6 (evenMask 217) (s31376,get4 s31376 0) p31376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h78 h81 h87 h88 h91 h92 h122 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u122 Z3079 122) 124) 128)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have good : Claims4 f s31376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,Z5052,Z813,Z813⟩,⟨(R (R Z1884 u108 108) u116 116),Z5709,(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨Z2734,(R Z6794 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z173,Z4204,Z173,Z173⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5155 u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2050,Z5972,Z2050,Z2050⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z7229 u30 30) u88 88),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z333,Z4732,Z333,Z333⟩,⟨Z1307,Z5277,Z1307,Z1307⟩,⟨(R u107 Z2237 107),(R (R Z6254 u16 16) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7424 u88 88) u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4876 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1606 87),(R (R Z5589 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u128 Z2475 128),(R Z6452 u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3546,(R Z7724 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3830,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z906 u22 22),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨Z2779,(R Z6849 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z191,(R Z4364 u22 22),Z191,Z191⟩,⟨Z1126,(R Z5177 u78 78),Z1126,Z1126⟩,⟨Z2082,Z6048,Z2082,Z2082⟩,⟨(R u43 Z3011 43),(R (R Z7297 u16 16) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z388,(R (R Z4761 u8 8) u78 78),Z388,Z388⟩,⟨(R Z1354 u92 92),Z5312,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2312 45),Z6294,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,(R (R Z7502 u88 88) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z602,(R Z4916 u78 78),Z602,Z602⟩,⟨(R (R Z1672 u88 88) u92 92),Z5645,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2512 113),Z6510,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7772 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5115 u27 27) u78 78) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1979,Z5770,Z1979,Z1979⟩,⟨(R u87 Z2820 87),(R (R Z6923 u16 16) u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4491 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2101,(R Z6132 u92 92),Z2101,Z2101⟩,⟨Z3158,(R (R Z7337 u16 16) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z443 65),(R Z4783 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1494,Z5373,Z1494,Z1494⟩,⟨Z2329,(R Z6332 u116 116),Z2329,Z2329⟩,⟨Z3433,(R (R Z7634 u30 30) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,(R (R Z5667 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6578 u30 30),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3654,(R Z7833 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4132 u22 22) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,(R (R (R Z5133 u27 27) u78 78) u91 91),Z997,Z997⟩,⟨Z1995,Z5819,Z1995,Z1995⟩,⟨Z2847,(R Z7138 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z292,Z4568,Z292,Z292⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5254 u27 27) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R Z2203 u108 108),Z6190,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z3235 u64 64),(R (R Z7364 u16 16) u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z488,(R (R (R Z4839 u8 8) u27 27) u91 91),Z488,Z488⟩,⟨Z1554,(R Z5442 u22 22),Z1554,Z1554⟩,⟨(R Z2381 u78 78),(R Z6404 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3493,(R Z7660 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z750,Z5010,Z750,Z750⟩,⟨(R u107 Z1830 107),(R (R Z5686 u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,(R Z6678 u116 116),Z2681,Z2681⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1889 u108 108) u116 116),Z5715,(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R Z2756 u22 22),(R Z6801 u116 116),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z177,Z4224,Z177,Z177⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5159 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2055,(R Z5990 u92 92),Z2055,Z2055⟩,⟨(R u124 (R u122 Z2975 122) 124),(R Z7239 u30 30),(R u124 (R u122 Z2975 122) 124),(R u124 (R u122 Z2975 122) 124)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4740 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1321,Z5284,Z1321,Z1321⟩,⟨(R u43 Z2244 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7435 u30 30),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4888 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1618 87),(R (R Z5593 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2490 49),(R Z6464 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3553,(R (R Z7735 u30 30) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R Z5081 u78 78),Z921,Z921⟩,⟨Z1953,Z5754,Z1953,Z1953⟩,⟨Z2783,(R Z6853 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z201 1),Z4432,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,(R Z5183 u78 78),Z1130,Z1130⟩,⟨Z2087,(R Z6068 u30 30),Z2087,Z2087⟩,⟨(R u45 Z3111 45),(R (R Z7302 u16 16) u116 116),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z397,(R (R Z4767 u8 8) u78 78),Z397,Z397⟩,⟨Z1430,(R (R Z5353 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u109 Z2316 109),(R Z6304 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R Z7522 u30 30) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4926,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5654 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R Z7778 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4004 u8 8) u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z969 87),(R Z5119 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1983,Z5777,Z1983,Z1983⟩,⟨(R u87 Z2828 87),(R Z7001 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z4499 u27 27) u91 91),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u87 Z1190 87),Z5236,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6150 u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7343 u16 16) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z460,(R Z4789 u8 8),Z460,Z460⟩,⟨Z1499,Z5377,Z1499,Z1499⟩,⟨(R u45 Z2333 45),Z6340,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,(R Z7640 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z689,(R (R Z4991 u27 27) u91 91),Z689,Z689⟩,⟨Z1780,(R (R Z5672 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z6586 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4148 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R Z5138 u78 78),Z1001,Z1001⟩,⟨Z2017,Z5839,Z2017,Z2017⟩,⟨Z2856,(R Z7174 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z298 u78 78),Z4592,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z6214 u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3246 128),(R Z7377 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z500,(R (R (R Z4843 u8 8) u27 27) u91 91),Z500,Z500⟩,⟨Z1567,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1567,Z1567⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6416 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,(R Z7674 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z755,Z5015,Z755,Z755⟩,⟨Z1848,(R (R Z5691 u27 27) u91 91),Z1848,Z1848⟩,⟨(R u49 Z2694 49),(R Z6739 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u78 78),(R Z5065 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1905 45),Z5731,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2769,(R Z6821 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z181,Z4296,Z181,Z181⟩,⟨(R u87 Z1070 87),(R Z5165 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2063,(R Z5996 u30 30),Z2063,Z2063⟩,⟨(R u124 (R u122 Z2984 122) 124),(R Z7257 u30 30),(R u124 (R u122 Z2984 122) 124),(R u124 (R u122 Z2984 122) 124)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4752 u8 8) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u122 Z1340 122),Z5291,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u43 Z2251 43),(R Z6269 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3321,(R (R Z7448 u92 92) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z579,(R Z4904 u78 78),Z579,Z579⟩,⟨(R (R Z1646 u16 16) u30 30),Z5604,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2496 49),(R Z6472 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3560,(R (R Z7754 u92 92) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5087 u78 78),Z926,Z926⟩,⟨Z1962,Z5760,Z1962,Z1962⟩,⟨Z2787,Z6860,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z213 1),Z4468,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1140,(R Z5189 u78 78),Z1140,Z1140⟩,⟨Z2091,(R Z6106 u16 16),Z2091,Z2091⟩,⟨(R u109 Z3134 109),(R (R Z7310 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4773 u8 8),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1477,(R (R Z5357 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R Z6314 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z7535 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R u45 Z625 45),Z4930,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1743,(R (R Z5658 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R (R Z6550 u92 92) u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R Z7784 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R Z5125 u78 78),Z989,Z989⟩,⟨Z1987,Z5784,Z1987,Z1987⟩,⟨(R u87 Z2832 87),Z7016,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4508 u27 27) u91 91),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1194 87),Z5242,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2176 u58 58),Z6160,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u122 Z3191 122),(R (R Z7348 u16 16) u116 116),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z471,(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),Z471,Z471⟩,⟨Z1515,Z5383,Z1515,Z1515⟩,⟨(R u45 Z2337 45),(R Z6364 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R (R Z7648 u88 88) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4995 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R Z5676 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z6612 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3682⟩⟩,⟨⟨⟨Z150,(R Z4172 u78 78),Z150,Z150⟩,⟨Z1005,(R Z5146 u78 78),Z1005,Z1005⟩,⟨Z2029,Z5853,Z2029,Z2029⟩,⟨(R Z2865 u64 64),(R (R Z7178 u16 16) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z318,Z4624,Z318,Z318⟩,⟨Z1286,Z5267,Z1286,Z1286⟩,⟨(R u43 Z2221 43),(R Z6238 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z3293 128),(R (R Z7388 u16 16) u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4848 u8 8) u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6424,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3506,(R Z7682 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z774,Z5020,Z774,Z774⟩,⟨Z1853,(R (R Z5696 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1930 109),Z5737,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2774,(R (R Z6839 u30 30) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z186,(R Z4340 u22 22),Z186,Z186⟩,⟨Z1077,(R Z5171 u78 78),Z1077,Z1077⟩,⟨Z2078,Z6016,Z2078,Z2078⟩,⟨(R u124 (R u122 Z2988 122) 124),Z7287,(R u124 (R u122 Z2988 122) 124),(R u124 (R u122 Z2988 122) 124)⟩⟩,⟨⟨Z381,(R (R Z4757 u8 8) u78 78),Z381,Z381⟩,⟨Z1350,Z5302,Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R (R Z6276 u16 16) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7457 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u16 16),(R Z4912 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5612,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6484 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3583,(R Z7763 u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z932 u81 81),(R (R Z5095 u22 22) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1970,Z5766,Z1970,Z1970⟩,⟨Z2804,Z6871,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4480 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5198,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2096,Z6114,Z2096,Z2096⟩,⟨(R u109 Z3147 109),(R Z7326 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4777 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1489 u30 30),(R (R Z5362 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2325 109),Z6322,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R Z7599 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u45 Z633 45),Z4939,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1756,(R (R Z5663 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6572 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,Z7797,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R (R (R Z5129 u27 27) u78 78) u91 91),Z993,Z993⟩,⟨Z1991,Z5798,Z1991,Z1991⟩,⟨Z2841,Z7076,Z2841,Z2841⟩⟩,⟨⟨Z283,Z4536,Z283,Z283⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5250 u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u122 Z2198 122),Z6176,(R u122 Z2198 122),(R u122 Z2198 122)⟩,⟨(R u122 Z3202 122),(R (R (R Z7357 u16 16) u92 92) u116 116),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z478,(R (R Z4812 u8 8) u22 22),Z478,Z478⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨(R u109 Z2357 109),(R Z6382 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R Z7654 u30 30) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5000 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5681 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),Z6657,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4184 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1009,(R Z5150 u78 78),Z1009,Z1009⟩,⟨Z2046,Z5871,Z2046,Z2046⟩,⟨(R u128 Z2874 128),(R Z7184 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u87 Z329 87),Z4704,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1302 u81 81) u91 91),Z5272,(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,⟨(R u43 Z2225 43),(R (R Z6246 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7401 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z512,(R Z4864 u8 8),Z512,Z512⟩,⟨Z1588,(R Z5498 u22 22),Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R Z6432 u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3522,(R Z7699 u30 30),Z3522,Z3522⟩⟩,⟨⟨Z809,Z5040,Z809,Z809⟩,⟨Z1862,(R (R Z5701 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2720 113),(R Z6781 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z820,Z5056,Z820,Z820⟩,⟨(R Z1885 u108 108),Z5710,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2745,(R Z6796 u92 92),Z2745,Z2745⟩⟩,⟨⟨Z174,(R (R Z4205 u27 27) u91 91),Z174,Z174⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z5156 u78 78),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z2051,Z5978,Z2051,Z2051⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R Z7233 u88 88) u116 116),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4733 u8 8) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1309,Z5278,Z1309,Z1309⟩,⟨(R u107 Z2239 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3305 128),(R (R Z7425 u30 30) u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4878 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1612 87),(R (R Z5590 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u128 Z2477 128),(R (R Z6456 u88 88) u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3547,Z7727,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3831,Z35,Z35⟩,⟨Z907,(R Z5077 u78 78),Z907,Z907⟩,⟨Z1946,Z5749,Z1946,Z1946⟩,⟨Z2780,(R Z6850 u30 30),Z2780,Z2780⟩⟩,⟨⟨Z194,(R (R Z4421 u27 27) u91 91),Z194,Z194⟩,⟨Z1127,(R Z5178 u78 78),Z1127,Z1127⟩,⟨Z2084,Z6050,Z2084,Z2084⟩,⟨(R u43 Z3016 43),(R (R Z7298 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z390,(R (R Z4763 u8 8) u78 78),Z390,Z390⟩,⟨Z1424,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1424,Z1424⟩,⟨(R u109 Z2313 109),Z6296,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R (R Z7503 u30 30) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z613 u108 108),(R Z4919 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5646,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z6518,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R Z7773 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),(R Z5116 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1980,Z5772,Z1980,Z1980⟩,⟨(R u87 Z2822 87),(R Z6928 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z244,(R (R Z4492 u27 27) u91 91),Z244,Z244⟩,⟨(R u87 Z1187 87),(R Z5211 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2102,(R Z6134 u30 30),Z2102,Z2102⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R (R Z7338 u16 16) u88 88) u116 116),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4786 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,Z5374,Z1496,Z1496⟩,⟨(R u45 Z2330 45),Z6334,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7637 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4979 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1775,(R (R Z5668 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6580 u30 30),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3658,(R Z7834 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4140 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R (R Z5134 u27 27) u78 78) u91 91),Z998,Z998⟩,⟨Z1996,Z5830,Z1996,Z1996⟩,⟨Z2850,(R (R Z7140 u30 30) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z294 u78 78),Z4572,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5256 u27 27) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2210 43),(R Z6194 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3236 u64 64),(R (R (R Z7365 u16 16) u30 30) u116 116),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z489,(R (R (R Z4840 u8 8) u27 27) u91 91),Z489,Z489⟩,⟨Z1556,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1556,Z1556⟩,⟨Z2382,Z6406,Z2382,Z2382⟩,⟨Z3495,(R Z7661 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z751,Z5011,Z751,Z751⟩,⟨Z1833,(R (R Z5687 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6690,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),(R Z5062 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1890,Z5716,Z1890,Z1890⟩,⟨(R Z2757 u22 22),Z6812,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z178,Z4236,Z178,Z178⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5160 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2057,(R Z5992 u92 92),Z2057,Z2057⟩,⟨(R u124 (R u122 Z2976 122) 124),Z7242,(R u124 (R u122 Z2976 122) 124),(R u124 (R u122 Z2976 122) 124)⟩⟩,⟨⟨Z341,(R Z4749 u8 8),Z341,Z341⟩,⟨(R (R Z1333 u30 30) u58 58),Z5285,(R (R Z1333 u30 30) u58 58),(R (R Z1333 u30 30) u58 58)⟩,⟨(R u43 Z2246 43),(R Z6261 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3314 128),Z7438,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4892 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u91 91),(R (R Z5594 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2491 49),(R Z6466 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3555,(R (R (R Z7736 u30 30) u92 92) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5082 u78 78),Z922,Z922⟩,⟨Z1955,Z5755,Z1955,Z1955⟩,⟨Z2784,Z6856,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z206 1),Z4448,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,(R Z5185 u78 78),Z1131,Z1131⟩,⟨Z2088,Z6076,Z2088,Z2088⟩,⟨(R u45 Z3113 45),(R Z7303 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4768 u8 8),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5354 u27 27) u91 91),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2317 109),Z6306,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,(R (R Z7526 u92 92) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4927,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5655 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6538 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3615,(R Z7779 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,(R Z5120 u78 78),Z972,Z972⟩,⟨Z1984,Z5778,Z1984,Z1984⟩,⟨(R u87 Z2829 87),(R (R Z7004 u30 30) u116 116),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4500 u27 27) u91 91),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u87 Z1191 87),Z5237,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6152 u116 116),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3183 u30 30) u58 58),(R (R Z7344 u16 16) u30 30),(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨Z465,(R Z4794 u8 8),Z465,Z465⟩,⟨Z1503,Z5380,Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4992 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1781,(R (R Z5673 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z6588 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩,⟨⟨⟨Z139,(R Z4152 u78 78),Z139,Z139⟩,⟨Z1002,(R Z5140 u78 78),Z1002,Z1002⟩,⟨Z2018,Z5841,Z2018,Z2018⟩,⟨Z2859,(R Z7175 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z299 u78 78),Z4596,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1275 u27 27),Z5262,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2216 43),(R Z6216 u116 116),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3263 u123 123),(R (R Z7383 u16 16) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z501,(R (R (R Z4844 u8 8) u27 27) u91 91),Z501,Z501⟩,⟨(R Z1568 u78 78),(R (R (R Z5447 u22 22) u27 27) u91 91),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6418,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,(R Z7675 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨Z1849,(R (R Z5692 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u49 Z2700 49),Z6742,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1918 109),Z5732,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R Z6823 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z182,Z4308,Z182,Z182⟩,⟨(R u87 Z1071 87),(R Z5166 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2066,Z6006,Z2066,Z2066⟩,⟨(R u124 (R u122 Z2985 122) 124),(R Z7261 u30 30),(R u124 (R u122 Z2985 122) 124),(R u124 (R u122 Z2985 122) 124)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4753 u8 8) u22 22) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1341,Z5293,Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R Z6270 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3322,(R Z7453 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5606,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6476 u88 88) u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3566,(R Z7755 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z5089 u22 22) u78 78),Z927,Z927⟩,⟨Z1964,Z5761,Z1964,Z1964⟩,⟨Z2789,Z6863,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4472 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,(R Z5192 u78 78),Z1141,Z1141⟩,⟨Z2093,(R Z6108 u16 16),Z2093,Z2093⟩,⟨(R u109 Z3141 109),(R (R Z7311 u16 16) u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4774 u8 8),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1481,(R (R Z5358 u27 27) u91 91),Z1481,Z1481⟩,⟨(R u109 Z2322 109),(R Z6316 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z7552 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u45 Z627 45),Z4933,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1744,(R (R Z5659 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u49 Z2526 49),(R (R Z6552 u92 92) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R Z7787 u30 30) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4076 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R Z5126 u78 78),Z990,Z990⟩,⟨Z1988,Z5788,Z1988,Z1988⟩,⟨(R u87 Z2833 87),(R Z7037 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z4509 u27 27) u91 91),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5247 u27 27) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2177,(R Z6170 u16 16),Z2177,Z2177⟩,⟨(R u128 (R u122 Z3195 122) 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u128 (R u122 Z3195 122) 128),(R u128 (R u122 Z3195 122) 128)⟩⟩,⟨⟨Z472,(R (R Z4802 u8 8) u22 22),Z472,Z472⟩,⟨Z1516,Z5385,Z1516,Z1516⟩,⟨(R u45 Z2338 45),(R Z6366 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R (R Z7649 u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4996 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1801 43),(R (R Z5678 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),Z6614,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3683⟩⟩,⟨⟨⟨Z156,(R Z4176 u78 78),Z156,Z156⟩,⟨Z1006,(R Z5147 u78 78),Z1006,Z1006⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨(R Z2866 u64 64),(R (R Z7179 u16 16) u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4676,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1287,Z5269,Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R Z6240 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3294 128),(R (R Z7389 u16 16) u116 116),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4859 u8 8),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1575,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6426,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3517,(R (R Z7688 u30 30) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z775,Z5024,Z775,Z775⟩,⟨Z1856,(R (R Z5697 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R Z5071 u78 78),Z883,Z883⟩,⟨(R u109 Z1931 109),Z5741,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2775,(R Z6842 u92 92),Z2775,Z2775⟩⟩,⟨⟨Z187,(R Z4348 u22 22),Z187,Z187⟩,⟨(R u87 Z1082 87),(R Z5172 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2079,Z6032,Z2079,Z2079⟩,⟨(R u122 Z2991 122),(R Z7294 u16 16),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z383,(R (R Z4758 u8 8) u78 78),Z383,Z383⟩,⟨(R u122 Z1351 122),Z5305,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u45 Z2309 45),(R Z6278 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3326,(R Z7458 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R Z591 u16 16),(R Z4913 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5624,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6494 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,(R Z7769 u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u81 81),(R (R Z5096 u22 22) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1972,Z5767,Z1972,Z1972⟩,⟨(R Z2809 u23 23),(R Z6892 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4484 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1145 u88 88),Z5203,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2097,Z6118,Z2097,Z2097⟩,⟨(R u109 Z3150 109),(R (R Z7332 u16 16) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4779 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1490 u30 30),Z5363,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2326 109),Z6326,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3415,(R (R Z7600 u30 30) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4940 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1768,(R (R Z5664 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6574 u30 30),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3641,(R Z7798 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z994,(R (R (R Z5130 u27 27) u78 78) u91 91),Z994,Z994⟩,⟨Z1992,Z5803,Z1992,Z1992⟩,⟨Z2843,(R (R Z7109 u30 30) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z285,Z4540,Z285,Z285⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5251 u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2199,Z6182,Z2199,Z2199⟩,⟨Z3211,(R (R Z7358 u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z479,(R (R (R Z4826 u8 8) u27 27) u91 91),Z479,Z479⟩,⟨Z1547,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1547,Z1547⟩,⟨(R u109 Z2358 109),Z6386,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R (R Z7655 u30 30) u88 88) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5001 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5682 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z6660,Z2651,Z2651⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4188 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1018,(R Z5151 u78 78),Z1018,Z1018⟩,⟨Z2047,Z5895,Z2047,Z2047⟩,⟨(R u128 Z2880 128),(R Z7185 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z330,Z4708,Z330,Z330⟩,⟨(R (R Z1304 u81 81) u91 91),Z5273,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u107 Z2232 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3298 128),Z7405,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4868 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5505 u22 22),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6434,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3524,(R (R Z7700 u30 30) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z810,Z5041,Z810,Z810⟩,⟨Z1863,(R (R Z5703 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2725 113),(R Z6784 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R Z5057 u78 78),Z821,Z821⟩,⟨(R (R Z1887 u108 108) u116 116),Z5711,(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨Z2746,(R Z6797 u30 30),Z2746,Z2746⟩⟩,⟨⟨Z175,(R (R Z4207 u27 27) u91 91),Z175,Z175⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5157 u78 78),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z2052,Z5980,Z2052,Z2052⟩,⟨(R u113 Z2937 113),(R Z7234 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z335,(R Z4734 u8 8),Z335,Z335⟩,⟨Z1310,Z5280,Z1310,Z1310⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R Z6257 u16 16) u30 30),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7428 u88 88),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4879 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1613 87),(R (R Z5591 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u128 Z2481 128),(R (R Z6458 u30 30) u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3550,(R (R Z7733 u30 30) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z908 u22 22),(R Z5078 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1947,Z5752,Z1947,Z1947⟩,⟨Z2781,(R (R Z6851 u30 30) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4423 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R Z5181 u78 78),Z1128,Z1128⟩,⟨Z2085,(R Z6056 u88 88),Z2085,Z2085⟩,⟨Z3105,(R Z7300 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z392,(R (R Z4764 u8 8) u78 78),Z392,Z392⟩,⟨Z1425,(R (R Z5340 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6298,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z7506 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4920 u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5652,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z6522,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3606,(R Z7776 u30 30),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4001 u8 8) u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z960 u27 27),(R Z5117 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1981,Z5773,Z1981,Z1981⟩,⟨(R u87 Z2823 87),Z6940,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z247,(R (R Z4496 u27 27) u91 91),Z247,Z247⟩,⟨(R u87 Z1188 87),(R Z5221 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6136 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z7339 u16 16) u88 88),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z455,(R (R (R Z4787 u8 8) u27 27) u91 91),Z455,Z455⟩,⟨Z1497,Z5375,Z1497,Z1497⟩,⟨(R u45 Z2331 45),Z6336,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3439,(R (R Z7638 u88 88) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u109 Z664 109),Z4987,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1778,(R (R Z5670 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R (R Z6582 u30 30) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3660,Z7837,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R (R Z5136 u27 27) u78 78) u91 91),Z999,Z999⟩,⟨Z2006,Z5837,Z2006,Z2006⟩,⟨Z2852,(R Z7141 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z295 u78 78),Z4584,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z5257 u27 27) u91 91),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2212 43),(R Z6198 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z3239 128),(R (R Z7366 u16 16) u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z495,(R (R (R Z4841 u8 8) u27 27) u91 91),Z495,Z495⟩,⟨Z1558,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,(R (R Z7662 u88 88) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z752,Z5013,Z752,Z752⟩,⟨Z1837,(R (R Z5688 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2687 49),Z6723,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),(R Z5063 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),Z5723,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2762,(R (R Z6819 u88 88) u92 92),Z2762,Z2762⟩⟩,⟨⟨Z179,Z4240,Z179,Z179⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5163 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2060,(R Z5993 u30 30),Z2060,Z2060⟩,⟨(R u122 Z2982 122),(R (R Z7248 u30 30) u92 92),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4750 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1338,Z5287,Z1338,Z1338⟩,⟨(R u43 Z2247 43),(R Z6264 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3317,(R (R Z7444 u30 30) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z559 u91 91),(R Z4899 u8 8),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1625,(R (R Z5596 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u49 Z2492 49),(R Z6468 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3557,(R (R Z7737 u30 30) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,(R Z5083 u78 78),Z923,Z923⟩,⟨Z1956,Z5756,Z1956,Z1956⟩,⟨Z2785,Z6857,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z207 1),Z4452,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1138,(R Z5186 u78 78),Z1138,Z1138⟩,⟨Z2089,(R Z6084 u116 116),Z2089,Z2089⟩,⟨(R u45 Z3115 45),(R (R Z7308 u16 16) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z401,(R (R Z4769 u8 8) u22 22),Z401,Z401⟩,⟨(R Z1439 u60 60),(R (R Z5355 u27 27) u91 91),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2319 109),(R Z6310 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R Z7532 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z618,Z4928,Z618,Z618⟩,⟨Z1731,(R (R Z5656 u27 27) u91 91),Z1731,Z1731⟩,⟨Z2522,(R Z6540 u92 92),Z2522,Z2522⟩,⟨Z3616,(R (R Z7782 u30 30) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,(R Z4052 u78 78),Z87,Z87⟩,⟨(R u87 Z981 87),(R Z5121 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1985,Z5779,Z1985,Z1985⟩,⟨Z2830,(R Z7005 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4505 u27 27) u91 91),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1192 87),Z5238,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6154,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z7346 u16 16),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z466,(R Z4797 u8 8),Z466,Z466⟩,⟨Z1513,Z5381,Z1513,Z1513⟩,⟨(R u45 Z2335 45),(R Z6356 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R (R Z7646 u88 88) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4993 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1782,(R (R Z5674 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z6590 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩⟩,⟨⟨⟨Z141,(R Z4156 u78 78),Z141,Z141⟩,⟨Z1003,(R Z5143 u78 78),Z1003,Z1003⟩,⟨Z2020,Z5843,Z2020,Z2020⟩,⟨(R Z2861 u64 64),(R (R Z7176 u16 16) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z300,Z4616,Z300,Z300⟩,⟨(R Z1278 u27 27),Z5264,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2217 43),(R Z6234 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7384 u16 16),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z505,(R (R (R Z4845 u8 8) u27 27) u91 91),Z505,Z505⟩,⟨(R Z1569 u78 78),(R (R (R Z5448 u22 22) u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6420,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3503,(R (R Z7678 u88 88) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z772,Z5017,Z772,Z772⟩,⟨Z1850,(R (R Z5693 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6758,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1924 109),Z5734,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2771,(R (R Z6824 u88 88) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z184,Z4312,Z184,Z184⟩,⟨(R u87 Z1072 87),(R Z5167 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2076,Z6008,Z2076,Z2076⟩,⟨(R u124 (R u122 Z2986 122) 124),(R Z7283 u116 116),(R u124 (R u122 Z2986 122) 124),(R u124 (R u122 Z2986 122) 124)⟩⟩,⟨⟨Z348,(R (R Z4755 u8 8) u78 78),Z348,Z348⟩,⟨(R u122 Z1342 122),Z5296,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u45 Z2300 45),(R Z6272 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3323,(R Z7455 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R Z587 u16 16),(R Z4910 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5607,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6478 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3581,(R (R Z7759 u92 92) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z930 u81 81),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1965,Z5763,Z1965,Z1965⟩,⟨Z2795,(R Z6869 u116 116),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4473 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u88 88),(R (R Z5196 u27 27) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2094,Z6110,Z2094,Z2094⟩,⟨(R u109 Z3143 109),(R (R Z7322 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4775 u8 8),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1483,(R (R Z5359 u27 27) u91 91),Z1483,Z1483⟩,⟨(R u109 Z2323 109),Z6318,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R (R Z7569 u30 30) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u45 Z628 45),Z4935,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1754,(R (R Z5661 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z6558 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R (R Z7788 u30 30) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z991,(R (R (R Z5127 u27 27) u78 78) u91 91),Z991,Z991⟩,⟨Z1989,Z5789,Z1989,Z1989⟩,⟨Z2834,(R Z7053 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z276,(R (R Z4511 u27 27) u91 91),Z276,Z276⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5248 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2178 u58 58),(R Z6172 u16 16),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u128 (R u122 Z3197 122) 128),(R (R Z7355 u16 16) u92 92),(R u128 (R u122 Z3197 122) 128),(R u128 (R u122 Z3197 122) 128)⟩⟩,⟨⟨Z475,(R (R Z4808 u8 8) u22 22),Z475,Z475⟩,⟨Z1517,Z5389,Z1517,Z1517⟩,⟨(R u45 Z2339 45),(R Z6368 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,(R (R Z7652 u30 30) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4997 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),(R (R Z5679 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2626 u116 116) u123 123),Z6616,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z3684⟩⟩,⟨⟨⟨Z161,(R Z4181 u78 78),Z161,Z161⟩,⟨Z1007,(R Z5148 u78 78),Z1007,Z1007⟩,⟨Z2043,Z5859,Z2043,Z2043⟩,⟨(R u128 Z2868 128),(R Z7180 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4680,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1299,Z5270,Z1299,Z1299⟩,⟨(R u43 Z2223 43),(R Z6242 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7392 u16 16),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4861 u8 8),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1576,Z1576⟩,⟨Z2435,Z6428,Z2435,Z2435⟩,⟨Z3519,(R Z7691 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z776,Z5028,Z776,Z776⟩,⟨Z1858,(R (R Z5698 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2718 113),(R (R Z6774 u16 16) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),(R Z5072 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1936 109),Z5742,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2776,(R (R Z6843 u92 92) u116 116),Z2776,Z2776⟩⟩,⟨⟨Z188,(R Z4352 u22 22),Z188,Z188⟩,⟨(R u87 Z1083 87),(R Z5173 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2080,(R Z6040 u16 16),Z2080,Z2080⟩,⟨(R u122 Z2992 122),(R (R Z7295 u16 16) u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z384,(R (R Z4759 u8 8) u78 78),Z384,Z384⟩,⟨(R u122 Z1352 122),Z5306,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u45 Z2310 45),(R Z6280 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,Z7462,Z3328,Z3328⟩⟩,⟨⟨Z592,(R Z4914 u78 78),Z592,Z592⟩,⟨(R u128 Z1661 128),Z5631,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2509 113),(R Z6498 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3586,(R Z7770 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z934 u81 81),(R (R Z5098 u22 22) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,⟨Z2816,(R Z6918 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4488 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z5207,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2099,(R Z6124 u88 88),Z2099,Z2099⟩,⟨(R u109 Z3151 109),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4780 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1491 u30 30),Z5371,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2327 109),Z6328,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R Z7601 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u109 Z657 109),Z4942,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,(R (R Z5665 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R Z6576 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3652,(R Z7803 u116 116),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R (R (R Z5131 u27 27) u78 78) u91 91),Z995,Z995⟩,⟨Z1993,Z5806,Z1993,Z1993⟩,⟨Z2844,(R Z7112 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z286,Z4548,Z286,Z286⟩,⟨Z1219,(R (R Z5252 u27 27) u91 91),Z1219,Z1219⟩,⟨(R u122 Z2200 122),Z6184,(R u122 Z2200 122),(R u122 Z2200 122)⟩,⟨(R Z3232 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z480,(R Z4827 u8 8),Z480,Z480⟩,⟨Z1550,(R Z5435 u22 22),Z1550,Z1550⟩,⟨(R u109 Z2360 109),Z6390,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R (R Z7656 u30 30) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),Z5005,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5683 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2653 u60 60),(R Z6674 u116 116),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3712⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4192,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5152 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2048,Z5956,Z2048,Z2048⟩,⟨(R (R Z2889 u88 88) u116 116),(R Z7193 u30 30),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨Z331,Z4716,Z331,Z331⟩,⟨(R Z1305 u81 81),Z5275,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u107 Z2234 107),(R Z6250 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7406 u116 116),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4872 u8 8),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1600 87),(R (R Z5587 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6436,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3525,(R Z7702 u30 30),Z3525,Z3525⟩⟩,⟨⟨Z811,Z5049,Z811,Z811⟩,⟨Z1867,(R (R Z5704 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u113 Z2726 113),Z6787,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,(R Z5060 u78 78),Z823,Z823⟩,⟨(R (R Z1888 u108 108) u116 116),Z5713,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨Z2748,Z6800,Z2748,Z2748⟩⟩,⟨⟨Z176,(R (R Z4208 u27 27) u91 91),Z176,Z176⟩,⟨Z1042,(R Z5158 u78 78),Z1042,Z1042⟩,⟨Z2054,(R Z5984 u88 88),Z2054,Z2054⟩,⟨(R u124 (R u122 Z2973 122) 124),(R Z7235 u88 88),(R u124 (R u122 Z2973 122) 124),(R u124 (R u122 Z2973 122) 124)⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4739 u8 8) u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1315,Z5281,Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7429 u88 88) u116 116),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4881 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1614,(R (R Z5592 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2483 u108 108),(R (R Z6460 u30 30) u88 88),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3551,(R (R Z7734 u30 30) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,(R Z5080 u78 78),Z920,Z920⟩,⟨Z1950,Z5753,Z1950,Z1950⟩,⟨Z2782,(R Z6852 u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4424 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z5182 u78 78),Z1129,Z1129⟩,⟨Z2086,(R Z6066 u30 30),Z2086,Z2086⟩,⟨(R u45 Z3108 45),(R Z7301 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z394,(R (R Z4766 u8 8) u78 78),Z394,Z394⟩,⟨Z1427,(R (R Z5352 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6300,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7507 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4925 u27 27) u91 91),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5653 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7777 u30 30) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4003 u8 8) u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z968 87),(R Z5118 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1982,Z5774,Z1982,Z1982⟩,⟨Z2827,(R (R Z6973 u30 30) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z256,(R (R Z4497 u27 27) u91 91),Z256,Z256⟩,⟨(R u87 Z1189 87),(R (R Z5235 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6148,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z7340 u16 16) u88 88),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R Z4788 u8 8),Z459,Z459⟩,⟨Z1498,Z5376,Z1498,Z1498⟩,⟨(R u45 Z2332 45),Z6338,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,(R Z7639 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z665 u78 78),Z4990,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R (R Z5671 u27 27) u91 91),Z1779,Z1779⟩,⟨Z2575,(R (R Z6584 u30 30) u116 116),Z2575,Z2575⟩,⟨Z3671,(R Z7843 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1000,Z1000⟩,⟨Z2012,Z5838,Z2012,Z2012⟩,⟨Z2853,(R Z7173 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z297 u78 78),Z4588,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5258,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u43 Z2213 43),Z6212,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z3241 128),(R (R Z7367 u16 16) u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z499,(R (R (R Z4842 u8 8) u27 27) u91 91),Z499,Z499⟩,⟨Z1563,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6414 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R (R Z7673 u88 88) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z753,Z5014,Z753,Z753⟩,⟨Z1841,(R (R Z5689 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u49 Z2688 49),Z6725,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),(R Z5064 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1904 45),Z5730,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2764,(R (R Z6820 u30 30) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z180,(R (R Z4268 u27 27) u91 91),Z180,Z180⟩,⟨(R Z1067 u22 22),(R Z5164 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2061,(R Z5994 u30 30),Z2061,Z2061⟩,⟨(R u124 (R u122 Z2983 122) 124),(R Z7251 u92 92),(R u124 (R u122 Z2983 122) 124),(R u124 (R u122 Z2983 122) 124)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4751 u8 8) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1339,Z5288,Z1339,Z1339⟩,⟨(R u43 Z2249 43),(R Z6266 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R Z7447 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z565,(R Z4903 u8 8),Z565,Z565⟩,⟨Z1630,(R (R Z5597 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u49 Z2495 49),(R Z6470 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3559,(R (R Z7738 u30 30) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R Z5086 u78 78),Z924,Z924⟩,⟨Z1959,Z5757,Z1959,Z1959⟩,⟨Z2786,(R Z6858 u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z211 1),Z4464,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1139,(R Z5188 u78 78),Z1139,Z1139⟩,⟨Z2090,Z6092,Z2090,Z2090⟩,⟨(R u45 Z3121 45),(R Z7309 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4772 u8 8) u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1466,(R (R Z5356 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u109 Z2320 109),(R Z6312 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R (R Z7534 u30 30) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u45 Z622 45),Z4929,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R (R Z5657 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6548 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,(R Z7783 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u22 22),Z88,Z88⟩,⟨(R (R Z986 u81 81) u91 91),(R Z5122 u78 78),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1986,Z5782,Z1986,Z1986⟩,⟨(R u87 Z2831 87),(R Z7011 u116 116),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z4507 u27 27) u91 91),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u87 Z1193 87),Z5239,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,Z6156,Z2155,Z2155⟩,⟨(R u128 (R u122 Z3185 122) 128),(R Z7347 u16 16),(R u128 (R u122 Z3185 122) 128),(R u128 (R u122 Z3185 122) 128)⟩⟩,⟨⟨Z470,(R Z4798 u8 8),Z470,Z470⟩,⟨Z1514,Z5382,Z1514,Z1514⟩,⟨(R u45 Z2336 45),(R Z6362 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R (R (R Z7647 u88 88) u92 92) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4994 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1784,(R (R Z5675 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z6592 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩⟩,⟨⟨⟨Z149,(R Z4168 u78 78),Z149,Z149⟩,⟨Z1004,(R Z5144 u78 78),Z1004,Z1004⟩,⟨Z2021,Z5852,Z2021,Z2021⟩,⟨(R Z2864 u64 64),(R Z7177 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z315,Z4620,Z315,Z315⟩,⟨Z1279,Z5266,Z1279,Z1279⟩,⟨(R u43 Z2218 43),(R Z6236 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 Z3292 128),(R Z7385 u16 16),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4847 u8 8) u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1571 u78 78),(R (R (R Z5449 u22 22) u27 27) u91 91),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6422,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,(R (R Z7679 u88 88) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z773,Z5019,Z773,Z773⟩,⟨Z1851,(R (R Z5694 u27 27) u91 91),Z1851,Z1851⟩,⟨(R u113 Z2712 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1925 109),Z5736,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,Z6833,Z2773,Z2773⟩⟩,⟨⟨Z185,(R (R (R Z4324 u22 22) u27 27) u91 91),Z185,Z185⟩,⟨Z1076,(R Z5170 u78 78),Z1076,Z1076⟩,⟨Z2077,(R Z6010 u116 116),Z2077,Z2077⟩,⟨(R u124 (R u122 Z2987 122) 124),(R Z7284 u116 116),(R u124 (R u122 Z2987 122) 124),(R u124 (R u122 Z2987 122) 124)⟩⟩,⟨⟨Z380,(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),Z380,Z380⟩,⟨(R u122 Z1343 122),Z5297,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u45 Z2301 45),(R (R Z6274 u16 16) u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3324,(R (R Z7456 u30 30) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z588 u16 16),(R Z4911 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6480 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,(R (R Z7760 u92 92) u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z931 u81 81),(R (R Z5094 u22 22) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1967,Z5764,Z1967,Z1967⟩,⟨Z2801,Z6870,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4476 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5197,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2095,Z6112,Z2095,Z2095⟩,⟨(R u109 Z3145 109),(R (R Z7323 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4776 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1484,(R (R Z5361 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u109 Z2324 109),Z6320,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,(R Z7572 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u45 Z631 45),Z4936,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1755,(R (R Z5662 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z6570 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z7791 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,(R (R (R Z5128 u27 27) u78 78) u91 91),Z992,Z992⟩,⟨Z1990,Z5792,Z1990,Z1990⟩,⟨Z2840,(R Z7057 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z277,(R (R Z4512 u27 27) u91 91),Z277,Z277⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5249 u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2180 u58 58),Z6174,(R Z2180 u58 58),(R Z2180 u58 58)⟩,⟨(R u128 Z3199 128),(R (R Z7356 u16 16) u92 92),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z477,(R (R Z4811 u8 8) u22 22),Z477,Z477⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨(R u109 Z2356 109),Z6380,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z7653 u30 30) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z724,(R (R Z4998 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1815 107),(R (R Z5680 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,Z6618,Z2647,Z2647⟩,Z3686⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4183 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1008,(R Z5149 u78 78),Z1008,Z1008⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨Z2869,(R (R Z7183 u16 16) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z328,Z4692,Z328,Z328⟩,⟨(R (R Z1301 u81 81) u91 91),Z5271,(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,⟨(R u43 Z2224 43),(R Z6244 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7399 u88 88),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4863 u8 8),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,(R Z5487 u22 22),Z1582,Z1582⟩,⟨(R Z2456 u64 64),(R Z6430 u116 116),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3521,(R Z7697 u30 30),Z3521,Z3521⟩⟩,⟨⟨Z808,Z5034,Z808,Z808⟩,⟨Z1859,(R (R Z5700 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2719 113),Z6779,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z905 u22 22),(R Z5075 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1939,Z5745,Z1939,Z1939⟩,⟨Z2778,(R Z6848 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z189,(R Z4356 u22 22),Z189,Z189⟩,⟨(R Z1093 u81 81),(R Z5176 u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2081,Z6044,Z2081,Z2081⟩,⟨(R u122 Z2997 122),(R Z7296 u16 16),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z386,(R (R Z4760 u8 8) u78 78),Z386,Z386⟩,⟨(R u122 Z1353 122),Z5309,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u45 Z2311 45),(R Z6284 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3337,(R Z7474 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z596,(R Z4915 u78 78),Z596,Z596⟩,⟨(R u128 Z1667 128),Z5637,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2511 113),Z6506,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R (R Z7771 u30 30) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z5100 u22 22) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1976,Z5769,Z1976,Z1976⟩,⟨(R u87 Z2817 87),(R (R Z6922 u16 16) u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4489 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1185 87),(R Z5209 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2100,(R Z6130 u92 92),Z2100,Z2100⟩,⟨Z3153,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3153,Z3153⟩⟩,⟨⟨(R u65 Z440 65),(R Z4782 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,Z5372,Z1493,Z1493⟩,⟨(R u109 Z2328 109),(R Z6330 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,Z7612,Z3432,Z3432⟩⟩,⟨⟨(R u109 Z659 109),Z4951,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R (R Z5666 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z6577 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3653,(R Z7809 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R (R (R Z5132 u27 27) u78 78) u91 91),Z996,Z996⟩,⟨Z1994,Z5816,Z1994,Z1994⟩,⟨Z2846,(R (R Z7128 u30 30) u92 92),Z2846,Z2846⟩⟩,⟨⟨Z289,Z4552,Z289,Z289⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z5253 u27 27) u91 91),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u122 Z2201 122),(R Z6188 u88 88),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R Z3234 u64 64),(R (R Z7363 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z483,(R (R (R Z4838 u8 8) u27 27) u91 91),Z483,Z483⟩,⟨Z1552,(R Z5437 u22 22),Z1552,Z1552⟩,⟨(R u109 Z2363 109),(R Z6402 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3491,(R (R Z7657 u30 30) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z749 u16 16),Z5008,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z5685 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2654 u60 60),(R Z6676 u116 116),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3713⟩⟩,⟨⟨⟨Z172,(R Z4196 u22 22),Z172,Z172⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z5153 u78 78),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z2049,Z5970,Z2049,Z2049⟩,⟨(R u49 Z2908 49),Z7196,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u87 Z332 87),Z4720,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1306 u81 81) u91 91),Z5276,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨(R u107 Z2235 107),(R Z6252 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7417,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4874 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,(R (R Z5588 u27 27) u91 91),Z1601,Z1601⟩,⟨(R (R Z2460 u16 16) u64 64),Z6438,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3545,(R Z7723 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z812,Z5050,Z812,Z812⟩,⟨Z1876,(R (R Z5707 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2731,(R Z6788 u116 116),Z2731,Z2731⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31376 ok31376)
