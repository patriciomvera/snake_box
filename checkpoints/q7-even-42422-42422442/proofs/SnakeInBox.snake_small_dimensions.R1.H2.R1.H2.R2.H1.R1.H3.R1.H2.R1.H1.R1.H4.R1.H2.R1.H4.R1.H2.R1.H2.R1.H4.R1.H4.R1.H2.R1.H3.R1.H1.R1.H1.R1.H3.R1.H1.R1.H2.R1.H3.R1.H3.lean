import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s26544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987154460) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 9150395800859894513704) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947140) (lf 122608163455024) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 846774590507466800) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490004101) (lf 13423370312) (lf 13490004101) (lf 13490004101)) (node (lf 4228177935) (lf 131953475846196) (lf 4228177935) (lf 4228177935)) (node (lf 16175079633) (lf 114358336749576) (lf 16175079633) (lf 16175079633)) (lf 13724918087124272316468)) (node (node (lf 801725406134829203) (lf 1144008871808172060) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1107989974220161190) (lf 136352864600136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778319) (lf 738671705970737172) (lf 778319) (lf 778319)) (lf 1139548161054703836)) (node (node (lf 12953329823) (lf 7527028273677414498334) (lf 12953329823) (lf 12953329823)) (node (lf 106115624304800) (lf 9298276037806919712880) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577847527) (lf 6936741473815424745508) (lf 16577847527) (lf 16577847527)) (lf 3375425))) (node (node (node (lf 1597587) (lf 139651063988252) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 138549740404776) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 1004417078864248894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 13153894448) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 900827140743299136) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 9150503893848021368884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778311) (lf 6567779557548658819084) (lf 778311) (lf 778311)) (lf 16980549813)) (node (node (lf 1237127) (lf 1116992771199516700) (lf 1237127) (lf 1237127)) (node (lf 35738221977645) (lf 136355548954736) (lf 35738221977645) (lf 35738221977645)) (node (lf 1013431976714698912) (lf 103364025614356) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1148555360443547838)) (node (node (lf 88255274414894044227608610) (lf 9371756724247253647390) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758931077) (lf 1004396184787566604) (lf 13758931077) (lf 13758931077)) (node (lf 132506789404841) (lf 97867541135396) (lf 132506789404841) (lf 132506789404841)) (lf 3539279))) (node (node (node (lf 10000375941) (lf 878307491728326696) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 8855446054063609479208) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 15839518828) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 8707718990081450033212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758734477) (lf 1080987063388209219) (lf 13758734477) (lf 13758734477)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 1098955282677366796) (lf 761931) (lf 761931)) (lf 17114783927)) (node (node (lf 1269787) (lf 1080969471201902620) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 8855365002464456196160) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925315) (lf 801734202898137130) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 127005875314855) (lf 131951999451166) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 14966439950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 855775192826642470) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 1144021519816441908) (lf 13355835527) (lf 13355835527)) (node (lf 3288686631) (lf 138550008840236) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192777) (lf 7231889363602151653384) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 134154378182736) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071631) (lf 1134993975837704220) (lf 14027071631) (lf 14027071631)) (node (lf 134702322573461) (lf 9298167919530025418806) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 6936741461720796839950) (lf 1663131) (lf 1663131)) (lf 17114816755)) (node (node (lf 10551960982613777399830) (lf 1080977167783411740) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 9298239987019668127816) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443580645) (lf 1062952876890751036) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 57727112241161) (lf 8855446048566051340318) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 1071979317867429924) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 97867943788586) (lf 15772246187) (lf 15772246187)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7084369471799921393704) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 127558314950704) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 855787287454646320) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490266249) (lf 15033720928) (lf 13490266249) (lf 13490266249)) (node (lf 3288703017) (lf 7379562419573154644020) (lf 3288703017) (lf 3288703017)) (node (lf 16443285653) (lf 6272559594774731063308) (lf 16443285653) (lf 16443285653)) (lf 136905641320629)) (node (node (lf 1220755) (lf 900818886352863260) (lf 1220755) (lf 1220755)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 9002749779680795328532) (lf 1827023) (lf 1827023)) (lf 9335178535360133824700)) (node (node (lf 1843361) (lf 9297915704756752678942) (lf 1843361) (lf 1843361)) (node (lf 12953551008) (lf 1004392885984198664) (lf 12953551008) (lf 12953551008)) (node (lf 15503777959) (lf 9002776810074652622884) (lf 15503777959) (lf 15503777959)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 7600923341861002149928) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854109071898083468) (lf 1004417079266902084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090831) (lf 15570108464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 24740957888517) (lf 1008911880586788928) (lf 24740957888517) (lf 24740957888517)) (node (lf 819754100241744018) (lf 9298167918430513791028) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (lf 8523817079)) (node (node (lf 10671546503) (lf 13422362652) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 139654620758136) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 90170691289124) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 95119098552453) (lf 7527091324072197799966) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 1071979316256817164) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803301) (lf 9002857874867945439268) (lf 136905372803301) (lf 136905372803301)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 1144021519011135528) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 9150666016837537234984) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125265038) (lf 10738532360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 8560172059089269456956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480971) (lf 756691601501437980) (lf 10671480971) (lf 10671480971)) (node (lf 7852236853) (lf 7527136373262611120182) (lf 7852236853) (lf 7852236853)) (node (lf 1007691) (lf 7010609501709550452748) (lf 1007691) (lf 1007691)) (lf 8121131113)) (node (node (lf 86871821664394) (lf 918844280247222300) (lf 86871821664394) (lf 86871821664394)) (node (lf 1135012671898681516) (lf 9298167925027583557696) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8929278100447367282850) (lf 1044928582776586282) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293461)) (node (node (lf 8486322021408760414342) (lf 7379562407478526738462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 122606687879206) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 8560136018197622521894) (lf 1925227) (lf 1925227)) (lf 3178861))) (node (node (node (lf 1122313) (lf 878307492667850806) (lf 1122313) (lf 1122313)) (node (lf 4228259879) (lf 7527091336166825705524) (lf 4228259879) (lf 4228259879)) (node (lf 14027448525) (lf 846751500763267080) (lf 14027448525) (lf 14027448525)) (node (lf 1085498367919587536) (lf 130857722298476) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027071625) (lf 864783491727163420) (lf 14027071625) (lf 14027071625)) (node (lf 134702322458773) (lf 9372080996614564446262) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 9529851918) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347548)) (node (node (lf 88521357615255) (lf 1117015860944044060) (lf 88521357615255) (lf 88521357615255)) (node (lf 105565935550622) (lf 8855446073854818779212) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 13154648132) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 2751766537) (lf 9150666011339979096094) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 1004406082137194534) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 8707709972986590625834) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 109964249595932) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 9371765736944066543656) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724033677) (lf 1826864) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167116) (lf 1062952873400696880) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 8855301945472603127860) (lf 7583703081) (lf 7583703081)) (node (lf 16376168596) (lf 738678309214519308) (lf 16376168596) (lf 16376168596)) (lf 139104933028069)) (node (node (lf 1482901) (lf 1116991671687872540) (lf 1482901) (lf 1482901)) (node (lf 4362526761) (lf 123159127523406) (lf 4362526761) (lf 4362526761)) (node (lf 12986944728738600517712) (lf 9002776801278559600660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014)) (node (node (lf 417827) (lf 98966650126366) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1004406080123928584) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 855774093315014692) (lf 62129453998121) (lf 62129453998121)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 900827138461597726) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 9298023796645367906344) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 14966882372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 16375513136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9887797121270128132100) (lf 1135014321366990912) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1089971177395601554) (lf 9372026952319524274228) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 6936741460621285212172) (lf 1826967) (lf 1826967)) (lf 8523800631)) (node (node (lf 10134659209) (lf 16107044892) (lf 10134659209) (lf 10134659209)) (node (lf 68723570810909) (lf 8265042170506912530496) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 1098968479770247204) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 9150404802561591132190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165191) (lf 1004393985898496014) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899561) (lf 114360215797796) (lf 136904835899561) (lf 136904835899561)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 9372080988917983051816) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 6936714436824497684488) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 127555966140476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892837519) (lf 10603446300) (lf 13892837519) (lf 13892837519)) (node (lf 33538661720085) (lf 9150449851752004452406) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827037) (lf 107761535320076) (lf 1827037) (lf 1827037)) (lf 136905708437736)) (node (node (lf 10478020865789331144716) (lf 1144024264971190300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823350956087) (lf 9298276011418640646208) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258149) (lf 97867272699952) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 2751782949) (lf 8855301933377975222302) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614601) (lf 130856850292846) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 801734195516145706) (lf 16040960235) (lf 16040960235)) (lf 3342701))) (node (node (node (lf 1188989886728839174) (lf 1008906378532118582) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7449600049) (lf 9150404814656219037748) (lf 7449600049) (lf 7449600049)) (node (lf 15101206735) (lf 9127198728) (lf 15101206735) (lf 15101206735)) (lf 7852679219)) (node (node (lf 114359947870348) (lf 1080956277062172700) (lf 114359947870348) (lf 114359947870348)) (node (lf 1098981675319459988) (lf 123158187999296) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 7674701296663068655630) (lf 8389369885) (lf 8389369885)) (lf 14020088509751603462204)) (node (node (lf 8191075032088930599054) (lf 1144046255204073500) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287656606) (lf 9371954909019137376334) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369543845) (lf 15973220462) (lf 15369543845) (lf 15369543845)) (lf 3260721)) (node (node (lf 7046832169) (lf 9372062969021915398174) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 122606955397162) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 7674728333653995716650) (lf 139104396091627) (lf 139104396091627)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 131954482479132) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 113260972589096) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1062972120223285308) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 936853181466918960) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 16913031292) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 8855337974269622157364) (lf 62126769446953) (lf 62126769446953)) (node (lf 729111) (lf 1062937482385784844) (lf 729111) (lf 729111)) (lf 136905641205941)) (node (node (lf 2080563207) (lf 864791188308672540) (lf 2080563207) (lf 2080563207)) (node (lf 8120705077) (lf 131956428636256) (lf 8120705077) (lf 8120705077)) (node (lf 1585320401457315920) (lf 8707664924895688933396) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204578889919)) (node (node (lf 1466531) (lf 8264952079822667284510) (lf 1466531) (lf 1466531)) (node (lf 11953940561512599404548) (lf 1004380791624548364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751488355205487591464) (lf 1098968476816900132) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055))) (node (node (node (lf 9463472261) (lf 819747502097350696) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 8265060171711282511912) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 14966980688) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788374734) (lf 134152364916786) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11610988683) (lf 1135017070347386952) (lf 11610988683) (lf 11610988683)) (node (lf 3557187605) (lf 109963377180726) (lf 3557187605) (lf 3557187605)) (node (lf 135254830006422) (lf 93467883945996) (lf 135254830006422) (lf 135254830006422)) (lf 16712130743)) (node (node (lf 10738647188) (lf 900825483422728220) (lf 10738647188) (lf 10738647188)) (node (lf 106115557138605) (lf 8265060184905422045248) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990887) (lf 855775199403425830) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 8412526040113556504708) (lf 109961766567966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 1004407180038225934) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 134151425392676) (lf 132506789159081) (lf 132506789159081)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 900818892459933748) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 105564659515436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 8560036922513145774088) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 114362363281476) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805698701) (lf 927828389891653660) (lf 10805698701) (lf 10805698701)) (node (lf 103915996995733) (lf 8265060179407863906358) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827019) (lf 765699907113009166) (lf 1827019) (lf 1827019)) (lf 8523849851)) (node (node (lf 85837127663780156267462668) (lf 1117004865827602460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 8265069196502723313736) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 846774597218435122) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 26940786663433) (lf 8855337962174994251806) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 1004406082002976804) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 1062942977795948586) (lf 16846282987) (lf 16846282987)) (lf 3482023))) (node (node (node (lf 11342520455) (lf 1144014371850010678) (lf 11342520455) (lf 11342520455)) (node (lf 7449436199) (lf 109963242962996) (lf 7449436199) (lf 7449436199)) (node (lf 15101206733) (lf 8560136001704948105224) (lf 15101206733) (lf 15101206733)) (lf 16846315699)) (node (node (lf 10403094675) (lf 900814488306286620) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 139650862661696) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810637) (lf 846764700808478740) (lf 1810637) (lf 1810637)) (lf 139104664527069)) (node (node (lf 8191210140077751713934) (lf 6715371534432717832222) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592305) (lf 9372026976508780085344) (lf 4362592305) (lf 4362592305)) (node (lf 16040927463) (lf 8560036937906308562980) (lf 16040927463) (lf 16040927463)) (lf 3309875)) (node (node (lf 128104447402149) (lf 7084360464600666636328) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 1071979318270083114) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 114360618450986) (lf 139104127639725) (lf 139104127639725)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 107213658325020) (lf 90117) (lf 90117)) (node (lf 1044928033423917192) (lf 9297969753449839362088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827885064449117683724) (lf 122608297689136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 1062947375842476080) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11342520453) (lf 13691805772) (lf 11342520453) (lf 11342520453)) (node (lf 7449600039) (lf 136351522422836) (lf 7449600039) (lf 7449600039)) (node (lf 8855446076609906966728) (lf 129751499767816) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13724936101522781798452)) (node (node (lf 1220629) (lf 819754091852234780) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 138551887888456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1040479) (lf 6567779561946705330196) (lf 1040479) (lf 1040479)) (lf 1139548161054703804)) (node (node (lf 15100813471) (lf 7600815249972386922526) (lf 15100813471) (lf 15100813471)) (node (lf 12953567420) (lf 9372081032898448162936) (lf 12953567420) (lf 12953567420)) (node (lf 16040911047) (lf 7010528450110397169700) (lf 16040911047) (lf 16040911047)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 810737553727979550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 139649252048936) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1062972120357503038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 1044949469739221040) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 918839888039215168) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 9298086853637220974644) (lf 100617462112403) (lf 100617462112403)) (node (lf 778263) (lf 6936714439023520940044) (lf 778263) (lf 778263)) (lf 16443547829)) (node (node (lf 1499287) (lf 1135007169977434140) (lf 1499287) (lf 1499287)) (node (lf 35738221977629) (lf 138554572243056) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 129752305074196) (lf 843877) (lf 843877)) (lf 1148555359906676926)) (node (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 122604942131212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 7231970443788607258660) (lf 136904835915977) (lf 136904835915977)) (lf 3293521))) (node (node (node (lf 11074117765) (lf 1008898681950502947) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 9150593959243499175976) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 15973736558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946257) (lf 8781505966376422457404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891447050372) (lf 1135030264486920288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 138550679928886) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 9395634188) (lf 1007709) (lf 1007709)) (lf 16577781943)) (node (node (lf 2080612379) (lf 1116998268757737500) (lf 2080612379) (lf 2080612379)) (node (lf 138551351550132) (lf 9371873836529263165504) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925283) (lf 846770199171924010) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 819747502366670982) (lf 136350046027806) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527523827993837576) (lf 1004396185324437524) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150634525732254580904) (lf 936839987327270950) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 4228259883) (lf 139649520484396) (lf 4228259883) (lf 4228259883)) (node (lf 12396716465226540220488) (lf 7674611221371986198536) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856721) (lf 129757942218856) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805682313) (lf 1144001175226662940) (lf 10805682313) (lf 10805682313)) (node (lf 103915996881045) (lf 9371954895824997842998) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056347) (lf 93468018163726) (lf 2056347) (lf 2056347)) (lf 17114816747)) (node (node (lf 10551960982613777399822) (lf 1117005965339246620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 9298276015816687157320) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241477) (lf 1098981673909780540) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 3288670245) (lf 9150593953745941037086) (lf 3288670245) (lf 3288670245)) (node (lf 1044949476249731208) (lf 14966620196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 7010609518202224869418) (lf 1941613) (lf 1941613)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 1597468) (lf 1106053) (lf 1106053)) (node (lf 129204227498123) (lf 8264961092519480180776) (lf 129204227498123) (lf 129204227498123)) (node (lf 112713566560397) (lf 129757338239024) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 882808885621522480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490266249) (lf 15033172035) (lf 13490266249) (lf 13490266249)) (node (lf 4362477613) (lf 7527136372163099492404) (lf 4362477613) (lf 4362477613)) (node (lf 16376365252) (lf 666609713886167052) (lf 16376365252) (lf 16376365252)) (lf 16980549875)) (node (node (lf 12147925139) (lf 918833285130780700) (lf 12147925139) (lf 12147925139)) (node (lf 4362526773) (lf 136353133035596) (lf 4362526773) (lf 4362526773)) (node (lf 2089183) (lf 90169885884436) (lf 2089183) (lf 2089183)) (lf 1139544861982818492)) (node (node (lf 15101075617) (lf 9371702681051725103134) (lf 15101075617) (lf 15101075617)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 93469494558756) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 8265006128515753967656) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1044957722250641476) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1099008059235991600) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089971177462849698) (lf 9371954894725486215220) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 103367511432038938879508502) (lf 91268860657676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121147447)) (node (node (lf 12282224791) (lf 13690830876) (lf 12282224791) (lf 12282224791)) (node (lf 68723839311901) (lf 139654889193596) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 801730904363253796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 125905692598437) (lf 7600878300367170224158) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 14966423564) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 103365099356196) (lf 132506789388489) (lf 132506789388489)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 9298239969427482083368) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 6125057697579801018376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 107764756545596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892706443) (lf 774706000279355420) (lf 13892706443) (lf 13892706443)) (node (lf 3557072917) (lf 7600923349557583544374) (lf 3557072917) (lf 3557072917)) (node (lf 614427) (lf 8707709956493916209164) (lf 614427) (lf 614427)) (lf 13872496543863466164312)) (node (node (lf 33537051025421) (lf 1080973869248479260) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1062942981286101034) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 1035927981061849222) (lf 7527136360068471586846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 122606956314666) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 103365233573926) (lf 7449976939) (lf 7449976939)) (lf 3195245))) (node (node (node (lf 1188972292462395396) (lf 918841538581725238) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288653839) (lf 7600878312461798129716) (lf 3288653839) (lf 3288653839)) (node (lf 132505178595529) (lf 882780298319101960) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507124990160) (lf 134156257230956) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 87970460827784) (lf 900812289282998300) (lf 87970460827784) (lf 87970460827784)) (node (lf 846776247694688404) (lf 109964048269376) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321693) (lf 7010564466812788293646) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675347516)) (node (node (lf 105014166282395) (lf 1144037459110920220) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650863194294) (lf 9298167931624653324364) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906676901) (lf 13959954512) (lf 15906676901) (lf 15906676901)) (lf 3162407)) (node (node (lf 7046766629) (lf 9298239963929923944478) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 1004407181648838694) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 8781496949281563050026) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 112161125400604) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 105564391079976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960662733) (lf 1062972119552196658) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368016167084) (lf 1071960072789655600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 9150449850652492824628) (lf 7583834161) (lf 7583834161)) (node (lf 134155184144532) (lf 765699906978791436) (lf 134155184144532) (lf 134155184144532)) (lf 16980582645)) (node (node (lf 12147925125) (lf 1135006070465789980) (lf 12147925125) (lf 12147925125)) (node (lf 8120705079) (lf 131955220676686) (lf 8120705079) (lf 8120705079)) (node (lf 12986944728738600517712) (lf 801722100888240148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 7084360459103108497438) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1004407179635572744) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 936838887815643172) (lf 66527500509225) (lf 66527500509225)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1008913529518686238) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 9371810772940340330536) (lf 33538393350157) (lf 33538393350157)) (node (lf 100948774286038799349235726) (lf 1044957723055947856) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452495) (lf 103366038880306) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887797121271134789642) (lf 1144019869408149568) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1482805) (lf 9372062981116543303732) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 7010528436916257636364) (lf 2023623) (lf 2023623)) (lf 16712130803)) (node (node (lf 10805764233) (lf 16643981340) (lf 10805764233) (lf 10805764233)) (node (lf 68723570745373) (lf 8855337980866691924032) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 11007164452) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 8412526040113757855906) (lf 9297978755151535980574) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 1004396184921784334) (lf 15503777927) (lf 15503777927)) (node (lf 128108474212521) (lf 127554355527716) (lf 128108474212521) (lf 128108474212521)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 98967589650476) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 8560027915313891016712) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 129754989428796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955787) (lf 864777994168942620) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299813) (lf 9371810780636921724982) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810635) (lf 114358605185036) (lf 1810635) (lf 1810635)) (lf 16712122600)) (node (node (lf 10478164980977407000588) (lf 927853678659469340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 7600977402648716738632) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 103364830920752) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 22542605918217) (lf 9150449838557864919070) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1004393987374891044) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 846770192460939306) (lf 16846266603) (lf 16846266603)) (lf 3285391))) (node (node (node (lf 1188989886728839172) (lf 1008913531129298998) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7449485327) (lf 9297978767246163886132) (lf 7449485327) (lf 7449485327)) (node (lf 16174948559) (lf 7010609499510527197192) (lf 16174948559) (lf 16174948559)) (lf 16846332147)) (node (node (lf 114359947870344) (lf 1134999473395925020) (lf 114359947870344) (lf 114359947870344)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 738678309751390228) (lf 1843421) (lf 1843421)) (lf 139105067245805)) (node (node (lf 8191210140627843104918) (lf 1135043453861691420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139650796011678) (lf 9298276019115222040654) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 16375873652) (lf 1892455) (lf 1892455)) (lf 3309873)) (node (node (lf 57727649128457) (lf 9372080983420424912926) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1004406082405629994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873101) (lf 8560172049193664806954) (lf 132507057873101) (lf 132507057873101)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 136350381572124) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 123156577386536) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886822541) (lf 1071979319478042684) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 1062953972912341040) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403045515) (lf 17046986878) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333661736) (lf 9150485879449511854132) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 680007) (lf 10738565132) (lf 680007) (lf 680007)) (lf 16712114357)) (node (node (lf 3691241495) (lf 900819985864507420) (lf 3691241495) (lf 3691241495)) (node (lf 8120606761) (lf 136354475212896) (lf 8120606761) (lf 8120606761)) (node (lf 123709958095056) (lf 9002812830075578630164) (lf 123709958095056) (lf 123709958095056)) (lf 140204578824383)) (node (node (lf 1351717) (lf 8855247890182446678046) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 122606285062156) (lf 13758963909) (lf 13758963909)) (node (lf 108807751488355205353373736) (lf 11006246948) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 8265069178910537269288) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967755) (lf 15571083368) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788341966) (lf 7231979464182001549372) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13758472331) (lf 1144024269602144328) (lf 13758472331) (lf 13758472331)) (node (lf 7852171315) (lf 112162400469046) (lf 7852171315) (lf 7852171315)) (node (lf 6510288969) (lf 801717702841729036) (lf 6510288969) (lf 6510288969)) (lf 17114783987)) (node (node (lf 10067542152) (lf 918839882200645660) (lf 10067542152) (lf 10067542152)) (node (lf 139101174472885) (lf 8855355995265201438784) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892547) (lf 1044926383753330726) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 3691323431) (lf 112160789856286) (lf 3691323431) (lf 3691323431)) (node (lf 44535120437257) (lf 1004410478573158414) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835670185) (lf 6936741474914936373286) (lf 136904835670185) (lf 136904835670185)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 927840490224205876) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 123156845821996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 91268592222216) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 127556503011396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026924173) (lf 1008893184392282140) (lf 14026924173) (lf 14026924173)) (node (lf 134702859460787) (lf 9298077847537477845046) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056415) (lf 6936723447322287325198) (lf 2056415) (lf 2056415)) (lf 17114833147)) (node (node (lf 10478164998020038557708) (lf 1135019264605519900) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341879) (lf 8855365006862502707272) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 1098976176351641650) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 57727649128487) (lf 9150485867354883948574) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044949476249747652) (lf 1004407181514620964) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 1098971775351783466) (lf 16040943819) (lf 16040943819)) (lf 3277173))) (node (node (node (lf 13490004103) (lf 1144021519950659638) (lf 13490004103) (lf 13490004103)) (node (lf 4228210703) (lf 112162266251316) (lf 4228210703) (lf 4228210703)) (node (lf 16174948557) (lf 103363220307976) (lf 16174948557) (lf 16174948557)) (lf 1126035163149394098)) (node (node (lf 12013707411) (lf 918828887084204060) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 113263120072776) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072797) (lf 1098966279941685268) (lf 2072797) (lf 2072797)) (lf 139104664527037)) (node (node (lf 1319071) (lf 92369580261406) (lf 1319071) (lf 1319071)) (node (lf 4362575921) (lf 9298276029010826690656) (lf 4362575921) (lf 4362575921)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375)) (lf 3244349)) (node (node (lf 128104447402121) (lf 7379508369780556333096) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1099000916034355242) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 127554758180906) (lf 130307900154029) (lf 130307900154029)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 107214463729692) (lf 90119) (lf 90119)) (node (lf 127554691580040) (lf 9371756729744811786280) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827939109294114947084) (lf 122608700391472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 1098976173398310960) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1384585) (lf 13826023502) (lf 1384585) (lf 1384585)) (node (lf 7449403407) (lf 138550545711156) (lf 7449403407) (lf 7449403407)) (node (lf 16443482309) (lf 134149546344456) (lf 16443482309) (lf 16443482309)) (lf 139104933028083)) (node (node (lf 1243022085866012676) (lf 12080021532) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1107986125593821334) (lf 139651399532616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778271) (lf 6936714443421567451156) (lf 778271) (lf 778271)) (lf 1139548161054572732)) (node (node (lf 123708011454623) (lf 8855193846986918133790) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624304800) (lf 1004379691844468744) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911015) (lf 7674611236765148987428) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 872488965) (lf 878300893987373086) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 7379562412976084877352) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 1071979319612260414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1071971067906097200) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 918841539252813888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 8855446060660679245876) (lf 133602945179827) (lf 133602945179827)) (node (lf 974919) (lf 8707601870102859120652) (lf 974919) (lf 974919)) (lf 9298276040563618513076)) (node (node (lf 10671546515) (lf 1144014369366392860) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 139654083887216) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 134150351650836) (lf 942181) (lf 942181)) (lf 1148553160883421374)) (node (node (lf 88255274414891845003001860) (lf 7084369466302363254814) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1004406080392364044) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 7674692301558441803812) (lf 136904835915945) (lf 136904835915945)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 1008898681950724136) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 9298167911833444024360) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 16376389748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946225) (lf 104466221613116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 1144037463741677664) (lf 1171471) (lf 1171471)) (node (lf 4094074917) (lf 139650191573046) (lf 4094074917) (lf 4094074917)) (node (lf 761883) (lf 8707664920497642422284) (lf 761883) (lf 761883)) (lf 9372063017957968363702)) (node (node (lf 10671579283) (lf 1135012667535654940) (lf 10671579283) (lf 10671579283)) (node (lf 138551351550124) (lf 8855446067257749012544) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990851) (lf 882798996190953514) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 1035927981128999074) (lf 138549069316126) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877768) (lf 1062972117538930708) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579047833768) (lf 1044926379994775590) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 3288686607) (lf 100067638165556) (lf 3288686607) (lf 3288686607)) (node (lf 114912858317001) (lf 8560054936911655288840) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367919587536) (lf 130857453863016) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026907785) (lf 819747494782369820) (lf 14026907785) (lf 14026907785)) (node (lf 134702859460773) (lf 9298239977124063477814) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126021967398912154) (lf 846754799298150414) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 2072701)) (node (node (lf 10551960982613777367054) (lf 1144027563506122780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 8265069198701746569292) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 12617777212) (lf 15638241445) (lf 15638241445)) (lf 3260709)) (node (node (lf 26940786647049) (lf 9298167906335885885470) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1004396186532397094) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 7231970447087142141994) (lf 68727060930637) (lf 68727060930637)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 105564055535644) (lf 1138821) (lf 1138821)) (node (lf 94569476931722) (lf 9150404808059149271080) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871693) (lf 130856849883184) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 936852081955274800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 7600923348458071916596) (lf 7583703085) (lf 7583703085)) (node (lf 14765555860) (lf 8707529812508821061644) (lf 14765555860) (lf 14765555860)) (lf 139104664576181)) (node (node (lf 12147925125) (lf 1008905279020367900) (lf 12147925125) (lf 12147925125)) (node (lf 3691421737) (lf 138552156323916) (lf 3691421737) (lf 3691421737)) (node (lf 1826975) (lf 765693303735009300) (lf 1826975) (lf 1826975)) (lf 2089087)) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1004396184519131144) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 801730896981262372) (lf 66528037642313) (lf 66528037642313)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 864780749256523806) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 8855301938875533361192) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028331806735) (lf 1062972120760156228) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 15838576688) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887652997285959254020) (lf 1080969474624847936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 9150666023434607001652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827015) (lf 765688905688498188) (lf 1827015) (lf 1827015)) (lf 8523800691)) (node (node (lf 12282159239) (lf 13825064988) (lf 12282159239) (lf 12282159239)) (node (lf 33538661785629) (lf 7527172407557188288576) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 846766900637040676) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 99517145063557) (lf 8264961087021922041886) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 122606285078542) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 107763145932836) (lf 132506789388457) (lf 132506789388457)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 918841537910636588) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 9372026945722454507560) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 6272631650169745866760) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 8560226102284798001212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480967) (lf 810734797835190300) (lf 10671480967) (lf 10671480967)) (node (lf 7852171301) (lf 8265006136212335362102) (lf 7852171301) (lf 7852171301)) (node (lf 1007643) (lf 103363488743436) (lf 1007643) (lf 1007643)) (lf 136905708437736)) (node (node (lf 33537050976269) (lf 1117002666804314140) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592311) (lf 9150666030031676768320) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1098971778305130538) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 1384489) (lf 7600923336363444011038) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 14966587440) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 8560226090190170095654) (lf 7315742795) (lf 7315742795)) (lf 3244397))) (node (node (node (lf 9740205152082650513412) (lf 1008906378532012067) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485351) (lf 8264961099116549947444) (lf 7449485351) (lf 7449485351)) (node (lf 14027448521) (lf 936823494652854280) (lf 14027448521) (lf 14027448521)) (lf 132507124957392)) (node (node (lf 936836692953890952) (lf 918826688060915740) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1098981675319574692) (lf 112163071557696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369933) (lf 7010609502809062080526) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675216444)) (node (node (lf 105014166282391) (lf 1117024657037197340) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 9298276018015710412876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443547845) (lf 15570567272) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 57727112224777) (lf 9372026940224896368670) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 1062972118746890278) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 103365502009386) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 112163272884252) (lf 1138823) (lf 1138823)) (node (lf 128654337392778) (lf 109962437656616) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323533) (lf 14966734898) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 1098981670956531760) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 9298023803242437673012) (lf 62125695672361) (lf 62125695672361)) (node (lf 729159) (lf 87970325856268) (lf 729159) (lf 729159)) (lf 139104933028021)) (node (node (lf 1237015) (lf 1144013269854748700) (lf 1237015) (lf 1237015)) (node (lf 8120623145) (lf 136353267253326) (lf 8120623145) (lf 8120623145)) (node (lf 1585320401457348696) (lf 1062930883168043028) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884494345342271550)) (node (node (lf 1368227) (lf 7379508364282998194206) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1071979315988381704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820840) (lf 1044925280483147812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 1116982328389730334) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 8265042157312772997160) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465358) (lf 1062972121565462608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374758) (lf 9003074055346641010738) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81000834017453136196747268) (lf 1144021520621748288) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094074931) (lf 9372080995515052818484) (lf 4094074931) (lf 4094074931)) (node (lf 1630359) (lf 8707628891700623392780) (lf 1630359) (lf 1630359)) (lf 17114800375)) (node (node (lf 10805747849) (lf 16912449564) (lf 10805747849) (lf 10805747849)) (node (lf 11658630518499183001628) (lf 9371846814931498893376) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1876131) (lf 765703206855852070) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 9371765731446508404766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 122605076348942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 9003074047650059616292) (lf 136905372803273) (lf 136905372803273)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 100067101294636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 90169080578056) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 130854501072956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927828394254614662) (lf 900806791724777500) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987297813) (lf 9298059833138968330294) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 129751768203276) (lf 2056413) (lf 2056413)) (lf 16712106216)) (node (node (lf 10478164998020038606868) (lf 1008918473160097820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 8265060189303468556360) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 129753110380592) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 57727112241189) (lf 9298023791147809767454) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1004396186398179364) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 855777391849898026) (lf 15906726091) (lf 15906726091)) (lf 3375473))) (node (node (node (lf 1122439) (lf 1135007172595253302) (lf 1122439) (lf 1122439)) (node (lf 4228210727) (lf 9371765743541136310324) (lf 4228210727) (lf 4228210727)) (node (lf 132505178579145) (lf 7231970428395444469768) (lf 132505178579145) (lf 132505178579145)) (lf 16443662515)) (node (node (lf 114359947853960) (lf 810742494416699420) (lf 114359947853960) (lf 114359947853960)) (node (lf 4228309043) (lf 136352327729216) (lf 4228309043) (lf 4228309043)) (node (lf 15101305037) (lf 765699907515662356) (lf 15101305037) (lf 15101305037)) (lf 139105067245757)) (node (node (lf 8191210140627843104910) (lf 1144052852273938460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 9150666047623862812768) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 747687701318516772) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 7046766601) (lf 94569274638376) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 1004407181917274154) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 107763548586026) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 136352529055772) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 131952670539816) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 14966816828) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 936856480001851440) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 17047249022) (lf 11476787339) (lf 11476787339)) (node (lf 11289650596080848748562) (lf 9298059832039456702516) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 974931) (lf 6272631652368769122316) (lf 974931) (lf 974931)) (lf 16980549861)) (node (node (lf 1237139) (lf 918834384642424860) (lf 1237139) (lf 1237139)) (node (lf 8120705065) (lf 138553498501216) (lf 8120705065) (lf 8120705065)) (node (lf 1013431976714698912) (lf 97866467393556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 140204310388927)) (node (node (lf 29140078370853) (lf 9150395795362336374814) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495621) (lf 1004392886252634124) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803303) (lf 8707664933691781955620) (lf 136905372803303) (lf 136905372803303)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8855364989270316662824) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 1071986468652433516) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 7674701321951836094524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11610988677) (lf 1008918479804039244) (lf 11610988677) (lf 11610988677)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967257) (lf 846753699786522636) (lf 8120967257) (lf 8120967257)) (lf 16577880247)) (node (node (lf 10738647176) (lf 927847081589604380) (lf 10738647176) (lf 10738647176)) (node (lf 139101174472877) (lf 9371864829330008408128) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892515) (lf 11141382182) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 88859811120682653817520134) (lf 113260301500446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1004417075643023374) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 93469628776486) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162467))) (node (node (node (lf 10134610055) (lf 1116991674574110772) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 765686706665242632) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 129755526299716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805698697) (lf 1080950779503951900) (lf 10805698697) (lf 10805698697)) (node (lf 99517816152213) (lf 9371873831031705026614) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 7010510423617259749390) (lf 1826971) (lf 1826971)) (lf 16980599027)) (node (node (lf 1302559) (lf 1144026463994478620) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 8855446071655795523656) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 11946688562) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 2751782921) (lf 9371846796239801221150) (lf 2751782921) (lf 2751782921)) (node (lf 936859236700815496) (lf 1044957720103157796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 11408900138) (lf 16040943787) (lf 16040943787)) (lf 3309941))) (node (node (node (lf 1122437) (lf 12886237248) (lf 1122437) (lf 1122437)) (node (lf 7449600043) (lf 113261777895476) (lf 7449600043) (lf 7449600043)) (node (lf 15101206729) (lf 107761266884616) (lf 15101206729) (lf 15101206729)) (lf 2007157)) (node (node (lf 12013723795) (lf 927836086473162780) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353229) (lf 10738630676) (lf 16980353229) (lf 16980353229)) (lf 139104664395965)) (node (node (lf 12953329823) (lf 7084306415907579953182) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047702576) (lf 9372063005305799114848) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 765702099828031524) (lf 15638257863) (lf 15638257863)) (lf 3277117)) (node (node (lf 128104447385737) (lf 8264952085320225423400) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 14966669354) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 9003074050948594499626) (lf 139104396091621) (lf 139104396091621)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 107214597963804) (lf 155655) (lf 155655)) (node (lf 127554691563656) (lf 100066832859176) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114897932) (lf 122609505796144) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 11945787440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1646729) (lf 15033172003) (lf 1646729) (lf 1646729)) (node (lf 7449600015) (lf 139650057355316) (lf 7449600015) (lf 7449600015)) (node (lf 16443482261) (lf 6051198665889813790732) (lf 16443482261) (lf 16443482261)) (lf 16712114419)) (node (node (lf 12147925139) (lf 864790088797028380) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220062870) (lf 123158993305676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 8707601874500905631764) (lf 1843423) (lf 1843423)) (lf 1139548160517701820)) (node (node (lf 1581217) (lf 9150341752166807830558) (lf 1581217) (lf 1581217)) (node (lf 12953567392) (lf 1004380791356112904) (lf 12953567392) (lf 12953567392)) (node (lf 16577781927) (lf 8707628904894762926116) (lf 16577781927) (lf 16577781927)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 878301993499017246) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 7527136365566029725736) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854107422429315212) (lf 14966833214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 13959299120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 927847087293972544) (lf 1155085) (lf 1155085)) (node (lf 133602810945683) (lf 9150593965840568942644) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 9002749775282748817420) (lf 581655) (lf 581655)) (lf 2023543)) (node (node (lf 12282159251) (lf 12885426204) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 138555109113976) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 765702107344224292) (lf 876647) (lf 876647)) (lf 9408965512754617893054)) (node (node (lf 99517413531813) (lf 7379517371482252951582) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 1004407179904008204) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 8707709969688055742500) (lf 128108608430249) (lf 128108608430249)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 1144006675268616232) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 9371954888128416448552) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297806) (lf 765699906710355976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 7674728343549600366652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301854223) (lf 1144052856904466556) (lf 5301854223) (lf 5301854223)) (node (lf 4094074901) (lf 7379562420672666271798) (lf 4094074901) (lf 4094074901)) (node (lf 1007699) (lf 97865930522636) (lf 1007699) (lf 1007699)) (lf 2039929)) (node (node (lf 10671579275) (lf 1144019866924613660) (lf 10671579275) (lf 10671579275)) (node (lf 138551150149804) (lf 9150593972437638709312) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990819) (lf 936842191719497770) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 1035920284480454790) (lf 139648580960286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 14966489108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052578913616040) (lf 11140464678) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 864791194952532022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485355) (lf 7084369478396991160372) (lf 7449485355) (lf 7449485355)) (node (lf 132505178595533) (lf 93467615510536) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507124990184) (lf 134155988795496) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14027071629) (lf 11274616860) (lf 14027071629) (lf 14027071629)) (node (lf 134702859460757) (lf 9298276005921082507318) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321741) (lf 936826793187737614) (lf 6510321741) (lf 6510321741)) (lf 68727329366077)) (node (node (lf 86441664369572064459407374) (lf 1080987063388209180) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 8855365009061525962828) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443613413) (lf 12751994942) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 57727649128485) (lf 9371954882630858309662) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 122606686961702) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930605) (lf 7674692304856976687146) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 107215269134364) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 9297978760649094119464) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306155323589) (lf 134155384815664) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1044938474622779440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739467) (lf 16107462768) (lf 1006739467) (lf 1006739467)) (node (lf 4362477609) (lf 8265006135112823734324) (lf 4362477609) (lf 4362477609)) (node (lf 16376365204) (lf 81373255860236) (lf 16376365204) (lf 16376365204)) (lf 16443662517)) (node (node (lf 1220741) (lf 1080962874132037660) (lf 1220741) (lf 1220741)) (node (lf 8120623157) (lf 139651667968076) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 8707628896098669903892) (lf 1843297) (lf 1843297)) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 6715425577628246376478) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 122604673695752) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 846766893926055972) (lf 66528037642281) (lf 66528037642281)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 878307491057238046) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 9150449844055423057960) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556295) (lf 1071979320014913604) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 15972810800) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9887797112474035109892) (lf 1080971125838446656) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089970077883973778) (lf 9298239976024551850036) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023647) (lf 6567806579146423091212) (lf 2023647) (lf 2023647)) (lf 8523800679)) (node (node (lf 10805764245) (lf 15033171996) (lf 10805764245) (lf 10805764245)) (node (lf 68723570810925) (lf 7600959383852160712768) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 1062939682751217700) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 125906229469349) (lf 8855256897381701435422) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 1004392886386851854) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 8560226089090658467876) (lf 136904835899593) (lf 136904835899593)) (lf 3375457))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 9298275998224501112872) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 738665108900970504) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 114361826410556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706439) (lf 819741997224149020) (lf 13892706439) (lf 13892706439)) (node (lf 7852171285) (lf 8855301946572114755638) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608356753915930) (lf 8707718963693170966540) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16712122612)) (node (node (lf 51129237020685) (lf 1135017065582231580) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356211743) (lf 9298239982621621616704) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 11409817642) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 26940786663461) (lf 8265006123018195828766) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 122608298491966) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763)) (lf 3309933))) (node (node (node (lf 9740205152082650513412) (lf 1008906383028650038) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228259855) (lf 8855256909476329340980) (lf 4228259855) (lf 4228259855)) (node (lf 132506252353743) (lf 1044909887320358920) (lf 132506252353743) (lf 132506252353743)) (lf 132506990739664)) (node (node (lf 114358739894408) (lf 1008898681950502940) (lf 114358739894408) (lf 114358739894408)) (node (lf 1098981675319574676) (lf 113262583201856) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241755165) (lf 103363622961166) (lf 6241755165) (lf 6241755165)) (lf 14020088513050138345532)) (node (node (lf 105014166282383) (lf 1135039055815114780) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650863194270) (lf 8855446074954330406990) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443547813) (lf 15839002732) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 3288670217) (lf 9298275992726942973982) (lf 3288670217) (lf 3288670217)) (node (lf 15772278987) (lf 14966636582) (lf 15772278987) (lf 15772278987)) (node (lf 110016824868412175078228012) (lf 8707718980185845383210) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 123158389325852) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 112161460944936) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1004407183125233724) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 12616958000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 9371810779537410097204) (lf 62126769446957) (lf 62126769446957)) (node (lf 974937) (lf 846764700271607820) (lf 974937) (lf 974937)) (lf 16712114405)) (node (node (lf 2080563219) (lf 12214255644) (lf 2080563219) (lf 2080563219)) (node (lf 4362510377) (lf 138552290541646) (lf 4362510377) (lf 4362510377)) (node (lf 1585320401457348688) (lf 9932505108) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 115457101795695841518534718)) (node (node (lf 1400995) (lf 7527082316872943042590) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 14966390792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 1062939679261065252) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 1116999920575774750) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 9298059825442386935848) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 1071979320820219984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796814) (lf 129754318340146) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887797121271134789636) (lf 1008916280780783688) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3557187621) (lf 105565330604086) (lf 3557187621) (lf 3557187621)) (node (lf 2023575) (lf 9002776796880513089548) (lf 2023575) (lf 2023575)) (lf 16712130791)) (node (node (lf 87970997764232) (lf 17046683676) (lf 87970997764232) (lf 87970997764232)) (node (lf 11658900736126696718380) (lf 7600977398250670227520) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1925351) (lf 91270202916902) (lf 1925351) (lf 1925351)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 105563719991326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1004406080526581774) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 129753378816036) (lf 136905372803241) (lf 136905372803241)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 878307492533633076) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 9297978762848117375020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843434569) (lf 747672308155727880) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 134153036005436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 918821190502694940) (lf 9597722761) (lf 9597722761)) (node (lf 103915996995749) (lf 9371846809433940754486) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810587) (lf 134149814779916) (lf 1810587) (lf 1810587)) (lf 2056315)) (node (node (lf 10478164998020038606860) (lf 1080976068271767580) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823350956063) (lf 8855355999663247949896) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 1310768) (lf 7315693605) (lf 7315693605)) (lf 3408159)) (node (node (lf 3288670247) (lf 9371810767442782191646) (lf 3288670247) (lf 3288670247)) (node (lf 128106595131529) (lf 122606552743972) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 936842186350526506) (lf 15906726059) (lf 15906726059)) (lf 3457393))) (node (node (node (lf 11342520455) (lf 1135014320695902262) (lf 11342520455) (lf 11342520455)) (node (lf 2886000655) (lf 105565196386356) (lf 2886000655) (lf 2886000655)) (node (lf 14027432137) (lf 7674692286165279014920) (lf 14027432137) (lf 14027432137)) (lf 16577880243)) (node (node (lf 3422724115) (lf 11543085084) (lf 3422724115) (lf 3422724115)) (node (lf 3691405351) (lf 138551351017536) (lf 3691405351) (lf 3691405351)) (node (lf 16980386013) (lf 801728704534691860) (lf 16980386013) (lf 16980386013)) (lf 139105067180221)) (node (node (lf 8191210140627843072142) (lf 6641584558137745408030) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592317) (lf 9298240000213807661152) (lf 4362592317) (lf 4362592317)) (node (lf 7047274535) (lf 7674593222366639472676) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 1004410480452206634) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 8560226092389193351210) (lf 139104127639757) (lf 139104127639757)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 138551552344092) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 136350717116456) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 1004410481794383934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 1044942872669356080) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624270987) (lf 900825489529700416) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854242) (lf 9371846808334429126708) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 679959) (lf 738667307924226060) (lf 679959) (lf 679959)) (lf 139104664461493)) (node (node (lf 1302679) (lf 1008906378532012060) (lf 1302679) (lf 1302679)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 9002857866071852417044) (lf 123709958095008) (lf 123709958095008)) (lf 1148555360443678942)) (node (node (lf 88253503491431971867082756) (lf 9297969747952281223198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 1004393985764278284) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404873) (lf 9002812838871671652388) (lf 132506789404873) (lf 132506789404873)) (lf 3490127))) (node (node (node (lf 13221568645) (lf 864783498371137576) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 9371873823335123632168) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717199) (lf 1099008066416705644) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 8560145037491505184828) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 1080987063388209187) (lf 13758472325) (lf 13758472325)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901705) (lf 1062926485121531916) (lf 8120901705) (lf 8120901705)) (lf 17114783975)) (node (node (lf 10738630792) (lf 1008911876090232860) (lf 10738630792) (lf 10738630792)) (node (lf 139100905971885) (lf 8265069192104676802624) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990891) (lf 93469226172458) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 100616656707719) (lf 123155906297886) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 1071979316391034894) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063144) (lf 846767993437683750) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 1144013272338382900) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 136350985551916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192781) (lf 6936741458422261956616) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 129756331606096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14026924169) (lf 1116979577059786780) (lf 14026924169) (lf 14026924169)) (node (lf 134702322573477) (lf 9150593966940080570422) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 91268994875406) (lf 2056395) (lf 2056395)) (lf 16980599019)) (node (node (lf 10551960965571011592206) (lf 1008919572671741980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 9150593976835685220424) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 855787294031331388) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 7046766631) (lf 9150503881753393463326) (lf 7046766631) (lf 7046766631)) (node (lf 1044945627757707400) (lf 1062972118612672548) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250155) (lf 8707664936990316838954) (lf 16846250155) (lf 16846250155)) (lf 3342709))) (node (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (node (lf 7449436175) (lf 123157382692916) (lf 7449436175) (lf 7449436175)) (node (lf 16174948553) (lf 8560226073697495678984) (lf 16174948553) (lf 16174948553)) (lf 68727597867061)) (node (node (lf 12013756563) (lf 1080958476085461020) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 131954818023496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 6272631656766815633428) (lf 794719) (lf 794719)) (lf 139104127525053)) (node (node (lf 15100813471) (lf 7379454321087469649950) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421857) (lf 9372081019704308629600) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257831) (lf 6567806592340562624548) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 92919873962120) (lf 8855247895680004816936) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 122607492284464) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 129753781469226) (lf 132507057823949) (lf 132507057823949)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p26544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf27b6c0c51ed93d6e26b84d11eb53ef6043813c8a43141c2904fbb80fa01d40114fb98d523cea797c4ff097a13a47974fb78d761afc2a44fb5899a3d2a3c3c7890f0d3ece3fd879d8fb21e727d8c60308f610927d7c6db0e413eb635084fb0e093eae0a185051f553e1e282835d1f0d3eae27585150f5e1fdc3aa8fa986b239d27d3c33b07113e9625e84eb0a293e8e3888f530a29148624085209f4304442474f9f8a060d7c7a34511897611842884f9d9ce6008a7cdc47308913e662d485490be21b7c3804f978aca06ca78ac1551e2a1fd27cac50d06c23e4c02a81769f2714341b08f5d1e1e05140114f878db23e1c73a4f6789f6123a3dbc7810f0a1fdc3dc87550f6e3d9c0b04f9186ae140c310829306fa1e043fb87550fea058425487148ebb1e243ae4f8f9ac60b346964f8d89ea11e428e4f8b89c61c127c4c6b70d6615227c3ce7f1e953e163c087850fee1ee43aa87b702c2131428a4f1f9e3e1fd27c1c62f08853e06285836502e6138c3904f5f9ebe1d527bfc43d0c6d3df637186e10a913d5e370867a8eb71d6c7ab837c9ef709fc7094f7981a211127bbc4f9091d3dd61cd848a9ee70d2c7a04f7188d20fa42104f6f89d213fc3c087af0fd60df428b864f0ddd3db605380ea9ed71ee43db4efd8ba2197477e4f6981f60aa21d6c3ad09713cb62d48f2c9dbf15e42af8ede9ecf126428a4f658596363a7b1ce33056e36aa34cc6890d3215227b0c6270c56152279bc5031e6d3d7e3fb87ae9ebb14341b08f5b825605ca79bc5150f5e1fdc3aa87f51e6d1fb628187ec9e7313c479c4f498a0e3d227acc147019205c27abc7b90f093d562da86d29ea71ebc7a8c7f70fe93d3e27e86030e0d3d3628186b106a21c427a5c5030d620d743884f3986ae3ce27a4c4f30a3d3d1e31087129e8b0d5c28287ed89d23c6c79d87ed092e1fbc3d885149e87141c7914f4185260df279fc3a907c13cf63f787ec9e77140c36c8f1b0e221fb43f787f89e73140c36c8f1b0fda1fbc3ab87f91e6f058425487109e6b05f4799c11f02713cc62bc871e9e5f1bb428a879f8f3e1fb2796c6b50a1616742a486e30c4e1c7a795c12302713ca634b859b0a911a4634286910a913c9e3dc875a9e4b1ae4367474f8fde1d3a791c4f70a3d3c8625b86ce9e3f1fdc3c04f1d82461b041814f1b8db21bb278cc1430c16055478bc7551e2b1fdc3a6461b8a0e186a789c6b51e231a6c3674f0f828e05ca0d1c03703453c3627c839b0919162604b8eac8b0f16242c384b89e17177431a4f098d821c823efc1950b121f7a783c53f0a8603fc1574f058082030a781c4b507b93c062af85be9dff15842df4efd8abe1852109c197012e091c1094efb8bae025c12582129d9b3b343b04edb8afe3b6a77cc6fb0ace18623bdc0a109c91d8e3bd8762885316142ee842903953bde2eb820e9de7066477947d38ada1a923bec7d30ef93bd62bc86349de703ec1708eb09de316ec3684e9b83320be41588e9b0a7200540e54eef813a0842762c38b1d891e463d687909ddb103420e84e49dd715ec2a44ee9875a008a1cbc38b072d3b9e0cc85370a7e072c00b82b09dcb066400a801b039614e415842d3831a156c16981a09dc7023c0564ee18ac2170276fc65d0b811f7e03281c88e5f1cbc3ef47c38fc21f0a76ec5d10c253b6e02f81ca8e7b1fa439e4ed98a7e18d23bdc7e10ef53b5e2ef84e49dab0e2c2ac83988fbb064c02382e303711dd63f387748e17137c212404f809e1f72381c70309aa1c2a769c06509711f6e2bc85c08f1f1e3c3e987da8e8f03dc3c7872b8e561d1c0824ed18326010c12681b09d9f017c0e34ecd8fd21db2765c1c3038a005429b82149d5f064c75747d18e5e1f423b5c7e70ed53b260c9804b0ae206da763c553071600c4762c3ff07311f263e485ec80c30e3c03084410b060ed22eac5d30baa1392761c1930ade19d40dc800f05593b0633a86a49d7f175c108429d81ee0a723a4c38d009615c41d1472d820a013e3968748800f0644003804f05420bcc0e44e938322077c17b8e93000e0a82214c0150421108e21484d308453af63e787418f5a1d0275dc73f0f1b1f843c64eb98326012c2b881b49d6f1f3475ac7e10ec53ace2f080a304253ac633a82ae9d5f15bc33a82af001e06e2756c5dd0421186e279851c8c2f185c297861a9d571fdc3aa4ea98ad21c02753c20503fe15942de49e9814613924ecc09d0bae08524c3c5850ba218f22e3c5c712fe276c2c789d8930b141c23e851c8b8f171c4c3858d1309171e2c8859313d117162e3852d0b893a9628384b898a7076c0e78c529d47141c28f4e878a123a1a750c3cb09713a7e2ee8636980b301425c4e9d974e12e274dc2b10a7e085274cc5df04213a5e73c81791d2b051c0114e938aee06f22cdc5db0bb213922ccc59b0a461662748c14701493a3e27581530a263a363a7879f8fde1ec2398c7310f3d3a2e088813a894712a425187109d1314241d483e908ca1112743c3a908913a161f4841e9d0719e4157463b8bba085231cc63b0a6e18e2740c7111cff1d6c3dc87fc9cfb02841094e7b8b9e17aa73cc125028a05e273bc5610b7917de2fb86090a91182e28281431ced17e62fc860b0a9139de1a78e7582360582739c09501321392738c5430a5e011c0dc4e6f81f60ab2736c18d0345) (q (ReplayFast.packedGroup 6 0x4f2847c79d0f69423608f813ca117129c219508988a23e6a843c5d10c2942161b38172a10740743325081808a0e8a83fc5b70da941f6390871f069618740b2843520f71e743ac405d80ba0eb228dc4f70a3541e62fb83eb083d41de264870ea0eb13343885073873a0f727daceab1ea23ed473a50718b9615342cb85ed0f4e1f02826c127209941be04e8eac8e631cc43f8506d8d521c42835c6250e29400633e9000887f166c21f83f29faf3f5c7fd8704a0d30fb421050678d520c02832c3a70865418e04980c28fdf04b43f750618db21ba282fc4eb0a2a050c82ec7af1d56057a82dcf1702bd416604485bb2045415e7d98430a0ab1ec42895053824a008a828c6d90e21413e3ec86eca09b0a8c080504b8ada0e8a766ce6d1d9a0a6a824c3e70865411e0928100a08b16140e550438b3618da820c6db0e4540fe3108714a07b1b04390503b8ac60e8a81cc09701853fbe7f786caa06f13cc28d4ff1809615c40dc4fef894a0f027d2c6db0e3d3e7e80e871e9f370f9c2184f9580920e8a7c9c3e908893e16310835b0e293ce61cd8f38881310242724f838c3e10c279cc5bb07c53ca636c8f9e9def1d9c3a080b69d9719f43744ec5807600fc2464e9780b612e2747c39f0915314e31186568fef040c24847ef824e008a3f4c6871e511f9e7f78ff08fcb04ac7c947e382563e5227fc4ff1f091ede27f87b68e8f0aec3a34007832a001a3f0c50d1d2d1f2e27f8e8e8f8f0cac79c47bd88d63e0a3dcc5091f35068e2ae81a28f5b13fc7d247ab832e3b2a3d4c1971ded14662aa8ec48853065c214429d83b2314a0c8c1910539058e2828162872b13fc28c42a183220a8214fc191053d0e2e1c5839487330e2c1cc41a1831a0682219c5010865145e27f85168e23140c38841678a0a059a0afc50502bd059628281648e27140c389470f8a061c3a38bc5030e2d10e62808438886f140421b44318a0210c221ac501086906960c681a4833f06340cf44cf8f72133a3a8c7b90ea11cde3f087368f171fa43c547618fd21d823d3c7e90f9506f63f281bc8f4b1f943f144ab8fde12aa3cbc7ef0f2d1ca63fb87288eff1dfc3e347938efe1e4a3d1c7ad0f451ce63d687388a571f9c3de852a899f1eac26747298f4e133a255c7a9099d06f63d284aa80131ca4004418f831e06f2288c4ff0a2140d608d81618a0a0582289c4ff0a2540ce00d82ae9eeb13e47ba5031823e05ca38ac5030e293cc62858f309f1b141c7c64f0f8a1a3c3a7b4c1991ed13c8e2858f229dab00d476a4edb832a3b6a777c1971ddd3b3e0ca8ece8b13065c2c449d9832e2762758c1991d613abe16f8eae9d870b7c761502f8b0a3a7a74cc1971d313a0e0cc8e828c77065c31d41b9832606e20dbc193036d39f60cb8e7c8367064c0d941b5832606d20d8c193036107260ca81c8839706540e5420d832e083228ec5070a39146e283851a838f06540e341c5832a07120e1c19503850fce1c883f287470e341d144458a1211121dac38f076908560cb8214841f065c1074211832e0842223c509088d110e284844288931424224444b8a12112a393c50b0e4d1c7e285871e8e47142c39142af83320aba158c19905610ab60cc82ac8553066415442ab83320aaa737c1991cdd40b6091813c82ef14340bb41718a1a05c20b9c50d02e505d628681748e43142c39047258a161c927d7c3631f5d3d5e35d8f569df7065c77d4eb3832e3aca73cc50d1cf140ae08e81369f331b3c36a8fd70d663e62814c6e30dc218ac79686990da905e62868178a04f0eac25c502588be179472f5023875211b41f0502187d2109280fcf5900453cc635f8f30a03b1a743458f60a0371b6c78450198be23eda80bc509075212e21e3c0690da2162c1e3501586b60c02809c139027a04247dd4f598a1a3d62808c1431f0d403e2b285c0a01b048c09d46898d6a1b3c36986891e59402e06480cd004540261f183dd0ac215f42df47558fee1d547d45007810e0f7228ac4ff0a2940160a18fa8a00704447954f9783263e5a800c103091d3ffe08181389ffb1e041be4ffb8dbe1b742a4479588d2107a3c4c7e50f291d4e3c487529ff30c7c38247f58fee140c3fa87108eef1f843bb4ff78d2a1b3a7a3c5031e8d3cde79b8499092e1a8a7fac6b90da53fce34a86d49fe3142c317871f0e461b041b44f798a1a0ea42368f789a6f06ec69b4f098a1a0d9c7844405814e10127f7c50d0c5e034438f84b31f353fb605f80229fd71d3c3c14fe9874e0f127f3c18913093f96369857d09713f8e35a86ce9fa31a847e84ead832e3ab27f0c08708fe03ca7efc10302a939d6282835d1ce93ea62828fa89f070ea47c14fdd810e03d407980930186011402083dd096a04da7edc5c51ad91e663fb87989d7f065c75f451f8a0e05fc28f47d9899a130c0aa47d78fb21f5a7ecc4fd0c061c027ebc6b70b3a1b327eac4fd0e013f4e3498f669fa313ec7d04fcd823e14340bd8171027a04e40648fcc9f9f13f43834fcd820e3eea743c46b1d0d3a0679e87828d47140c740468f8db23f2a089c10b05de1a3c35185488217044c08580229f970cc433f8f2e9f9316341e24fc789f61c227e2c3e909c93f0e08480229f831a2c2a44fa387d2180c212430189fe13a436c8fa285ff0bfc25b83009d033a040b04faf8d82142c7d74fbf9e3e) (ReplayFast.packedGroup 6 0xe8c01f8206a3970f543a451c98b0a0e340cb8ead1ff6028405191c789f61392293c5230a4e17b28e2c7930e75470e0c48f8ca383189438951bf874e11542194b67831604e217ec4b70e3e1c842c282fd03952d6e33a82ac96af2d6c5ab845516cd46f616582b91b1946ee16582b91b392d4e22f8b5296ab114c22b8b5496a711642308b5296b7114422d8b5aa37317443084cfd99fa0b2c69951b789f61a4c24551b58c5a0ebc221519d82223ddc8ce8490a367157c8d8c5670d9946be25d84550a2546b607c809b004546ae25d9162a35312ec1ca51a788e619a28d2c7fb0ffa1e747b58431092a144a8d1c07d021e04da8d0c4bb08c243c28cfccbd1b1e08f47085131a262083a8cec6b902461b4409d919b807e158c1eb83a2a333175c2b582450c29465e12180430185465612291249b3f1f5c3da4c578ad215b438149fb93fe16344fd4c4b98ae079c0ed81f31895315e6cf81ed03aa315a8c9d193232a385a6cfcd9f189d46566cd82391985464e8c98dab045e33328c9c22d046632a2718d1931c6232c41128ca29c6308ac71851939996369c1118de89bdf37bc11382391b0d37be65a82211949333e32e8f009993007c00980c2996733246598def044e333a659c229047e32ca664ce411bc608ac6644dd59baa36441108e08a32315ac0da512f8bba44ba8c7c17d02e546360c58f42a31715bc0d950e7a1ce16fa718c23d1b01084e2ee82129c0f381c15d82b9056e38c468b91151b353aa627d869d1d52122a82ac74f20a946260c38386a30f064c0cb8d8a9b6b36246da821f1b3146166538db5046e36628c1cd9b195208dc6db51819ade08ac6a7517f856e34ca8bec5dd041d45ee1468d569b3f07846ba4d7f828642bc3aa874c9a37346c6bf8e03043236726bfc21f044a363268dcddf1ba208c46bf4d039a36367c1678d029a370b341658d1aa24b15ac0d94e858b0a3a120add1251cd905460a884c502b545e625e8514a2ef13ec2fe869d0e0145d621a91738982144a8b8c7230e4a1afc7be50f98b7243e28b7c4e70a2545b61b28e94a2d7139c22f8512a2d3011c025848ca2cf18bc239866ca1fb0e6c88f50e182361aac25e835d21fa407687085149f3f40747cf866aa2cb1c1c7cf8704a2c713a42895161899210c28afc47f0b720f828aece79025205e43f084e107621112094c4b50252111482bc3f10045406610885dd0bae19aa020c041008a1232805c625074e0f9c82b87169d2b450474a4f9f8db640647cf4ed784223acc76b4e95a01645040bb817502523a528adcfb70e49456603f915780ee008a882c0432209455604480f2a2a7165c3bf8768a2a3137c20f514f813a18ea8a6ceab2009452e25a83dea29311dc1f15147883e137c7ec51458762033c222511f8112447a8a1c6b1060145060a2812502e544fe863838aa27b11fc07a5047828a411a89dc01b042144e627e860f0e0d44de0a284e4a26b0f9c21a513384ae44c612f912f812e0852829c12920a53e0e22e83e7074e3e0a492c6ab0d522492896c3650e4144ae23e861aa25316346b651278a7e1852660ccc10446376a892ceb50e7d448e2f486eea24309544ec825ea23f16e423f83e2a23b181412f5117a22e447c88e8dd3047232b288fc219045e08b4658511d8442088c65e5117a22e363c64f82271af9445e88b8c9d0466360288dc219046208b46f45119844208947085117843a086c6514cb7843208bc65b5115808e444e2b781b8a2234434887c35f134544361ac835b138d442e26185148afb1c547a98512879f0f3c25c457b8afa15ec25c50e78ac2439a884c221045a3772883c6b121e343c428951058ad609440dc51038a1a142c1b9510198821b9c62250ff801a084287ec4c509861a8a87dc3bd1ad143e61d4846b07c11f2e25e87caa1ef12f485d4e8d89d61eb474690aea1eb022c81647c98c061f22879c6b91ea943c63fa87aea1df13f4301841ea1db423c21b50eb8b6a0f6a814c6b50e4240a439250e98afe072a73ace751e4e1ff41ae86b1207d439e2af8702a1cb1d543d750e386be3cda870cfb50f5d437e2338446a1bb0e4427250db86960e0a86cc62f088540563589014a1af15e47be50d58e421c947f186d30dc61b842bc85610a91434e7be871ea1a3010c0dc45b38b4e16cc2a450cf8ba21522866cf511e51432e75d838aa19316ec36950c78f261da2319c6330c6215223d0c48f09161c04087879b8ad20e8a263c71f0e4218741a587a1086d034e0a380d302e106f62c684bf0d52140c1f383a70c3e10c43cd879d037a1fec263870e9ceb050c73a50c582860582861c3b5097106f63c481bd078a045485b47a18f421d740b1508ba116057a73bc5611cee14e435250c18db613ec247901d21521c7a85fc3ed084d42f685790bb9d1a145285ccf6b0a2919ce33986a4a16f01a409e50b58752110a859cf59202542c62fb8ffb0e01413e3a78f3d209d3fbe27c8f77091a19f41c98feea15f050c0aa407980f2048409d50ad8c5e1c7a80cc5fd20311ca61f38728a157180c23d866ea15312dc09c50a789c210927f9c5b71fe542961d38f9aa14716dc36950a1819e008a742c05f03951f262338e848a5714ac3e4509f9ebe144a84ec085027d426e35a871ea133021409e50978a1a12cc393816b09c9425625a813aa12716c42a45091896e))) (q (q (ReplayFast.packedGroup 6 0x2e1a5c6c35706a2268a5c3cb9b184d2e161358bea947f188451f4849895e12c461f83028ebf142c286837089bb13ac25d901c89b3071c00c8548853f1d0405642878db23cda105c1a7053e239c104c1a70a16288c286897b0a0e286c27581431e6e1b647e88a20820312bc2588339020208240d382d705c630fc18182870a1612c4286836f179e037409d420984120ce4285850d041608245eb826304e209a45ea8be123d62f4a14fcb9b1425040614f833f05a6029c26e84d90326069c12082d705c602948f2810111cd0f561b78302820314344bd84b109ba040425783d506960c0c14343d5828613ac1ea8f370db228821eac50b096221247dd813a853f082419c8baf17ae142c286826f04170dbc5ed420987aa082c10b82d303360ce40538259053e08245c6429f80d20acc8ed875f0eea12c45c2829f02750f5610582b3042e0b4c8ed875f0ed60ce41ea85090a1614341b78c03221a0a0c60685dd0c7a47ac2b9818f17cd0f56159821705a6476c3b0876d06721424285850d06de2e8414d8b9b05ea309431d91eb013a2fac1358bb885eb09cc1368bb923ae2faa105c2d303360ce405382f50bc62eb412c83d504160234047850b0a1a0dbc5db863b177209c45df43d587aa30fc5c982710c762e521eac50b0a1a02745c3836f04de2e4a105c2d3014e066c17a85e3067200bc159821723b61d9c3a08259175a142c2868bb106de02c41fa83fd07fe2ecc1378c21183e0f54286850b06720dbc2848507090609bc60f919b04152ece04e85090a0e2ef45dd919b07aa082c2414bb18566476c3b38741005e02c415991db0ec21db41fa83fd07fe2ec4614919b007e30cc3268bb3076e0e8c29782149767454c31d8c3697630ffc1fa8bb1076e0f641ea8c2b0c9a454c31d8c2e9763142428585070a1a120c31f80df06de18ec14d8b9b177209cc6124bad85a600bc159821723b61d9c3a082f5171e2eb405883fd180e03a45e6420b8a12142c006820b074614b431e8666975b02340478bb717692e2e02c8585038d0bd65c58c0b05a62e2c5d680910566085c8ed87670e8200bc25684af09622e3c05883f5179a01f404380e9180e0fec3cd8c04853f0acc17382d9181e2ffc17a8671053d2eb6605824917e12e2e169819b0672029c1048b8d04b22e2c61e850b0a1a0dbc8f58c2304d22fb25c5c50b0a1a09c45c54b8d8a1614341248b8d17f209c41b78bf4971b1424285850d06de261c5fa826917c908261698b8d04c6029c0cd820904b22ea613385090a163094130898717d52e3619c8c3e97170dbc6114b85987e300a169c2d3170a2e8a169cb8505a60ce4284850d048e2fc461f8c0304f609d45da8bf717cd2e161698339170a2e345c54ba18c7e47645cfc63918852e36284850b0a1a0dbc5c6826304de09a45fd4b9b8a1614341aa8b9986a6271a5c6c5090a1a2fd4132826117722fdc5f54b8b895a12bc28584b10a1a2e84131836f1d392e161238b8523be2ea25c2c50b0a1a47ac1b78b9f04d22e9a169c21718222f0c16982b323da00a40cf875f0ed61d843b68b9b170a01a4284850b0a1a2e2c2ee91eb0c7218f48f3863f0ae6080c14d8375171a309c1b882f317de063e029818e97230efc2cb4b8d8a1614346164b8b9786310a5c2c25704aa14242868b850126035402f80d9179209845e542d3978630445cd85090a1a0b4c12b8255170a024c06b80d5171a017c1308b8a970b14242858b85130e2e445d9826117612e461328bac970b2fe41328bbe85a72f0c60882d304962ea45c285090a1614344c38b9f04d62e6404e8c3485a72f0c60891ed1736085c159825f012e0b4c3b0876d172244bc5ca8c3d06f60a6c32780e5186d2ede284850d18692e46284850d18362e448f58be904d62edc61ac05501a90b4e0d082d30aae30625e2c5090a1618e25e1cc1123da47c45e191f285a706340d1819f03420b4c019855717892f0e12582b31786085c136827323f22f0406d8c35053547e68fc837b176d47e606c91d7179130d63258645186947ce60891f323e147de32491f58aea165a8f9c5090a1a099c136827317f72f945d98bf780be024c06a4bc3831a085c3b78eb50346067c0d080330ab6155c5e2824b04ce2fdc5e1848917f547c66088b9b04aa477e1368273173e475c5cc4c3f8a1614341b742878a1614344bd91df14450a0e1418be723ae0a1c5da4c2d92f60d5c5114bc5978a30fc2448c2ca3df1424285865d0c7147b65cd8be2a223142c28691108bf717ec2a451eb8a12142c5e851e997a609ac5eb4bd18bba2f428f3c5090a1617742bc863c97372e6c1218baaa3bf0d745034153828613ac0a94b9b9756069c2838a1b23be2e6c0d385091432039c0608c0708a2285a8efcb9b034e14248ef91e701ce030406c8a17177a114450c51e7834e47962838a1aa3c71b4c367859d0d31467634d919ca3c314344bd51df84ca2ff25e8c5850c792eb61358be49737069c5cd824317962f341338bd1179a09941308bad179247762c28ecea3b700bc0cf51d98c8a3104124826717f9475e284850d013a017c06a4da9858e0b2c6d44bdd97ba30240f58bd697bb078c0f88bdc84fb300c5f8827d18194756018838b1d7602ba8e9c0291cd947462ab91cf1d6e17b28a9c5750aa2454c8e74f7f8ba2161432f8f7ea39f00bc73651cd8e92) (ReplayFast.packedGroup 6 0x18c17e4c0d812e465a605c09d04191ef609590848347142c3de418d831a068a28cc0310a313026174911496cf048c5b34c078c3e45843894c058db20d5c79b4c038eb6058a224c449088e0ec482b4c018a2211843da87d70cb52fee0c58f48887f1afc35d8f7d1ec21c8a218c455074e10c204fc4e5013e10fa5fcc05b079a0ed25fbc17b023e04f47ac8fba97eb0f9c8df4bf3871e1ad425c4bf188da2ed234ac6950e052fb629d85330b862ec42df4beb810a17025f4c47b08412f9e1c6839109ea11e420f4be5871a0e3c29d853308fa0f6c1ee80890b7d2f8619c838897b70d2c1c34bd98d6a1b4a5eac47717692f4e1c685450a66123424581110d492f3e09884b8979b1b6444c4bcb9a060adc6844bc98c6a112a5d8c47f17690a766258bb1053a35e40f28c5887bf0e341c783de9787452c09e4bc18e222efe2548160977b0cf41c44bbb88f62eda5dcc19b1c6208ec6f74ba98d822ea25dbc38d072243ba5dac38d071e401a5d9c47307220e3c86c4bb1989631bc6ca81d31b892ebe1c6838f21d52eb61c786b91753048c25c4ba781960fc42224ba3a37218442e9871e974313cc2464b938b4a424a378c5790bb21522375c6eb09861bc25c4c14b09622e240c3813c9713040419a8269010a27d2526c143050d28c628b8f5f02c51ffe0c383888ebb1d743ff906a909321245188bf3045a2f52518c21b174521266008bd704422fc2268c26913e9052e0808b8714b2052c5c484d118022f5c110823b17e23bec60544d182022e1c52c814b171213445ec821b046a2f5477d8bde89a304045c38a5902962e24116821917423bec5f9426997c630741168c108297052c1348085149909a60808b8714b20b741348a31187e084426885d7175109a60808b8714b212bc2588849187e0c0c1348c17174e2fd2518c0970f522ea2424c101170e296461f84d1895e12c4181826918062e4c60b414b82022e1c0a581b5008e00f4526414b89b613442b5856f0aca1c140a5884914612e9e1138ba697532eac60e823f18812e1e1ba850b0a1a0dbc5c34ba5832e08442a08022974708645ec40118022030a5d0cc19180208c45ec4b9f808646425c9c23504362e4a5cdc09704192e562b2804303692e4e6118efb17e92e3e2bf81c497132e245d18ba5045a2e725c4cb8917ae08cc5ec4b89845e08e46004b8598222eac10e8bfc909321246084a3f8aca28fa526c4b1027528fe0fe8a3d807a06d23b8c1fb0ee1272639c8766931714dc30a484983e230ea134c50b0a1a09a23bec77d17ae07445f3477d83ae078c5e947718afe01640e44269a21a44445cd8ad2820309a408047658ed21f442f547638b0a07123afc1072099194e02f81c28c8f0d7c57c44d98b9617b21c0c57f09b10cd61c081e303a207a419a438197ba07345eb81d703de2f4c1058b88866b07345ee8be704162e3a17ac059038d0b4e02c81c284d3073460881ef03e2075c5cb8c3b17de082e02c82098afe071a0a5d101183904060a5820b06ea085c284850b0c8e04043be877107023042080c14b06ea085c1598335020209a41a582088203040416980a704be09544ec82f487030a6c31f863918860a96284850b05490bd608082d3014e0954105814b06ea085c15985090a160bd41c08c430c7247ac31f91e923b61d843b6829b18210e0610b82f504e630421bbc5090a1629343128a3c85eb0dd45d78bb523b61d843b685090a160a6c31f8639177e0a963118a3e8417040416980a7042e0acc0d3825f04aa0bd41528bc1041609cc621428380a201b2105c08f17c6476c3b387390e8200bc05385090a0e30341428be70416081c5c7805100da02c41db83f5050603ba105cc0d005e07ec6048bcd041603a433642a5a3ae02745db81fe8507198c24142698296040416980a704d2069c12f825507020bd4152865284fb0144035426984d209f4284850b0a1a0a0c5dc83771306262c3128c25180647ac5c24377818e0dda141c09d0c760a0c612427d8a1647841af8a2284d3040416980a704b609f41348ba917e909a6284850b04c609a41388be5130e2fe213ec5090a16300c5f8827504fa261c5f34647820230721bbc50914310a968eb80dd03fd082e04785090a0e02c41fa808901d2301c3238b57085a2dba0a5c101187e052c613837906ee30020a5ca130296082c08082d3014e1424286825f04aa0a9417a80850032007c01081ff01aa3a6c32942a58bae066404281ff040e157c2bf8549054a3b9410a46538506194a17ad1ef23d60802141c2f504e20a0a17ac2f51805194e5df8c2504de30320a5c75f0296284a19bd1a50e25052e3af820b05a6085c15985090a16141c0a58b4b167e30445f191db0ec21db414d863f0c3e2e7a0a5c75f0a1614240a58b4305a6082c10b82b318222f8c8ed87610eda0a6c31f8623173d052e329810105a6082c3af821705660cdc36c84e9183a2f8c8ed87650efa0cd40a590e2866f0404169820b0ebe085c1598c1d17c60cdc3b191da8ca7040416980a70416097c2f1875f0a1212b428585070a1a275c4e789cd1092275488e860f13a2272c30f845909ce0f9c28b87af0f621ed43cc87970fae3e0c200865313920e4c2c5808907bd212636c84e910921ec479e86e90cfa0bb2424c5170a2a46bc2268451097a27244e589d301123ce23afc8490ebe)) (q (ReplayFast.packedGroup 6 0x2b6c90a924b24cd49661878acca497485456d9265249548561ce8fe923862b6c363847b0ce6492c92f84f900e20444247848d0726496433e84bf02860e7491787af0f663aac90a85931f52282290ac7890f4a12fc36584a52429497e0a18ac71662452625e90e5245d19ce786810f022219ca56dcfe923860e7457886c71fd211ec8018123234619cc56d84bf249648bc3d8874f073a3cac081925e8d4b181c12f46739eea452433985610d492b6e61a9003073a4882339c4f91e1a0e6c043867302120f742568ee91ce60fb456d527186be058a7f4cf491fd149be043902ca4db040c09f526b80be072292ec8e9062a24627f4c39d24963fa41a1925d1ac9487e1988f3a9fd33fa4801839d00e2044409f80871626487a934c5690ace122a92bcfa9159d3fa6925839d24ae3fa49329267959a0c3c547526582860e7425e922f0f5e1ec4755874f24c2021484e813d020604547b6c1531eda057a7f4d257073a3fa4547831b186a28aa7f4d25724960e7425e922f0f621ecc3a7878902463cac61a8fbd027a040c910806918360cc4545885710aa27e422d90130b263fa41e28a8d074a496a931cfa914cd4986930830f06362822930c9f9062a299a92fcc1b24bb0cc453b525b88e62e9a92ccacd00e20c545155257a4960e748018af1028612f491787af1d563ea455b5255873a2bda929c7992409480e25985b9240549461ce893e9f2711a47c9524f88a2031c89a524b873a249a589c6c70b8a35b42c6859314592bfe187831b14152bee57d846108aa2c4a57dcafb08b22bfa915c363070d3fae04280f495cb3dac8d7404d865e013256dc4770736108252bc7f11ed61442507c47b01e91cb61be8feb02ad0e76396839d24560c74189924b141e248c572835315b6295c0d3924d810a04f4912c20703fe04848744adb82860c9c1be87830e9e470c9248ada95cb4894572524b863a0e74816808514412b961498ae4a49313bc05581568e5b0e7458e872d073a48ac92487ad0f5e3aac305831d00e2283a924c39d1269491e03a80bd01e13ffe23d8422873b3d241ce872d11cb0c4c55e439d8e5a12f491787b10e9e1ebc75584e911ca0d4c7ff4191832203dc1ce48e5a4560c4c088831d213a2392249c53300450e7e1cf8492a48b11ec078477987d211a4212472da00648aa1cec72d0ef101362f386ea80830e74762804122d20132921c28f11e11d6e3ad8160a14b113c852524186a6031c91fc293180548f63c18f40a47712f491751498736021c8a4523987360f8a91bc0c101e948d60818e8ca4671edc7a05231865624127ffc143065605840aa81151ffd024e04980f48ce7137c26a8f75073619cc2b3841ea45f13a428a522d864624d2915c319150a0c64482832b24530dd41a18d648fa712343e9848e97eb031c5fa522786a6058a200c4ed0dde132420043c187fe0f02912c4810c3541262289048a4472a5c1878ad294672a5c18d8a32a4432a2418d8a24a43f2b1c18a8a24875b04841d6521d811643e2813c6c3204d486e762813aa433031c219521786d21c8290ac3c300d204fa909c08b02751a7e34f868d0a9111be2379036880b095c12a85e308090fce2f083f29dd30e3c77452118e7a1cd2907cf610e3d4836360871ea41708646d552098abe16f2903c357069e2b8a520c28f05262902902c453018e3d3283dc453018e059c83d8f4ca40702241f052018c5e43c28ffc5350d4b151c35251fd81ea10f407551fb842a09628fcc585040947ce299853b0b7d47c6299853b0b7947be0ff8edb040d2f2629d838f0a820e445e451ed85ea04f28f4c5350a7a06540c985bd0401479e18a8a6ca3cb0c1c17f86bd055d44f6043913ca3c3163c6b651df808e06da8ecc0fb055d070e0e181c500c6161a3f7c7ef0971475e7a88c26a3a3028c10a51278a62449a8cbceb309c946461168db6854b0a94621518f80ee06fc0ff44078326065c12a440388061304203516f834e097a8b0c63f0b1e27ea81dc3d3207545562b581b6a25f0d8c81e511d8db2288a093c2ff060e049c1574059840201641034d19856e346288cc6c10e49445633a9056a2230f9c2288625234a1c52887c45122dd44362b581b8a143032c85051018ade06da878c473088d43be6f68ddd045a362a875c3630705438e2fa8548a15f14b40e5509386964622842c4511681112e0af80c5089541ae1d48ba6a0af15bc352405980b2072a826c45b21e140ae2b787089f0b3b1409b4f83869e2b125c6cb8d138d3d3631191349d033a041be4f3b8cfe3a762f286ea9d373aac7a88163099a41b2715c5a10b5a3df26edcd97184637626dac2110a5e06e26d4c38f0971333e28584fb0db639ca05ec0b9017a008a62cc1092055312e780855f131531066da8c41046208646fe4c419c5608946ed4c3d8a5e14dc2e14bed8242019a1efc199032a0c12039c08717da0f7a038c11121390006038800100e530de354861f0e2a3ecc89a4c3582464262175c2f105d619d41584c338d520d5c79d4c2f88fe4552616c4710a3930ae2708170870306541c04c29847a47421bbc4eb20390a96152837696af2d4c5ab4b5588b22d52613c6b11f0930961678da89847086488c4c1fa21e1c348864c1b89d642ba3e3c1430f8d2fce2858bf28d2b0cec34a4c198db23d3260bc579199d303e08f918e85fb) (ReplayFast.packedGroup 6 0x2ec290880f101a404a365c4fd1f6103b602e851d238603b457846aba1ca144a076c8e51fd214747b6851d00ba06f425f86ab18b21b2c84e8103021e03b40a184eb0a42144c05387af1d5604f408a815f018a03aa076c44d08c2227c4a088af115a0fa42909145014e008c06580ec91cb30d4365489f88c229a2365c51d037a2c4c355cfe9037a12fc02e851d08f61aac7f580f3014e03040628a59186a23940a184eb0a2a1ebc3d88eab0e9e057c0ab811b065a299a355c39d00ba180c23d8fe9037a12fc27e851d11ca13ac28a87af0f321aac0768425018a0f941f491bf151a0c6c51446ab91ca06f425f80a724da14820e9cc7f1b5e074c6e645fd8b1a3002290c4eb2176054a1e2c087027d06f602e851d073a1b1c7e883c5037a49e40438bd508ee3dd41cd90091f3e21541878866878b017423d85210d8e0e7428e805d037a0f148e18b31166a2b1c25e9134878b11ec5db83c514d643f444f43c5944a11ec5db860309fa0f14290c08707363c0c7de43c5913e17f484141bd873a3f4428e8123186a3ef4910405d878a14741ce86ab120e1b2c02e8907073a14741e286ab24a2148430d84710c3611347918fd124462bcc0de830f159514861e28907073a147492c86aa80bb241c1ce851d09f601747918521130a186c59a8b33165a2b1c226847106ba30dc5974907873a14741e286ab186a42dc1ce851d078a1aac61a890724a22bc430d8471089a28cc18d8a2d037a28a2519c39d2182147461a8fd11465494e1d784b8a4a30e7428e83c50a422bc2860c39d186a14741e286ab1e462a5e18d8a2a920f30d41ce851d09f63f4402e898524411aae27d8fd1151e2a2c7918521130a186c54b8a911512113423881bd15190f167f4851d078a1aac54586cb861e2b22355c3c50a3a139c35586cb0a3a49ea365c4bd128e407448c46ab897a139c287805d08b6144c483851d078a1ecc3d287b10e9e1ebc75592530286430492b858d0d561b2a860c39d0a3a143c7f4805d078a12f4273845b0a26241c9299261010a1ec43a787af0f3235ac239830f159621a443383a707ce43043399250a4a70c3c48c49078a3a3fa41e287af1d56299c802890694130c3c50443c59fd2147461a92530a3a143c02e8123186a3fa41e2831b14250f1628e885510ae27e42c983c516260e941d3901324b62a32929ca8b216f0c6c51343c5897a116c27385130f661e2485b83c4a42b39fc0b3405d8a3a2bc402e927924de147493d88e4a223139c888513586ee24e202ed27d0a3a01740438aea80bb017428e8aec80bb14747f4805d186a139c25e9135213a040c90a81430a2a1ebc3d88eab0f321d3c0a980a701ea03ac23680c502be129c08d8acb07ce494290acfe90a3a3db648c830f120d017602e813f0206139c25e851d027a045492e81430a2a1ebc3d88eab0e9e3db202ec1231fd2142c36084b9074a017427384bd0a3a2bac80b85150f5e1e64842921515dd421622f9084a1eb494c3d7405d897a14741ce815d250243d402e913595120c3c56350f58db61b0487a871f24be187489a5281873a12f436d851d0d8e04fc848871f0c3a18bc89a847f1f7a12d41f083dd182e122493fc4fb0e0144d62738b2f018e114489a908f0a253d5e7ab8f60a4fb1474578527b897a2adc1bb8af88d571aac55b52798a3a2baa365c6cb05920b3c0aa52658db63d3a92fc6db0fcd48d673980c2880705342014b13876e2c4a83cc08915b53e7e27e847701123dd41cd868b07c6169c83c85b2887f10fc3904a6f88c2117c5964a6b8db63e7a534c4551681239628e89268ecb34cc0e78d3c8a3b49ec4728a6f1fd2499492f839d06261d9493c923509ee470c28e844d08e249f418c8a69037a29aa93ec313063229d2537ca6f24f70c7c9314a6f9fd2499492f839d062649e491a8521063229ba91ac313246949e661a925ea46b0c6484e923514d91d961ce8f231fd2499492f909d02063a34395c31914fd06863b281a080131cac0045277817a03aa93ac23d1aa946a623091a8a4e71edc1be526788c20e52932c39d06323f4448252639aae0dec6b24f9f88f63e7c7ec51a98f5e46a2825c48d2096123a92fc39d063a0c647e889f6a17342e43c2525589fa030430787788bfb1b6c79885c30bfa158438051e188c224c2472c39d11ca13dc4c291e0986f031c61b50f9989234cc0e98d3c985f03ac07a846d01a90106087804080bb11fc2858087185e480c87c8feb00ba333c06a52378332065418448e5a3c248dc472525181d603d4062844d0865239693788e4a4971e0c3a787d8a46f478418c839d24de3f4453289050c1648667af87aca42b0f9c90c4f8386ae3e0a8f0cfe9063229e27f4cfd107393f1e6cf86588a4313dc2904e77851e286a56dc477246d2b3e3508fc6944b1b6c7ec46738206029c0a9439da4aa3fa48e1839d0d8e2b6c339921523c228949259267097e0e7436392511ae639dc6b6858d15220c3c5675251a45e1ebc75581430cfe498a925c39d00e22c4a512cac7144a01c41878a88a3c31b1c7f4867315b60e7461a8b13144b1b1c2e28b3323c2289290ac6c71fd219cc56d91c3073a49444a084bd09d248543d987a50f12492c48c89390b1a11847f7830f0222241a339c4770ce5492e8018c35120e0c6c47452158a261444226867312712b6e7f491c3073a)))) (q (q (ReplayFast.packedGroup 6 0x369e2ef917d0e3d36062df86b90971308e6c0911b1846374a6c0cd8f1b4e087c6c0528f9b5607446e5528d828e05c2351c11b02861a8a85ace570d923942741c3630d823c7474187208c5318a485a528b8da615847f15289864613ac78c52878aae08f48e752858f323d447cd84a50e1d4a0e35c8302a503048c1814dcd89e20ccc6e6527d88be145a93dc333249149e61a5906ca2570d9402ac17d023e303c02a81769e8f1b647a343378c4a0f9c19b5067897a419a85cd0b906f943e60a1832b0eb541ee03281c6a0eb3cb4370909a89ff1e0427f87b71ea2125c83a50698c4241aa7fec35720d63ff2762cec520951c9635a8724a0bb15fc7674cfb99f633e41678d6299f70b1c1648cfaa0b70fe41dd838a8f1f085c30a4643872e1e3c34044638c8610b42315055842e08327eec60708453d361eb8b809e77091451f4e31865629826f7ce311bde08fc1148c9c9dd3191426c42d58c8613620d2c55b05aa00cc0d24973805625cc03642a185ee0a82734c12b086e31662718178985f031c08d8164985b18bc7db90d297e3061c0a98fdc9703158c2e14b7383123a8a03dcee9004601ec1ee4b6d86ca46225b5cbf701be2c1e0a281708d0714e4157418b83163a8a238c47118590b06090817b019a05c2020c08709f20e6c786847700820f740848ee9017641a2027c0f70ce204140278682857f0b2c15b8d1c857b0b0415e8d0b057e368215ec2d1057a3472160cdab1a420b0471949c998f60ef472542e185c239ba4d7c6490c9a39a241bc0f902911f2e0a1905d0a2d054e0c3808702a611f40c9819521f220ea23ec193032a07fa0a9c1872256021c23e8019003e2ed40398bf1089a01c487e813d027e1ca408a8103111a20dc61780a71016054c0a180c70f962c5241bc825104e0c3c41b49739392063223ec187010e316423e80bd02423ef2277c4ef09e22daa0a9c14320b6054a398c4eb02a61d3c3d8851688fb14a4043818701ea11b423e844d01d6031489e8adb027a04fc39481150246040c0888389063e1cc44b989af160e0c3c4824b0782862db41ac81670eb21e7458c8b07240a2c425b6c4bd09d6415460d49af922e2af44d5c4bd20bd25ce560835913562dcc4b98b6d1702050c83d49ab963624cc2748a308e63270c398830f13211cc64d489ab131e26bc4d98f4d0e623cea518c14314612ef61b983868a53061c5de43c5830e0f12150c76b0eea063c29482a0a38b153c1de8001238a0e2a936d15504b606c27c0c17d023e1ad47c04055827a04e402a803b2359124e0c98493036d498601e925d8aca06da8b0d09d010a1f740ff49fba2c227ec2c98a989f0b043c7c251778cea0aaa7e0c4fb22ee3f0438051df85d2477a92dc05124b30094036519f813a0852651d19f19451fd636c835702860cac3ad837d09521fd292bc7991ea210d21c2c361070943561b186c121a9494600a81c6a4470b5c12091bf055e006c6da522184820832901c1e7239d47ae04780b0a33f47ac8cf822d045e332a8cfd1eb197e08e48cf51eb847608f41188cbc994747ac6518c9f047e467a651c235194547ae6cb8ca50466369a692c5872185177e2ef820e8e53047c0be813c8a03140427387288e4f34941658db889370d5481f442f893610bc25544378d821c9a21ac437086a129483b51d18d8208542ef871e985b0344616818309a6135c22291c9896a05c27d9c16502c6129c25484cb099a10e47d98716a37f003c0068241042214fc1575175877a0e2a8b9c2a90556005c29c81ca9f9b3f340a28bf6a26b1ad4851510b8bae3bba87ec18718694396275851489470d5c251444b822a12d422550df90ce436609186b907bd16be2d785a31ef9128e7a88eab094522b60b28163093222b242ac75910aa1e7424a84369f0713a428b4e8f8d2e3a3a7a6c4531e992e367c18b8c985b060c6164ee788fe480a2f0c5e123a13b9617c8ee51dce08527f7c4bf1fdd1e8627d87a0980b13a460250c1a3d64722703c2b31c0d402e227900a8253049409450bd8d263c92841c35f0c42420a85dc5851e1542de08d86a2a1173ed47f444a382c6059426684a291cb031c47245ff8bfe19ba3fac7f50f01420e3d7906b9d563d443898715099a2efa7b7cf511edd13fe1ab87810f0a13fc7a88f6b2216128a804c5911801328e11b8ca29fd31ebc28b4fc59ebe145a7d8c5651f3f011c0dc4f6d8bae184a1cfd113073e06e2791c391071a109a374c6e905921bba78dc6d90ddd10ce84784329e07031c51446a38d621a8a6e6c5e70ddd36be1af91c098ff15ac0d38614986f11b48354bb78b56167c2a440a587da029259ac607084a0fac8e8825a9663089c6ee428b85160df2597c62f14d50f5609183d4965b13a478d4b1388d22b1e1f48446951b183c384479f8f3e1bba535c3e921bd29a62848fc494671e6475584cd0992422a1d0c3a1091926163c587c0920f1d64755879d0f5e45cc21948e58e3e1c8430e834b10aa058c26284cb0a26423c21a48ad898a144a44fc6c106c61c9242ac7591d561e743d791748a3b0fa423390d8837b16e475c40ed88e6436202ec51d00ba470c7f480ed010a06f4406ca97151d0e7627590bc837b03b40428fe90a3a498407680851fd206f425f839d00ba14740918f2b02062034589847b0d962edc1f6901310aa0c6c41f480d814e) (q (ReplayFast.packedGroup 6 0x20ac964889d1832301c44c8bbb11212e260c392dd186a2e2296ec50f258e202c5ea8865110a220422a84bb0a261ebc75592ad113a4b245f99189105604541a590c4980f0d4460352db818e49c27e2c60b08b23f128f9c32b1e3513d61c6839108f213d421043db871a0e3c1ed83dd011647ca930c50b24c14b66060861297d30e341c884f917d149865b692608e8b0d843a2522b830e48aa96bc361070d4b561b28c0e9b0b379c6eb822d1b0901ce61a8072a2d705ec08f8fbca14b45ac84790a4a5a7060c7a452d19bda385c10f8e529fbb11ec0608fdca59f0e3c5d44e6983063e32681c3671cd131661b38f0902563162483c3a708aa241a5e5cbcb0576340a6f7c4bb08aa1aaa5dccbb91bdd2e262a280210a7600640918bad0d723cac0e38305055e0b6416e8b88a13f427c86252cd8b821b423dfc6b91e561dd43df8f24a58f4b0c40b84f1258d4b0e27492c2a42f1ad490b44cf893e133a7ebc17b1fad4b0e27592c2a5972ed440852c9823e2fca5d7c47f175d43ee87d8d6c918f0e348db88c6a58f0e348db88c2a5870e348db881ea3db1ae48f652bd8d36350a5c3cb8717592f4e2798bd2a4c31b6c1724bcb9a060ae45e551ed8a0e36a28c0c1fd24c1459635c850d025636a2526c35f14993ade2e585570bd63adc8e9512da2d24972871c4fb0915180630090e285c7011c17181b0a1d3090416b8db4a1bb3dac7c150d7822204e220cc419071a46da83ac6070cd540de0f18dc6a01707fc87482069faf047c84c4fbf89fa29a27ccc51111f134d61498d349e2f16dc3374ed58d620d6c8884e9383123d226a6cbfb14b1352635c90a29a8f138420f4d45801a06e26a1c11109213506139906a9a7f04449544d359f7e1c4a693c6b106b6402a692c367223133d68b4911299b33b4c6924c2f8b6a30ba623c14318363c5c0b04c2f8d261b525f8c305178707ec10547c989fa1f223dfc1231de60c12170c67505c11dd609191ec8b3b1adc2ce86d28e9714e43618747855e0c0a3a2c181070d1cbe27d86931f311aae27581430d55078601581e08bff061c84c45ab8b5617fa340c6b50b5e1b4a338c359185d190e35a872521ae1c822ccc6b520ea1b4a240cdbf19ca09dc6e94419a36e1a4c27d8c571fad0e7e23f8bf0872f05dc0ba84b709c644b2172c01f0042052486e4105890240da07bc4fb0db64592037c55f0cba184a027c5632101009e013806e806b00d410f8d56806b03dc6a28555009e0edc9638d27042e04141cb8035036206cc01e8565178504161cb92c71a4e03dc6a28555009e0edc01a81cd0bc6085c8c08d3f257a010c95f8d4d21a215946a4864d0d9216643e0878b020a0224623403585ca0b8c01a8cf481ef013c1db92c71a4e085c2b8804b1d7206e40e682b301ee311c51f81f71a9234fc69a854d0c9a15dc11a85971a861efc95f82d70ed61dd46a68d410ce23a4a07bd2c71a4e012c10b80f71a9a4afc1cb40f7a58e349c10b8eb9039a013c1db80f71a6a07e469f8d490c9a1b24150c5990f8a1ce400040f7a58e349c02582170ae206e41598eb9039a013c1db8053073e33d4013806f0e6603dc6a082d7072d03de07b82a0873f4b1c69382170ae21f741cbcd43046a34fa172c2e319ea0e5c1728d4d05ae1d1c6a0404f8c864b1c69385e3042e460469f92bd046a010c6a1804f03620b8c09f404f842e4b1c69385e323024af40218d3f046a350c95f8d4d0aa6190c62381cd009e1f742b285711a9235141de864d020a1e443e286c90b31041601583bd072d013e0e68217258e349c2f19181257a010c69f82351a864afc6a685530c86311c67a8027009e35143a48419073e0acc16b8d4101ee19c408287450e960a843978d350d0207e4961404f804e073410b92c71a4e178c8c092bd008634fc11a8d43257e353402787930e761d1c0008d41077a0b5c6a4856521a1013e0138217258e349c2f19181257a010c69f82351a864afc6a68553072e3b541de85e91a9215940dc82b305ae013c6a04643a58e349c2f18217147e35242a691811a7e4af411a8d430c8607dc69a826b01ae3362321c217007a4afc6a69181257a28fc6a48eb90362351415982d705c6350467a8671006a1b2432183b901ca351a963c2251a9d4b1601f879a84734b1469382391a854b1611382231a594b0e3648d4899274b0c649821919214b0e117821d1a4d4b0664d8d57043a353a95fc2e522254af664a8c99043e324a95dc18900b94ae60aa802302820b02939c143065613ac93952b79d72124295ac35720d5432635c90c8a18f15741cb90c703194ace82984b8a5631ae47fa8ee10d9d4abe04280eaa55b1ac483b512389e20ccc8915077a35e18943d787991ea241dc21852ab83020e22954c69b1eed06160c28f42a54f050c60252a589321452951c4970a294a860a183570656055c3a68eab1ea2431425490508107020c09d529f8d363e825b5c11f02f62daa94ec11502714a6e042813aa3bf0dac6af433789ce114419b5175887a18e26bbc56f23bd07b60cc819505fd07862a7917483a707b46bb81e103a507b60cd81ed03a537c6354871498c737c41de8c62a533157c3084665a0ea199294bd11704aa296271ac2b71c694a561a9834d13452ea62858ba89d2f048474b5291a52234a2949c22b1af94a4669f82231929016e1e8805b0769) (ReplayFast.packedGroup 6 0x47643e948758b321b6c56183590db61c9486345998dc21b8c36d850b06960d8c8638bd91d1e226443a88771d0216642a48ad5157e15ec25d8461022a2fd244cc6db1132225c340859916062c8c88cc4bb08c21aaa863c143164e2b0c25e90351d56415e3d790e4a003138c26a86cf0da615e43f44e818db621d443b85ae99db1c6c8c4836982f21b6c57b4279830e49ba0bcc6db04f205e454242639d021bba0bcc27924621b6c1ba834302f2098c6c783690dc644646768e089b1f05ec6b24263869a29920bcc4e31b1e04ac1b3817904f248c436d837506861b8c8cf82631c89363e6c7827906ea1b8436d84d51506264495d9231150624144c88a7f1d1a390e08187d29b1f363c13c8e431b1e0d2c39282790db60dd41a184e302560d2c0bc914f2462098e6f682631c2d390e1a989909b1f09e491886db06ea0d0c722871b1b1d385614789fe9c03161c67543798572348213cc279064a1b6c1ba834306f2385a6c7c50b21b22eb48af4c258da246046124173823e05fc0b94cb39d0a372a38cc4f10dae13543a78f3d02aa40043764309808e497213cc3090e3609e2184c6db06121c641ba8343245a0de4704471986a6271213cc6db06ea0d0c916830906f232cc37086e30e32390c8cf8e131ba609e46df90c71c020aec15b8e151b1e415c0fc86d29c870da436d83430dc21b8c7098ce504fe0a146e98dbf032e474410782f90382007c7008549056e06ac6c743798dc60de488c8e5504ce09cc89f8dec99db390c133827319d9446638d8e4499671b6c2b3c31714410c2636d837506861b8437184e322da45cc360812b06ce05e48cf80d101b201cc659856724da003c157830923ba44622b3c6db0d821b8437185669967095488b8a608acf48dc1838303038247642a4856704b629846598379044d2d8e25d8b628acf15ac2b38c24a2e70c2c36d8ac2a2db1b6c9169228a2bf1b84371850b02463fd43408599172615ec9584ced99da467c6f1513f842a02746774bbf86ae2efc82851298c8a416a124c2490f5143fe10b917ca1d316140e38e59802a18ea100c20103d627d271ac54d0bd91e460fb82f48aef1e443e787c50a4e165a0eac55103aa15dc2cb4e118abe198c2e046c98d922802665c4f9084932f610d8cca9913085c11a821f19621f746444227844e384465682291979384611f822b1ba5089e65f8dd9044e3842652cca5045e08dc10e8d86994b327465282191969327610f82311939347e1668e349a1314b4297863499a7022c79f4cd189661c7422143f987f2334472c83fd1cb90fe61fc8e5f07f633521fcc3f907fe334a682c369241a0dba612cd09184a34141668d1e9a13309416282c91a1117be3e885ee9dd71af477550c785f245ca649c3b9006d13fe649929089430d5c27f442f894210ba84fc18122d92f9601591c48f9713ac3e54037806e2f9213ec02504f9416e27891f2872f0d941cb4fe9806e431a7a3c187255d369e3608da69da7155482d4e8f8d6a4a2a718c3271c6139b611792028c532f24874406f8ba201ba1f7c3ef0c512f2616b91be89df13ac2774b9f979201ca1f9c251173d028e05183f29b5313e47474bb3976601ca6bccc3524991a9606086a49aeb12ec9334d718112457a675d1030396018c7694cdd8d6e15fc36945a58d6e16943694881841a45f41078015110214dc0e54c919aae07bc6488771189132466ab81d71a792fd6275909e97cf047c8d18e9497cb157489f818c9763011420d83e10f352e862ab8e6c81ff0b6c07f8eb0970f08c411b8c90874313e41d041eb83d607440eb81df1b2907ae5c381e303d637125c3cd7503e235e2518c4fd068d06ce0d981b10a5e43fa442c55723a5220e09591e49103355c69e826d1ae1212e2758a308e630d547a34545864e0df223bc02307b70484809434f818e489a158c5410a660d3a039c477111a0f6c03992bb056111de5c383db830e0f6c23b8bb1110111de1ed82b117f6223425e8073110a11541ca8d6b0f5e11ec3cc8bf511050f6e15883db030e2e821edc80b05621b1c5f282b1111a01cc44885450206221422c87310d8e0f6c23b8153110602ac4254545830e0ac42a2888d097a01cc448880b21ca1ebc3cc888508b235ac5d08477240a220a5d0c8910d8e22048f891288a8b0e345d04073905601cc44682b102fe1b1c7a18bd280e720ac28682b10d8e151429d8b87023e05f466e8be7110236a45b680730d89337608f850d0d4e36a25f3c885101613ac83b8b6d11392f3624582e909192e1e44282b110fe2e1c44e8313259e21925c3c80b0d521eb43d78f5109eb18941aa871485632e1c158882a869f2f9c96c84f485630ac45e68bfb10fd0ac65e688950562141c5d642b1856221920b1c14302c50ac600c853b0396007c5c380d5069e0dd444285450042031c158836919d60bdc66e4bd5806a35525c3cb8725a622325e6c88d170f22545ea8b87259222725c3c895170e220c4428451071a189438791b71799301e92b8fe897ab2e1c4418bd5180e224287ac0870275301e442845109ce20ac87a851697ab20ac4428895170e2ebc44188810976443c3d7879917e91c3e27383e7234a4a1438787af092e144a5c3cb8711292e2630f86b10e1d2e1e287888517aa22041d384bb08aa202c9638b8910fe144c3d78eab0f323d445c388650c16))) (q (q (ReplayFast.packedGroup 6 0x329e653821d1b11304e7798bd697bf33cc10f8d0697af476433cc67924fd066e10c8231059a066c6fe4b9d97ae2f7c5ce42bf846246ec68c4275857e09d46854bff84620adc6624bdf97be08c415b8c1297bf0adc5ff4bd79d462f7c11b8bd69d470adc11e8c129d071b748198e989cfb15ec2e14e438b0e15ec0f54d139c860b2c15b8d129c8746f468042239bba088c6614e059c5a08f46614de1a1ee055a6ecc0971e0936e66548d9b043a362a393c727059a0b3c6854d8fa06608426b1c5650fb9356e2b790d09ab33acc695c77b041933e601e81b099ef3c9433b453f85560aa429f913a8337066c16582b719e63bcc68d40ff81fe1392679cd0f1a1a08c467f4bbfa30608c41178cd49107292c2c68a3685930b244418bbf1de633ca441c883059333e46ac8cf7058a0b246958d771ab533e615b82bb056a0ae46b18d2d1aee33e267bcd59058e33da698cd7723021b5267dc5391db133ce6798d2d059633e2679c2c5058e33ca5dfcf8f05920b146984a8d89fa2a32441c88319f63ac400787509107011c8ec8531036d04b6096903c8d5f18cc51046ada28204ac0bb88830e963b3a2e6c179225d14ae35a81790e41140e0c3807d027d12ae27c848a893b0d5c82886ad0d5e127436c850309e2050c3e387f5177e4a843ab8f3d0956416c2e68553046e0fdc2954bbf82862efa319c97b0c66281c50d8a1f11ce050c8a44633940e239c0a18a1b1f0e288c78981431f0e288c35a883b107a05e484d87210c3a0d2c81a8fe31d1e1a1c7b08633143a286422c80c710a935fe7c38a46999705e490b4cbf89f242fa5c9c187010a45840ff856504092dce30380c108f6096c2f08cca94af19ac337862b1e991c5e22184450c3a031490a87168cef0aac8bb86770d9d1e561f4879493170d44883489f994a365c6ec8223197d22666638da104463782448ca83064624ca447c2b7057636e243bce7d232d21be94a8ab706b226da431c8631c0a0adc6cc4863859a0aec6c647d38b363e223dec4f1209d1d560bf8f328ea30b7c88044d98c8213623a3c55500620e2a392c64120e11c66296898a8d0b1a1433d46f189fa1092371c4f920411a060fc91dc8c8715ac12787dc8b5f355c1bf8e16825b1b843608127113e16140e38017025a1d1a2ccc6e10dc63d848ad444b9c2e0e5e677838184d6372a1b4c6070607030421242c1a1b221ba13ac2b91b41062e160901e82f30da418181790dae13540c58a7704ea2bd47e58b7315e109d60bc818b10fe1b8443e827515e63cb45ec418b84ea0c0c1b4844b03160e5c58c888f11221b8437186d71f962c845ec859917260d8c50e830d157d062e26a818b0c861ad42d786e1111222341c046438b5e0da4181844b066213c427192d509aa062c4df86e10db61f4c08181091d0635fc55e45af86d20c0c22583310c861bc437086db09aa16bc0a187d30206042460d8e830e9a1d54560464388961ad43708bd921462ecc79690d910760c3443145af89c64b544e1444b86d20c0c22584e325aa264426a818b14fe050c54187ad0f5e3aac86387b10e320c7c1c1444b84ea2a0435a88510dc2214c1c0cf2d0da509d60bc850b0c861ad413a8a7710a2214c1c0899106ca4004392438182f209d453b84d503160c0c0a1827510a621440bc8a770c860da42788a7f21aa29941c090351d562f643d785af0a2229e21c0c85310a243541ac8a6484eb190c13a84d502f221fc37086e310fa1ad41c085490a1640042d2915f14260c3455b427589aa062c181827502860da4198844b11121c643ab87b1245e1264849816088970c0c13a814306d20cc422592cf0e3221943ab8fa888971d44181827506d20cc432181430d6a18fc27886e10dc6137c26a850b07021c642a487570f621a048008fe508962bec28b47518c86061c37086e317b222645c98abd061a286a1cbc4d503150e0643a86970d9909d61b48303066205e436d82750686363c4db42758c86138c1c083650e4a06043de83971ace453c7428d4f04ea34f21c0c64306d20c0c19886e10dc61354415882917b23a3c2cc875117260e041bf887712f51d46414882b0dc21b8c5ec88991726268c186897a8ddb295c4dc464386d20c0c27881790dc21b6c36b84d50c862bd453b867f06621bb43f887511c8626dc7518fcb15e13a8e0bf84d51d45390e53b833109e2050c72146438606190c5fd8a7f09c64b544c88143150612f487287af1d56431c37086db09aa1f4c8ec8fdea18f0d2c1b1903514c93f7e25e84e325aa264487281430f5e3aac78e8e819f522992321c369060613c437086db09c61b5c26a83310c864b540c58b1b137e19fc0a186ed0fe21d44721cfdf0fa51bc636b8fca8c871b8436d84e30dae135496a8643066213c436b86ed0dde19f433f85e513862c2c0a187191eea1ec42888b008c870cc43f887511f96270c7218c1a86071bc4482864312660c0c676c30f122d0c0e48286f10c861b8436d84d506c60c0a321c80b10121b843718bd91d1e2e4c32188e706c60c3448b48998dc20d8c0918f1d23b204e243bd12d251d1bc60bc892686d31b6c1b489348b331b843928bd91d1e1bc21b4c4e30b324b541b445998db616640bc8af70db613540c58b1c8b331b6c2cc89c490eb158c2b0848a8b3333b437086db09aa0da42cc872510ea0c0e36081230606) (ReplayFast.packedGroup 6 0x3ff23bac5b50dd3021c81146cb8f6e0c8c7a0462d82fe40b43f1803b16cd17c657287fc8bd7220c52743258e922f32129c6d91e961fe479e86e882ef04a453b4175864a48b2094d2311509017e02f80d1003a11cc0bd811f02b205c40bb91a302520e24270889f096618bc1ef836a80bf03440bd805f08e6007412981750252170e079803901e116be00e915901e514fe3b881ea86f31d8c3ef87b8855311cc3354253a4be0d0a0bac17b02e9088618b8311109d05d602f80d1044212d4095889f09c20dac0ba422181a205c40bb84e106d6227c25983de80bf034400e8473030203cc078803902520564317805e82b3034423984470f7213848e4412981a2008c0948c2b2289017e316847301a2060407880a701e6017c18f84710a6a047c7f0808502e20d1c0a084e104a6030444f866f0966170c09c86cf020619f440484ef02b21d4c3f9889711362cb444441db9b0a076c1108d5883b735f46d2419b8ffe017e0c3833d03360aa427e8bbb08f642ac301866b194a358c1c381db0a7e02145c9847d1fd616b407980bf01763fec742805f06c246b453480d483b70cf415486cb033642ac6b18603030e3e9c6098d1b00aa11ec652866b09fa076c15d8c410912107c3e483eb236e17c41bc42a983360cf40ed81870dca0aa43ba85eb0b5e376427f47a78f4e22041188d1e8f4f0adc15d91848eeb061c154819b067a3e9c6b187dd05c639c433786670a5a11cc2f8c7e50c7917ae1ba863f0a7e073404282070b5a3e542f88dad1b6e366c2aa829b0eda1e9c73d85eb1b16172410745f18be20a6c3b78eb5031a31f44428e5c8be338b46388557110a3adc3b48e2f0fa245f473d8ddc8a7f061c4fa8d8900ea04c429f85f1182236ec7218775039117c60f1853f9b12366c0f881d71b662f0c6bd42a98dee17c419e8ef903b61e82109c88f1b420b3471c419b8336076c19e86030be23be437b87a0833716ac19e81871f4e066c33382a90a7e084c0d98763197922066508d8d046e367229fc2a90336199c65a833d030e3e9c2d5818705c604fc3b180e502a20802154c19b196a16ac19e81871f4e22041718387027e03940a88a5304020be413a419b830e3cac65a866108e601cc0cd8197030e0e1c09f90a916d6365a0cdc1871f4e0cf42d58f97185e066c29f917705520542617c1871f4e0cf42d58f97185d32d62d5833d03b6061c3378ca5196a34741bc85c30a6215847d3833d1f2e04fc8548bc31a96048c18282af17be05443938a529a970cf47cb8c2f0556066a68ecfa7067a3e5c7958677185e066e0cd8054985f1dc44fa45ab830e42721bcc4fd0b862e042b0914683b7061c89e837901823e9c23f85ab21a21b2c3018279215616e46a585af03b50de6617839e858f0b1c15a8378858f38cc1638d1c9bd337a443142a985520aaa6f4c2b70576329a154c2a90dba006c0078fd901853176634822118b9361e6c38db318aa07cc6cd4ddb99de09946f5827319c12cc661e8e171662330a00ec3910039365e7d28372987b30f46f6823319711dc66cb8d870ee236ee0e890369b2f366c0f781d718aa1dc46bd4d899b0e366c0f78c549b0f07a40f18c709afb361410d8d929ab3379c10c8e0c9a9715fc3b8926b01e535168778d452416385a6a2d1090436366a68ac38f0722110c0394c23984634546a2821b046a361a6a2cd97045235f268acc23223608ec6ed46cb88f6180c759866b0b121b2a67acc990a9132f627f81da86770cec02a88f4996b19ac837821301e132c65d980f6994b19ac2bc866e993313ec36e868b0e0900761c7889f00e5004600e8010992b116c5fa4c3d843a086c6664227844e30f464a821d1979325661e8de9046632d261ec235046e087c6584c0f89f635625efc01b001e030a3b2c26b1b75066e6898d1b03360ae45ef41db93ea355c69e876503b63e5c6b647658eca355a5c3cddd046237fa518cd8b1a32366a44fc4730889220613c8c0b0f5245f45cd820f0cce3d1c29b87bf18791f968c48faf0db6142c0c3833d010a2e4c84882fd1c01140e8f2830701f642a2171c1b105c6140a3abcf890d9d16be01a87150b5e355238ac0351a9516be10c8d2e89ff13fc5c38d2f045e326227fcd2924ea32520c2c0d121e10546652889e80ab0cec19e81870eae26440c28a7f16da2a1c4298851120a0c7c3f28a8300aa3cd43948361020633d44408a6509fe1ac405381510e9a3d441a585af1a9e099c38a47e589d60c7c8bc87af0f623d443a787e514ca28c40a084cd24f2303a518c155020604fc042831513ed1f9608f885310a20d847ae914102ee05048f2815500be040c28187e48eaf0cec4828143030e0cf418f8d451a2a1d5c755874f0f5e492453d8a311f1a29fc2758c1b02ae040c0538d891e1a29e26c4c4bb1b12144a6a2c33b063e061c4828a651a8a02ac53d8f8d14fe13ac85e8a8322f21ec46e8c74f1836040c7954d89889a118422a8a811f4629f26a2ca6502863d2485e8a7f1b122a0a68ac143212640d267ac03d147e444c36a4c8d89f63fc467a90e2991708dc6e8452f8a5e08741158d148a5f322c10f8c8c841b083c106852f1a89378667a848a9b1313ac6f04d198432087c6db4cad843208bc65c42238446366a64fc5d10cba3bd244fc89f193e08f49494c9f993e08946564d0786b62992679c2251c59)) (q (ReplayFast.packedGroup 6 0x34e08180870b761134069475389d629cc7e28aa28e6329cc54e811b097611845fa43d19b5a0f443a98f250cfa1cc44f6883913d51cc61ba8dad0ea6263c86c81230d721cc477088bf21ea0b9c0818976931f3fd409186b919ba15ec2bc830709b63412398cf250cfa021480690c902061cc44bbcf3313e51cc63de87b10ff235d439889dc8ea736b44c7897712f202143a9498f93360c2c55f47539b5a1d4c4f98f1f13651d4e4bb84eb05ce1d4c4c785171aea113479c87f4931f1ebc3dd8f510f0e1cc46db89b492ef268478f898e917f01044cb831713011fd618589a68f0b263c188897685cf13ac173475393520c2c4cb43d1938236b43a989c521b2048c35a850b09d60f441498989060e0d2c1be90b90f0a12ec7b585171372117c02089ba87a3021480681031e4a19f477983d11e3a1e0c7b9475386ea332a1d0c10f074113ce4238da502da2b844f084f3154a22fc5bb44f382da211c57089e11b4a1d4c2798dfd16fd13ce570884702da27843a98f250cfa048c35c8da50f8e050c1a9924105262dc41be8509202e1e0c7f283d109e63b823a9c1431b4a481c46084f113ca0c2c57187c70fea0b3c3a9815493cb29b48088aaa93c336944f089e51a6a279a570cb19163a05b442389bf15c2048c1ba83430d6a369453f8b7902064a6c09d8a4100fa30948808f6496f313c40a181550e9e0d4c91e4ae1908e29fc1858abc91832aa41858ae0917f22fc460861b16f12e9e1a99232908f1a6c790884695fb040c341cc1b188e1d3c3414755988e0f44341c4991825186e27881430f8e12741678f1489e7040c94d43d186561ef2069d09507c1016e0bf811f09e63e1430d87550a1a1ae48f690d91e5640b4752810901a60f4466c805b0d060c123aac1110ea90b067e9810305823ccc3978b18918f19f43f648659faa2c7a423c69b02224af469f813b23361b523f1c62f2135088623a8d3882db05b42868847236e0e347e88865023e3f5c0bd8f590fc60882432cfd1236e0e34386837505e60c2c428817b06d62f9a423c50d1622047c7eb817b1eb2211c3f1811f02f63d644328220908f05ec57d837506861c34179835123bd20e61aa87ec8443404c110883887870e4c1e146ef896e3c4202fcba700bd05b60b686ef0dca231c7e991b70092047c7eb817b1eb23f6442346ef82da14341ba8f8f16220d0c08f817b1eb21bbc3f1d0d9175a404a377c17b1abd0b9e22f85170f621d3c3cb8f3d0ddd05b67ea86b50a1a0dd417387e317663c4c0bc834315f614ac57e909b02da05bc6778fe31c021a1c34b8dcb1ec2065c13b8dec9d3b09dc6e542e796222bec1734b11823e05ec86b47f788a62c42377ce9d0cfa17943fb86ee9fbf111403947f788021f641c987f69fb343648094d5f86ea0dac7c68d5e9a7316d491c48478a1a0dd41b58f8d03863a5469c88790376211a7eac6931fc53f36191832b1569293e1888a4e9f973ccc55f4fa7960e017a7d1c45b1c313e2e26b8f8a87ab1ae42db83d50da219d48ec8e969f27021c23f83e09f23404455e4f8f86562caa502ca750622281274bc085201939c614787f494230c5c5084a0b9ce2282c18b8a6c81a7047c28680d31d2e008a7c6c34d15893e1e13992b49ef71ae49404f7193120c127a9c4fd216101fe03f900a9e3f309c78f8db69e930c8c53f4f41824201d409e47f389fa3dc23a9c6d90e9a1d4c3f949898972161c83d46b793120c444d942e782f6047c6b28afd02720b9c84686cf0daa1adc5f585330a6a3f323f9cf510fe644a43894ee18d9e3b84369449786ae126424b81611cfe126a799c29306aa3ccc925837c9bfb050c7c88b771bfa1f1a69ac62106aa1b6469a4f338c420d5469a4f17852642e277cc17b15f92926149828f14913bd63178e868c1b0cac59345fb8c1a17ea76cc52d0b5a016275bc17b213904361a68ac0810704340414ea38286270a6e9cc3d1c2d33966728f7b1ba525e618b830b12f1349600b811d21851a2628590d9175a1a22483c0c7120e0d3a3f1c6b502560d9c91b8d250fc618bc0394e7b8376371a738c311061627f2721c32b163938e628a87af1d56182c185899a9bfb19f47924afd86ea0d0c6b28afb86ea0c8c0bb4a458c66291222bcafb16322bec57e8afb08ae2c426f5c60f1fa92c4e0688b129b7703447c946598b2219626dbc293069a0df26d9c623086136b6191832b133d3696191832b1551131e1f380c7098e129c83e42638526179413141738a3e135c0b94d9d82f630d26cbc0cd00cd024e04980f297c3061c5f04d8da19a1faa6c5c5cd067243aa5d1c6b523662e8a6c2cf3d0e9e49ec26691228b330d841c1443f8b3210fa6bec2e71e4918b61b081ed0c59358e7588e5697e3048c81686b91e561b4c3678ef317e135660438ada9a970dac6b34beb810e2faa3dfcff50b6e16743df4d1f82f2426a68ec6c106ce05ec81884e30e4132f635c859d2146061c3df4cb585260d541be87810f0a3d447b592a3207d0c9e2b2856f0da10a2e193828a8d970d4c3654ca1949a298263ed19318833bec6a24c2f911e1eb2615d0dd0fe1304e3d890e496cf0d4c149927295cb11ec78b4a4d89d62932534c0bb1fd9227e25b85b70da1223e8a687ae8a8b475c3f54297852e1512441cf530a211f961af90688fc740a429547df82f605623eec6210526) (ReplayFast.packedGroup 6 0x345433244cf897642920e9c06903a512762ba8724892f163c2f54419862601e21a4ccef04d6385a0a7c31900f33a4c03c410d876a00540a4407980f22c6c03c8497021a053c1ba834902f6047c7ac8d4b1766224c8094349892e0d247e88419092f01e424b817b200630d45418317143d125e03c849d0c1a270c593835324e61a0c1478496893b01e47e888911506270c1a98683062e125e0818e97143d106603c8ac106162a0a1a4c07909d6053c56089c3164e182c18583111d562a0c31987af0692145425d8b0087ef05ec1eac11f21650f4628486c324a50dc61f3849c8693021c08890951ae10cae25d922e864709946f6414f829e01e4590414f80f2053c1b8832b06460d242758cb4864713ac03c89f102862d9c5d38b8306463f44559432b80f22df44f1832b0fb90dc603c83d102f630d45248d56869322447e8860c86570c8c1958aa71fa22dea173cf6f1831053e03c8b2100f2053c44882e71a3a3a8c1a484eb174e270a0a7c07905ce347475186c10246142c7e881112006183409d90f52536038c52489890b8a345c66183071c52053c1a585c706fa1edc1a442e787a20dc4173834887a30f447e8834907aa047c0bd813887ab01e444884eb0206043c084811f00f2224c44a8ac11b6e05ec3c18f590e9e4ae21e8cb111df10dc603c837109d60f54191830b07a226c21eac4eb00f2267442e8a710c163aac3d785171aea117c54d804115410dc603c8aa706162b7a173c07902223f44173832b1c622b9c1b88a4e85cf13ac7e882e707a3050c5d34371a536069c042922485cf13ac03c883513de26c4173834d0526277c85c80410976276a1a4c07916350c063a582f48583424436841cb8d6a16a434d86870d6a05e490740799d2601e20b6d1ef01dd01e60b6807903961a4c7928fd302061a4c27d82c109d60d247e88fd507a20dc4944887906010f460a184eb06ae3cdc34186d71ff10dc67ea8fd3020629d442f8f19063e10621a4c6931fa241fc2824301a36e0e3439742c18d263f4483f8a0a852f021410241cb80f205b47e881cb1fa6040c7ea82c106020a5c54083230ea50a5e0a184eb0d963f4c081869302861ae4368812309d646dc02484fb06ea2a1c1ab84a11e6e0a5c36b8a530d060c7c3848a8d14f61e6c81d845f1d420dbc610430193823f4c7ea810313220c8c79989c685833f4453f832310ca46dc1c682f30581072e0b680791fa2072c7ea8fd302060c045c68371069229921b8cfd51fa6040c1b8814325120ddc24b8a8086e32a1c1858ac486930c8c341430193220c2c4d141cb9faa3f4c08186b71e923f2c1858a7e81a7117c845407982da0dd406983d107ee0c0403c81cb06920f54953856715090d266d284f3069218fc58e83171086211430d4349955239c44fe42a18c3a4ad20e5c3d106ea0f545438317144501e6180816d01a60fdc1e880790542072c25b8ee72536040c35383230656369453984dd15390a867e686ef096e1cc43aa929a80f3034c18083f700f20a840e5ca0b254e072c1918a03062229ca0e5d2a703950a862db86d10cfa1f1c4608afb039713ac250835706fa128c3a687af1836145408184bb099e2b541858a9c80f30fdc0b680d307a21bbc0b680d307a20fdc7e6837506e20c040a180850b6e081c10286d10cfa1adc3c28ae917320a841a4824f0f7a040c03c84cf03962b5c2c284bb120e469c56e47bd89d61ef462387b125491e16275860b06163c6475581030f5e133c28a84bb153d1d565718b7f020613c478c46a786ae1a0c3538357028623042788f1520a11cc625b84eb1dce4a6c0818f1918362b5c3a784bb18250a8631f86ef039a02142db820718e638fc15083bf077a0edc71e8e3b08f61d22377ca050616284235bcae306162aaa2d4c6970b521b32180c16d01a60fdc18083d106ea0f544bd8317132113ce1e8837507a90c060b683f701a60f44279816d06010da623d836886030c04282c9790f090c066d6850506aa0c044d9830b133d0c062db87ed0cfa1b443538ee7060212ec3fa89948a0b268418589b489e7266418589ac89df3b2424844a39f0e128a24ec44f20c90fde8ce816d01a60f440888d3f09de13cc1fb84cf093a1414561831114a2137451b4505a54e2b141888632893b1adc24e89a2899f021c2da90951f2512764e38c190d620c441a887fd060226047b584bb0a2e25fc22880870b6a408c4c143f787a213cc69f89bf09de18fc58e9207028614143778ae310da21c456c86d9093a4a843fc87fd1e7a3c9c82d90c507ee133a377c143062235fa279c1110dde4a6a1e8cbb307a243647928ff50d0e3cb21e8c3751e26332a069c16d108e13cc1e880d30e62048c41c8755155e0c8c18b8a4b21924a6c5b0810309760e723aacf250d2e19f47fa812306ea0cac4c78beb06a604ec08187549073050c5b3883906462ad43108497256a415a398c731028613ac5b38ba706462ad473a8a728e632afc1858ab1254e2aba069c16d108e13cc1e8850b0d6a034c57d81230e621d4c081929b13120c1c1a588bf14960c5c55748bfa4e6385418b8a1c8ea7306c3a787b121ca0d4c24c8c468e632bec41c40d387a213ac3988abf0616182c5578e391d560cac18884bb0f5e3c644ff8a9901a6145a398c83906460cac3a98a7306a61cc41889059140520e60a184eb174d))))) (q (q (q (ReplayFast.packedGroup 6 0xacc6b182bc906b0ee441a4839816e3af416a483587f6153c8ea47f98ad24202027c3bf077639440278e4a8feb09943efccef0fb303646b247c784e639523dec3fd07f6394c9628e4a8f77038c6b247b9885a25823dbc3fd0c9e255a3c3c0e71ac91e164a980c711ad1e0e1938dec8ee3029c729825f07fe1d723afc0df19dd1d763a48e4a8eab3a746774753887a3a7a3a6ca4114560a445a2474782de3592397ce5920891cb61368dca869b0d34493472b924e0d5449b4725939239421a6c34d122d19ce31086728e1f2d545ac845d16c91abe1338dec8d4f09fc6f6467392e2188c4b2407984c2099413380788ccb3a4c49745ff89da3c6a193c2671ca90b0601a8d6080b73a4c02d8a7e8517085c02a834680b70a2c0c3832717e20c9c14585ff0582016a2ffc28b064e061c02d821717e217fc5c9808519ba424467591888bff3a4c193828b030e016c10b834717e2066c1718a1b033a0c3455f82951b350c9e1458187064e0e22251ccf90362011c09f432785160c9c87e828b064e09e402d8217068e066c74982e30b8a128c5ba8b5f148616440ce82951b290c9e7498b1b00b60a2c10b834715fe323410b8187070e02148488b93040e15fc67542c1830e085c16085ab010a17fc84881212016011c19381b88583085c332918b19f23e5c16046659ec636ac16682cb1cae0b861708d208c5b0cd44c445fd973635122f5cff11bc1171e1af875d25b5147e15b8cba89371b646e687e50fd50fc63498c8d19ee084a19ec0bb202604740908a6880b73a4c52d849b0516016c0c38bf080b7126c749805b163e0cf433b8e3314fe0ae41f88abc867b016c749828b163e0cf428f458d8ee21aba28fcf911639126e1458e9314fe126c58d44f5a3ca1d2c0e344a988e64284078449b893643f4251c31b1435126e53f8b1b061e2af21f8c14307e23ed43a687d88833030492243f186ba42da1e1c00915dd0b1e5ad82c686f7404453243798b1a3fba19fc26519dd0a866e5826b04c209b46778ded00ff453c72a400b801606a403f405b80b63a4c1458a5b067a4aac4df428b9d2606120b9c00910f905560048af680b705cc02d81850e8a26fa02dc05b034205544c841a1801229da02dcbfb00b50556091862d23da2f4a02dc009136e002457b805b034205540bfc00915e905560bf815506963d6c28f41a180122be20b9c173034226fc444888d1e6a04245fb41a182e606160048af082e72fec0b941558cfe05520b9c009136e0dac0b9416180122bca0aac4f11f71053e0d58ed880f339546598cee801305840aa82a1029e3f440048079063a28745b38a2082ab05540b0c009030a1ebc75582a106a6050c0b0811506f105561508009030a1ebc755835302c603140a187bb0f0e01e4145831d069e06844fa85eb02aa0d4c1ba8a190b8e11cc92a8a2306de285c95a84a31c32116c30e8e87142905560a78009030a0d4c03c831d0f5e3aac0b180c502860d3c3d8874f144220f450c883b180a288c900862f09c20fc40aa875f1f750a161428dc085430a841bd833e87830214103437b82460de608c814e867f06843328078854301e40d0831d12f5053e1bd800906f2050c0c287af1d560d4c0b084a9094e1eec3c3828b069e0a840a787251ea229f45298a8124aa126c1498a7b150e1b04150814f1502002422f8379067e1c9409181850f661e2403c84eb097a3a5c80b810314f214842c683c10bf90a8619f8085001206143d78eab06f20d4c0b180c502860d3c1bd814f0f621d3c53e85c702aa0a84543437b8e4a0cfc004837915f61d4c0818e9686f3053c0d08990867f01e418c831d13ed055623987b901de19cc84a41178ca60de2004c009022e3f447498f48822f3a4c721400980123a4c7e8814f14fd00261bd84190012048c08b8119810a3a2a08bce931ced00b61e18d4280130acc749833f163a3a4c1a9814309e243e43968c0306fa045c08c808f0f061d3c0aa802d110e222c004437b80f23a4c395433f9d2626fc0d0c70f0e5e01e4189831d030a1eec3c387af1ea21aa41aa86a709ea126c6f8861d0eaa06846ce8a54834301e43a3831306aa419c0c287af1ea21aa427a849b063a37c430e87550f0a1eec3c386a70e1a0dd419f87b706f636740d047b780f206143d78f510d5213d424d831d06aa37c430e875520da1ec43a787d902063ada3c2cd9d15850686159836b14aa281c55f81a703411d5650c87df14391d1e0c287af1ea201e4354814f06aa13d424d8df10c3a2a043ef8a7c803b01cc068801d173d1cbe0bd872e83431b9431f86051c36364489985570b920682151c1070546411a398c79b04bd1cbe08f8f591d26222444690128e1f1c3c68e872502f601c42f5c079062617ac503472580f20c4c0a78a648e1f01e4387831d1b3a288a387c37506d63e340bd8d668ddf13e47d046d790ea16fa20cce9308322af2365cf770e911ade23d86030cd11a9e1aa828a8b7b1b646e643cf879e16f2342c0c1141d199618989a28c37491c079460d82f62f9a224c4510e1d05d668a8448825305d409444d98a9a1362305c237193917ae18e80788b8f066c92f42d985b23da2123c2471bb10cee19e833a8b530ffc3a345678d661a12282c2df222913ce0158ed288d7154473643ef88d60fba0c2c7ad00f10566317818509be05640c087e689bb) (q (ReplayFast.packedGroup 6 0x36ac0f2802907ea105420d8e4f1c9615741dd80370716085c6a287930e760a0c4c141a598f6385c6d581e5005200141fa8e5304622e843b38741034a02dc66641a5800a0fd470b8e531b56155c1188c7b005207945d087690fa20694727864f0bda17242e791311bd9069600283f51c2e394c6d58557046231ec01481e517421da43e88ee91caa00fc06d8cef04ca16246f6419f933e37b201fc0c1000b00141d1803f0ad600f40cf81a5011206d20d2c03f000a0e8c70b824512ee37b20cfc1a5199a06f4727819f1ca200fc00287490f7a392c1dc8948837b001401f803d074615ac70b81e3133606d40de8e5483c7001401f83a31c2e09143af41d5836a06f60fb872c833f00fc70b800507463cec51f919b1bda085c1288e4b199a067c72788c1076e2194193419f857a00fe70b8005074630746d5819f1c9e06946669193005e06f4725838d233615a4962803f1ca20edc1e685510ca211ac0f391530ece1da472a87410efe174477180ad03aa165c677808d1b9615cc0ca8e850a921af43f741bd9b5600bc1fd80b70e7e3ad40f141a59c2e001406b8cef07463bec191419f9b56385c00280e5199a464c017819f07b2222c728419f9b5600141d180e5199a00bc8c98e17258a392c0c6c1e30ece1d04771804f99de03746b2400598f60e8c3328e17000a013c66681a51c9e16a40de8e5107c607cc1c68f3f07c20eac14f819f031a175c61e429f8b520edc01283a3053e1cfc2dcc737000106f602781a50746385c07785b9037a442c61e41bd834a393c70b83a30b723bf472a864b18f600140278ccd0b52213447f81bd1c9516e663d8005009e33340d28e4f0b52385c1d1856b0326085c122884d1bda392c1c682671caa19742bc91b9193217e22d4c7491c960fec1dd8948834b31ec70b804f199a00141d181a5076e0af472881f308fe46646e9883c887b122469042bd8746385c33191991121069663d8e17009e333401283a3000a15ac3a48e4b034a39444e4854f10ea1cfc14f899b0f82395214fc217048a02b40488dec834b385c1d186650a1e198c8cc84831bda099c72a8edf087a07e43aa419f8ad6064c67a8618831b23ec22888fc809f385c0028c0d1bda0e8c128804320c60cfa002ce1718f636ac0f2804f076e06346669193053e00147258767239e06948ed418d98f6013c70b83a318820edc6d581e500522664725818d23a6067c0d2c55b1cae12241658d20831b1d9c39c897e809f31ec70b8dab03ca0634727804f199a464c07781a51ca20efc23580050ecd06968c98ccd1c2e36ac0f280290cca06944a488eb000a117c3b387731296067c14d85b7063225320d2c3a30abe0794014866508b6115423083bb1026205447680b711f6254c4ab8e4b0e7e1d042fa860501a216842db8f951d6a1dcc616895b11ae256469081a5053625742748c32809f06347278c7b1c2e36ac0f2804f11d6081c0c68e4f18f6013c332894908be252c70b83a30cba395462083a3131e23e20c6cc7b1c2e36ac01483a30b5233348c9818d1ca21fd4235418d874616a48c98ccd18f6385c6d581e50052157c3fa818d1c961e6c7ca800f057916a663d8e171b5607943fc80db1c9633bc02885a91ca227244cb821712e516a670b86a704960c8a1d1c787199a394c70b82370b52393c1fe87b711f619ac652825b04be0e8c3c8914f072d13ce1358cee87471e1c6668e531c2e08dc2d48e4f07fa23ec12f87b70cde15943358c7b01de009434080b71b961cfc0ec878d11da13cc0d485b90746392a2d4c5a910ba31ea3aec661108516a63c38ccd1ca6385c11b88850eba0edc2d48e4b07a639440f9883d8f76241c677475d8f0e3334729883d0eb9221666680251ca6385c11b8dab03ca4a1c3fac7670e823b8c67787bb81c235923c3c7bb1c2e1e1c60687f51bd91e1e63d8e171ca636ac01481e5046222143b387390f0e26041db897e933f09846e5499d8ba219b24cdc65f210d26660f2897300a21f7a4cbcdab0aa231ec0288e1703ca00a472589c9050625cc39d8d450efe47dc4cac5891ca91a9e2af86630c2a421c2eb86a71ca9263e12586ae9307442c67749819c9e013c4bfc2830fbd25e632091f492ef099c72a896184ca09846778dcb03ee4772002c0250009241e0128ee324220a0a002c7410e7202b4002806c8ebf37b43af826b04ce372c4228e549183385c6668e4f1182085c6e98a3f23323944336883520de023c67748c190f2153c72888bf9e7622464388dec911711ac443c7670e823b8c3af487980620fec86580b690eb07cc3e1873723ee01b41418e5500a633bc7bf8dca909b0edc2d48e530ad6064c01883931c9e0f8c1fd80b70e7e1e341c585591cae21c46f685d72332091430c859f0b72213434f919490e309846e582650afe07e4436cecf19dd16a6018823707fe16a475d80b6853f333470b80311b56464c0f2818d12e61d9c002829e90cb00c43de88650e7e1e344368e510a9e0ee41c5486d8cba3cec3c141e39b56078c0c64327812220d47288843064d21963de80b690bb03a46b2484583ee2e2a421c57903fa403a0adcccd004a385c6d5919303ca15740ad80b6907b009411b83ff016e1cfc3c68518857b348415e8daa8f8307cc1338ded0bae0ef42a791f70f821f143b0873908d6496c6d58cef048a3bba15ed1db034a) (ReplayFast.packedGroup 6 0xf488041bd89ae351a0d2c4d50e15063e0048b3a831b135c853415b9e9e137c3784131945a002447840b7968a00244b3406380c6360205ac5650fb502ce0598e49077e31d2059c3b9077631e2057c8f30376248a047c5dd1d3e30dc10a408da4862502035c5790b021b4a029c217041d013e28692b2807f369c2144037806e33841308cda806f09943b240338c6623ca017c0430096109a001c0b3000602da013c21f1c81001e2f68ebd012208ac05a40059c2e001401b8033000e009c2b5803d048a41bc046402792c237b2002c03318fa36ac70b806b1ca2079c0138e4f006600141fa802e806f00cc0038e171caa00dc10b8c7d007a15ac0ea40379c2e395435780271caa00dc01f866d0066393c70b864b048a23fa01fc033000e22fc70b4037804e393c0198e17000a0fd46d580371ca2079c017c02f199a106c6498e4a806f385c01b8cef007e0e0201bce171caa1cb401b8006804f013c0038e1700a6009a046c1b519de07dc1c040538066013c2b58007007a385c1338ded048a0752027c033000a10548c98ccd081e392c0188007031a385a01bc1fb20b900ce0038e17000a0fd47298033006e39440478e4f00a6333411b808d1caa21146e5826b009d02362a684d910721f3c00187410165014e70b8033000e0234729808f006e19bc70b8e510c9a001c06b8052811f385c0198007011e009e72a8845004d023e7298005000e00dc0728ccd1c2e08dc72883f509b21f3c3a0800507ea037c677808f016502364228dcb04c237b4037c2430b1100de0198193000e00142b28a3f03fa00dc12d808d0af201bc2ee8423071a3d342a486870ead023601b8033000e46040fe8565000a3074046866b08460f5c2e085c50af604c4954408d9c2e001c01981fd0aca00140468027804e372a046c3d90afe11ec2e0406f87b21d7201bce170066001c51f82431bda07f4105899e8067394c70b800507ea36ac118806b1ca200cc666802f805e3bdc23540339b56385c03580370cde394c727864f046200cc037825711fd01be2ee91330b1100ce70b8e5103ce393c32782310aae00141fa8e5505aa12742ba87cd07723ad43e18e4b17421654019843d216901ae70b803f0541014e72a8e4f000a33bc56387b8806f394c70b8dab046200141fa8037199a097c01780531b9600fc728864d03ce11ac61487670b96173c3a08e551bda02d40468eac80a700bc70b8231000e073c4438ba0807f2f0c003403781ca001a013c0df09e5001e70b800507ea31ec01b8007004e085c0358e4f0056333461e85d7007e39440f983bf00a63bbc6774053804a023c92d9211015d00fe63d80051c2e00dc0038027042e01ac727802b187a00fc6e5826d1caa41bc279402b87ea106c1f98e4b039a0eec0158be51ca100ae01581cd03f2372c029806d0e661cd43b5878b0716148c2ac818f1cae0bcc17b8ec31c6501ae10b800507ea103c20a8e4b199a30f4015806b1caa41bc677808f015e1cfc3c681e11ca201bc1c0406b800a1054666840f1c961f04728872d007f15fc0fc92511d7d009e003803718f6385c00283f5004e393c01f8ccd004a02dc39f873700d639440f983bf000101ae01b8e1700d62242037c65d0af2174434081f91dbe3a2431b406b800e001401b8e1718f6009c01f806b0cba091483781a480d7385c72a86af048a442c077403f98f6009c7278005083609441f98e4b077600fc1f188f8807f07e46e5826d02b63952013c00507ea103c20a8e4b199a00ac05b873f0f1a078472880271b9609b472a81bd1121009e331840f1c96064c1fa857f03f2384478083b708ca0e2c039855910e2395c6f685d70d324652003c03718f6385c00283f51ca600fc6668025046e02dc39f87430eee1f0c39b87d104fa37b40378e4f0846193c2b8804b0a4e001c0138e510a9a07cc5c84027999a08dc012800507ea02dc3a187d10e7e1cdc13e8ded004e372c02981d900d5009e2ee857903f2494410a40079c9e394c70b8e550cd60b5413684d90a4a154c6e58e511cae15fc0fc8d7722021d442e08d21056638cc1db81ef000e009a13ec2370b9e21c4728864d1c6901be1fa823700de39540de8e5103e6453c13e8cee837b19842bc8753034b33bc1c085790aca40bc0fc8e890b8101be774826d09b215542a98dcb1ca2392c72b857f03f2012c1e98b810d36440201fce53006e385c01f821725a2162463d81bd1c9e00141fa8e55034a3ae40e6806f1ca215341df89790f8a1e8c23181e3981633ba0dec005082226540d2ce4b0aaa31ec00283f5034a39440f989c903c226144bc41a5972a01be0fc872c807f394c70b806f1c9e193c01f88ff0cd619bc01b81a51c2d01be729803718f6385c00283f50822392c2aa803f00de394432681f3139215dc0f0406f9c2e394c0378e55034b2e540fc8dcb02b716241308dec80df1044725855507ea3ba43e6878d04da07846e58e510afe07e45ca82431bda0994436403798f6385c00283f5183a36ac01481e5034a00dc666919302b6392c05b838d0ad21cfc75a846b23a6476c728855b1cae078c0de8e550ba201bc32e85790de60a0c6f682611b9601e40ca8c9f1dd61a4417e8ea124110a0e83790c1072d06f613381bd1bd9078e1c68e17006e36ac2038255037a39542bc85fb0cea0adc71941bd84e6276467740379c2e))) (q (q (ReplayFast.packedGroup 6 0xa261e2909d092e3f6a038c071126601c4749831f1126225458d912b1386061c915918915820d2c08d8c470206427409f8a1f05a60a22038c3e1030e48ac48b831500e2239a1f0c3e116da061c91581111346427418a897a87c33a4c18f815d030e48ac8c4834b07c21a0c6ab8103213a04fc31982d3192207c40eb8d3a87c3061c9158e9302222af484e831514350f6619c88f687af179c1e9c79f24750f3e01a8d6e85130a2469b42d7814e178c11b84ff05ae35421e6c21706890e8e68290408693330c1a48e2c851f0a3c473438b87fe35ba1a4c3ff1c410c9e36c8934864704d476242fd969e00244b742d593aa002447042bd80122ada14fc00912510a6e004893484db228c004881284c712fc7e4425194d2108a122c143136d0896466830f119d082e1ae891683e7363478d41ef801224ca0ecc00911a1075614984ed06a6098c266875a81c3002449b4079863e34d2036c7971e7a1002031c5e50bfd01460048904807f0024495402b801224c2014c009122d00962e785ec800b00ac70b802918f60014004803f004a372c8ee8e5500a239440f986491459014601f802b004a41746e54025807e00ac70b802918f6001400481d9145a009472886510f76393a012c029000a00240158c7b1c2e076441f8a2b145a210401f80250abe1eec727826d08be116472a8a27145217442bc8c1707d215241938f8904c2327c20b838b1bd900fe0158e17005231ec002800919de112c01f8e5103e628b43248e5521d20c8a01fc02b004a157c2258c1d00c500ae01580511c9e385c7288651005200140048c7b077e2ccc1f18b45007e2d04228839b167500fe7278e171ca219440028009077e334c599402b807e009401581f913b200a400280090fb24a5a015c0250abe0144727803f1c2e00a463d80050012372c1368e55005629641308ded048a07fa028c7bb007f385c67787c708960144677802504a242ec01f8245040d01466778e170f8e33bc01480250692372c0fc805104a23bec07740519b5606542bc80250ba2157c70b80050012307412890bb205e00fc21d826f1c8a3b94105871b0e3a38cc20982fd056e46e41e786f9057a0bb442b402998f6385c0f7807900da0f340148cef0712477482e80e10cd900a603c806d1c2e31ec3e380510c7e001400480250cbe19747278e51077e00a439c87730536099410b917d1bd901e60ea8e5507a601e20eac079039a01b431f8e1718f6001400480250cbe19747278e51077e081c1c483a301b230f414d85b90edd01e60368e1718f633bc3e38cef1c2e01e472881cd0c7e001400480250cbe393c1df81d51bda3bec666925b0e721dcc87f829a83ab33bc1328e1680f3009432e829e80db0f340368c7b00f2394470b8025044a395432481f3000a00241338ded22160e8c10b81d51b55089616a838280db385c67787c71c2e33bc1e680250ba2161413782650c6a01b47224079879a01e472a822507a7385c01289d90d5d089672a822519dd01e670b80250706327c1b1872f00f237b2036cded06c61cba014c02524b201b4666802907e636aa1e6c44b1b96385c012826113b237b2015ce17004a085c83790871a8a00ac61e42d58ba2161431a83631d0902ce05982d48747091488542bd9f121a4415e4397896646ca1c5c6e104161c821c0cb4d001225b219fcb5716ba2da42278b6e864f17442bc8edf0c6e11041ee420b8a161c6c10542d59c9a31dc1de8e46857b3fec33d85f885432d4c38741d58aa2075213ec6870d9909c60928b0684730e3c1c88fde83f7002459f41e3888633441d790d280ff08e464b402580fe0014729800903f6078c70b82a1039a07e40fb8e5118f61934138806f199a08dc14d876f0eda1cdc39e914f19de45f40128e171ca608dc92d91eb076e09f2138ce5303c601fc15081f91ca2153470b864d03ee31ec0e6800500123954138838904e633bc06c8ccd01c208dc14d8e4f0ede0efc3e1897884e3078c03f82a103f2394472a8e5303f6199c70b864d000a00245a2829f19de09c47228ee51c660af40d38a9105721a0c3a389d0857b00140048a59046e1f6466642a180fe07ec874807f03f639541128cef1d9e14dc8cf429f9caa08961398e1683c707ec0f185dd2261078e14f8e171caa08940fd8e171caa09cc0f1429f9b56394c70b823103f600140048a5904be025c31d8005001236ac7298e170462296412f8e5504e61f7a112c25f04e633bc06c838883f7394c60e807f03f618fc1128e170c9a39440fc82bc844b07ec31f8ded000a0024729807f1b56089470b82570c9e19343228a591c9e394472a838304a233bc76d836322e907ee6f680050012394c03f82a1053e07340fd81f71c2e4b4463d838904a233bc06c8ccd0122009414d876d0e7a02c41fe80e11c9d07ee7298ded1b56089412b8a5d00fe394c6f682a1053e36ac1128e170aae07ec337820701d20e220fdc1cd000a00240fd81d518f50af62b2806380c62e3a150c00500124b4452c82510fbe096a14fcded00fe385c14f91dd067d0a7e3c18e168413090c5cd419f9bb63392031c57f04120194031407f9b96385c03f819e8507085c108419f833e385a13ec3f50ee109461918e16841f12ec64a420b89ca028431d41e78db644e20f0c6db1f9d01fe135826d00fe33ba0eac0291d9900de01b8480839f) (ReplayFast.packedGroup 6 0x3bcc341834b1ef6307a293c4eb0a4b420c2884523949a2c0a27fca4d150913ce09284eb138a2704414898d0b7a1fc47b58511008226e2276c125138513667798f2489af3aac74044c582f2142c0cd86b51a3e3f8c5ec91351eaa42b4315865d0cc234943ff81871e820d1c26180bd0852186a261cd77039e04fa259cfa9158512862308e4e893b293459140839d16020c8ab4125824a002443f811f02f621f4859418b823e05ec0c5449b88b646aa24bc1110d364af469f874905e1124e22f8459114e010459b42ed8332064c176443b8a2211842c88fc6824b2db4092417da2fe3572092c745007604940cd817d09d645ac21d805f0926125c543830f1589125e24b830f150a341c833449795861a3c532449389262b02092c17d023e1ca421d909902490ed603a9013027214f42a383b50d8a2f3a092c2d302fa3cd4698853f0249124e5808b29255a2c52221cd5d05ee34f20e1c50d03850df66bb8ec9091504960848085023e0df201dc74502fa047c275803b21ae049201dc2b30a1a1d140be811f2132070c7a0801d1eb23cd4394803b0212404c24985350a7a2fac0f5883a824b1ca40be811f024a05c40a288510885049608f817d003a3d648b580d12026217c42c884f255a216a02fc473092e12d4092805e892f03447ac8fa682b71814060815a870b0024509427d88fe16d413e86010cdd06360c683e11b5213e41c2859b23c51206015916e88cb1d24398446388be30aa227c00906662bda1abc23706ad0bae01582ea867f08e48ae42a185420cfa145c02b0515112e015805a888300ac875427d8d6609f221ecfd119190fee0158ace87b300ac7d642ef80560bba178c02b05e10bb601582ec868f00ac1a3434180560d021a1c02b06850f5e20d87f887a71b742b343c580563b420a5c02b0295044e015811287470acc61242e380560b8a1c2c4af0fa50d5e644860a825b0d8c0964351996e329a164c2b305910ce6015838485cf02848e3402b9fa200aa0aac35702a902a636d83a2805b0fa42348779228a29a2015c0a91d262c7401580a9005a2caa015c2e706a202a457b80a906722984015802d063e0e0408883c5126a13ac1e984bd16c50f4e49a85150f5e1ec43a78b27138a1aa41af81430b8e41ac74d9249162e18740628a6b16190e060c387bf06e646221a8c0a908762bda173c009126a02a617380a8831b181c060847b03190b9e21d802d030e400c5de40a98152061216bc817001222aa0c8cacd0012247a054c02d07020384016838105ce2be40168b110702271c274831f0566298c49b814306a22ca491d81110f621d3c79e8d85030e16ac60d8157161e288c05483fb062a1bac0c882d686a300ac1e98b11030e0d421e9c4410f7d0e1e471800913ad0e06588802b063e0e0400488d106ae3d14833867d12660e1c48b9143062212ec47381111252227c909438780120d5c833919d12650e06588838116220e1c36c84e9063e211c526893307a63cbc2f483fb12550e1e36c831f070e211c4e1438789d20f4c79785e907f626ea1c0c381136e2934493438186720f64526898c86fb20ec22141c5838a14fa1a8c387005a0dca16dc21700f21ea4111cbbf1c0a460a03cc223195a36e2015ce9300562c74015802d1d262c7c015807903090a264e7800911b501e60158e9316320ce403c802b1d2624bc52d849b137d061674980b7830a199203cc28900560b6c749893f00f202da16dce9300560614144c02b1d262c640158e93125e3a4c19c8a5b0b7a1fac7a88181184e4b5c55e415586fa1e042508eab1ea213142618bc080570a240158155005624d2144c02b1646211c0158b270222061c144402b86a20f5c015843d05b60e04833835515e510f61a883d70db200ac274831f067210f452e8b2107a63cbc2f483fb161110f6220843c82c3058449842db863e3c9433e82db0fda0d2c7bd44439eb200747dd444186fe3c9416d8f7a86a30d448ce802a887b35f4795435187ae01e4015835115ea0f5c36c84e9063e0f4c79785e507f62bb21ebc02d01c200ac0168af906a3061c80142e786722be2015c3d7087a00ac004891706a21b6418f82e6887b00b407083d6852b13a45928a630bce061c088909d078a288c582829520110f5e42384e9005a0c7c588843d0672110436c844308960f5c55f444b805a110422184bd089627041bb8930889700b422084430672438427488d1131a16f408883c50dd9110e4998ac12022270a220cac516520c5408885ab144510f6588802d15f21b6421e8ab7097a26dc1bb8926887b2b444a189d306ba1a8a21dc11f02fa435a1ebc3d714a90d162a28f1a805b211c016407186a63c5a016c071001200b44994071868a211c03844018bce0a3432a4345868a00b419c8f1315e900b62008e93005a00244974429a29e0962200c6c700e200b408cce9315e100b608c802d05350466363807115ee00b601683130012245c18e81230232239a016c6c700e2249c91d87b10e9e0c7c58886c700e226dc60d810308022adc09187b30f1212f487a8aeb082e284c2c981230d82142c5d4900d1ee20e9403482db0059105e74b8ab6880348ec3d78eab200a26da1f0c47b20e901c603883e087f719f437743e18672297c19c81872456044484e89f5062a2952038c071164e01c40c3922b1586044418a909d1441)) (q (ReplayFast.packedGroup 6 0x82c2f2839b1ab224aa035c53f05a63622019c7ff005605e40c3803321363a3c7f18bd91f023d040358beb027e04f425a811d091203543ed838315b6023c1ee8ba308da096403986370a8602f206acf411d2616ec6bc824f049a47f407a80eb090632fc06a4033a45600ca1b2c58523ba0bd4075403382a6061c3ff8033010a47a4225824d0172402c00c83da80671ffc0158e9323120d941b1827f0ffe00ac749807f006633b420c4033924200cc4b6444b82a6061c0158179010a3d1c848871f1d0a3a9c7988204888f24c422f892a83770a4432c4033837600ca222c7e52351110e4418f288737245c1cd893088530a44804441980fe2412201cec922d2440424542fb85f626221f0cc5b03d235ea1e3c07f12690de61bc8932873f247c4b4830f1219089611288de86f323441bc893687371ac48d0892884ff09fc58d43939d560d7c6a0927083a3074462a412785fe19d4093437986be0de21c1c4c30daa1b3c8c0909086fb112c6b24379926e24bc833893486c7291403f803286bb0c7c225427f8636479a0ddc1bb052209fc6e3434586b624da19ec33d00b509fe3d587630ca63774717827f19d10cf658e833114fd0bc62228447075e3c2a024c04908c90bbe4fd8a01155a164454d42e582221a6c24b82e5242612dc77842e585e20b9417742f781ae039411c80bc85bb0b74365849085cb0b7495b407f80da0e8454280d305ca2c9a036c06d01a604944e1807f024a2644347830f138e17344d1407f824a01b406989c30a1e01fc08889a30b560c543194295822216aa03fc06d024a034c4e1802b0882271c86d906680db01b41d0814301a601fc092829505ee48ec3d787b10e9e135c1988c1b0206143c18d85ab0c650bde5858ac102360e7c1ac820f16010a561d080d305ee48ec3d8874f052a0cc460d8103030e3caa14ac3a10b9a0a5217bc5cd06f101b61d080d300fe0bdc036923b0f620cf46c2834524761ec479e921f061e2afa1a2c18710a2214c5298a65062a046c4fb89ab0b5602140628f41021249da19eca7b061e2aea036ca8316162c84198806c85ef01fc1d080d305ee48ec3d8874f030e09e424e42f795062c2c1cd8b2084fb117c4478f8281a7049413e80d3138909f60318f1302f244bc35a852b00fe049406989bb105220ac4d18bd90cee0d8c7988ba3138233ac2f28e3705ee373a069c0631e2605e4295834b225e1ad45ec86771e6233ac19e406380fe04942758063138a2cac586827d1586046c1ae820f1606061c04390911eaa034c591427d997a049403189c500fe2c3459584eb1646117c841851680c701fc092837d0706018c2ce83451376271c414882b13461b6435887ff23120d1c1a5827d0e2226e41bdc7fd1ed6126a1a2c37d070619dc1bd8331030e46246ae834b05721a0a031c12509d6018c4dd89c7134627044c885e506620d12031c37b0662018c5878b2500db117c2f28f830f621d3c79e8c1b0dd619f40364063a0222aec55f846300c50e0e015837d024a0dcc1c1406d8f2e040c2488393080601b21beccbd233a01fc1be8a4d161e2c94543839b88be0cc47c187b1030e37421bec12509d626ec0c390fd04f21efc4bd89b9138216442f2829118010dee1bd8a8686f32934594436383963f8a0c6c0c10c0e11ec7ee83e108323fac764842882af0d8c295410188f600ac0608101080e1a943038fdd17d206340d3866f194a0e6c5c0407f80fe12f41e3814321ca1ebc755815707422a1425990fd06362882172c30f06362b0c87e8a2082af01fc1e382e5097a43943d88f3d0e9e1ebc0a186c709f213ac0c3844308f60de426b83310cfe0c3c3478c1b02ae1bac5628103014e178c2d5848d14ae283a1bcc18709f243f4795810318360df418f833106661a9452942e580fe0f1c25e90e50f661e243d287b10e9e1b1c22182e509da13cc198830f18362afc55c810308c20de2279c4bd21ca1ebc75581431d0113b636382e5030e12f487287b10e9e127687e8f2b0b8a040c6b68c1b066227ea221c187097a43943d78eab02224a745ed90c4878f01fc09283a113220f1c18789a2878f43f418d897a874300ac3ff42e59eea47fc020429589fe2a1a03fc1250a1e01fc14a82e51126270c23d8187245601046b58ac11602115408d84bb162a417c0628b2e85cb3c4c0bc912f07423f8c5ec91352202163214ac07f024a0a545908893138601049158b0122322b0214ac50b09f2049435a8f1302f214ac84d912f06960b947f18bd90cee3cc46758295067b061c2218d5d14ca0ae415a8682852b0e846d484f91052061c5f58f4100821fa419e813f0fb646b47a3407f80fe0f1c594807f052a0f1e092838080ff01fc594807f052b13b45268b2680ff13e40928da900fe4a7c4e38b2b164a226c543804106622c1414a84bb08c21aac5624295830e0a54795834b15f901fe275807f149a2c8c44b80410a4a2c0a14ac1870d72048c87e8f7b1e5603ec779874b259901fe03f84f9024a13ac4e289c11052030436c929f030e01044c889b9066212ec28884610f5e1ec43d98f511e7a1e245968f1b0cfa178c2558779072626f414a8b8913450a5635c83c7205901fe6d484f9068e12745958b251136227453183330bce0a542f58187067a35847b6807e893b34fc2798ca1024a13fc196849d0a4e148c7868f750206) (ReplayFast.packedGroup 6 0x47d780a91d52070428581d30c620c7c390834b1e1242f474980f70246017c36b89891fa2022c004818d151e2a5c5a3418d9fa213ec20180090d06040c2468bf90792124c425818d1e05022e004899313a60c6c4be405f80121b0428583ad09f63e949678ba900023ebc36d80a91d5207042cd81410c62074c18f861d1e1242f4749805f074a3a5c0458103106e46b466780ef008211340f289cf139a272c4e99089211e1eb20f2c0090e420d2c3418b39098e2cfa0e0c637075207020e9c4fb0e0e326486740f7a59e000407b41c19d52152464c868b068237ac3d040f7815203dc0048faf15e503de96780010d82048c1ef893101531b6c7d7901b015203dc31383410c0a3f020a6c1ef15e903fe004812515e1028e1968321124d012605d83ed0de1000600086c302463f4427d80490b0e16140e0857f08062f7405186d1188a2f8c61d82cd0d91028e37d86670549012600081230d8614e47e88307060a4764795837f187e000436181230a723f4418291d91ece1bec37a82af003613ec246853700be409c2bd80ff2096102c02480a31d2e100a051c53723f5012627d843d10ee01e410040018d8614e429b805f02463f44000843d00920c1405190270af612e410083b31b1e14f429d84fb222e308c1eb848b091a1bcc0848f9c8147048c024877d04d227d404281fe80931b0c2c381c10c5a1342000c00109f6012426d87068093000429b91330246161c2bd8fd109f60a5c201400182463f4427d86050c1e00042019199038201242bd8296809330445fe826117dd0006000860f0c0a1b0c29e853b00be048c27d8049204e12e482583b3021202f2024c24b18222ff45e2826718850006307860500be13ec12a80490de6028c5e284fb00be183c12a80490de6028c2838605042e048c1e8814d0906021c1db8be3175630445cb81e500023fa439a8c310ec240ec2358c3a8093183c09184fb1ece122c024902709b61c120a6c12307a2017c7e884fb0de6146c05184ad1822310c61c8c1d17c62eac32582a103a62f1c0a682d1121d074e24490068147048c1e880a30d8614f429d90270972139482583b301423f0a02fc12309f6017a0c6c1d31901055e473812500b500ce87e803303020d8419c86ac81ab2f5410d8714806700cc85e80d51fa2061c13c819b0b8a055c1778d6c82af061c16440d580660354015800b030e128c00588f70676061c699819d11cd054e6998d570432353a06ac033030e3cac081802b217a0c7c06a834b0d06054c4bd40d5830e40b47958109024600ac18080d482a7264418d89c2806700cc1e3414f81d2037411c9158827b04f4116823b1aa904f669482351a5d023e11f8e2c809b0b346b94033806600ac2cc803308820132019c6e500160d1c2cc80330dca01fc2e6808e813b027476b412d9fe211ec7ff866f0b5a4342095c22b1bb9027e16f82dc809b013401986e5011f143c1bc40338016013447b86b900661b3c8ce800b1a92462c372834700d717f416d40339e4a00cc095850d06c21ae41838587250607b48b2919d0d2e1a1c2a481811e0e3d72019c6e5233a055c03f803280bf043c90d404d8dca01fa019d19d09d2002c01988cb11ba233447185e7065e3c6c3f88f6b0a2209e446a4033a33a002c01988ff121e25c4197835f118e3c92019d19d09d2002c03585e7011e19f4019832f009a017c3f88f6b0a22027a019c9151b1a00ca047c06b0bce467435c84e90da2162c047832f00be0a34600809f84f22542047c9151e5218843fd87d7080101ae274800b12023ca43fe8f6b04f23e6202fc4e903e500ce487891511ea179c830400b97c200cc02f8187010a4244851800b00d62fec0cd833d21fa0e7a035c03303361064019819b00fe24d402f90fd0066066c02f8187010a4244851868502a601fc005880b00d600cc02f8187010a4244851847d07aa0892035c9370db213a4105806b011d002e019805f030e0214848847d0d0a16ac2858bb3245605e41c4871f029e002c16c8f57090e04247a09277235a027a047c9211236247425e8925209901ae36c830f1e9625341bd895880bf01ac0198bfb03362c740358bfb14fe023c01981870f7e06340358bfb025a2db402f916b157a0c345238a39146a28ec88e8d26825b023c019806b17f60e045d98889098901ae019808f0336061c1c1807f0f7e01ac473408f827a04b40478bfb0066066c19e412d827a2fec019819b16da04b413f8362827b023c019819b00fd023e5fd808e81ab048c28182fe811f24bc019819b030e054c129808f02463cac8d18f41205a042427a834b031a24dc19380d5103620744ac82f7066e12a44b1408f84a6054c0c38033011e440c09e8372811f054c0c380330336202c047850d00be047c8468f0f0769094e019819b16da362c047c08f06c504f602f811f003a42347ac83b481ab41b43fe8f6b01aa244c484849b1215035618d88e6811f023c481831b1241023e1868315122100ee4118825004500ce29480d500fe24d40198745007500ce019803b00fe09e4274893711a224c42218928807700ec01987ff06ba199401dc08f006600ec49a8033011e00ec8b584e9126e24c448b89290db21ac41a291a0811f023c06ac0330ffe3a4c1ae892e811f01fc49a87ff00fe00ac482803300fe061c49884e9126e234448b86d904a6)))) (q (q (ReplayFast.packedGroup 6 0x21423e8c350029006600c818701f2002c031917b143903e60c3800b03360702055cefb18c901ae10d8c4c80ab004c1284019830e0e2400c81cd030e002c03182e3231207cc02a806b0df602ac5f882790b8a07ac17c82128157061c00c81cd00160b8c0f9806b0df606740d886f700c60154124860900563d040558539039207ac2df867707a502ae00980210016018c05582ab14d23bb407c8bca833b073425881dd17ba3ef42e2406b839a002c17181f300d6177c19a8c0e80d7002c03181f300aa06740e682e3146100661d0822f039a002c03581b3003101ae005806b00c508be005819b068d08ae186831b15a108a64e5800911ad089e0f98342844b39bc109421197c60adc60a415197c60b3462240cf9b620b34730404d809a34ca055c0ab02a20b3c1668e6f0422033c68042119cde0ab4688800f059a443467f41dd895e1b3a0e8c3e103ba0742067c21d190d00d60d8800b005608340c3800b00c600d4067420f841e084415c83571a1908466458cae841f14bc10f822b057232ea105c20f0572082a107ce03198a08746ef40cf830e033c6b7420b8a5e343a0f7c8811c0608bc66241b18362074e005806300aa0d1a0d8c1d30362033c015800b068e2f7c1578eb10cf1074e067820a8363033c0d8800b00c6346c15b8a30836306c400580cf00c60d1c37e86f503a607bc5cd800b00c607ee44082b91a1507be00580631d66091c5ce8d2a83a7074c12381ef03f608f428f41fb856e380a0f7c22f17fd074e15f8d128363002c067834709f6177c38041998f4e218a067c00b0c2e018c02a86fb224e00ac06782af23b2003c8868726819f002c03180cf0c2d05466f48898819f015437d86ff0426190c24740ab86a233046cc407f8c0a018a010c02100e700244044021804221f201dc1970326101c88b80628067095c6118062804300cc010800b00c601540c9819904261bec0cb8e071a360adc68c9186806707cc010c8510326066401082c5056a3682010c19303323d8a00fc4d522a100761d880cf17d9006689281b1008607b200ac187001616ac04280150032402c8578f9e802b004c00a83da803308147d881fe8027202c03f84fb03a6498400e838d02a200cc7e8848d0206004c039887b061e2182009c07f1fa2054409281d3006600740098021003e0064413830f007501ce0e981510066007425e800b00c601fc039838d0a420ddc05380ab0fe621aa0a8c07f03a64634446407f83f621fc0a8807f0016018c2a085330c32332474988c3102e22f42f480ab19a9054603f800b00c601cc1c68541071e14cc27c81ef0f2a05445fd86131186205c28e833306f901fe019801d00fe201c1878315100a0a5440141ef80e60e341c885410a6613e40f7401d803a22520fdc0091015074e405800910fd054607380d9047100760e9800b003e00742a0853303f6185466481508417002c111806283f7074c005801d00e60e342a0853b0a6611a411c8d150c6a082c309842301b207ea105c4fd24c1074e00e807303a611a4105851b0561082e03981d308d2345400e85410a7608e431a80c5071e36ec16b820b115e203c4178bf3176a045445084610f95082e03981d308d20074004881905260b5c71384612595074e1c691b704163a4c0e982d7116a203c4588125149a20ba105ce93003a074c29985410c220b5c96380730012206440a8821103e117c2f290250db211b440884bb0a22262c3d888071e7a3b2c79241d38a6600742a086111d2601cc2848bad2592074c0048819102a207c14985e51c59074e16b88af114a203c458882f04fa21a200ec10504162ecc00e81d3070222d20e9c20b071e01cc5d9801d08e614241c8820f106622ac5d6835f033621cc0e988c3102e046c36c81430e2d083e108820b00e62ecc00e8509175a0e04417880f10d20d7c526811b1162083c5dd88a48423082c5d9801d175e228445b88311176066c45c8a4d1021082e5d78009102200245d9882100120dd40398bb3003a142416b84bb175a4b0c400901d100d080611d8d9a83f7002c03180190042007c0098ba5006a15042998bb30c2635ba0a8c2110016018c009853303da054401581b881ab035416041f380160d1a0f7cf230842119c30941ed844e079612d8062828305049688ddd045238b20e9c8730d6223120b9c24b2071034e12e8bb900c501b603683530c8d01b64e38355136d018e0b988f7001229640e980d300da0e34031869309f607940158ff70d2a315c7c582ed095e17547c441e591ee002452c81d301a6018c1f88a5281a73f54069417382e6296a036c8f702e6074c8db806d14c1074e0b98a5b11ee04944c688f7001229640198a5511ee30bc52f406d8dca002452c806d14b507061a38388831b36bc73f8fb282e7353400488f682834b4410d82351bfd017e7d7805f02e62022086c38511cd02a605480f708a607ec4af40f7967200244aa40a988b2124c22f808b8012254a02fd2cf000202a436d8faf09f62ea4360850b1e123e940e0859b0c62017c692810c80bf1b6c27d86c11f4a4b3c5d480011f5e02a475481c10a16166c0a0863103a60c7c390834b1e1242f474980f71fa2017c045818d119a0c6446f418d831a25a418c890c831b48fc020878509ce2e9a045c93f1286234c49e84bd08b2239202fc6db09f61b047d292cf1752) (q (ReplayFast.packedGroup 6 0x1de1cf8e5480af39a40258027002a01540b0819300ae25d44a2862100cf0a4c71740578c72342467d8dbb0ef20ebc10b8266809739a41be8355009600240138161052618e43398e2e809300ac024404b80960054578404b802a04944934049852a1a8438140378cb6367c1ca402788f6012c01382b3018203bc01b8027067a0404764403783fa19ba013c47b004e180c01b8fff034a0fec19c4037804e064c23d86030092012c096823f006e038c02b80770ae2027403381c8813b009c03b83390c060fea03bc47b004e180c025812d00ae064c024823f006e038c27e87c9083e007c1f580770e12289401581b90a5a159431e86b680ef064c1ab824900cf16840d586b680af13f416481b5078a007c8154027809611ec0c98027030209c407880f300ae00de23d804b025a064c0668171059202740de4027804e113c23d804b079a035487f8125001200dc2c2879101e6060c57840278096035c06a90ff014a11ec0c983b50b0a0f3409680670e56009c1b582f900ee17cc04e8307037e044a03bc0d521fe01da013c33f1bc638244c3802681af012c1e680d5076a43fc01b40a58176051c052405780ae097206ac47b009604b40c980d7019a060406a40cd88f603c405d80cc81ab11ec025812d01ae03540a280bb05420ed482a819e828b11ec02580ef05ee19b2096c043007a03ba06ac47b009603541f680bb1d2203bc17b86690be6014a06bc09d036a159433440d5889e0494004847b0326012c1508ac7019a060c59f8cef1c9e10b472a40cd84e216ba033c1930096033405d80bf047a0f34033905501aa113c0cf40d5879a0ed40cf4067819a019c0c980bf047a02ec313828300ef0f340a04067817e02ec025847b032614342b5841d013a1034033862b04b606cc08584e5002e05ac2d740678326027411f847b01aa019c11c866c80cf012c23d81930216005c03b8067212e16ba06ac47b03f219b2066c47b019a0b0427c83050849033623d8193009603c40c083cd01de00f40f6809d060e022403b80cd02d602940c9809f0045033603b8e790362053c0b480a4809713e40254055801204945a4404b80aa012c007809d019a0da419e80c107d63b24015919f03d9033602a804b001e027423d81b50aca19ba04ec56b036a0aca025c47b00aa064c066825d0192008c025833d08460b7401580c90765015606480cd08f6064c1d0809d0046012c02a409d874211ec06b86690aca02740fe800f037205ec1bd409d819a03241d081a7035a064c01181450a1a02740d3802b03da036406a40d787a60e8406880c9019a11ec0c983c7025a00ac0d381af035a0b8c01181ed01ae06ac31e80f9038206cc93282a705d219ea0d5c5a123f104b623d83a1194a0e8423d83c7025a06ac06881930c7a19bc12d918102de0dea1e9c3a115c90f1e06480cd0bb6176408543b5873e249a1d9c34516610ba61748505208d0e8606482b3068a15ac066847b0742042c20683b3007a06e40158b30876703341d080c9056617cc141847b0c060ed4085840d07650ed606482b30be60a0c23d8603083a0ece07a8181079a2cc2085c50d226e064c011825d02150e86159856b08f60ecc0dc802b065e0e8459843b389be1354021810b8096108204fc1930216027c82343a1883610745e6439f865224d21cdccc7191e0b0c66b4391a4d20ab2181c4d91ed1058600a8160842f085c76e409d842e0272031c30300c50e3e6ac8062825b085c096438d842e17aa1c1d12100c50b9610b82e486d30da403141018202018a005c00b00c50e06240806282b7056c031437f842e28f20f3c1e700c50df610b843c86f71a14031426784ce018a1bccdeb00c50dce10b92348023085c0084363842e1c621b0c2171d050d5e10b8d5a841b085c1064355a4aa018a1a8cb7300c50d1e10b8b9a868b085c75f4341842e442a19ecfdd00c50cee10b92be8673085c7f84337880a018a19ac21721a10cbe10b85de865b085c8894327966a018a190d07900c50c1e10b910c860b085c3d440bd817a018a180c2171b690bfe10b8c4a85ef085c51f42ef842e2e52176c21719190b8e10b906e85bf085c70342dd842e449216cc21720310b5e10b8c0885a7085c78242d1842e1622164c2171d710b0610b8eb2857f085c75742b5842e3a62127c24f00c506a60d480628373085c0dc424d849a018a121c24300c509061208062834f069c03141b5842e06d2159c60700c50ac610b8616855b085c30c40c3842e030a12fc25f00c5096612c8062835706ac03142a5842e184a150c217068d0a5e10b8340817302e403142958c1e018a060c0c100c50a369468022851724cc0928b1a84ff02fc117418b833600d209ec13d1ac234b41188d528027004c0c540838026020a016c0130059078e00981e284fb004c8b8404f8026013a0e5c013039509e600983f684cf004c2fd425d802629a212dc013087d095e009860c84ab004c23b425380263d4a128c01322b1092e00990a08493004c34f424780262daa11fc01320a508f6009909e80f7004c03d423b80262eda11cc0131c5502f600980bc845f004c74a41dd802616ca0e4c0131ff5042e009810a8227004c08941c180263eda0d9c0131ef906c600987e0833b004c2fb40f980261522011c0130045005600a81870033002c031828b071100561598019030e) (ReplayFast.packedGroup 6 0xb344fc81a193124a3a097c1ab14ce27e418a8a92824f307409186c11de63dc208cc009024a359409a8c7b03d228bc746897c821f068457b40fd8a6a150c30881b081f30dbc09340cf8bae0a92047c00d011d02be092811880cb005405780648143122465f407b9cba193472d406580ca3c94015804f0d9e1b5479086b300f60c24112407b809e00ac09d918105562f2a032c04f00ca01ec36a8f21027607f4393406580ca01ee349822680cb00ac36a85bb0042019435985a5044e16c412981c90f41019611386cf091246da000c02b0042013c00080fd1de6084403280a101f204bc2448109021e15ec0678eff08fe01ea07cc04f0002073407e40a1844e03f437a808d009e000477982110dfa0282032c04f0002089c07e8ef304221bd437e808d0142013c0058227000203f477981c5039e04d40ff857f025e084437a86fd0ac200ac01088370d16015c07c918f00ca166c68284b90e461b120e7c04f039b3bcc0be41c58056008413c41b9811a096207ec001044e013c109802b011a2f5a052c245124d015e08780568003013c39380a50ac200ac760867505560abc07e86fd0002123409d8e971e99028673980a104b1068e0e28d1281e70064540400d977e03cc11b8233043a394c6ff804f001a39ac0dc80471792068a0dcc2370466394c015800d1cd6013c10e8dff037214c491182bb1c6d03ce5df80f319aa08d4666802b009e003466b81cd037214c491182bb198d0736027804717920e6a0e2c1fb04620adc0f741c1801a0d5c0f640a1814227a20dec69d0d16000407c41b59456002447741b3869610dc43741b18326065c01941af882a0ac20a3c35f028d06b626f91b5036506ae0d5831706320c2c50641ab845628245174101820228aa0d1ce370586348a0bcc1a302f106963ce8438834717742e8803283430cc4493418d830e06341c4406b825a08b40358c4e831b062c150808c83070b04197877b20a9053e1168d82811f385c0478cc280a3198c0a2401980a229dc00c800b009e053c1068141220a2cc20a7c00b009e31f4005804f00660514073809705b103b63f184df0c5e03b426e8397029d06061f3845106a6031c0668165115a129c219406980d2098a0bfc4e724f9056e23d815a82f344c4019416f80120e7a00ec075003905ae010825482d307340e2414f83c609f20a3c0c70c4a06320a2cca304bd04fe6eb82771b8504b662e8c4e8227002c0bf410b98f632143738c8282030494474400d8542040419d800d00560d5c02782d70df60afc910820a820304042f1802b06ae013c16b856f057e083a080c33b001a18a4015835705ae013c08582370201042e16f804e8203331c15c8c8e81e732e410f8cd481e3326c6b782371aad028e051804881af2b34092891881ab0d0407740cf8ac239f2066ceab0f5e1d643ce910f092a412204fc385013d02d66bb81cf027502be349834281530ee42a78878814b09d4027409f91920184474408d844e093c027802b1d26002c37d86f7052a1c9c109815123b23da435e81230972438c3d0808d202e0f2405480ce813b104c204408d80fe0582045c63f08be1164045908508b22cda030c0610012245c046837500be0d0a046c0610012013c18f808d122e24cc49b831711ce35243ee8930811b0c6402740618616013a02bc109004501560d184df0fc5013e0e9802b009306844824027809200b4013819300c215ac2e8805709fa1b6c02a8637052e43fc2c185850e0a013c16b82bf208e0234128837e811b064c04680431661023611f8d9700450186024806100560bb41e64061805a07840308049013e0494016809d00ee31641a68e4480c30124016871b052e43fc7e7807725a1013e06480a48093027c092850f004e01240d3804f06860184042800480c304a4493404f809206a40c9804f02f608ba027c02d009206a40c9871d011a03240b7832100c2013a046c02d0092069c0bc837903ce090406080a502f60352024c0c1005a023436d80af06f201246bb81cf016a05ec07540b582de04fa057c08d004e015414a802d0db613f4060850d015e00ac764842709c2410c35f8720815f0a5401686db09fa030406681e4811b03040c98343011a0794009c5dd042a003400d814700250236013809f024a030430e802d0bc605ec68e838f06ca02d4473808d015e251427480d6815f03c4057408d957e023473d40f189d20a6421d8928815f0bf44a780af053216446e240d7928210a449c40d5832609c40758251039d0336286863b0bc2051c272409f9cd202da04ec0c90c76027406c81ec813b064c13f81ec80ef113c1da405587d211a48a2802d09fa1b6c7df8147021500b6013802d00aa11a406883e91b7645141d782f10c6a02942ec84f90215015601680270c7100b600a8e69004e058402a8009024a2d2c03b835d005a39541988333151e069c3a68e2e80ef187430f8b13167d0156013816100aa1874589867280af15ac10b4055804e0584734801500aa25ac4a3829300ae11a41f48f7912a2019e2308e2680af015c0b04055805a009c00a805480af18e403340559cd224bc36c872b0e261ff47b5816109d214448b58928809703041c0402d89f239a40258027002a01544a2897502c2064c3108057018202ec1e6809d00ee18e4684846907d245147bc802d013e0cd204ec56b042e))) (q (q (ReplayFast.packedGroup 6 0x50635a81cb0d9d047600a893b024a03da083c11d020e04ea017c01514de117c230802e80f3005405b403d802a0dba018c059005b00f403c802d006101e603c9190807b00f403c8e2c81670c140934001800202ca07ec00101f904f60009262825b0004096406b800201aa028c00100a104d60008724826700041a8413180020c9a01dc001007504be0008382825700040ad412780022cc208cc00103d9044e00083a2821f00040ed410b800232c2080c001066d03ee000814481eb000493240df800209a206ec0011b91034e0008e4a816b00046f240b18002382a057c0010e1102b600087068153000470940a78002368a050c00118a100ce0008032813f0004707409d800236fa04dc0011c1902460008c68811f00046f3408d8002317a03dc0011c9d00b6118802c80f308d4100406f8002067a032c00109fa0724032868d0e09019600081c9033a3f3a02dc0011a8a016a031c009024a2cfa030c11d00450016000800480b7000414a80c101a501660008c7c809f013c02c83bb18ce086c63840599c42086c6fa404f9c4e086c6fc404d8002023c0378140808f000463d403d8002385a01ac00102f100c60008daa805f00244a4402d8002394a015c00109f6471c0a5838d109100960008dd50436053a00dc0011a89003e0bb8129021d00360008140801700043814007800204f2001c08f0003019400180070016013c0008e9305160c644934003800e002c00480af0003019400088d1000e002c0008061124d0006003800b1d2602dc0048007001626dc0018001044e12f418f839d0206001c00580090056013c27d8403061e105a001c0070225000600480070016000c027802b1d260c7c0008d87040e011c51781030201001e14b8003003600ac1138187033600d4003800d170a03ac07a80790dee0274183809b001e05245b6802c800f089c0cd803509fa009400386fb0836122a012c187003600ac88283ce8007000c01880e3004a00bc01c804f005602e40b580fb02f900c60178003009e038c67e4025804a0a5a017c003005e0932001c003003600ac65c804d007a330c1308cab03ee440466b803100b10136001804f19520b2c6478031826a326a012c003003600ac027800b004a00c465482cd05960adc66b8c8f113203ec7584031804a002c01e8062804b0094005802f8056441400d80e3079d00960128007001500960c6841d0836122c37d81f2800f006c518804d170d000e00180a7003601e400180a7003606e2001c0a7005600f48c08063011a016c0db91011d92152c04f8091004a00c40178003000e0fe2018c0911cc6397441a8e5f000f03a4003402f805e3882001c5cf011a000c39f87430f1a1f442f680a900f5001e6ab8d6f1ada35a42e7864d00620ffc0034025813e00f4015805b036e152c76480a700c602348c0802501420d241fc807b01d20e2a050c091011a028403d803101621cfc3c68398815319347638e66814302440468e2d1c42173c01880b1044e1d0c37285ee804b029c0159181007a018c005808d00b63b2400480a101d2355c0128d68814319bc21183f91675009604f803d0056016c0db854b0a5a3b240538063011a00c401283ff07f203a46b74025812202c43a187d104c20bd40128dce813f00f4015805b036e14b476480a700c6460400d8ddd013e028406f8ce304d61e446de40a1803637746fd808d1bfe19346fa800b014e37e43378423031e02a202dc01b03ee016c6ee8dbd04d6338c06e8d4e813f006c053803d00c602346ff83f507fa0ffc6fc91cb1be9016e0fb805b1b8e09dc67480dd1aad018e01583070019016e13081f704ca337c06e8d3c80b3013c1678c8e809b006c5188d1919e5003600d800d1c5a04ac661401b80c6016402680650036090400081eb1716016a031c059009a006c1208d8880b3019400d824100020162026c01b0016027c026802b063e055a026c227009a18ec2f086db0a160b9a02cc01b04820f02026c2270db6483400d871f0d7e0194120808d001600040b48667009a0164098405b803602343338161009b01347328e630c8a38a2017c0310a323aec056401b852e0c14113802b00b613f4017834720aa006c0318eb106c21c02031c04f033202840d1402f85820ce40178427012e0c0202dc18b044d01364d78e2d0c8219347174047808e01940238009025e013409180b504ea016c24686fd044d016e091813b1e5600842b684851d821bec0de90f501c603a4191822307d6018a026c047009e01342778726809b00240978123008e013c749810300b6084c0a88101145e013409a82fb03a10406004831b101a12f4080839d12f9016e0238ec921c6089a023c00900b604bc091812702323b2405a8e57059e348418480471ca242d48719155145e2d440fa810b026a359208cc00900b604bc0938dab0596046469041278246307400c80f313f22a4c2c78e510b8a409c77f85bf1e02439c2b18e53152a17942558a8a80b7002402d850f024e006407980051aca04cc09a90f501d212845444127824e068472b86cf05760b3c3598e331cde34820d0c1a11b5644046bb800f058d068615b82cb05c238ca093cf25024602d46d582b7059638cc1818d2080b73074004805b1d261ad454781b5061a06447928123016a068208ccdab183a002408c805b025e1b0409181271cae) (ReplayFast.packedGroup 6 0xc2012c0ad004a0f5c0a4800100561054027402b805602b4061804302a500ae00d80ad017600ac04a84fb07e644140a585d518fd00ae04980ad004a0f5c0258148804b02b4012841b008a15a400880c302e6026404a809308fe00aa012c0ad014a009405680910dbe1b7400d819303ba0fca048c0250abe02b427d815303260fcc88280910b4e0192012c4fb000202b408c83e32296036c20a847f06c63bec012809102a5009627186db039205c42b58024815b02b407840b580160532056c3052581029e042837e814b025c1a24091808644140a58372811f0ad4056406f8326065c02d402f829200bc22e80f68097198c047403b8292027419587af1d561e6401d809d01a218fc06383710ce2056c03d8034807702740a480a106561ebc7558473006a401401d814d0096063c076404b82920cac3d78eab200a060c35c85090c7e05740a484bb0246125c25c83d101e60ec4198839d02064a6c09d8113038e03e201dc0a1023e012c037920101b200ec048406f8c5e00d404e814906561ebc755815d09be01bc06281a302c501be1f4862f006a02740a4832b0f620f942698797013a13a40a481590bc2361422d806f02020c9400740a1813a13a41af815d014a0a1a04fc45b1c4d01a62308068813b24d400480a080db027406e809e80171a4c005807f006201b409380bd001501b68828ff307e50096036803d004902463179167031a11cc335855f0359023e87d8c4880b3081c6c380d2809b233c004813c808f06641998146800b38741de8e22800303540238001008a106c1eb85690022030c0b98095013200ac002804d095a0eac1e58135238e06d2015c2b106c60724015404d81aa011c00083d7000a35c45d882ef00b1001606a8047000211fc1eb4001809a0004002408b81161fdc07b406b82be00244af4001809a011c06a808f012200042af80a70562033c20e806b1fce0522058cefb00b5029e28d8091809a011c06a80e71e8606ba047c507009a011c06a8193008615ac0478415035e0d8c06181b7039239ca047c047009a470c28d82b080d70244035810f011e0eec10c80a6809b011c06a80b1029211fc0e18030808f02d40de80d50376013402380310292070e000911f05dd06f605a847b037703540dcc031181a003205ace930009023e05a83bb011d035606a8002836f13dc00241b5933a0ab209ac4d50ba607241c840d5824e035409a800508f2466416d4135836a06dc23f8135029200c43a480b0836f03bc171866c836b157c2eb834101de198c3c78479000906ae27e82b5015d04d6207866308ea04d40a440dd83ae037204ec1f103be0272058c0b1026900061f18001029105a6138828c826705a400488d8804f058401380a080f705840d5814908aa056423d8133066601ea0d5c1ab02b106ce3d787b103631e6422880c7249e4124519842e8357021c0b58021008105ae088900c80c72594004816a802b005403141a5802a0f0a015c0150055029600a80a481f3005407c41a3802a06ca06bc01501ad028e00a80a283430054114419f802a0a2207fc01501fd022e00a808a809300540244077802a01da036c01500d903de00a80f6832300540c8419d802a0af20cdc015070d066600a82d4832b0054136400f802a003a0c7c01521bd052e00a814a831b00543f3418b802a229a0c3c0151059061600a88a883070054569417d802a219a0bcc015167905de00a8b3682eb0054564416b802a2d0a0b4c0151399059600a8aca82bf005459f415b802a2ada0acc01515d9054600a887c829f00544594147802a234a09ec015134904de00a89b6825b00544c94129802a0db2090c0151695047e00a8af88143005457b408d8306090a035c12d00d6028410c808c823306540c9829d0406034a05ec30500fd014e05e8148809b01342f9841b00a6049a026c003009a00cc20882d10cd50136208804d0cd5020e0908082821b17c48e0410b802a251c0928b4a81fb021c0a440d1802a0f0c49640bd9ada35ac1dc8d68816f0d4c06384590c4621540b2834f115a129c26584328103051c26680808153050c275885502be126425390ed0a250206063814725b6171c2648759094a069202ec08120e5012e00a805c806b005449340278db60f64010810a802700540c28015024a249c00980091012095a009c01306ce0c4c48b4013829a004c00ecf130289004e00489311d26004c22b814f0dca00240a4829302ae12ec8b187b50fae00740138329025224b40a88623099e0434069892b0bc6012a013c293001202a4311892c803b00540a68e930026115c0a7814902ae12ec8b187b50fae0a4c372861d0cae178c7898035001e026c013848280270564068814f0dca004c5898d0301fa02dc068811f1fae05ec1238137038609c47ac80eb05a6007405e40b78dca05ec0ad4013816e05340a786e5002601ec7898128802705340a786e508d203f400984690c6205ac0b4811901ce04f20b5c6310d6a11a401a8611253246c20b4c56b0c21056e06885c304e22c4c07e8174816f052474980150012478405b414d802a05320abc015030905463118455037610ec3ea84c10f3236ca0a7c015029a3f5414d407189d2075424c807082930a7c00a8aea821b0a4c62940d3802a0432058c663008d024604d8091077602c2023c0d3008e0eec03d41458042)) (q (ReplayFast.packedGroup 6 0x27c009400980120a3a010c01b2006004200fc12300ea01f40bd82a302d20324011401d863a053200dc313029a0c2c00d82e50091006e17983110616034c0248085034e044408382ea8007000c0b740198d12051200bc00300ed00562368148802700fc0ac40118052056a006c1d9026d002e070811e800f01cc0a84005801200140068136800b3a4c03c8005002229341af809d0006001c0a687ad0f5e1f9483581610c3a01fc15440078022293404e80070246001435c800b02c2111480b81488023005c2758015029212ec28a87b30f1200440098007001246740888ba9029a40341d2803b00d2058200bc011000e1b0409183df002e050400a81490976004c00c8103001e0e7200cc123027204ec04280e902c2034c2308291001e026a00bc013001e00540a484bb073a040c00380110d82004c09180050a12002474b898901a600ec2e2806c802b0044002800702461b0480b40138022017c0034005800a0692006c005034a11c407f400582ae0494004800d02c2001409b400d9d2601e40068015002600240928136802b18fc00486e5004d004e06381430c7e001c004809d007643cc0a6807b13561eb4228849f0f5e28cc280400d801200340ab81250026005c01d819a8027055c275800d02923a4c8d787af1ea21e6422a83a70856189421a84311f36031c2648013021a11ec00c400d82ae005404e800b029a005c354847f001a13ac312842b08a24444603801984de09ec1408e251bae2f446e1400d824a0034001812a802f3a4c005814d000600240858121033613ac25e814321ca1ebc3d881b1025605e200ace93001213c400a810b0242053c0cd8143008205e422881b30a2d00560ab86d90c4a3a4c0048125149a11240c380410027002408e81a08023002408f400d803e0682003c007020a00340088079024a004c00a80d3010a00940038009030e00ac0168019034e05b480580b9002d004603c8125002600540698085004a001c004818709d600ac008844d08f6145c0d087b11daa0f9c3cb819b028200b400c81a7040e04048058051012e005e00b8082802b004c015802f001b001c009800900f204940c384eb0056004400e819b0d623b5483b800d0341004e009807906b2050c00880c70236059c00380091bde26ac066801f02920534043801d044205e2009c00702860044004817d032213ac00f8183003a05343d687af0f6206c40ba80f5008200ea003c00702c10046003816100220524004801300360084035801502ca018c0998377149a12f405a809c8043002490e803102ba050c09480210322060c2758a4d06be0274005814d22f21ebc08b8e9b07260a148354021a43a00840694031a43a034c01580218eea00ba00dc0130022052400d8055243a034c010802b005f0c540a6402b8012035c0264021a43a034c77a80c500aa05341f78009062a05f40c889ab022a405c35d823b0dd1006e009800900d600540b2818b0266050480292190299004e23780d0802300440108007001200ac00984bf097605340c281411631004e03c800902b613ac01083b7002614543d78eab200a006a016c30f029900ae1db8013001204840c1819b09763eaa009c0090026042a010c011004203fc003870d02c20024094802d009a067c358835b09d612ec01780030016053401881a108b60c542be80d308e6021470c8273005633c2018c00306a900be026819f202a0272016c70d025201e41af8143000e058400484bb014243941bb800306aa1ebc0ba847307263e8a010c00900d600540b284bb06ee04ca00fc62501010046003810502c1001e74980ff033a0024003850b0036004403c84eb223200140a490051d561ebc0bf87ad0a2e05dc0ca814d089a007c1d4805d0d6a12e41d680608023067400d802d029a00bc34d8021002201e2017cf750292446403c402da00a3aac3d787ad00f100ae18791ef034e04b2012c0030012011c000401b801204da003c19d000e067c0cd8c270ffa3dac00d817f0341006e004819f184e1ff47b584eb0a2205240c38040800f06740038e75001204840a78011a23200360208148800f002473a812102f240147af817e800b116431180c70151000e00d8003000a0f5c0a4800701c6039c77d804f000100160018005001a168c2d3859f07e602c417f400d800600142af800d00de00440329104802300340588002801b000c008800d0296441406f400d80560032008c003000a157c0e481930061003627d8372800b000c003801b01ce038c00283d7083601142b48bb1095a0eac00884fb026a0dca002c0070036038c00080e7000a086c1f1814900060034012802d07763bec6fb402d9df637ca012c0e30002086c055400d81c6000410d80e707c6052400683b9077e3bec630400d81c6039c77d8c62800b0f8c0a4800d004a0014636402587720efc635400d87c600340a4401b8166000a006ce2318de0eec70f40038006003427d81b90176023a003c01b000e0f3a00fc02f186e022a003c01b015a007c6068006803f006c00f80ad079e00b40a584fb0119007e05680bf003602ec00f80250355007e056801b09f600cc0e08339015e007c05180e5000100961968006803702b400d80bb068a006c3048025014e016a00dc0ad004a039401c8173003615ac1f9808905ee47340294025815a0294012402b8086) (ReplayFast.packedGroup 4 0xc0028035003600440b58049000a00d400e80170006000400481a91d26001401a801b002201e4003900d205a04240bd800d0016004c27c800f01a202dc0b0847b0261003e234824b01dd002e0018e93000a00d400d8011205a05ec006900d0212005c0008009035201240918079000e0604068800f001600f48f281bf0046032c0778473002a11140b0400f80be0274007831900e2053400c8160802f000c000800900923a4c00280350036004403c8007018202e4104801702c2111c149801f205a06fc06c80e7027e339a00bc003000202e40028035003600440038017040a06fc00fc0572019005e0028017006900260018049000a00d402c8009002f16dc18c814c8013000c0008059001203047498005006a006c008807902c2111c14980171b260b1404d401781ce40b2004c58b000a00d400180011d2601e409780fb01d603bc2f1866302f611340b0800d052602dc01b80d109760052000c0170001000e00480030092021400ec31701a5000e0018009800a00d2001c003031202140888f2b01a60c440084003800e006c008801f00f2021407e802101d2038c004800300ce0582001c009001a006c008807901a600940018155003a00640054025804a389c22d845500261b8c06840258566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26544 : (runProg 6 (evenMask 217) (s26544,get4 s26544 0) p26544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h28 h29 h64 h72 h76 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u107 (R u106 (R u76 Z2272 76) 106) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s26544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4124 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5349,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1964,(R Z6460 u88 88),Z1964,Z1964⟩,⟨Z2773,(R Z7634 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4520 u29 29) u93 93),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1165 23),(R (R Z5604 u29 29) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u72 Z2095 72),(R (R Z6873 u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R Z2970 u42 42)⟩,⟨⟨(R Z455 u105 105),(R Z5101 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R Z1408 u92 92),(R (R Z5722 u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7190 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u72 Z811 72),Z5200,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5869,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2612 113),Z7414,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4188 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,(R (R Z5371 u29 29) u93 93),Z1100,Z1100⟩,⟨Z1991,Z6608,Z1991,Z1991⟩,⟨(R u23 Z2796 23),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z237 65),Z4556,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1278,Z5629,Z1278,Z1278⟩,⟨(R u43 Z2219 43),Z6935,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5135 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1530,(R (R Z5747 u29 29) u93 93),Z1530,Z1530⟩,⟨(R Z2485 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨Z905,Z5246,Z905,Z905⟩,⟨(R u106 Z1775 106),Z6052,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2661,(R (R Z7443 u64 64) u128 128),Z2661,Z2661⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4276,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,Z5408,Z1126,Z1126⟩,⟨Z2041,(R (R Z6700 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2841,Z7772,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z289 72),Z4695,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1315,(R (R Z5660 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u45 Z2299 45),(R Z6980 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z618,(R Z5153 u78 78),Z618,Z618⟩,⟨(R (R Z1566 u78 78) u93 93),Z5770,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7321 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩,⟨⟨Z971,(R (R Z5264 u29 29) u93 93),Z971,Z971⟩,⟨Z1858,(R (R Z6168 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2677,(R Z7504 u88 88),Z2677,Z2677⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1149 23),(R (R Z5462 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2066,Z6811,Z2066,Z2066⟩,⟨Z2872,(R (R Z7842 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z388 72),(R Z5071 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1343,Z5700,Z1343,Z1343⟩,⟨(R u109 Z2326 109),Z7098,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z747 u16 16),(R Z5174 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z5812,Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R Z7366 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨Z999,Z5303,Z999,Z999⟩,⟨(R Z1888 u108 108),Z6340,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2726 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z5353,Z1042,Z1042⟩,⟨Z1972,(R Z6476 u88 88),Z1972,Z1972⟩,⟨Z2777,(R Z7652 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4534 u29 29) u93 93),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1202 23),Z5608,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u106 Z2201 106),Z6904,(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z2976⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z5118 u78 78),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1412,(R (R Z5728 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7200,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3209⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z5206,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5972,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2617 113),Z7421,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4210 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,Z5375,Z1104,Z1104⟩,⟨Z1995,Z6632,Z1995,Z1995⟩,⟨Z2816,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z264,Z4570,Z264,Z264⟩,⟨(R Z1301 u93 93),Z5645,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1534,(R (R Z5751 u29 29) u93 93),Z1534,Z1534⟩,⟨(R u49 Z2496 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3323⟩,⟨⟨Z921,Z5250,Z921,Z921⟩,⟨(R u107 Z1815 107),Z6092,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2665,Z7459,Z2665,Z2665⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4312,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z5412,Z1130,Z1130⟩,⟨Z2047,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2047,Z2047⟩,⟨Z2847,Z7777,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z328 72),(R Z5057 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u28 Z1320 28),Z5664,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u45 Z2309 45),Z7001,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u28 Z3067 28)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5157 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1571 u78 78),Z5781,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2521 113),(R Z7327 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3418⟩,⟨⟨Z986,Z5268,Z986,Z986⟩,⟨Z1864,(R Z6240 u16 16),Z1864,Z1864⟩,⟨Z2681,Z7534,Z2681,Z2681⟩,Z3810⟩⟩,⟨⟨⟨Z141,Z4476,Z141,Z141⟩,⟨(R u23 Z1153 23),Z5590,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u72 Z2079 72),(R Z6820 u88 88),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R Z2889 u88 88),(R (R Z7850 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z397 72),(R Z5078 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1353,Z5707,Z1353,Z1353⟩,⟨(R u45 Z2332 45),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z751,(R Z5184 u78 78),Z751,Z751⟩,⟨(R (R Z1619 u87 87) u93 93),Z5828,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩,⟨⟨(R u28 Z1003 28),Z5307,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z1918 109),Z6368,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,Z7601,Z2754,Z2754⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4156 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),Z5362,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1982,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1982,Z1982⟩,⟨Z2781,(R Z7656 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4540 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1208 23),Z5613,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z6917 u16 16),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,Z2983⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z5124 u78 78),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u28 Z1418 28),(R (R Z5733 u29 29) u93 93),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2456 u64 64),Z7225,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5236 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5996,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,(R Z7426 u88 88),Z2647,Z2647⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4220,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5380,Z1108,Z1108⟩,⟨Z2017,(R (R Z6652 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2827,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z270 u8 8),Z4584,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1306 u93 93),Z5649,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2237 107),Z6962,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1538,Z5756,Z1538,Z1538⟩,⟨(R u113 Z2508 113),(R Z7305 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨Z930,Z5255,Z930,Z930⟩,⟨(R u107 Z1828 107),Z6116,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2669,(R (R Z7478 u64 64) u128 128),Z2669,Z2669⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4426 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z5417,Z1140,Z1140⟩,⟨Z2051,Z6784,Z2051,Z2051⟩,⟨Z2859,(R (R Z7790 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z335 72),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1324,Z5669,Z1324,Z1324⟩,⟨(R u109 Z2313 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z692 u16 16),(R Z5164 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1579,Z5786,Z1579,Z1579⟩,⟨(R u49 Z2526 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3456⟩,⟨⟨(R u28 Z991 28),Z5273,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1870,(R Z6284 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z7567 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4495,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u23 Z1157 23),Z5595,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u72 Z2084 72),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z5084 u78 78),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R Z1359 u92 92),(R (R Z5712 u29 29) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),Z7146,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3184 u64 64)⟩,⟨⟨Z772,(R Z5189 u78 78),Z772,Z772⟩,⟨(R Z1623 u87 87),Z5846,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2558 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3548⟩,⟨⟨(R u28 Z1007 28),Z5311,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u109 Z1931 109),(R Z6404 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2762,Z7612,Z2762,Z2762⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4176 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R (R Z5366 u29 29) u93 93),Z1096,Z1096⟩,⟨Z1987,Z6588,Z1987,Z1987⟩,⟨Z2785,(R Z7661 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4548 u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1219,Z5621,Z1219,Z1219⟩,⟨(R u43 Z2214 43),(R Z6928 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2987⟩,⟨⟨(R u43 Z530 43),(R Z5128 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1426 28),(R (R Z5743 u29 29) u93 93),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7244,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3250⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5242,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1756 u42 42),Z6032,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2653,(R Z7432 u88 88),Z2653,Z2653⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5392,Z1112,Z1112⟩,⟨Z2022,(R (R Z6672 u64 64) u128 128),Z2022,Z2022⟩,⟨(R Z2837 u87 87),(R (R Z7732 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z276 72),Z4616,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1310 28),(R (R Z5654 u29 29) u93 93),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R Z6970 u64 64) u128 128),(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z5148 u78 78),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1556,Z5763,Z1556,Z1556⟩,⟨(R u113 Z2512 113),(R Z7312 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨Z934,(R (R Z5259 u29 29) u93 93),Z934,Z934⟩,⟨Z1849,Z6140,Z1849,Z1849⟩,⟨Z2673,(R (R Z7488 u64 64) u128 128),Z2673,Z2673⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R (R Z5454 u29 29) u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2057,Z6801,Z2057,Z2057⟩,⟨(R Z2865 u64 64),(R (R Z7822 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z381 72),(R Z5066 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1339,Z5682,Z1339,Z1339⟩,⟨(R u109 Z2319 109),(R Z7055 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z696,(R Z5169 u78 78),Z696,Z696⟩,⟨(R u23 Z1589 23),Z5797,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2530 49),(R Z7344 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨Z995,Z5281,Z995,Z995⟩,⟨Z1882,Z6316,Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z7574 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4510,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u23 Z1161 23),(R (R Z5599 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u72 Z2090 72),Z6851,(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z437 65),(R Z5093 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R (R Z5716 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7179 u16 16),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3201⟩,⟨⟨Z776,Z5196,Z776,Z776⟩,⟨(R u28 Z1630 28),Z5865,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2602 113),Z7406,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3560⟩,⟨⟨Z1019,Z5342,Z1019,Z1019⟩,⟨Z1955,Z6440,Z1955,Z1955⟩,⟨Z2769,(R (R Z7622 u64 64) u128 128),Z2769,Z2769⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4128 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1038 u88 88),Z5350,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1966,(R Z6464 u88 88),Z1966,Z1966⟩,⟨Z2774,(R Z7639 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4524 u29 29) u93 93),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1166 23),(R (R Z5605 u29 29) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2096,(R (R Z6880 u64 64) u128 128),Z2096,Z2096⟩,(R Z2971 u42 42)⟩,⟨⟨Z459,(R Z5115 u78 78),Z459,Z459⟩,⟨(R Z1409 u92 92),(R (R Z5723 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7191,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u72 Z812 72),Z5201,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5872,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2613 113),Z7415,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R (R Z5372 u29 29) u93 93),Z1101,Z1101⟩,⟨Z1992,Z6616,Z1992,Z1992⟩,⟨(R u23 Z2797 23),(R Z7673 u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z239 65),Z4558,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,Z5636,Z1283,Z1283⟩,⟨(R u43 Z2221 43),Z6937,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5136 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1531,(R (R Z5748 u29 29) u93 93),Z1531,Z1531⟩,⟨(R u49 Z2490 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z906,(R (R Z5247 u29 29) u93 93),Z906,Z906⟩,⟨Z1780,(R Z6056 u88 88),Z1780,Z1780⟩,⟨Z2662,Z7454,Z2662,Z2662⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4293,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5409,Z1127,Z1127⟩,⟨Z2043,(R (R Z6708 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2843,Z7773,Z2843,Z2843⟩⟩,⟨⟨(R Z298 u78 78),Z4704,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1317,(R (R Z5661 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u45 Z2300 45),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u45 Z622 45),(R Z5154 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5773,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2517 113),(R Z7323 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3380⟩,⟨⟨(R Z983 u87 87),(R (R Z5265 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1861,Z6184,Z1861,Z1861⟩,⟨Z2678,(R Z7506 u88 88),Z2678,Z2678⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4470 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1150 23),(R (R Z5463 u29 29) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2072 u8 8),Z6812,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2878,(R (R Z7845 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z390 72),(R Z5072 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1350,Z5701,Z1350,Z1350⟩,⟨(R u109 Z2327 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z748 u16 16),(R Z5175 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,Z5814,Z1605,Z1605⟩,⟨(R u113 Z2551 113),(R Z7368 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩,⟨⟨(R u28 Z1000 28),Z5304,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1889 u108 108),(R (R Z6348 u64 64) u128 128),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2734,Z7597,Z2734,Z2734⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1078,Z5358,Z1078,Z1078⟩,⟨Z1976,(R Z6480 u88 88),Z1976,Z1976⟩,⟨Z2778,(R Z7653 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4535 u29 29) u93 93),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u23 Z1203 23),Z5609,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),(R Z6905 u88 88),(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u106 Z495 106),(R Z5119 u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u28 Z1414 28),(R (R Z5729 u29 29) u93 93),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7201 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z822 76),Z5207,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5976,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R (R Z7422 u64 64) u128 128),Z2628,Z2628⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4212 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨Z1996,Z6636,Z1996,Z1996⟩,⟨Z2818,(R Z7683 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z267,Z4572,Z267,Z267⟩,⟨(R Z1302 u93 93),Z5646,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2225 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1535,(R (R Z5752 u29 29) u93 93),Z1535,Z1535⟩,⟨(R u49 Z2505 49),(R Z7296 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3324⟩,⟨⟨Z922,Z5251,Z922,Z922⟩,⟨(R u107 Z1818 107),(R (R Z6100 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2666,(R (R Z7460 u64 64) u128 128),Z2666,Z2666⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4328 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,Z5413,Z1131,Z1131⟩,⟨Z2048,Z6779,Z2048,Z2048⟩,⟨Z2850,(R (R Z7781 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z330 72),(R Z5058 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u28 Z1321 28),Z5665,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2310 45),Z7005,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z679,(R Z5161 u78 78),Z679,Z679⟩,⟨Z1572,Z5782,Z1572,Z1572⟩,⟨Z2522,(R Z7328 u16 16),Z2522,Z2522⟩,Z3420⟩,⟨⟨(R Z988 u87 87),Z5269,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,(R Z6244 u16 16),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4484,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u23 Z1154 23),Z5591,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2081,(R Z6822 u88 88),Z2081,Z2081⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z5079 u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1354 u92 92),(R (R Z5708 u29 29) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2333 45),Z7120,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z753,(R Z5186 u78 78),Z753,Z753⟩,⟨(R (R Z1620 u87 87) u93 93),Z5830,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3498⟩,⟨⟨(R u28 Z1004 28),Z5308,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z1924 109),Z6372,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2756,Z7602,Z2756,Z2756⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1093 u93 93),(R (R Z5363 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1983,Z6520,Z1983,Z1983⟩,⟨Z2782,(R Z7657 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4542 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1210 23),Z5614,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z6919 u16 16),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u106 Z505 106),(R Z5125 u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u28 Z1420 28),(R (R Z5734 u29 29) u93 93),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R Z2457 u16 16),(R Z7227 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5237,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z6000,Z1731,Z1731⟩,⟨Z2648,(R Z7428 u88 88),Z2648,Z2648⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,Z5381,Z1109,Z1109⟩,⟨Z2018,Z6656,Z2018,Z2018⟩,⟨Z2830,(R (R Z7704 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z271 u8 8),Z4586,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1307,Z5651,Z1307,Z1307⟩,⟨(R u107 Z2238 107),Z6963,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1539,Z5757,Z1539,Z1539⟩,⟨(R u113 Z2509 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨Z931,Z5256,Z931,Z931⟩,⟨(R u107 Z1830 107),Z6120,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2670,(R (R Z7482 u64 64) u128 128),Z2670,Z2670⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4428 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R (R Z5432 u29 29) u93 93),Z1141,Z1141⟩,⟨Z2052,Z6788,Z2052,Z2052⟩,⟨(R Z2861 u64 64),(R (R Z7793 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z341,(R Z5063 u78 78),Z341,Z341⟩,⟨Z1325,Z5671,Z1325,Z1325⟩,⟨(R u109 Z2315 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z5165 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1580 23),Z5789,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2527 49),(R (R Z7334 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3458⟩,⟨⟨Z992,Z5274,Z992,Z992⟩,⟨Z1875,Z6296,Z1875,Z1875⟩,⟨(R u113 Z2712 113),(R Z7569 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4496,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u23 Z1158 23),Z5596,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u72 Z2085 72),Z6848,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z5086 u78 78),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1360,(R (R Z5713 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7173 u16 16),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3189⟩,⟨⟨Z773,(R Z5190 u78 78),Z773,Z773⟩,⟨(R (R Z1624 u87 87) u93 93),Z5850,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2575,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2575,Z2575⟩,Z3550⟩,⟨⟨Z1008,Z5312,Z1008,Z1008⟩,⟨Z1939,Z6416,Z1939,Z1939⟩,⟨Z2763,Z7613,Z2763,Z2763⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4178 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,(R (R Z5368 u29 29) u93 93),Z1097,Z1097⟩,⟨Z1988,Z6592,Z1988,Z1988⟩,⟨Z2786,(R Z7663 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4550 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1227 u8 8),Z5622,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2216 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u106 Z2988 106)⟩,⟨⟨(R u43 Z531 43),(R Z5129 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1428 28),(R (R Z5744 u29 29) u93 93),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7246,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3252⟩,⟨⟨Z883,Z5243,Z883,Z883⟩,⟨(R u106 Z1768 106),(R Z6040 u16 16),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨Z2654,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2654,Z2654⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4270 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z5398,Z1113,Z1113⟩,⟨Z2025,(R (R Z6688 u64 64) u128 128),Z2025,Z2025⟩,⟨(R Z2838 u87 87),Z7769,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z277 72),Z4620,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1311 28),(R (R Z5655 u29 29) u93 93),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u43 Z2247 43),(R Z6971 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5149 u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1558,Z5764,Z1558,Z1558⟩,⟨(R u113 Z2513 113),(R Z7315 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨(R u23 Z941 23),(R (R Z5260 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1850,Z6144,Z1850,Z1850⟩,⟨Z2674,Z7492,Z2674,Z2674⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4442,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R (R Z5459 u29 29) u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2060,(R (R Z6805 u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2866 u64 64),(R (R Z7826 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z383 72),(R Z5068 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1340,Z5685,Z1340,Z1340⟩,⟨(R u109 Z2320 109),Z7086,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z697 u16 16),(R Z5170 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u23 Z1590 23),Z5798,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2531 49),(R Z7351 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨Z996,Z5282,Z996,Z996⟩,⟨(R Z1884 u108 108),Z6320,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7576 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4512,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u23 Z1162 23),(R (R Z5600 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u72 Z2091 72),(R (R Z6855 u64 64) u128 128),(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R Z2942 u105 105)⟩,⟨⟨(R u65 Z440 65),(R Z5094 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z5718 u29 29) u93 93),Z1401,Z1401⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7186 u16 16),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3202⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R (R Z5197 u29 29) u93 93),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R u28 Z1636 28),Z5866,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2603 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3601⟩,⟨⟨Z1025,Z5343,Z1025,Z1025⟩,⟨Z1956,Z6444,Z1956,Z1956⟩,⟨Z2770,(R (R Z7626 u64 64) u128 128),Z2770,Z2770⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4140 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5351,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1967,(R Z6468 u88 88),Z1967,Z1967⟩,⟨Z2775,(R Z7641 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R (R Z4528 u29 29) u93 93),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1167 23),(R (R Z5606 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u106 Z2198 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2198 106),(R u106 Z2198 106)⟩,Z2973⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R Z5116 u29 29) u78 78) u93 93),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1410 u92 92),(R (R Z5724 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7193,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z813,Z5204,Z813,Z813⟩,⟨(R (R Z1674 u92 92) u128 128),Z5956,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2614 113),Z7417,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5373,Z1102,Z1102⟩,⟨Z1993,Z6620,Z1993,Z1993⟩,⟨(R u23 Z2807 23),(R Z7675 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z244,Z4560,Z244,Z244⟩,⟨Z1284,Z5643,Z1284,Z1284⟩,⟨(R u43 Z2222 43),Z6942,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2994⟩,⟨⟨(R u107 Z551 107),(R Z5137 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1532,(R (R Z5749 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u49 Z2492 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3262 u128 128)⟩,⟨⟨Z907,Z5248,Z907,Z907⟩,⟨Z1784,Z6068,Z1784,Z1784⟩,⟨Z2663,Z7455,Z2663,Z2663⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4295,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5410,Z1128,Z1128⟩,⟨Z2044,(R (R Z6712 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2844,(R (R Z7775 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨(R u28 Z1318 28),(R (R Z5662 u29 29) u93 93),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u45 Z2301 45),Z6988,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3047⟩,⟨⟨(R u109 Z657 109),(R Z5155 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5779,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2518 113),(R Z7325 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3412⟩,⟨⟨(R Z984 u87 87),(R (R Z5266 u29 29) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1862,Z6220,Z1862,Z1862⟩,⟨Z2679,(R Z7507 u88 88),Z2679,Z2679⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4472 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1151 23),(R (R Z5587 u29 29) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2076,Z6813,Z2076,Z2076⟩,⟨(R Z2887 u128 128),(R (R Z7847 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z392 72),(R Z5076 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1351,Z5703,Z1351,Z1351⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z7109 u88 88),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,Z3158⟩,⟨⟨(R Z749 u16 16),(R Z5177 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,Z5818,Z1608,Z1608⟩,⟨(R u113 Z2552 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩,⟨⟨Z1001,Z5305,Z1001,Z1001⟩,⟨Z1890,Z6352,Z1890,Z1890⟩,⟨Z2748,Z7598,Z2748,Z2748⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5360,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1979,(R Z6484 u88 88),Z1979,Z1979⟩,⟨Z2779,(R Z7654 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z194,(R (R Z4536 u29 29) u93 93),Z194,Z194⟩,⟨(R u23 Z1205 23),Z5610,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),Z6913,(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,Z2979⟩,⟨⟨(R u76 Z499 76),(R Z5122 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u28 Z1415 28),(R (R Z5730 u29 29) u93 93),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7215 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5211 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5980,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2645,(R Z7423 u88 88),Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4214,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5378,Z1106,Z1106⟩,⟨Z2006,Z6640,Z2006,Z2006⟩,⟨Z2819,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z268 u8 8),Z4574,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1304,Z5647,Z1304,Z1304⟩,⟨(R u107 Z2235 107),(R Z6959 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1536,Z5753,Z1536,Z1536⟩,⟨(R u113 Z2506 113),(R Z7298 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3326⟩,⟨⟨Z923,Z5253,Z923,Z923⟩,⟨(R u107 Z1819 107),(R Z6108 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R (R Z7473 u64 64) u128 128),Z2667,Z2667⟩,Z3756⟩⟩,⟨⟨⟨Z87,Z4340,Z87,Z87⟩,⟨Z1138,Z5414,Z1138,Z1138⟩,⟨Z2049,Z6780,Z2049,Z2049⟩,⟨Z2853,Z7782,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z331 72),(R Z5060 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u28 Z1322 28),Z5667,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2311 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z688,(R Z5162 u78 78),Z688,Z688⟩,⟨(R u23 Z1577 23),Z5783,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2523 49),(R Z7330 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3451⟩,⟨⟨Z989,Z5270,Z989,Z989⟩,⟨Z1867,(R (R Z6248 u16 16) u88 88),Z1867,Z1867⟩,⟨(R u49 Z2687 49),Z7552,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3813⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4493,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1155 23),Z5593,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u72 Z2082 72),(R Z6823 u88 88),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u72 Z401 72),(R Z5080 u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1355 u92 92),(R (R Z5709 u29 29) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2337 45),Z7137,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z756,(R Z5187 u78 78),Z756,Z756⟩,⟨(R Z1621 u93 93),Z5835,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨Z1005,Z5309,Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z6388,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,(R (R Z7604 u64 64) u128 128),Z2757,Z2757⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4160 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5364 u29 29) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1985,(R (R Z6532 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2783,(R Z7658 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4544 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1214,Z5615,Z1214,Z1214⟩,⟨(R u43 Z2212 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2985⟩,⟨⟨Z512,(R Z5126 u78 78),Z512,Z512⟩,⟨(R u28 Z1422 28),(R (R Z5735 u29 29) u93 93),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7234 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5238,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,Z6020,Z1754,Z1754⟩,⟨Z2650,(R Z7429 u88 88),Z2650,Z2650⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4242,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z5385,Z1110,Z1110⟩,⟨Z2020,Z6660,Z2020,Z2020⟩,⟨(R Z2835 u87 87),Z7728,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z272,Z4588,Z272,Z272⟩,⟨(R u28 Z1308 28),Z5652,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u107 Z2239 107),Z6967,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1540 u29 29),Z5760,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u113 Z2510 113),(R Z7307 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩,⟨⟨Z932,Z5257,Z932,Z932⟩,⟨Z1833,(R Z6124 u88 88),Z1833,Z1833⟩,⟨Z2671,Z7484,Z2671,Z2671⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4430,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),(R (R Z5443 u29 29) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2054,(R (R Z6792 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2862 u64 64),(R (R Z7795 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(R Z5064 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1327,Z5678,Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z5167 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u23 Z1581 23),Z5791,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2528 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩,⟨⟨Z993,Z5275,Z993,Z993⟩,⟨Z1876,Z6300,Z1876,Z1876⟩,⟨(R u113 Z2713 113),(R Z7570 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4506,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u23 Z1159 23),Z5597,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2087,Z6849,Z2087,Z2087⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z5089 u78 78),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u28 Z1361 28),(R (R Z5714 u29 29) u93 93),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u109 Z2357 109),(R Z7175 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3191⟩,⟨⟨Z774,(R Z5192 u78 78),Z774,Z774⟩,⟨Z1625,Z5863,Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R Z7399 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3553⟩,⟨⟨(R u28 Z1009 28),(R (R Z5316 u29 29) u93 93),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1943,Z6420,Z1943,Z1943⟩,⟨Z2764,(R (R Z7617 u64 64) u128 128),Z2764,Z2764⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4180 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R (R Z5369 u29 29) u93 93),Z1098,Z1098⟩,⟨Z1989,(R (R Z6600 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2787,(R Z7667 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4552 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1275 u29 29),Z5623,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2217 43),Z6933,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5130 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u28 Z1431 28),(R (R Z5745 u29 29) u93 93),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R Z2483 u108 108),(R (R Z7247 u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3255⟩,⟨⟨Z894,Z5244,Z894,Z894⟩,⟨(R u106 Z1772 106),Z6044,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2659,Z7440,Z2659,Z2659⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4272 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5399,Z1114,Z1114⟩,⟨Z2032,Z6692,Z2032,Z2032⟩,⟨(R Z2839 u87 87),Z7770,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z285 72),Z4632,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1312,(R (R Z5658 u29 29) u93 93),Z1312,Z1312⟩,⟨(R u43 Z2248 43),(R Z6973 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z5150 u78 78),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1560,Z5767,Z1560,Z1560⟩,⟨(R u113 Z2514 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3373⟩,⟨⟨Z960,(R (R Z5261 u29 29) u93 93),Z960,Z960⟩,⟨Z1853,Z6148,Z1853,Z1853⟩,⟨Z2675,(R (R Z7500 u64 64) u128 128),Z2675,Z2675⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4458,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R (R Z5460 u29 29) u93 93),Z1146,Z1146⟩,⟨Z2061,(R Z6806 u88 88),Z2061,Z2061⟩,⟨Z2867,(R (R Z7829 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z384 72),(R Z5069 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1341,Z5692,Z1341,Z1341⟩,⟨(R u109 Z2321 109),Z7087,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z724,(R Z5171 u78 78),Z724,Z724⟩,⟨Z1591,Z5807,Z1591,Z1591⟩,⟨(R u49 Z2532 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3467⟩,⟨⟨(R u28 Z997 28),Z5284,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1885 u108 108),Z6332,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2720 113),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z4514 u29 29) u93 93),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u23 Z1163 23),(R (R Z5601 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u72 Z2093 72),(R (R Z6868 u64 64) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2946⟩,⟨⟨(R u65 Z446 65),(R Z5095 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5720 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2363 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3203⟩,⟨⟨(R u76 Z809 76),Z5198,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5867,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7411 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3602⟩,⟨⟨Z1031,Z5347,Z1031,Z1031⟩,⟨Z1959,(R (R Z6448 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2771,Z7628,Z2771,Z2771⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4144 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5352 u29 29) u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1969,(R Z6472 u88 88),Z1969,Z1969⟩,⟨Z2776,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z4533 u29 29) u93 93),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u23 Z1168 23),(R (R Z5607 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u106 Z2200 106),Z6902,(R u106 Z2200 106),(R u106 Z2200 106)⟩,(R u106 Z2975 106)⟩,⟨⟨(R u76 Z488 76),(R Z5117 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1411 u92 92),(R (R Z5727 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7198,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z5205,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5960,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2616 113),Z7419,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,Z5374,Z1103,Z1103⟩,⟨Z1994,(R (R Z6628 u64 64) u128 128),Z1994,Z1994⟩,⟨Z2815,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z247,Z4562,Z247,Z247⟩,⟨Z1290,Z5644,Z1290,Z1290⟩,⟨(R u43 Z2223 43),Z6944,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2999⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1533,(R (R Z5750 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u49 Z2495 49),(R Z7294 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3263⟩,⟨⟨Z920,Z5249,Z920,Z920⟩,⟨(R u43 Z1789 43),Z6072,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,Z7457,Z2664,Z2664⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5411,Z1129,Z1129⟩,⟨Z2046,(R Z6766 u16 16),Z2046,Z2046⟩,⟨Z2846,Z7776,Z2846,Z2846⟩⟩,⟨⟨(R u23 Z320 23),Z4732,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u28 Z1319 28),Z5663,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u45 Z2307 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3052⟩,⟨⟨(R u109 Z659 109),(R Z5156 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5780,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2519 113),(R Z7326 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩,⟨⟨(R Z985 u87 87),(R (R Z5267 u29 29) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1863,(R (R Z6232 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2680,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2680,Z2680⟩,Z3800⟩⟩,⟨⟨⟨Z139,Z4474,Z139,Z139⟩,⟨(R u23 Z1152 23),Z5588,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2078,(R (R Z6817 u64 64) u128 128),Z2078,Z2078⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7848 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z394 72),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1352,Z5705,Z1352,Z1352⟩,⟨(R u45 Z2331 45),(R Z7112 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3176⟩,⟨⟨Z750,(R Z5183 u78 78),Z750,Z750⟩,⟨Z1617,Z5819,Z1617,Z1617⟩,⟨(R u113 Z2553 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨Z1002,Z5306,Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R Z6356 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2749,Z7599,Z2749,Z2749⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5361,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1981,(R Z6488 u88 88),Z1981,Z1981⟩,⟨Z2780,(R Z7655 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4538 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1206 23),Z5612,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R Z6916 u64 64) u128 128),(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z5123 u78 78),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u28 Z1417 28),(R (R Z5731 u29 29) u93 93),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2435,Z7223,Z2435,Z2435⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5235,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2646,(R Z7425 u88 88),Z2646,Z2646⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5379,Z1107,Z1107⟩,⟨Z2008,Z6644,Z2008,Z2008⟩,⟨Z2821,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z269 u8 8),Z4576,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1305 u93 93),Z5648,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2236 107),Z6960,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1537,Z5754,Z1537,Z1537⟩,⟨(R u113 Z2507 113),(R Z7303 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨Z924,Z5254,Z924,Z924⟩,⟨(R u107 Z1827 107),Z6112,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2668,Z7474,Z2668,Z2668⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1139,Z5415,Z1139,Z1139⟩,⟨Z2050,(R Z6781 u88 88),Z2050,Z2050⟩,⟨Z2856,(R (R Z7786 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z333 72),(R Z5061 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u28 Z1323 28),Z5668,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2312 45),Z7012,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z689,(R Z5163 u78 78),Z689,Z689⟩,⟨Z1578,Z5784,Z1578,Z1578⟩,⟨(R u49 Z2525 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩,⟨⟨Z990,Z5272,Z990,Z990⟩,⟨Z1869,(R Z6264 u16 16),Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3816⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4494,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1156 23),Z5594,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2083,(R Z6824 u88 88),Z2083,Z2083⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5083 u78 78),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1356 u92 92),(R (R Z5710 u29 29) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2338 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z758,(R Z5188 u78 78),Z758,Z758⟩,⟨(R (R Z1622 u87 87) u93 93),Z5843,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨(R u28 Z1006 28),Z5310,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1930 109),(R (R Z6400 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2759,Z7608,Z2759,Z2759⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4172 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z5365 u29 29) u93 93),Z1095,Z1095⟩,⟨Z1986,Z6572,Z1986,Z1986⟩,⟨Z2784,(R (R (R Z7659 u64 64) u88 88) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4546 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,Z5616,Z1216,Z1216⟩,⟨(R u43 Z2213 43),(R Z6923 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 Z1424 28),(R (R Z5736 u29 29) u93 93),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7237 u64 64) u88 88) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5239,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1755 u42 42),(R (R Z6028 u64 64) u128 128),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2651,(R Z7430 u88 88),Z2651,Z2651⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4244,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5388,Z1111,Z1111⟩,⟨Z2021,Z6664,Z2021,Z2021⟩,⟨(R Z2836 u87 87),(R (R Z7729 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z273 u8 8),Z4604,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u28 Z1309 28),(R (R Z5653 u29 29) u93 93),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2240 107),Z6969,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R (R Z5147 u29 29) u78 78) u93 93),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1541 u29 29),Z5761,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u113 Z2511 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3353⟩,⟨⟨Z933,(R (R Z5258 u29 29) u93 93),Z933,Z933⟩,⟨Z1837,Z6136,Z1837,Z1837⟩,⟨Z2672,(R (R Z7485 u64 64) u128 128),Z2672,Z2672⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4432,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),Z5452,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2055,(R Z6794 u88 88),Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R (R Z7796 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z5065 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1338,Z5679,Z1338,Z1338⟩,⟨(R u109 Z2317 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3105⟩,⟨⟨(R Z695 u16 16),(R Z5168 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1582,Z5792,Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3462⟩,⟨⟨(R u28 Z994 28),Z5276,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1879,(R Z6304 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R Z7572 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4508,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1160 23),(R (R Z5598 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u72 Z2088 72),Z6850,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1362 28),(R (R Z5715 u29 29) u93 93),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2358 109),(R Z7177 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3193⟩,⟨⟨Z775,Z5195,Z775,Z775⟩,⟨(R u28 Z1626 28),Z5864,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u49 Z2579 49),Z7405,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3557⟩,⟨⟨Z1018,(R (R Z5341 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1953,Z6424,Z1953,Z1953⟩,⟨Z2768,Z7618,Z2768,Z2768⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4184 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,(R (R Z5370 u29 29) u93 93),Z1099,Z1099⟩,⟨Z1990,Z6604,Z1990,Z1990⟩,⟨Z2795,(R Z7668 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z233 65),Z4554,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1276 u29 29),Z5624,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2218 43),(R Z6934 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2990⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5133 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1519,(R (R Z5746 u29 29) u93 93),Z1519,Z1519⟩,⟨(R (R Z2484 u108 108) u128 128),Z7263,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨Z904,Z5245,Z904,Z904⟩,⟨(R u106 Z1774 106),Z6048,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2660,Z7442,Z2660,Z2660⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,Z5402,Z1115,Z1115⟩,⟨Z2038,Z6696,Z2038,Z2038⟩,⟨Z2840,Z7771,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z286 72),Z4693,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1313,(R (R Z5659 u29 29) u93 93),Z1313,Z1313⟩,⟨(R u43 Z2250 43),(R Z6978 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z5152 u78 78),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1563,Z5769,Z1563,Z1563⟩,⟨(R u113 Z2515 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨Z970,(R (R Z5263 u29 29) u93 93),Z970,Z970⟩,⟨Z1856,Z6160,Z1856,Z1856⟩,⟨Z2676,(R Z7503 u88 88),Z2676,Z2676⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4466,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R (R Z5461 u29 29) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2063,Z6809,Z2063,Z2063⟩,⟨Z2869,(R (R Z7839 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z386 72),(R Z5070 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1342,Z5699,Z1342,Z1342⟩,⟨(R u109 Z2325 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z746 u16 16),(R Z5173 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1592 23),Z5808,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2549 113),(R Z7362 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩,⟨⟨(R u28 Z998 28),Z5289,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1887 u108 108),Z6336,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2725 113),Z7584,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4516 u29 29) u93 93),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1164 23),(R (R Z5603 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u72 Z2094 72),Z6869,(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2959⟩,⟨⟨(R u65 Z449 65),(R Z5098 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u92 92),(R (R Z5721 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7189,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3204⟩,⟨⟨(R u76 Z810 76),Z5199,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1654,Z5868,Z1654,Z1654⟩,⟨(R u113 Z2605 113),Z7412,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5348,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R Z6452 u88 88),Z1962,Z1962⟩,⟨Z2772,(R (R Z7629 u64 64) u128 128),Z2772,Z2772⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26544 ok26544)
