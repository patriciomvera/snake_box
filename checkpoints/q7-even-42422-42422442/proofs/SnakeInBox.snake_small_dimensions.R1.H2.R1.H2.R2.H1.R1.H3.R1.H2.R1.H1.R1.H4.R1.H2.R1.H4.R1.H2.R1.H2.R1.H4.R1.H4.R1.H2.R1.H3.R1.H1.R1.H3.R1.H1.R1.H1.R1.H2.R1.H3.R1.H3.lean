import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s21183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927853686511222860) (lf 57349) (lf 57349)) (node (lf 11476983951) (lf 123159530176596) (lf 11476983951) (lf 11476983951)) (lf 1777865) (lf 1139548161054703836)) (node (node (lf 5033271307) (lf 918844284810657864) (lf 5033271307) (lf 5033271307)) (node (lf 35738356244511) (lf 1004407181514620964) (lf 35738356244511) (lf 35738356244511)) (lf 1892515) (lf 3309867)) (node (node (lf 7674638256168252850312) (lf 10603528222) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8560262142083443753096) (lf 129754989854828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 3342697)) (node (node (lf 319523) (lf 1144030862041055272) (lf 319523) (lf 319523)) (node (lf 132506252353737) (lf 127557308317776) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241) (lf 138551552344092))) (node (node (node (lf 1597587) (lf 1144052856904466556) (lf 1597587) (lf 1597587)) (node (lf 1369155863667154984) (lf 927851479636181056) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 6510321749) (lf 3162371)) (node (node (lf 95117487743109) (lf 86869471903772) (lf 95117487743109) (lf 95117487743109)) (node (lf 1614019) (lf 15571083368) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3440961)) (node (node (lf 1237015) (lf 113260301500446) (lf 1237015) (lf 1237015)) (node (lf 100344827939109294114947084) (lf 16375873652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057823917) (lf 3252619)) (node (node (lf 15503515783) (lf 1144016571477246010) (lf 15503515783) (lf 15503515783)) (lf 1728659) (lf 16577896691) (lf 112163273670732))) (node (node (node (lf 10000375941) (lf 1179688) (lf 10000375941) (lf 10000375941)) (node (lf 1466533) (lf 1080987063388209216) (lf 1466533) (lf 1466533)) (lf 794719) (lf 3326221)) (node (node (lf 87420906365063) (lf 14227767324) (lf 87420906365063) (lf 87420906365063)) (node (lf 7822338331541218279556) (lf 12617580552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3440973)) (node (node (lf 1269787) (lf 86869472182302) (lf 1269787) (lf 1269787)) (node (lf 100948774286038799349235726) (lf 8560226095687728234544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856897103) (lf 3539325)) (node (node (lf 11611234443) (lf 112162668904506) (lf 11611234443) (lf 11611234443)) (lf 680007) (lf 2023543) (lf 13691805772))) (node (node (node (lf 7305658333200028598407) (lf 13825605710) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638576115755) (lf 8265069198701746569292) (lf 34638576115755) (lf 34638576115755)) (lf 8302034753247350751392) (lf 3490079)) (node (node (lf 114909770817679) (lf 1080973869248479260) (lf 114909770817679) (lf 114909770817679)) (node (lf 99135754527527676485877828) (lf 12617678868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789404873) (lf 3539291)) (node (node (lf 1302559) (lf 16107044904) (lf 1302559) (lf 1302559)) (node (lf 62127843418185) (lf 13960183888) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762366017742) (lf 131954482741360)) (node (node (lf 6936768500368374268044) (lf 17046683712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 2023623) (lf 17114833147) (lf 109962102112320)))) (node (node (node (node (lf 1106053) (lf 1008919579315667022) (lf 1106053) (lf 1106053)) (node (lf 16040583335) (lf 139652204838996) (lf 16040583335) (lf 16040583335)) (lf 1007643) (lf 9335178535360133824700)) (node (node (lf 11476770955) (lf 1080976070419546188) (lf 11476770955) (lf 11476770955)) (node (lf 12819325087) (lf 14966718512) (lf 12819325087) (lf 12819325087)) (lf 1990851) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 1080950779504033822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15772278987) (lf 12751994942) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 3309933)) (node (node (lf 1368227) (lf 1409088) (lf 1368227) (lf 1368227)) (node (lf 8855446076609906966728) (lf 129757942218856) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192074417) (lf 954870333990141982))) (node (node (node (lf 2483101701) (lf 1179676) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833297) (lf 1144024264971190336) (lf 132503030833297) (lf 132503030833297)) (lf 6241820749) (lf 3318163)) (node (node (lf 918813498284261508) (lf 112155286634524) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 46734412161093) (lf 6125057697579801018376) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3547567)) (node (node (lf 1302679) (lf 10604183582) (lf 1302679) (lf 1302679)) (node (lf 130306155323533) (lf 8560081973902582349860) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605) (lf 3449251)) (node (node (lf 57727112241189) (lf 1144024268058640456) (lf 57727112241189) (lf 57727112241189)) (lf 102762089264516544363790356) (lf 68727597867123) (lf 138551552737404))) (node (node (node (lf 13221666949) (lf 109962706681928) (lf 13221666949) (lf 13221666949)) (node (lf 16443138213) (lf 139646433427520) (lf 16443138213) (lf 16443138213)) (lf 1843423) (lf 3326223)) (node (node (lf 13892722831) (lf 16912449564) (lf 13892722831) (lf 13892722831)) (node (lf 1630279) (lf 104462731952136) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3440975)) (node (node (lf 10671579283) (lf 900806794946347038) (lf 10671579283) (lf 10671579283)) (node (lf 8191291231262545068174) (lf 8707908134668730171440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13503521126143666995278) (lf 3441023)) (node (node (lf 8633913990596238000266) (lf 131953878499386) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 778263) (lf 139654554599654) (lf 15033720928))) (node (node (node (lf 1188989886728839174) (lf 1179768) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7010609527555859234970) (lf 8855392031758801862734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 843877) (lf 3227941)) (node (node (lf 114908697043081) (lf 1008918473160097820) (lf 114908697043081) (lf 114908697043081)) (node (lf 114912455598217) (lf 1062939682751217700) (lf 114912455598217) (lf 114912455598217)) (lf 1080992019110461640) (lf 3440993)) (node (node (lf 10551960982613777367054) (lf 1080966172666970152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912858316945) (lf 16376103028) (lf 114912858316945) (lf 114912858316945)) (lf 62129856946225) (lf 107212987154460)) (node (node (lf 8707709974640019669132) (lf 131954818023496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1777753) (lf 17114816755) (lf 131952334995520)))) (node (node (node (node (lf 1597573) (lf 1135023667417153620) (lf 1597573) (lf 1597573)) (node (lf 1071953479747289230) (lf 139653010145376) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1810587) (lf 14093884496544902398014)) (node (node (lf 42333143932939) (lf 10603446300) (lf 42333143932939) (lf 42333143932939)) (node (lf 139650796044446) (lf 107764756668484) (lf 139650796044446) (lf 139650796044446)) (lf 7315726437) (lf 3227955)) (node (node (lf 1243008891726479364) (lf 837764099294576670) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 44535388921869) (lf 1062977066146562152) (lf 44535388921869) (lf 44535388921869)) (lf 13429788193594314408036) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 16107536496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8855446076609906933904) (lf 132507057660081) (lf 10939269160))) (node (node (node (lf 4630618117) (lf 113259361976348) (lf 4630618117) (lf 4630618117)) (node (lf 1378164161560985618) (lf 112158239719488) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 6241755165) (lf 3211529)) (node (node (lf 918828891648401540) (lf 112161729380380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 117111747322053) (lf 6494001586253917896712) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3260741)) (node (node (lf 1319063) (lf 837756400163045406) (lf 1319063) (lf 1319063)) (node (lf 8707800064226900869260) (lf 8560081975002093977638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 26940786647049) (lf 1080987067414872160) (lf 26940786647049) (lf 26940786647049)) (lf 8117540287063797563540) (lf 139104664576213) (lf 13087752250))) (node (node (node (lf 1543626759) (lf 123156846215264) (lf 1543626759) (lf 1543626759)) (node (lf 1351829) (lf 8855355999663247949896) (lf 1351829) (lf 1351829)) (lf 1843297) (lf 3293461)) (node (node (lf 7600770206283894702214) (lf 112155286831132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 13490512007) (lf 114358605185036) (lf 13490512007) (lf 13490512007)) (lf 66528037642341) (lf 3391829)) (node (node (lf 12550627467) (lf 1134993975838441502) (lf 12550627467) (lf 12550627467)) (node (lf 1712209) (lf 129754184122416) (lf 1712209) (lf 1712209)) (lf 16175194343) (lf 89620802043934)) (node (node (lf 103915460059301) (lf 13422362688) (lf 103915460059301) (lf 103915460059301)) (lf 103367511432038938879508502) (lf 1693419988264484952) (lf 16107462768))) (node (node (node (lf 13490004103) (lf 109960827043904) (lf 13490004103) (lf 13490004103)) (node (lf 9224218816401005428890) (lf 14966390792) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892581) (lf 3162407)) (node (node (lf 97317584773257) (lf 1080977167783411740) (lf 97317584773257) (lf 97317584773257)) (node (lf 119311039013001) (lf 1062946279820984368) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939) (lf 3539297)) (node (node (lf 8191210140627843072142) (lf 123151745286184) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 123709085573265) (lf 8560226103384309628990) (lf 123709085573265) (lf 123709085573265)) (lf 62129722695761) (lf 10939269148)) (node (node (lf 16040468651) (lf 123158993305676) (lf 16040468651) (lf 16040468651)) (lf 6510288969) (lf 16846250171) (lf 918844288233209928)))) (node (node (node (node (lf 1597575) (lf 1135030264486920288) (lf 1597575) (lf 1597575)) (node (lf 167130062790696) (lf 16912449656) (lf 167130062790696) (lf 167130062790696)) (lf 1663131) (lf 1148555360443547838)) (node (node (lf 9887797112474035109892) (lf 927828389891653660) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 175926223028272) (lf 1827004) (lf 175926223028272) (lf 175926223028272)) (lf 7852630117) (lf 3522875)) (node (node (lf 14295408787) (lf 102265185058846) (lf 14295408787) (lf 14295408787)) (node (lf 59928820162573) (lf 1071986464424575084) (lf 59928820162573) (lf 59928820162573)) (lf 139104127639757) (lf 3457393)) (node (node (lf 1026915284114751620) (lf 900822191598796858) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 679955) (lf 1085498367919390896) (lf 131954482479144))) (node (node (node (lf 9463472261) (lf 139647641436188) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 1080977167783411776) (lf 16308920467) (lf 16308920467)) (lf 16980386013) (lf 3178765)) (node (node (lf 1215988393071165446) (lf 524316) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 117111478853765) (lf 96766150443016) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3424585)) (node (node (lf 1319049) (lf 927828389891932190) (lf 1319049) (lf 1319049)) (node (lf 61028331806735) (lf 114360618450986) (lf 61028331806735) (lf 61028331806735)) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 1400875) (lf 1144046258291196016) (lf 1400875) (lf 1400875)) (lf 729171) (lf 16980549861) (lf 1597504))) (node (node (node (lf 13355786375) (lf 12483428410) (lf 13355786375) (lf 13355786375)) (node (lf 16443220117) (lf 8265096218100487585864) (lf 16443220117) (lf 16443220117)) (lf 1585320401457348688) (lf 3490077)) (node (node (lf 114908697059469) (lf 139646432968732) (lf 114908697059469) (lf 114908697059469)) (node (lf 57729796874309) (lf 103364831641620) (lf 57729796874309) (lf 57729796874309)) (lf 66527500509225) (lf 3359063)) (node (node (lf 10478164980977407000588) (lf 524328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 53331750412361) (lf 936856487249707076) (lf 53331750412361) (lf 53331750412361)) (lf 17114718443) (lf 1335440)) (node (node (lf 97318390243469) (lf 15033172032) (lf 97318390243469) (lf 97318390243469)) (lf 1777815) (lf 8389615675) (lf 1597560))) (node (node (node (lf 900799099506311300) (lf 131951059927104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 139100906021037) (lf 104464342736958) (lf 139100906021037) (lf 139100906021037)) (lf 1876131) (lf 3326247)) (node (node (lf 6493974569610265067656) (lf 1080987063388209180) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7969930299079227113608) (lf 1062947379332612146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8255266859) (lf 3342691)) (node (node (lf 123705863954577) (lf 927851479636181032) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912724066449) (lf 114362363281476) (lf 114912724066449) (lf 114912724066449)) (lf 13577312605488510992464) (lf 123156241842204)) (node (node (lf 12819243151) (lf 116562057658446) (lf 12819243151) (lf 12819243151)) (lf 14564368585) (lf 1711436586065756252) (lf 1080973874818842696))))) (node (node (node (node (node (lf 90117) (lf 1080976073842098252) (lf 90117) (lf 90117)) (node (lf 16040419495) (lf 131955623329876) (lf 16040419495) (lf 16040419495)) (lf 1007709) (lf 1139548161054703804)) (node (node (lf 2885804043) (lf 1080973871396290632) (lf 2885804043) (lf 2885804043)) (node (lf 69823350956091) (lf 14966620196) (lf 69823350956091) (lf 69823350956091)) (lf 1990891) (lf 3326251)) (node (node (lf 7674638256168252833928) (lf 86865713889310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1663051) (lf 134153036365940) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3178861)) (node (node (lf 352291) (lf 1080987063388209192) (lf 352291) (lf 352291)) (node (lf 123709085524113) (lf 8781713142954398154832) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107217) (lf 10940039198))) (node (node (node (lf 7158066364012550996100) (lf 86871082516508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686289) (lf 1008916274136809536) (lf 11879686289) (lf 11879686289)) (lf 6510321741) (lf 3227907)) (node (node (lf 112709673787525) (lf 1134993975837704220) (lf 112709673787525) (lf 112709673787525)) (node (lf 1630403) (lf 16376389748) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3473729)) (node (node (lf 2080563219) (lf 116558836432926) (lf 2080563219) (lf 2080563219)) (node (lf 112713566560397) (lf 6494001601647080685604) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597) (lf 3375481)) (node (node (lf 126455045701766) (lf 1008916279237279816) (lf 126455045701766) (lf 126455045701766)) (lf 1744981) (lf 16577880243) (lf 123156846370912))) (node (node (node (lf 11074117765) (lf 9664200744) (lf 11074117765) (lf 11074117765)) (node (lf 2007219) (lf 131949449314368) (lf 2007219) (lf 2007219)) (lf 778319) (lf 3162383)) (node (node (lf 9731956871) (lf 15033171996) (lf 9731956871) (lf 9731956871)) (node (lf 8412634141899923931268) (lf 7231979435594699227144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 3490125)) (node (node (lf 2080612379) (lf 1134993975837982750) (lf 2080612379) (lf 2080612379)) (node (lf 100949364644900102929465358) (lf 8707800048277673082928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574799) (lf 3359103)) (node (node (lf 15772000427) (lf 113262180548666) (lf 15772000427) (lf 15772000427)) (lf 974931) (lf 8523817079) (lf 13826023502))) (node (node (node (lf 1122313) (lf 14228258900) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957909018) (lf 8855365009061525962828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1013431976714764448) (lf 3522847)) (node (node (lf 114910844559503) (lf 1144024264971190300) (lf 114910844559503) (lf 114910844559503)) (node (lf 99135754527527676485877768) (lf 127553281785876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789388489) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 983080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62128917192781) (lf 15570796648) (lf 62128917192781) (lf 62128917192781)) (lf 1974385) (lf 13087408248)) (node (node (lf 8707709976289488486564) (lf 113263120072776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630359) (lf 16980599027) (lf 113260637044800)))) (node (node (node (node (lf 1138821) (lf 1008922877850550356) (lf 1138821) (lf 1138821)) (node (lf 16040386703) (lf 131956428636256) (lf 16040386703) (lf 16040386703)) (lf 104576584825608356753915930) (lf 1139544861982818492)) (node (node (lf 13624254603) (lf 1008919575893114958) (lf 13624254603) (lf 13624254603)) (node (lf 17114325179) (lf 1004407182454145074) (lf 17114325179) (lf 17114325179)) (lf 1990819) (lf 3260721)) (node (node (lf 1220629) (lf 86869471985694) (lf 1220629) (lf 1220629)) (node (lf 13893197963) (lf 13154648132) (lf 13893197963) (lf 13893197963)) (lf 68726792478797) (lf 3342701)) (node (node (lf 1400995) (lf 13423181896) (lf 1400995) (lf 1400995)) (node (lf 8265082710607389065360) (lf 130857453863016) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507191877809) (lf 1080971123556745246))) (node (node (node (lf 4630585349) (lf 9664200732) (lf 4630585349) (lf 4630585349)) (node (lf 131953275011216) (lf 927853678659469376) (lf 131953275011216) (lf 131953275011216)) (lf 8389369941) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 123151745089564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97926681079912863791333380) (lf 6493992579054663139336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3178821)) (node (node (lf 1237127) (lf 138549069316126) (lf 1237127) (lf 1237127)) (node (lf 130305886822541) (lf 96768029491236) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573) (lf 3473785)) (node (node (lf 26940786663433) (lf 1008922876307046484) (lf 26940786663433) (lf 26940786663433)) (lf 102762974726248130400632852) (lf 68727597867109) (lf 139649520787582))) (node (node (node (lf 13221798021) (lf 112161729937484) (lf 13221798021) (lf 13221798021)) (node (lf 1548453) (lf 1144052852273938496) (lf 1548453) (lf 1548453)) (lf 1827023) (lf 3178773)) (node (node (lf 10671480971) (lf 17046683676) (lf 10671480971) (lf 10671480971)) (node (lf 5302198343) (lf 114358336749576) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3457359)) (node (node (lf 10671579275) (lf 918821193455861790) (lf 10671579275) (lf 10671579275)) (node (lf 8781650092566125297806) (lf 8781695110963702595632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735787) (lf 3473791)) (node (node (lf 97318390292645) (lf 12483231802) (lf 97318390292645) (lf 97318390292645)) (lf 974919) (lf 13872496543863466164312) (lf 15033172035))) (node (node (node (lf 1188989886728839172) (lf 16912613500) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9224227824150620029098) (lf 8855446074954330406990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 876645) (lf 3260709)) (node (node (lf 97317584773261) (lf 1080976068271767580) (lf 97317584773261) (lf 97317584773261)) (node (lf 128107668906181) (lf 11007164452) (lf 128107668906181) (lf 128107668906181)) (lf 128108541542600) (lf 3473761)) (node (node (lf 8191075032088930599054) (lf 109955995140136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 123709085573321) (lf 7674728344649111994430) (lf 123709085573321) (lf 123709085573321)) (lf 62129856913489) (lf 13087637532)) (node (node (lf 8707709976289488437388) (lf 138551887888456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510288981) (lf 17114816747) (lf 138549404860480)))) (node (node (node (node (lf 1138823) (lf 1144030866671910996) (lf 1138823) (lf 1138823)) (node (lf 1071961176731369614) (lf 16107110512) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2056415) (lf 14093884496544365527102)) (node (node (lf 1206980094170578948) (lf 86865713807388) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 175926223028272) (lf 1540179) (lf 175926223028272) (lf 175926223028272)) (lf 7852597349) (lf 3309875)) (node (node (lf 1243039678052057092) (lf 1080958479173025822) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 59928551710733) (lf 1071984265401319528) (lf 59928551710733) (lf 59928551710733)) (lf 13429734148749317144652) (lf 3342703)) (node (node (lf 1315106069256880132) (lf 1409144) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8855446076609772716176) (lf 132506789224625) (lf 116559171977256))) (node (node (node (lf 2483200005) (lf 131951059927068) (lf 2483200005) (lf 2483200005)) (node (lf 11289920815357025861650) (lf 1135019264605519936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 8389369885) (lf 3227913)) (node (node (lf 1171471) (lf 123156845821980) (lf 1171471) (lf 1171471)) (node (lf 125907840344261) (lf 8560036922513145774088) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3293509)) (node (node (lf 1237129) (lf 9371783745845017919518) (lf 1237129) (lf 1237129)) (node (lf 8707854107422429315212) (lf 96768163708966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 57727649128485) (lf 123156846018656) (lf 57727649128485) (lf 57727649128485)) (lf 9003002018649834406036) (lf 16980549875) (lf 524323))) (node (node (node (lf 2617368583) (lf 131952939237488) (lf 2617368583) (lf 2617368583)) (node (lf 2007205) (lf 7822347338732888768584) (lf 2007205) (lf 2007205)) (lf 12986944728738600517712) (lf 3375389)) (node (node (lf 79724190736521) (lf 113254932676636) (lf 79724190736521) (lf 79724190736521)) (node (lf 15503843527) (lf 12617629710) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3424597)) (node (node (lf 837756402512576650) (lf 1409064) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535523156041) (lf 130853695766576) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735759) (lf 107212988088350)) (node (node (lf 95119232770189) (lf 13690830912) (lf 95119232770189) (lf 95119232770189)) (lf 1827033) (lf 1693419988130267224) (lf 16107044931))) (node (node (node (lf 9731907717) (lf 112159850332224) (lf 9731907717) (lf 9731907717)) (node (lf 9224227823600260169882) (lf 14966423564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925349) (lf 3211559)) (node (node (lf 114909770817673) (lf 113257751363612) (lf 114909770817673) (lf 114909770817673)) (node (lf 128107132035209) (lf 1071953479075741744) (lf 128107132035209) (lf 128107132035209)) (lf 7315742795) (lf 3162467)) (node (node (lf 8191210140077751713934) (lf 131948912050216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 132505178595473) (lf 114361960628286) (lf 132505178595473) (lf 132505178595473)) (lf 62129722695729) (lf 109964249595932)) (node (node (lf 12819243175) (lf 131955086458956) (lf 12819243175) (lf 12819243175)) (lf 8120967257) (lf 2072701) (lf 927851487487967304)))) (node (node (node (node (lf 1204363) (lf 131954482544752) (lf 1204363) (lf 1204363)) (node (lf 1369155863667154984) (lf 17046683768) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 2056347) (lf 1148555359906676926)) (node (node (lf 1207006483456303108) (lf 954849988058529820) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 175926223028272) (lf 1099000917376532542) (lf 175926223028272) (lf 175926223028272)) (lf 7315693637) (lf 3350935)) (node (node (lf 1220741) (lf 10603724830) (lf 1220741) (lf 1220741)) (node (lf 59928551661581) (lf 1099008062188847212) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725) (lf 3482023)) (node (node (lf 1324080283297005574) (lf 1008908582655885370) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 1745107) (lf 1085498367650955440) (lf 13087211560))) (node (node (node (lf 10000343173) (lf 94568604368926) (lf 10000343173) (lf 10000343173)) (node (lf 133603213598867) (lf 113257751363648) (lf 133603213598867) (lf 133603213598867)) (lf 14832804045) (lf 3195149)) (node (node (lf 1216014781350232070) (lf 13422362652) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 125907571875973) (lf 882808890184990728) (lf 125907571875973) (lf 125907571875973)) (lf 7047274535) (lf 3457353)) (node (node (lf 1777825) (lf 954849988058808350) (lf 1777825) (lf 1777825)) (node (lf 61028197556295) (lf 882808892869345328) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007367613317292) (lf 3441021)) (node (node (lf 1342104577679573002) (lf 139649520484472) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 729159) (lf 16980549845) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 1179712) (lf 11208351879) (lf 11208351879)) (node (lf 16443023509) (lf 8855392028460266979400) (lf 16443023509) (lf 16443023509)) (lf 1585320401457315920) (lf 3522845)) (node (node (lf 88520417992841) (lf 918844280247222300) (lf 88520417992841) (lf 88520417992841)) (node (lf 44535120437257) (lf 1044923084413141012) (lf 44535120437257) (lf 44535120437257)) (lf 108807751488355205487820872) (lf 3359067)) (node (node (lf 1279072873654468628) (lf 13690830888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 62127843434569) (lf 1044942878306795588) (lf 62127843434569) (lf 62127843434569)) (lf 17114718439) (lf 1179715)) (node (node (lf 130304007577765) (lf 16107044928) (lf 130304007577765) (lf 130304007577765)) (lf 2023635) (lf 8523833459) (lf 16913031292))) (node (node (node (lf 1138699) (lf 9664659520) (lf 1138699) (lf 1138699)) (node (lf 16980091053) (lf 1310803) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3162411)) (node (node (lf 7674566190327676371080) (lf 1135030259721961500) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8560226109437932765320) (lf 11946688562) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7181262891) (lf 3178857)) (node (node (lf 15100813457) (lf 1080973869248479272) (lf 15100813457) (lf 15100813457)) (node (lf 132506252353741) (lf 127556503011396) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488510992432) (lf 123158389325852)) (node (node (lf 16040583345) (lf 123159127523406) (lf 16040583345) (lf 16040583345)) (lf 1777877) (lf 1711436586065690716) (lf 109964249989192))))) (node (node (node (node (node (lf 90119) (lf 112163273244748) (lf 90119) (lf 90119)) (node (lf 16040583339) (lf 14228062292) (lf 16040583339) (lf 16040583339)) (lf 761883) (lf 1139548161054572732)) (node (node (lf 9597722763) (lf 927853683088670796) (lf 9597722763) (lf 9597722763)) (node (lf 69823350956063) (lf 14966636582) (lf 69823350956063) (lf 69823350956063)) (lf 1925315) (lf 3178801)) (node (node (lf 1543675923) (lf 900806791724859422) (lf 1543675923) (lf 1543675923)) (node (lf 5302231115) (lf 1540256) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3195245)) (node (node (lf 417827) (lf 1135039055815114792) (lf 417827) (lf 417827)) (node (lf 132505178546321) (lf 130855843250256) (lf 132505178546321) (lf 132505178546321)) (lf 132507192107185) (lf 13087522846))) (node (node (node (lf 872488965) (lf 9664004124) (lf 872488965) (lf 872488965)) (node (lf 16174686381) (lf 1080973869248479296) (lf 16174686381) (lf 16174686381)) (lf 8389402717) (lf 3252619)) (node (node (lf 112711552868493) (lf 327708) (lf 112711552868493) (lf 112711552868493)) (node (lf 1663171) (lf 103364831543304) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3506497)) (node (node (lf 2080563207) (lf 123155906297886) (lf 2080563207) (lf 2080563207)) (node (lf 130306155323589) (lf 8560036937906308562980) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091565) (lf 3408249)) (node (node (lf 26940786663461) (lf 1080973873275338824) (lf 26940786663461) (lf 26940786663461)) (lf 64327135043605) (lf 9224480056519836713138) (lf 123158389948512))) (node (node (node (lf 13221601413) (lf 1409168) (lf 13221601413) (lf 13221601413)) (node (lf 12685041829) (lf 1144046255204073536) (lf 12685041829) (lf 12685041829)) (lf 1040479) (lf 3244303)) (node (node (lf 10671497359) (lf 16107044892) (lf 10671497359) (lf 10671497359)) (node (lf 8412670170696942895236) (lf 7674701293364533772296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3359055)) (node (node (lf 3959660571) (lf 1144001175226941470) (lf 3959660571) (lf 3959660571)) (node (lf 131405666967695) (lf 8781587024572645507120) (lf 131405666967695) (lf 131405666967695)) (lf 69826438291535) (lf 3383707)) (node (node (lf 102815948431499) (lf 116560715481146) (lf 102815948431499) (lf 102815948431499)) (lf 679959) (lf 17114783987) (lf 14228676692))) (node (node (node (lf 1188989884648439812) (lf 15033565280) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11585104751532957843482) (lf 9371900864724097204300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1013431976714698912) (lf 3178789)) (node (node (lf 88520417976457) (lf 927853678659469340) (lf 88520417976457) (lf 88520417976457)) (node (lf 128106595147973) (lf 801730904363253796) (lf 128106595147973) (lf 128106595147973)) (lf 1080992019110461640) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 16912449576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 62128917192777) (lf 15839232108) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946281) (lf 138551552508028)) (node (node (lf 8707655931444491223180) (lf 116561655005256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2023575) (lf 16980599019) (lf 116559171977280)))) (node (node (node (node (lf 1204357) (lf 1080980471888609364) (lf 1204357) (lf 1204357)) (node (lf 855780697633505422) (lf 15033368672) (lf 855780697633505422) (lf 855780697633505422)) (lf 1810635) (lf 2089087)) (node (node (lf 11476787339) (lf 1080977169931173966) (lf 11476787339) (lf 11476787339)) (node (lf 140200551866527) (lf 14966734898) (lf 140200551866527) (lf 140200551866527)) (lf 8929278100447367282850) (lf 3309873)) (node (node (lf 46731190509587) (lf 1144001175226744862) (lf 46731190509587) (lf 46731190509587)) (node (lf 1679437) (lf 1062963872007028816) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 3162479)) (node (node (lf 1466531) (lf 14228488276) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 134155988795496) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507057856721) (lf 1144021518340046878))) (node (node (node (lf 1409392645) (lf 109960827043868) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1008918473160097856) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 3514795)) (node (node (lf 918828891648401546) (lf 131948911853596) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97926681115941660810297348) (lf 8560027915313891016712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3195205)) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (node (lf 8707854109071898132676) (lf 12617809956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307497500845) (lf 3506553)) (node (node (lf 57727649128487) (lf 1080980470345105492) (lf 57727649128487) (lf 57727649128487)) (lf 121510330671253) (lf 68727597867093) (lf 139651064365182))) (node (node (node (lf 1006706695) (lf 113261241565262) (lf 1006706695) (lf 1006706695)) (node (lf 1548437) (lf 7600977402648716738632) (lf 1548437) (lf 1548437)) (lf 2089183) (lf 3227925)) (node (node (lf 10671480967) (lf 102258876825628) (lf 10671480967) (lf 10671480967)) (node (lf 13893181639) (lf 12617613324) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3490127)) (node (node (lf 12550660251) (lf 927828392710619166) (lf 12550660251) (lf 12550660251)) (node (lf 8781650092566125265038) (lf 127555160834096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194347) (lf 3506559)) (node (node (lf 97318390292621) (lf 138550948364346) (lf 97318390292621) (lf 97318390292621)) (lf 581655) (lf 1693419988264583272) (lf 15033983072))) (node (node (node (lf 9731907719) (lf 17046831230) (lf 9731907719) (lf 9731907719)) (node (lf 9224227824150620029082) (lf 9372026969911710318676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 876647) (lf 3309861)) (node (node (lf 114909770817677) (lf 1144026463994478620) (lf 114909770817677) (lf 114909770817677)) (node (lf 128106595131529) (lf 103365905481776) (lf 128106595131529) (lf 128106595131529)) (lf 131957033582792) (lf 3490145)) (node (node (lf 8191210140627843104918) (lf 112155286831144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912858284177) (lf 8560172060188781084734) (lf 114912858284177) (lf 114912858284177)) (lf 62129856913457) (lf 1335324)) (node (node (lf 11879669927) (lf 139651399532616) (lf 11879669927) (lf 11879669927)) (lf 5973385289) (lf 17114816699) (lf 138551552344128)))) (node (node (node (node (lf 1204359) (lf 1080987068958376032) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 1826971) (lf 14093884494345342271550)) (node (node (lf 9887797112474035109892) (lf 900806791724777500) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 175926223028272) (lf 1728700) (lf 175926223028272) (lf 175926223028272)) (lf 7047258181) (lf 3359035)) (node (node (lf 10182981046450943836164) (lf 94568604172318) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 59928820162629) (lf 1099005863165591656) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091627) (lf 3375473)) (node (node (lf 11611185285) (lf 16912842876) (lf 11611185285) (lf 11611185285)) (lf 696403) (lf 1085498367919587504) (lf 116561319460904))) (node (node (node (lf 4630683653) (lf 9664659484) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 1144026463994478656) (lf 12550824083) (lf 12550824083)) (lf 15101305045) (lf 3293449)) (node (node (lf 43432789794827) (lf 131952938975260) (lf 43432789794827) (lf 43432789794827)) (node (lf 112713432342661) (lf 91268592222216) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3342661)) (node (node (lf 1319061) (lf 900806791725056030) (lf 1319061) (lf 1319061)) (node (lf 8707854109071898083468) (lf 12617826342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855504637150434525356) (lf 3375485)) (node (node (lf 57727112224777) (lf 1144037462198173792) (lf 57727112224777) (lf 57727112224777)) (lf 9002984002601856041108) (lf 16443662549) (lf 1335360))) (node (node (node (lf 9597689991) (lf 11543904376) (lf 9597689991) (lf 9597689991)) (node (lf 2007189) (lf 8265069196502723313736) (lf 2007189) (lf 2007189)) (lf 12986944728738600517712) (lf 3391773)) (node (node (lf 88520417992845) (lf 123151745286172) (lf 88520417992845) (lf 88520417992845)) (node (lf 13893165191) (lf 104463134605326) (lf 13893165191) (lf 13893165191)) (lf 66528037642281) (lf 3473749)) (node (node (lf 15944730714125) (lf 11543707688) (lf 15944730714125) (lf 15944730714125)) (node (lf 53331750412365) (lf 12617924658) (lf 53331750412365) (lf 53331750412365)) (lf 17114734831) (lf 13087637648)) (node (node (lf 130303739125925) (lf 13825065024) (lf 130303739125925) (lf 130303739125925)) (lf 1777863) (lf 2056315) (lf 16107724912))) (node (node (node (lf 13490004101) (lf 113259361976384) (lf 13490004101) (lf 13490004101)) (node (lf 12685107373) (lf 1004407180440879124) (lf 12685107373) (lf 12685107373)) (lf 1990885) (lf 3227943)) (node (node (lf 114910844559497) (lf 1008922871206674460) (lf 114910844559497) (lf 114910844559497)) (node (lf 128107668906121) (lf 11812470832) (lf 128107668906121) (lf 128107668906121)) (lf 7315742763) (lf 3228003)) (node (node (lf 10805829777) (lf 139646432968744) (lf 10805829777) (lf 10805829777)) (node (lf 123709085556937) (lf 127556100358206) (lf 123709085556937) (lf 123709085556937)) (lf 62129722499121) (lf 116559171977244)) (node (node (lf 11879637135) (lf 13691191372) (lf 11879637135) (lf 11879637135)) (lf 8120901705) (lf 14020088513050675347548) (lf 954873085252239432)))) (node (node (node (node (lf 1335435) (lf 1135039060579942512) (lf 1335435) (lf 1335435)) (node (lf 167133284016168) (lf 139654889193596) (lf 167133284016168) (lf 167133284016168)) (lf 9224371956932425629850) (lf 1148553160883421374)) (node (node (lf 95117487743115) (lf 1008893184392282140) (lf 95117487743115) (lf 95117487743115)) (node (lf 21475369008) (lf 14966833214) (lf 21475369008) (lf 21475369008)) (lf 7315693605) (lf 3375425)) (node (node (lf 14295408773) (lf 109961766567966) (lf 14295408773) (lf 14295408773)) (node (lf 100344827939109294114947140) (lf 15839002732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029) (lf 3506545)) (node (node (lf 10847144904496058220550) (lf 1080966176693944378) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1728707) (lf 1085497268139327664) (lf 1409187))) (node (node (node (lf 11074084997) (lf 10604380190) (lf 11074084997) (lf 11074084997)) (node (lf 1089973376418857106) (lf 1135023662652096576) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16980353237) (lf 3244301)) (node (node (lf 87420906365067) (lf 13690830876) (lf 87420906365067) (lf 87420906365067)) (node (lf 125908377182341) (lf 936852085713534984) (lf 125908377182341) (lf 125908377182341)) (lf 7449927719) (lf 3490121)) (node (node (lf 1777801) (lf 1008893184392560670) (lf 1777801) (lf 1777801)) (node (lf 61028197523471) (lf 12617908272) (lf 61028197523471) (lf 61028197523471)) (lf 1957999) (lf 3473789)) (node (node (lf 1342130965958639626) (lf 12482773050) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 974937) (lf 16443547861) (lf 13422362691))) (node (node (node (lf 11208417415) (lf 13422952520) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675118133396) (lf 9371900862525073948744) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 123709622460577) (lf 3359007)) (node (node (lf 114908697059465) (lf 927851479636181020) (lf 114908697059465) (lf 114908697059465)) (node (lf 57729259970569) (lf 1062937482922655764) (lf 57729259970569) (lf 57729259970569)) (lf 108807751488355205487820840) (lf 3391835)) (node (node (lf 1279072873654468620) (lf 14227767336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 62128917192783) (lf 13154877508) (lf 62128917192783) (lf 62128917192783)) (lf 16040911055) (lf 1597584)) (node (node (lf 130304007577741) (lf 983104) (lf 130304007577741) (lf 130304007577741)) (lf 1728663) (lf 8523833451) (lf 17047249022))) (node (node (node (lf 1006739467) (lf 138548129792064) (lf 1006739467) (lf 1006739467)) (node (lf 138551150198956) (lf 1826976) (lf 138551150198956) (lf 138551150198956)) (lf 1990887) (lf 3195179)) (node (node (lf 7674638247921714299016) (lf 131949449314332) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8560262138234951729288) (lf 114361827065936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3228009)) (node (node (lf 123156108132496) (lf 1144024264971190312) (lf 123156108132496) (lf 123156108132496)) (node (lf 123709085556881) (lf 8707908152260916215888) (lf 123709085556881) (lf 123709085556881)) (lf 13577312605488242360368) (lf 131954482479132)) (node (node (lf 16040468623) (lf 131955220676686) (lf 16040468623) (lf 16040468623)) (lf 15101272265) (lf 14020088513050675347548) (lf 1135017070347386952))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144026468625399884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040419471) (lf 138552693194836) (lf 16040419471) (lf 16040419471)) (lf 1007691) (lf 1139548160517701820)) (node (node (lf 10403029131) (lf 1008918476381487180) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705567) (lf 792726998475997226) (lf 69823216705567) (lf 69823216705567)) (lf 1925283) (lf 3211569)) (node (node (lf 3422724115) (lf 954849988058611742) (lf 3422724115) (lf 3422724115)) (node (lf 13893214411) (lf 936853186835775550) (lf 13893214411) (lf 13893214411)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 1351843) (lf 12483657786) (lf 1351843) (lf 1351843)) (node (lf 132506252353681) (lf 8781713156148537688168) (lf 132506252353681) (lf 132506252353681)) (lf 132507192074449) (lf 900827138461597726))) (node (node (node (lf 1409359877) (lf 11543904284) (lf 1409359877) (lf 1409359877)) (node (lf 16174686353) (lf 109959216431168) (lf 16174686353) (lf 16174686353)) (lf 6510321693) (lf 3293443)) (node (node (lf 774698310208405636) (lf 109955994943516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1613893) (lf 10738532360) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3522881)) (node (node (lf 1237139) (lf 131951999451166) (lf 1237139) (lf 1237139)) (node (lf 114912724033677) (lf 91270471270436) (lf 114912724033677) (lf 114912724033677)) (lf 132507057627309) (lf 3424633)) (node (node (lf 22542605918217) (lf 109962706485320) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400632900) (lf 2007157) (lf 13087637624))) (node (node (node (lf 11074183301) (lf 102266125287482) (lf 11074183301) (lf 11074183301)) (node (lf 16443220147) (lf 138546787582016) (lf 16443220147) (lf 16443220147)) (lf 778271) (lf 3293455)) (node (node (lf 113810124972175) (lf 983068) (lf 113810124972175) (lf 113810124972175)) (node (lf 8412670172895966150788) (lf 8560145008904202862600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527) (lf 3408207)) (node (node (lf 3959676955) (lf 8855337962174994251806) (lf 3959676955) (lf 3959676955)) (node (lf 8781650092566125297862) (lf 114361021104176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 110621361578709332567834702) (lf 3408255)) (node (node (lf 15772115115) (lf 123157785346106) (lf 15772115115) (lf 15772115115)) (lf 778311) (lf 17114783975) (lf 15033172003))) (node (node (node (lf 9740205152082650513412) (lf 16107307120) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11585104749883086422042) (lf 8855446073854818779212) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1013431976446263456) (lf 3195173)) (node (node (lf 97316510998665) (lf 954875276826345500) (lf 97316510998665) (lf 97316510998665)) (node (lf 128107132035269) (lf 103365100175396) (lf 128107132035269) (lf 128107132035269)) (lf 131957033582820) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 17046683688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912858317001) (lf 15973449838) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946257) (lf 139651064135806)) (node (node (lf 8707709976289488486540) (lf 123158724870216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9076798002143725928598) (lf 16980598971) (lf 123156241842240)))) (node (node (node (node (lf 1335429) (lf 116561319755860) (lf 1335429) (lf 1335429)) (node (lf 1071961176731369638) (lf 138553498501216) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 2056413) (lf 14093884496544902529118)) (node (node (lf 1155085) (lf 1080987065535823968) (lf 1155085) (lf 1155085)) (node (lf 17114325151) (lf 122608298721342) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3162419)) (node (node (lf 46731190509573) (lf 11544018974) (lf 46731190509573) (lf 46731190509573)) (node (lf 59928820162635) (lf 13959954512) (lf 59928820162635) (lf 59928820162635)) (lf 110016824881924623630630988) (lf 3244399)) (node (node (lf 1315073083908046852) (lf 15033794656) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8855446076609906966672) (lf 130857722298476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507057856689) (lf 1597480))) (node (node (node (lf 2483134469) (lf 112159850332188) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375235407890) (lf 1080976068271767616) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 8389369933) (lf 3178761)) (node (node (lf 918828891447050372) (lf 1409052) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97926681115943859833552900) (lf 90169080578056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3227973)) (node (node (lf 10671546503) (lf 837756396404949022) (lf 10671546503) (lf 10671546503)) (node (lf 8117504253868195217548) (lf 104464611000356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127393965) (lf 3539321)) (node (node (lf 57727112241161) (lf 1144030865128407124) (lf 57727112241161) (lf 57727112241161)) (lf 9003002018649834406084) (lf 13724936101522781798484) (lf 12483584058))) (node (node (node (lf 2617319431) (lf 116559776448596) (lf 2617319431) (lf 2617319431)) (node (lf 2007229) (lf 8265060189303468556360) (lf 2007229) (lf 2007229)) (lf 1826975) (lf 3277077)) (node (node (lf 13892837519) (lf 102262634922012) (lf 13892837519) (lf 13892837519)) (node (lf 15503794375) (lf 104463000387596) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3375445)) (node (node (lf 12550627475) (lf 1080950780041494558) (lf 12550627475) (lf 12550627475)) (node (lf 8781650092016033906830) (lf 8781713125362212110384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192058063) (lf 9664225308)) (node (node (lf 130304007577771) (lf 139650460008506) (lf 130304007577771) (lf 130304007577771)) (lf 974871) (lf 1693419988264583256) (lf 16107044899))) (node (node (node (lf 110510650499207) (lf 102264245583930) (lf 110510650499207) (lf 110510650499207)) (node (lf 9224227824150619963546) (lf 1135023662652391508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 106994141370981130044981282) (lf 3326245)) (node (node (lf 114910844559501) (lf 1008919572671741980) (lf 114910844559501) (lf 114910844559501)) (node (lf 128107668971721) (lf 1044931881311469616) (lf 128107668971721) (lf 128107668971721)) (lf 131957033566408) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 113254932676648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 132506252353743) (lf 107764890763326) (lf 132506252353743) (lf 132506252353743)) (lf 62129856716849) (lf 1597468)) (node (node (lf 11879669903) (lf 116561923440716) (lf 11879669903) (lf 11879669903)) (lf 8120901717) (lf 16846315707) (lf 918844280247222307)))) (node (node (node (node (lf 1335431) (lf 123158389522528) (lf 1335431) (lf 1335431)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 2056395) (lf 1148555360443678942)) (node (node (lf 1207006482449645572) (lf 918821190502694940) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 21475369022) (lf 1540191) (lf 21475369022) (lf 21475369022)) (lf 7047258149) (lf 3391803)) (node (node (lf 1220755) (lf 1144008873956327454) (lf 1220755) (lf 1220755)) (node (lf 44535388872717) (lf 15570567272) (lf 44535388872717) (lf 44535388872717)) (lf 132507057873069) (lf 3441009)) (node (node (lf 15369347237) (lf 17047060606) (lf 15369347237) (lf 15369347237)) (lf 942163) (lf 8892402629997261095088) (lf 131948912074792))) (node (node (node (lf 4630814725) (lf 138548129792028) (lf 4630814725) (lf 4630814725)) (node (lf 16308986035) (lf 1008919572671742016) (lf 16308986035) (lf 16308986035)) (lf 15101305037) (lf 3326217)) (node (node (lf 43432789794823) (lf 12482723868) (lf 43432789794823) (lf 43432789794823)) (node (lf 125908377215173) (lf 8560081958509419560968) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3408201)) (node (node (lf 1220745) (lf 918821190502973470) (lf 1220745) (lf 1220745)) (node (lf 1695823) (lf 12617859114) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476) (lf 3391869)) (node (node (lf 57727649128457) (lf 131952939040880) (lf 57727649128457) (lf 57727649128457)) (lf 9003002017000365523092) (lf 139104664461525) (lf 548928))) (node (node (node (lf 11208302727) (lf 139649520631934) (lf 11208302727) (lf 11208302727)) (node (lf 16443220133) (lf 8855365006862502707272) (lf 16443220133) (lf 16443220133)) (lf 1585320401457348696) (lf 3440925)) (node (node (lf 97316511015053) (lf 138546787123228) (lf 97316511015053) (lf 97316511015053)) (node (lf 1646665) (lf 114358739402766) (lf 1646665) (lf 1646665)) (lf 62129453998121) (lf 3490133)) (node (node (lf 1279038238836817932) (lf 12482723880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 62127843434573) (lf 12752224318) (lf 62127843434573) (lf 62127843434573)) (lf 16175194319) (lf 1179683)) (node (node (lf 130303739125901) (lf 14227767360) (lf 130303739125901) (lf 130303739125901)) (lf 2023641) (lf 8523849851) (lf 1335416))) (node (node (node (lf 13490069641) (lf 123154966773824) (lf 13490069641) (lf 13490069641)) (node (lf 16980091067) (lf 14966489108) (lf 16980091067) (lf 16980091067)) (lf 1876163) (lf 3309863)) (node (node (lf 114910844690577) (lf 1144030862041055260) (lf 114910844690577) (lf 114910844690577)) (node (lf 8560262142083443769540) (lf 103366039699506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491) (lf 3309923)) (node (node (lf 15100813471) (lf 918844280247222312) (lf 15100813471) (lf 15100813471)) (node (lf 132505178579145) (lf 8560226106682844512324) (lf 132505178579145) (lf 132505178579145)) (lf 62129454063665) (lf 116561319460892)) (node (node (lf 16040468647) (lf 139651667968076) (lf 16040468647) (lf 16040468647)) (lf 15101272277) (lf 1711436586065756268) (lf 1008916280780783688)))) (node (node (node (node (lf 1597579) (lf 138551552344184) (lf 1597579) (lf 1597579)) (node (lf 167133284139057) (lf 900822184887844922) (lf 167133284139057) (lf 167133284139057)) (lf 1810525) (lf 9408965512754617893054)) (node (node (lf 112709673787531) (lf 1080950779503951900) (lf 112709673787531) (lf 112709673787531)) (node (lf 565315) (lf 13959323728) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3408193)) (node (node (lf 1745045) (lf 112160789856286) (lf 1745045) (lf 1745045)) (node (lf 100344237589254090412032012) (lf 15973220462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091621) (lf 3309941)) (node (node (lf 10847144904496058220550) (lf 102266125090874) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1990867) (lf 7852679219) (lf 1597612))) (node (node (node (lf 13221568645) (lf 86871082795038) (lf 13221568645) (lf 13221568645)) (node (lf 1548467) (lf 1144030862041055296) (lf 1548467) (lf 1548467)) (lf 16980353229) (lf 3293453)) (node (node (lf 9731956875) (lf 13825064988) (lf 9731956875) (lf 9731956875)) (node (lf 8412670172896167502018) (lf 1044938476770623496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3391821)) (node (node (lf 972865490509791368) (lf 1080950779504230430) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100949364644900102929465414) (lf 104465416306736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856929871) (lf 3506557)) (node (node (lf 12550774955) (lf 109963645616186) (lf 12550774955) (lf 12550774955)) (lf 729111) (lf 1135041812513980628) (lf 13423370312))) (node (node (node (lf 13356032135) (lf 13691387980) (lf 13356032135) (lf 13356032135)) (node (lf 1531963) (lf 8855446071655795523656) (lf 1531963) (lf 1531963)) (lf 1013431976714764496) (lf 3408159)) (node (node (lf 97317584773263) (lf 1008916274136809500) (lf 97317584773263) (lf 97317584773263)) (node (lf 57729796874249) (lf 10738630676) (lf 57729796874249) (lf 57729796874249)) (lf 108807456308923179341512744) (lf 3490139)) (node (node (lf 1279072873654419468) (lf 15033172008) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 53331750395977) (lf 1044949475376562256) (lf 53331750395977) (lf 53331750395977)) (lf 17114718415) (lf 109964250185800)) (node (node (lf 130303739076749) (lf 16912449600) (lf 130303739076749) (lf 130303739076749)) (lf 1826967) (lf 8523833403) (lf 1008913531397734458))) (node (node (node (lf 2885787659) (lf 139647641436224) (lf 2885787659) (lf 2885787659)) (node (lf 1564735) (lf 792723699941113892) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3244331)) (node (node (lf 7674638256168252850316) (lf 138546787581980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8560262142083443769480) (lf 127555966599272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3309929)) (node (node (lf 303139) (lf 954876376337989672) (lf 303139) (lf 303139)) (node (lf 132505178579089) (lf 8781695128555888640080) (lf 132505178579089) (lf 132505178579089)) (lf 13577312604388730732592) (lf 13087211548)) (node (node (lf 12819194023) (lf 13825409102) (lf 12819194023) (lf 12819194023)) (lf 1843417) (lf 1711436585663037532) (lf 1144024269602144328))))))
set_option maxRecDepth 524288 in
private def p21183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x211465085e714fa254c65a85d1099e13644c58077070a2a9c17d81b517662baa65ac143088e17041e785c302ca09fc30c899699671b9c39c865502b932c613b8b04995f100403b810302020214057804500820be4656c3e3027d325e3938729192d1cae0648b9e8e3717442a1871b0e551b5e37786d6995713b458b483b88920ffc231817b10751b163a286c49953085c4294c55889205dc62a4ca19942243a653c44d19393296204840302b50ac61cd82b08ce30e6c3384ca3888230a46374ca18512113c5fe81751089327e1598330993b155430d471b8afa1c6638d8718993710fc2918600993331bc10b8c92984f11046134c978d420a72634c39b087a31a264acc6f19271bb437786a50539309e6138c6e980b111c6024c91873631a2647cc010b9e32266448736991b307434f4b99888a2e62645cc7d0b9d307e2228c1e98db110421285d718d9322639c8724990f1964377873e97332e640b24c85872a16b41d54c838b860a0c60f4c3d987a0592601cc0305313206085815a98ff0fec6264c0f8882303c6374c6b889231aa63ecbab0e4931ee039806d004531e62e18c18982311041f9842518211a5e39c86968db3156463b43d18e8a1b641e84c778b8a171c2464c27984e0a6a1d9c3fb076531d6224838107fa117a353c6a90d4d31ce3a586cb8e361b2a638c5bb087a1812637c3f3084e115a636c611184a115a635c38708c92e56227828d172931a608f83b298cf0fd426985d088a70fc41b2845298cb13142744c1586e60d325ffc15b17fe305261cc69d0d4a1d14377865d0dda30e40b24be787362f9a331c6a90cc5318e21b837d08c1318620d860498bf1d1460a4c5d8e721cdc2fd4c5b8872179c3024c598d3a1a943a286ef0cba1bb40b2840508ad301660281649807300c3a14c57889e0a245ca4c5585122ff2618cc310cb9314e2f585e9091931461cf85e90b49313e0638348989b0e6c21d83b2875f0e6c1d942b185620eba625c08f02b931260ae808f01f1311e1cd83ae988b1bbc3764c4389fa16045f94c41828a056a61fc4390c0930f632e874518771a7414c4bdb897e12945ed4c39877e115a61bc5590ab6123261ac5550c2d195e1ca8656986717642fc4c2f888a30ba618c7450dc930562228c14985f115c3728745182b19743a18c14982f10cc60b4c2d829602f40b54c2b811630a614b8c278dda1bbc3524c258dca308e3a28742984310fc2918606982f0a1460b4c1f8c221d0c3a2869d052d307639c87368da3111c140814702c91ade36887390d6d306e216839507d60eac5d6808a983311142eb8c010c221cdc39c8746982f11142eb8c010e6e1ce432f8747182b05941e786108da70a2c30c465787561b4c394865702b5304e25f8616982317e422b8ba7974e1cda330c6ef0cc1303e5d4815a981b1ce432a4c0b8872118a604c5cf180f1bb4377872c980b0a5c32e8c038e8a1a72600c5d70bf12ffe3a2865297fb04a45ca4537889214da0c8c037032119c621d82b10761133603386710e6218ba265c4cd09960f9a5ecc189099a2f625fdc041015d2fe60e1848c97ef16bc3324bf5894a139a172c4a905ca13aa5f9c4a50a691c2e06b80a6816308643858666815b02b400580b097e3163c5f7c4a5098a139a5f6c4f717d511761ea83d708b92fae04181bc97d3193c388866a97cf10d41d94323883a021c19180ae8d671b8c3594be58cea19925f1c2d100452f8603f809897bf199c385821a97bb01f40494bdb8b0213a25ecc05f03451bf639086fc82a305440a780228c771ccc31d4bd78cfe18940ce46218c42001a5eac14f04d92f4e338873117a31a1410c4bcf896214ca38fc7210e0d0b1e150832b058d1a3e14f849f074a0aba326c64d0e4218f2314c64b0b5f1cc434741158b5e0454314871e8c171a44390867e8c07180c207860a979b0a841634bcb897e139a288c51104362f2638587048cf719ec39886aa8e171ccc343462b8c561c2a33ac7310ce1189631286748df311bc31586f8978f086c5e2c6710e621a125e1c6730cfb1ccc33e4bc1820e08ba5dfc3350c712ef6150804b096e0b0a5ddc2a1009612dc1624651822618a63148650866b1cc433d4331866a10341984bb98e1218fe371863e976f18f45dac7210d5d2ece0c3804b096e0662334c7210cd11bd624e8033032514ee31286f508dd14de21a83f708c111ce29b84730a7506760c1805303392ec63a2865c92ab12bc3004301809e0c024a3c95509ae269a482c5c30ba20a6c39387290d411176224845d0c2e105c1a344ef89de24144a484d5128d242e39586bb8e361aea484c44907fa0e0c23044ef89de242c269890889df135c26c894e89db13bc23884ec955b06b40d28aac9743112c5d045f18112073405342e585d60b941f345ef8be217bc2464baf8296008a180c4bb033d0bee18083d505f52eb63738bab8e721b425d4c655174f1ce437346cd860a0c7a316c62d0d990f261e783c90c212e9622582cd060e0d9c1a44ba38bce06fc13c826e97430b341a64b9f859a11241b58348973b17b430d437588920dd421b845e9737179c3044b998c221984377874c84d70514131426984d6106c1344529897213dc2a445198a3214a42464b978a3614ac2464b95829a05b2045c44107d6108422b4087810e022c20e4b9382fe06425c8c0410151) (ReplayFast.packedGroup 6 0x5c20b5c44f02d505b6227816c82df113c0b74619889a186230ec44d0c3926b62e28c5086eb0ff41ba49a9824e04fa0b9c44f02e5269e166836d05fd267e239850d1639267623e84e69337171c60945158a2a31da4ccc4c109d5245634b865e90af113c61648558a120cc2429c43310751c7e28986af8e3e1aba424c43318811b0e37786c28daf1b5c39f483b8286056a3aac4ab09d11cde2eb84330bf11b4e22685ed0da502f605e80c100451bb60948b9488af110422b465d870a01dc09f83e305fd19562ec8c1087d311240bb8bfc87a7170c2eb843307de16b42e787250e721cdc2fc42938e4a172a0a5c857029626243aa829307d20ffc4c7844d12a6110421383d3042e324c22b43d3936e26744cf89a0852726241e981450eaa052c42b8655089a254c3768217131e10e4605817710760a04149869d0e8a197436883bf1326135442446ed93121d540a588570caa11344d88c0b02f6214a1e9c7551312052c42b8655089a266c1e98c0a8cab254c2138441089a26644cf89a1136e0a7442a869d0d3e1a943a287390dde197432a86ed1882114c22b810b134e0efc66e86d1122926862208c94933f110410b8ca9136e31bc37686ef0d4a0a5c13f8281122604a40ba89ac933311044cf8c991339244608583ae90af26243aa895310ae24441ff84011331244642b814b13121d544a98911131e335c650817b195208ac4cb8283135124464a9899d1342266c10b8449181632840bd891104560a144d4c291167d268e1408c05077e212248bc4d90ba117962f285e30919215e4c4845102961d544a989b308820fcc63786ed0dde1a94396885719c20a7410b89b890af26744d084d50b861742423c4110836182235cc7290d711d0e1c3884487a705ec423414b93121d544a9814b07a60f5c3a185e118691d0e20087428f571bc4620865b8d52196a3a1c3e907fe0fec4cc8441084e1d0c66989bb0f5a1eac4d489af18de136437386ed0dd21ce437787290caa1a9439686b91882245c2e885d3074a0f2c42b82e106a201b24ccccdb13451d0e6688998829726243aa814b0e8632744da898e993b264c22085e1089a327266ec12902ea01dc09f47438e8626d621c8c748e8726cc66e89b508820fcc63786e50dda1d1437787430d4a1cb448b89a112220a146138215108e0e14671491799a60a5c140891699c7268448882850b8618542e8853d099e166a4d9c9b3133e26ec670c5df0506334c1de8c1e99bb33744dac99b190626d266ec44107e631bc37686ef0d4a0a7410a8cdd10ae334c4234cdd82ea01dc1c280c50201052e66e844d029626946054cdf8bc233520a5c9530eaa26240a5898e998f17846634cdd92a61d544c4814b19ba269c4d48999190711146414cdb99b6266a66ec9530eaa262466e8cdb089210e422f8ca1070e20ec42a844710ae320e2ef8c8299bb266c224843908be0e1c4234cdb936626d426c83f50b86177c14187238ba21c8c66cc745088a1d0c3084cd78892302a0a5c441029611342f08cd7134e327663786ed0dde1a9464e829699af11041f88cd50b82264c63784d91999331e2268555198d33562268c348297052c4d389a913320fcc669414b88820fc46688cd313761eb43d58c6f0dda1bbc35282970502245c42b814b00d9334e2138441050630a422b46918e421a42668c3f10882267c4d08c6f09b2333e2e18ccd980e1742617c4270bbe05141438bfb985e2e661df83bd1731052e1bf81750252113c11380c502d605240a58c7b027e2fec07c406d82ea04a42278227018a04040b5806d00e605245d74ccb82ea3326094844f082203140b54c4f889e0b341b68c4e98d30fec6344cc7851e186a65ec44f08220a3c0b64cb58146008a1d4c39507513286227843907fe05dc2314c3d889e09fc4d6c0c502e126960bd8844909f111c61e4849888e0a6c34e86a10e8a1ca432e872702ca0f3c2e84755932632d41ff84490872118c0bd88490456254c4c48ca90eaa179c66483ef06ea09dc30286070b7616e429a89ad08f6139c66348499942050c65a843913120ffc224846302f61d544248cbd196a0ffc21c84491942050c4c4846302f61d5442483f5134921261df844712a60a140b2865d0e8a1a744248ca90535212663a885507ea21223aac993196a0ffc224843908c605ec3aa884f045626242f38cc906ea215c13b86050c0e16e429a84fd05162e72664c953195213b44298cc789aa2d324d2ccb5087231d465c89a8909f32e442b47559942262465a8953050a1d5442a8ca9120a1354429484b89aa13644d247558872112422f8c7506f621542f3884b0eaa212413b84d90c0a181c2dd85b90b1a0afc42782a916f5331616582e2998715fc39387290e2d33060bd89088caf10b432b4cbf85520b8265accb5131d189e00386e30c4d32f64dd8cb98bce32e265accb5132531a62dd8c6887670e6c21e83b2996f089c65b4cbb80ee32de1c28100996b2624650844718de1bb4377872d0bce254c65a8cb7089a0fcc4c8821709aa309c2e8827f0b82186265bc991132e085c1428c26996b32844c4895302c232d40be844718de1b943a286ed0dde1cb43a183f30bce32dc4cb8cb98516329a64ec27f193932de22385c3050a18542e8853d099e1364113859b070a262a65acca1088e31bc37686ef0e5a1b943a2865d07e6)) (q (ReplayFast.packedGroup 6 0x6d40d48ab0936f2c8c5554947801a02a2425c9531096251c4db47af8f5e1ec463b4da58b022fd23fbc81709a61fda6d1c4b1033120264048da30ff20d8c3f84da386ca0d7c4014809902a1fdc1ad880884c3098459b49559a7e139a2dbc43d0b6e25546234b23835e2c8a666c3f309aa333422b4405801e004463b415f9ac22e4a0abc157080a057a6d0c4c10b91367e30d861d0b8e314a6cec42308a9366e04280a89b33011c02583b09b2f109422a4d9587ee10d42314d93972e181a6c8c43b076d363e207841104dd36360df81e29b17155430e861b07ae171c20783b1075e12cc629430b8616008a338c3f90ce12ebe1fc82fe825f010402283b0825b134c5c540bd825a02f4096817102de04bc5d74d89817e030c0114d8798a61b6630c86d90c351c7626f86e30cdd1b3615484210d9a1afc38e4d858bbe351a6c1c14d02dd245648a8262825b0524096816c9a4b34941554d81870a040a5fec14917f935fe2e78c890bfd35f60df81e69af7137c03386350dfd35e61a2838e86870d5418283429aef06fc1344d75882e186a394c361060a0b2c3944465886e11926b9c5c3119535c606281709adf0ff41c182fe991716b46454d6d8aaa16526b5c3fd0706119a232c37d08c935a628685d90bf5359e1fe838108cd35961548b0a9917322c1d34d638dba1cfa6b0c6690c79357e1ec84629abb100c22b4d5b898613041f34d3f894e34fa6a3cd4708a9356615483a89aaf170c5044d558b9e301c22a4d53810606ea6a8c36f08c9353e0df826e9a9b06fc0f0467d8cfa1a1a6a5c1450866057241dc427107534ee2138d3b0e0135262dc86029a8f33643724d45887e148c1964d438b5a173a6a0c5ad0bf1023604680229a7f12943014d3d819e0d3a237c46f0d552f3e2818bce9a771b9c606883a883b0a9420e4d398b5a304269bc555135d34d621084549a67154c1a34d31828e0a1c2ef8bfa9a5f170c2e74d2d8dbe1acc1554d2b976e0aaa694cc1d085617e2458c50d1161349e0cc84c50012068a692c6b50cdd348e25782c28d93134c1fa85c3060a0b2c2a1833f1a3e1b22690c14302c917d639a85f498fb31f42e54cd38bb21b6a3a4c6c90e92334a68fc6f30ba133ee5d886c519f6058a68ec3ef0b5a195a68dcba908ad34663968d17988a115a68ac085014d344e37985ce9a2317b430f4d0f859a0d1a686c6f30d722e52674c50d19d20c7228ac51f0a29342e18286da9a130f5c1f2813e858301141604d0785961ce2628c42107d60d7c1548c50819b05cc065c0cb019a008a682c5e704ee1822681c5570e093406090816299ff12dc5e64cfd8d961baa67dc3cd068133e61aa873899ef0b341c74cf584fe1862679c27f0a7a187a678c4fd0a6933be15385a7188d33b61f0834e99d701141614c73867e31cc3074ce9880e17d2673c08f066533962eb8cdb8b86336a671c5ed0c3133761e785ce99b7150c3074cd3867e101c3074cd188121842389c3f70e2532a62eb85c30c1d329e0a681728d6f1adc1d34c9d8b861842488c5a712213266166834898db170c6364c9585960d02649c0c9069531be21085ad01162eb65d683a698c7109c22b81430dca2ec40b14c59984a115a628c3a917561c7637384548c5b0cfc2bc862d0e3930e62e18c358bae1842616c419069d305625982c2982731f41d34bdf97be2e4a605c30506812ff6096810897db189c36f4beb89520b0a5e0c43318652e565ca85ca973b18843254b9587960b82556c3cb0ba11d162f086168e730c1419f47338d8a0cfa398c31d080e17ea394c543067d1c9e0858c4c807700ec01f83b08e43042c1da4713886a117a388c44118b11c362208c388cbb100432e4705889630520c8c4a303211c062208c6e8deb06045f546ef83562ab20c2c18517810c060d783008d5305fc37a4167888e059a0cdc1810335116e220845a846306141184233830a08ca117c185045d06f60c181bc8377060c0dd42ab853e0aaa156c29f05590abe14f82ae832705fc0c9434188860d021d5c39507550e9e1ca83a688b3110422c4611888a18420b1c44702c505a622381688c271114309460f888a183a19fc443067d0d0e2218342831f05fc0c746998d521a6236ec6ef0db9196637786588d7b1bbc35e40078e42001a319c7210c651ab639986ac8ccf1ccc33346f78e661c12379c7290e4d188e39c86228d7f1ce435f46db8e8a1b6a34ac7450d291a6e34d87128dc71a6c38046b58d361ad2323c6e30c8d18d637186348c9f1c44327446f8e6211ba310c7310c411b86398870c8c871cc4321446f8de611ba36fc6f708dd102e370840a8dbb1b7c20546db8db6102a311c6dd0815001e3118006967f12ec0cfc181033d114e220845282cb111c0b2445588821152158c3f908760ac230ac4450c29266e226899a9377112463149b9880233724dac5e1194d26ce2268c0a8d1f00d434749b183062fb24d7c44d17390afe15082be858b0a8416245a5873e1692084c3a1021106660c38198834706240d1446588921192231c44908c51186224846088bf112422f43b787360eda1d8c39b07610ed61cd83b485830a8416042c385420b0a1a4c44b0691119e22484668393062c0e4434b88960d2a1a3c44b068d0d36225834c869f112c1a7461f889a187a30bc44d0c2d186e226861a847b063411e4171889e) (q (ReplayFast.packedGroup 6 0x220a6f7c4cf05fd37b628485a70c11322664485cc9267134c68f49198502273a3bbc9190eee24ca482c42f1ad2323414c429b850a0a6c1df89049347051c4d14cc3998617426efc21712a5376e1428c050812307a14dc5c3050a0a6c427869d081233626d8c50d094136965d88c2302ce102464e4da38b862782554c2a3073a0f9a456caa909b222b24d4c09d0142008a08cc3fb023226a2656c35306be23ba609c3ef182531be5fa84a51bfd2a8e11a8109824e0422547c12b00c10f561ea8cac911701dc5518a8e8eef0a04637477585fe0be42548bcc8e67015401c80788e370d8c1ab888a8e2b0e5421486228d6f1dd43bb802287771dbc3b6802280d7150c035857d07761ccc38a406b8b861c6a034c6b705c10006034800100d517362e683bd0ba5304e60985d299a7051c66947838f061e140114d83888e2164430886710d635a42ec8147060a358a6afc28110b135660958071027d05c61448d8282df05bc0b884111abd30662e18285183132661b68c9898e7170c2ef854318e516de2f086190db20f5c2db4d458506232a699c42f0b5a0aa461986d7074d242e1d785f70b4e0a9c2e9890b05c132ce1b8846107aa0f641a4841902d5323e2148d5898df0a0c4964c17835a36c25fdc42f1ad1240e2818902834306240d04a51949a2942527c35d149d2fde0d88dba978b0fac6374b7f8286305a591c4bf1b4906460448b2282ff05fc0c845f787ee17da5bec5df05063272598c5e704ee31c24d6c2371359091611682670372079c12281e48617175c1428bfa85ab0d341a582d506152ca622983650dd61c642bf4b259762111c2ec86d1028e0f1436d4ab78b86323a559c14d02d52a8e23f847709d626dc2734aa18b5a2e32542c37915092a7615083fb023e0ec254dc6d7094129c65be8b410ad22dfa3fbc7f7102926de1c28a848ddf26dc53886ef164a06c45594a8f85420a8c20082fc850f0a1c3088a8b879e0592400c37f15111fce400835506be1fca400c80106b21fc2544c2a1054a3512542c2a1054601dc20082f895070a84152843f0a460cca32ec4010cb929f615282a31a6529de292827b0c0529c64db8ab71652069c59849b3884232cc69a4903839e14d2403c8070ffe0aa440945ff9b5a14c427f8616849309d40df81e3049209a22fbc4350761153613a81bf032e0782250c5f7080617fa20ac3ff136502ae00980aa858f011425782c6882715442a6848c8603256426c89d084db06340c582708497014c5e2423383020c0208ac59f022903ae11989030892113c0758a7c846729c41258def0465092e25084150826092c120826d03fe09c2119c4a104be08ca538c4a104be29c4119ca990466092c1268a83006629da538cddb150a2a240d281ab035a2a0c5388e0715411286226844f05221282539c0431b4512862508a7281d703ac0be4a81895629d602181988943377c226844f0522093c11f824d0496376c5408a7515162a6c01981070942064c335864f04fa052c0884a8d8366254a539cddf151d240e5398a7d1bda2a2409c8a71004a240c54c824b15061134227829103e6097c54281a70465240e539813914e2009454e8e0b12062a64119c24b049a08fc1278a8314ee2a34551859f020e12841198bf71725382e54e8ddf153204e453884150826092c11f8a8304e6069c0f68a849bdb2a646ed824b1bda254a704c6330cfd1b361fa86cc9c0f12ac702c03d0331380e31a866c9c0313a46ffc47b0a6937f632180ba9bf7163c1154df9882a104c6a74df78992068a6fac2f300f1068623f81a1004537ce26281a29be3068c1084ddb9bb62a626f7ca891bdb29f45418139036229c26edc2751bb6377e6ef844d089e37ae48d89e1050e26f26edc2751bb537a633283351361379e26280570345379627a81bc9bc72fdc0c945fd89e2144a294c3390a5113ee33e821e89f313e427d8d630bf9378616b83889bbf113c6ef8919850a0a0c48c4ddf889a113c4e78281125937766b08092921b175c5fd4903889a113c4868903050e25d2486c44d089e0a04141890c9bb72a74226844f05211a462cf8691046137660278dc49baf020c0de4dd589ee06f26e9c56d1ba312e426f4dcf80a637126e6c0530335372e029819e9b9319946e3c6750335371625e819e9b87147424641598286109c0ac4d3587d634d26e0c6e30cf136ce0418db3043136fe017818e88c70ffc2314dbd80620aac5db80949b7700a45c9471d89721c726dac07f1b691c7624b871d1b7300bc5c94db785d22ef26dac4f7043a36ce33e81bc9b63014c25d8bc5843a2f140cf4daf88d211b42894d9b80ce18de35a863694c701fc0de49bb87fe05ec4dd4a578072034c6cd4a5194ae29441ac8a62949b0d8c5264a4f86ae0d6c5274a4d86ba0d945264a5786aa0d7c52b4dad89fa14c26d5c2ed095200fc162465d80ee197409f84e307c62f3417c4d9787e2365a6d4c3f108b530c61dd83cd08aa30c40b24d0d87ea134c686433f8e961d343658c45067e0eec22a411d87f601cc08e813e9853109c61484569b4f00fc25482ed05852c6628184b103aa14d2579cb1915e615cc5894b2383a6010c05747738efa134c3b94ab18e321baa007c00f003a029a555c4af0966180a554c8e109aa229a366c35f0d9922b645684d3114d26de4db81b3035a06dc55449b7936e) (ReplayFast.packedGroup 6 0x2452019c3ef1a85009e72780330222046401383ff08ce0dec01d4027822200cc0138119916e16b42158396804f04440198027105100ee088803b022204640a3828111820ffc21a811f0bee0ebc2598e2b027e048460241198066044445b4027804e00ee29b88c0804f0e0c4dd8027007610bc4f741118066044408c85ad048e09661ff8e52823300cc08883ff1ca6119c1bd811910c5095e32d87410ca61a545d88433028608be14085d918662c94368826502ce098c2fd85a909e6048c041860a822310cc08889bb04ae16b4117425787fe26ec431811f189a169c4dd8247886608be1cb8858822310cc088839507de16b4117824710be360c42c83031a662172123c24704ae143432c84a112ae1cec26a8e2284af10cc12b424788660e5c4e4422f82220e542198351045e219c42f824706d6360a123c5ad09a22172117c3510b5a10cc1c18371045e091c12bc3971381091e2d684d1137e1eec3de832113c508be1f789e9139234cc4f941118222218c29b811988660ffc21a811f0bee0ebc25985a70b6a38ac08c823d049e0e5c5364111886600ec29b89c513de1964501403b87060dc401389c513de280c4f286bd13f1009e1ff8435023e38b41d784ed001a00ec6cc85b5047a093c01340338afe00cc69b88ca8067395c2a9857f074616b412f8717117a23142868b0116360964123825715ba2be45748033020e08bc31481108aff395c1ff8553028615fc2d784668c5b0a9c60945af8e561d0a2bfc3a30b5a0fbc32b810b021a043c12f862d0b5e16b421583a307fe15fc03b83d505f235bc15384cf182518b61d185ad07de195c086810f0c591cae13a8b048e2f386c2398275160518b612f857f070616be2d78b0304ea21122d7ce1b0486094c1278af715ce2c0411785af0cca1aa22bfc25f09da15fc5818b1504ea212a2bfce1b0486094c1278af715ce2c04117849d1bc5154e72b8ad90aa634dc504455395b215fc2a98a648aff0ffc4f78a030a1a218c2bf8461161a10341b083570e5627922bfc9ef1406218c286835107060dc44f289f907ea134c18282cb0c5a14f41458d110b8224cc38b857e95b3097c08f8537086a0ffc2fb83af096638ac127824314d92a96145845c804f2bdc5528ad915ce2bfc0838027092e06d40898be9172529b657b8aa515b206140838027133f19443494905885616b460c4855981a30740ae84a1011e21522a9cb0514da09d44cf445d84ea35da097c12f01510dbe22e855306de1034207834707c2185a32cc43302860a044828d69042a1cd439f8bb10cb2059c733c15d0166023c07f457f8afe0e0c4848b0d081a0d5c395c72b13f115fe2bf8371161a0d844f24b0d95fa399c586457f8afe0d841ab8a528aff2794269857f042e2572683c3531a0d245648a86d09ccf09d42394e6587e6396a731c42b1c4939862158c329cbf02940814e5d821634ea604c5c1138e0fcc6048e5b884a115a6aac3f31aa9396637985cc9caf10dc2314cdd877e3372662ccc51809182e118860b0379347e1e78d1e8e6310bc3984c87990e057257ac3850b392a9e57a8aa703622baa662c6a1077e3312677c4d307ea1bcc67783cb18cd3956085813e9ca70e1c2334e5186c21342727c5c3050a175c60f4e4d8a1a23e2725c077044626a40814d8f837e363a724c5d50c31391e14082969c6b170c6664c0b86aa302a661c50d19851af628683f509a61af2035c305042e01aa35ec6bd1ad1323626a84d312d52e7e1548b9489a310a415484d309a12e561f78429074d1b7e35382968dab0f340b246c3842e13544d146bb895e0afa268c3f509a117d62e086d28a8316e42d9848c8a7f051c140853f077e301229fc281028e0a5c6028cc50d4113461d386d517561aec3928b94877313542e64397850230cc64682968607051c1408c330e6a2ec45928303173e059a190c3570a1a0c142178447028e176461985f50e6a1cfc39d83b907820f0c1cb83990d8a38d436186f30b960d042a0853f063a0c8426880b5016e1b7c018862698730a1461c4cc58de63372482c28112091cf615382e08d7b0b2c18283610e6a1cfc39e86c50d861af438c8341064233142bf80b3011e018c10a80f89a6f0a2c69b4d5187ee2f9a1fec3fd059a0dac17c4be3832e078a31dc2a317c518c631d863099df1bcc35c85d319de0b8222ec55306de354422e845e9c8b0f043114b9f81662e7a721c3710a6d139625284e49c8315541084e3f860a1c5271ec28514211336119804f099938ee14089c69c1f17847078cde9c7316e42d98c369c6f0db45d04e35860a1b1436d83c10e71132e26581a29c3f11c470f4e3388fe12242e48aa8890311dc23f84e488f311e424084e69b0301dc6c04cff809633fa555caab057d25564cd89549c630bcc2764e2f8b461722716c3f717ce30542fb4e2b85d200ec1614e298a060722713c187031607825f5c2e717d538961f78c849c471bcc2e94e218a0614c270fc47b0a6129d625a81d914e938760ed84729c37386c70b45f58bb2334c2fa4e1b88ea120c2984cd3888e334a52cc3ef07ea296270cc3551b390c3e18786da838b07141374e17895a16fa649c3730aae324a70ac1bf041d384e5d38c329c23145c2464e0f8a2a181a706c355147133de17e8cf705f52eb61af82a9175a1152705c34b069e0b341c94e0786be)))) (q (q (ReplayFast.packedGroup 6 0x22b446d806b11b90ac62ff82b08a6f01dc1c28cb7044e14dc08180bf018632d4657414f822e053a29bc077196e030c1138385020614dc72580a1022e197239ec143080201dc65b82271b0202cc047816302b2048472a472f850a232a08cc3f30231083611181bf04191cae1118d4c8ce332041d741198d3a1a946118c45023114fe6348184856319c429f89c700ee230c14081470802301414b81210d3e1a8409f8c0d0de6042c6208cdd085a10c42d38a01056227c2392c69f181a329229fc67107e61c94395803b0e5e1084211853e8e5f34c4465453f8a7e320c2d388f7056223b2395c1610522273c1428b088e4b061439283f318d200ec140814711821084349472580ee1c944e08987044614da392c40100ee1c940858d3b116d1c961f9842308ae1b945d881850bc2342409f8cdf02421c940b28143116d1c961f9842308ae1bac38c827f0c3e27244ab853d06c618b238bc28512311b0610b84d505351af6558857c8d271c3414b467193ce0fcc4df803b1175196e21c8c6a8cb3050c60245bb8b763542328c5a71aa119360d58dd88c5b135410b857c8c5306340c582688bff32c40c2453786f2397a279c0b3053a085462444d19936093c61042598192340a0c2c02713be009c0c289bb13b2061429b84f3028609642d6842b004e022c5e286e7054e303460e8c4b09421424198837909a114de27981851376096401389d906fe050c2d6842b0a6e022a2a9c5d91a5114de5e286e7054e215212cc02713ae009c0c289bb04b2274421d83fb023e0ebc4ec85a707ea009c72d86e91cb213644ac4259823e19c20c2c02713a6154c0138259030a16b429b85ff1ca2276a29bc5ad07fe10bc1c1807713b6143429b83d51bde18a229bc3ef0b5a14da314c3d50c5a0be22ffc02713a114de0858a9b190906160c2802713ad096612c8552830b009c4e98553004e06141fa8537070627420c2c0270aa615fc29b8371070e0e0c1a8811f0bee0a9c4e885ff1a1a1b0439d81848bff10d41fb8a3912e60b2c26c890a8aff0fdc2d3811f17cd154e01389d9004e274c2a9857f004e17fc5908e1b163a14344ed45ff804e16b44eb457f8aa6009c4e983f31172396c2fa86e7175610941f984010afe042c64289d68beb0fcc21289d70b5a2eb44e845d3851626ba2dac21300b7016c0d145538bea174c01385b5145a14344b88b1d09aa387c2a944d189a22742256c4af095a311a2dac3f31cb61ba437984f30ba617d421980270bfe368c6338ccd12d616d44b645ff804e274c4ac850d09aa333458e8b170b8212942ff45f58bea174e279802713b20fcc72d86e90d721bcc01389d307f6047c4ac857f13a20d7c26c85d30ba2169c1e5873d076915fe3738c0d0dca2ec4219814300ee15fc09f80b31a01182e11189888beb009c4ed45b587e6396c3728c2312e625d41b18ce5161e0db44b745af870a0bfa2bfc385189603ea2a9cbf5162d13ce01388b889a313b458b839789a613644b9437b86f60d941ac8a6886f7296c1ae8a5286d716b432a42638b5a39420c2c42f19d104666ae8c9c804f009c08c860d02c20a1458482910e5626520a7c14f1545046613181850232009c4d1896509aa136450a8d6713d5098e10a81850502051c0138297180a1a7435083bf079e2ec437985d112ca059c10b84d9016628544358cbb13d5061608c8027143a061401389950606118a0c2c0271399046608c8027141d04660138a1d07e6061401d8118830b009c08c89cd0da6170438086e90de60fcc01385d11cba34244b284d913d601dc4354119804e232204fc09f01f500ee1408c28804f009c01d8c390e9a29ec6228e65118630e43a686610e8e307460685d7050a111c0a18b7f08660574429816502ce188c2d685fb005a01f409183130226193404b4111885616b4619403b804e04645088119004e06140a1803b0216047c68e8a008077009c08c81850076050c0888a010bea257c2d683ef0866322c2e78d7f054e1c943978509181a1a9c0ae829d011e0c6c432821713e2282c1bf83308223009c08c818500761f343e483fb0222071e2de81c684af331414b41c78da60a2c63b8243049e071c1344111875e0c0c4c7403b9c76271c0a185d904ae214c01d843302ba00b408883970d2616b432841858232009c4614119823206144e78b0504ea265a123cbb90a250616212824702860fcc72d86e7181a05740478d3b04c6046437886a70dd21bcc14e81850da608542e085cf0ba216b44ae821709b2280c4318d8113c90616016810b07e60e8c0c283fb0da617042e785d10b4e0ebc1da830317662a34572823f15cd06160c28321820e267a123c3f31cb61b9c5d58425048e042c08f8e251181091e123826307e6396c37486f30da617042e785ad1181091e13183f31cb61bc435386e90de6091a181c28b045d091e1fd829704fe1b4c2e085cf0b4e091a131c119004e098c4e285ad07e6396c3738c1d084a17e42ea86f10d4e0a5c6048cf484c7046445b8d3b021610941f98e5b0dce1bc435386e90de63074013829704fe098c2d38c091c9217e2131c3fb075e103c30c88590b8234242e8807712ae13644df4247875e22bc117c2751b1d04661f98e5b0dce30743728695176210940a3822e8223050c2ec825710a600ec2198e47072e1a742d486950462098a01dc105020e) (ReplayFast.packedGroup 6 0x373a556cbd70de92aae27a8dd695470c5416d82aa95370b9c15f446787fe119a546c3d900b92a2e262805c9513149c198405d97b2068c02e83e6950b0bb452c4a7b804e20d2537c013001601e2157c5690bf900d601a82ae94db159c2fe4a698b42168c12e45f181ce00e42f84a6585de13b2118c59f046127ae01589eb00cd19e633c868314b7067c00281bc94b312a427548dd82f6118a394c0dd029205aa23cc50d0866175c3948c5d0d8d04ae1b888dc818304ac0ba80c102d50abe0898479055d294e0d381b1166528d656082dd16b9220e2bb82df110527e62b68573171d27b670f8bf491cf1084211842711cd27ae701817e93cb3034373845893c70fcc63149cf975221224d1cc070b95267e4cf8b4d0ad62d1a4cfc56f0ada2e02080c12910ae05ac080814918f525f60268979804a019a4bbc49109760b7c2b884de92eb125411986ad855619ce356867292db0fec648484f92d630945be474b8bae0a140a1884f05320f3c3a5496b87e6116a328c433181a30744248c33021619424b2c08b174e2f024adc07d012d24ce2f08c3e923309e436c49158886108c68546018bc2180219dc3c10676188a46ec0c711ba05e4206841106920f8c0b5490b804a124418d890985ba0aaa47bc1470502059a0b4c28502d123b60a385df1732116a0b4cc23176205a2471c42508b11dde38b877691bb05e465943a787d60e9a456c3f314b121561f68c8e8e67034c39946c986ae1b2227cc4f509f10c2e212830a90a733b430e47e7884a384c72d4287828e308c5d885df050d1ef614285430e911dc61428a0888130a1462f416982ce05a420483c88abb15741a7474d851634423a5ccd90d391d265d88c230c2618542048a8a8e230a1434e86a50e22308c6228d5d07911cf629386d88e4b135c59446f98dca116236cc1bf0446079a358c2a505420cca32ec5d70bf517fe1bc8c9e86cf2e940fe83668a8b10942108a6e816b02d42a28bec883b2e546f6831c873b0e7420e453f90e20d9443c4369884a30021a5c0c906d20c1e183834a8a6f17642128e5b09a32e9c2fd44798c9e1ac21d3c421074d0fd61bb8596875716a437c4367860e0d9c68742b585161b6212cc2271ad90616169870482b30b3412c409f92ca135450a40638cba26ec03189d9030a31a404f83f500c605642ff8143084e115c37386e9181a1bcc35c8c8107ea0b5c27683970ba217341e589d713b60d9439e82e082b3018c0c2865d09a2368c291809f07ea10fc3a585fe8243109c68d815881f731f41d5409f8cba26ec03189d90bfe050c39280770cba0de429b806307e6109c22b86e50dce2ec4606809f0216056404780fb0166058c1e7874c813f01dc200812706f22a146ac813f07aa048417f82f902c611e415a80b3013e008a29bc725080201dc0c2865d06fe2a24291853f1376018c093874909a21dc43f385368ee3018c6d181850cba10fc1f9874b884e1d2c22b8d050dd2169c68944d18bc213423a4c725080201dc09381850cba0dfc544853f00c61dc429b465d80c606143de885307ea1974516843907fe105432d8461146a28bc1a883710b8628ac165854312661d2232ec65d07fe214c0c28415087211841a8837100c622b442a89e0915b19740c280630cb6276a429c063030a197421c885290ab1b244ea485392122742425c2231b191ef6228865c8f77356c273472f86c6383232ec06313b217fc213872f07ea115c37486b90de60b5c0c28c6900c6274c1af895909b22ab432e473d874a2b6a397c06313b217fc21380630e5e1c946d1873d0e9b1d344ed473d884e0fcc22b86e7181a1b945d8873c8e97278461789bc8e5f17fc392872f00c61d2c4ec4127824e045c09f474b830a17840a1806307e6109c22b86e517621b143a589db00c61d3666689588e9717041e783cb02ca274c13f861f0e8714f42af8cf913a91cbe03b818518d20e1466f840107c2342408d87748e4b018c4e8472384f6262236ac5a71a5d0ede1d783b707f22ef2365c5c119e519862578bcc8cbb274465f89d68bff018c45c42e3983e1c9414b429b86ca116a035c2070b2d018e14d806300d60b8c269896085c701ac16b8cab05370a6c031806b05c60612279c3b1182a0eba171c5e705ae31a413b84d112ba2aac6b2895a8537061432d806312be0a6c031806b07ea00ec4ab429b80c6229208ac2cb1b521b943628cf880c7018c03584d905ae32aa031c06b07ea136414d8143091e061432d806b07ea136414d8143022a38f4213870100c6089c37286e70dd22ec460686f30ba20f3c733816280c70d4414d814300d613641fa84270e021b9437386e90de22ec460686f30d721a9c2e883cf0796058c03182e2891f13cc14b429b80d6123c08a84d911960a6c10b88c4891f061403581150cb61cbc46184d907ea123c46544f3980a347c350448f8b860ac42e884031a310ac62e18722822b061408a806b0bc2136416b8b17133613ac69f827b029504560c2806b09b20b5c2f085f3162e266c275848f1a7e12a425584a716162bac5908037049a08fc56f8afb020e0e9408a406380c613ca035c2b1030a26ec20a865b087224241ff846106a20dc403581430cba10e4484865b082a17fa32ec97d12f225dc4bd85c3050a150c30a874b0e9a1b2c33086d50e7117fe4f686c113d101ae47188a711c2)) (q (ReplayFast.packedGroup 6 0xa843b187650caa0dac2d38d9110c52a261ac825f05421f04400837f142e09f45b04a79851e03141094a1786fe02945444a1588762a72509c12914170ffc71942938bf23074149432f889a10e42f08ca102a5029e197832d0a5e029a501c3eb175927f63728e18812f17642198d4b109217ec016807f012e27ce5df8de48f070044010801f00321e0a48ac355122a1b9447149e98022008400f8019077527262f389a5889e05341ce4991886a2a723e7c3fb0f9d25860858145084e303a493c5211c21102e278840a922f2d7418d8acc9213072c70248c589ea298a433c27f15b9215672d83bd1869214e0b58419189d213e4d2884e8b6f0a2c2db484f932a0ffc66b47d389a62c4a3e8c5c305c5184e2ef86128f9f047c1da4749825205d462b473f88ae0efc36846458c8a3762387cb0d10c519761ab850d0bae19742a187390e691c2e2d3896c8d37358c5fd4663825203140b5464998e639143a346139806184a322cbe51b7500761b88466802f005c00e80d115d501a61f682a906a60b2c03446278c4e06f2310c02b1211152e2a5850682a7007c0108153073914ce25285810a6514ee27e85850a6913761938bea86470114191441d895233aa205c567097a0ce405d85490d361922204c1830106013431044078dc215221e4c25f04790ebe042870a8753163c5f943a78976137218ec03f1a450c2e0bd8062850f0a143a441718e8e197c2ef83c90da1046608c885482d30a141438c3a82cb09fc6154121887e14bc20541198d9e1b1468341059aea214a009c013015102d60a1830a80e7198c14b40518ca6303461186e70c220ef422b400790ce0ebc50b80511392177c4628145000e282c0398351083a276c1d78a17000e282c039886706e227f41c189e9137627cc0bd88c500a227242ef82830fa61f3c493829114f20412028c86700a2249c0038a0b02f6018c5094051800e31545054007875e285c039835113b6231421384590dca001c0598169124e03144334007918a276c1d78a1710ce01444e48119124e0a140a1800706162852028c3af142e276c0398351109e284a003cc6914060fac43383af142e276c462842700e60d4422c86e90de61b9c5d586bf0dca2ec43e987cf0bce09dc08c8927028605a420481650e92014420385dd0bb60f3c0918007021e284c09085cb074e12e424a853b016a1c3c2a441218b4e0e943028603087e142418e89f2800f0fac2138c1b02420ea4018807d093e02d400386450175046609481751565028e0948289194d01ce43388c513b61cfc5058427075e285c039892702ea284c34c8171139101ce46289db0e7e282c1d78a170fa21f541428143185e0c2c4e48a15029e31a413b8a0301161b940b48749016614f403982d513fa0ce45b040738e7e282c46289db075e285c0a1830b142a245c1428c691406022c3728169016601cc05180fd1426085408c4917875e285c4ed873f141623140a1830b142a30bc4e4827713e6264448b819501421caa48bc8c50286276c39f8a0b075e285c1858a1518d2280c04582850dca1d2429e8169016630bc4e48277029e1f443ea82d513fa0d545b0473f90ce119e0bd84668ddb050c142815d0ca62ec46118d21079e30d21d7c9db10ce231439f8a0b084e0ebc37689c9028a245c085815b181a1b9c3808a12922f26e44f483f102ea04a44628c3d18511ca6094817510ae1ca463d473f91da0eba36ec5d9072a16b436e873f1cc110764dd89f3025627f4182844302ee04a446e8d951ad6104450189e902d61c5416580b30d8e0d021d7c867124e276c1d78a0b02f610540138a12875f276c20e8927075e245c13f8ce315f1245e61589da875f280c4ed841d118a249c0a18a130e021b945d883af0da205944e4827f19c50ebe1fd83cf075d1076493841d1406284c2e083d713b60ebe1f988c50e022c9437489c90de6173c2d3891716660eba48bce5d1189107650985c1083a285473286e90de600ca20ec9270bc2284c1f985c107c20f5c462842710ce276c38086e70dd21afc5d586f3164a272413b89170ba2258426784d913d20bf417f89a7054e0d441bc89fd13e60c1420e8b338606264248bc07713d2245c4b04b25918a0fcc01d4b1d8a0e15020b8c0c502e11eee25587ba921312544844b1b829a17b4146826e94b712f427b8a5a962f19d419a819d08da1bd226ec19f1b82137258ac52508152c3e252853087c70a3c067861f082e106c1a783e302e52c3621585ad18f12c2e13b8c5a96130a044e54b03805e2c0627a807f01322bfe5df81bc84e706340c5827285c30c742b282e095f7009c41e4af98502272257bc2dd1b792bae0c4818b0421255614281430bae307c1e78c048233046414c41c58b5a2f0436b8e6280eb17844aa407180e201d401181510389147e28f8d488ddb05d43764ae982ee119a573c13b02620f9a572c49d1b711ce63628c230e720f2c3074adf86c61162135c5d904d51c360a6870c95bb0fcc63648f7877a345a476c1770e2304a465e84628e1b0a245d1469987e631645be46638d3a1c443868c23077a3342311c8ed050e1b92205c5e704f2181a082c281060a10c40a184470db6102c31186530cc61a64363815d188223dc36882651a0e00b40488105016e26c4313c6270d012b6e1aa8d9d122a1b9256cc29f1a592ac610d86890c4a) (q (ReplayFast.packedGroup 6 0x5dc2314231820e00b419082308ecf31ec09f416d825205dc0b645f984162cd20adc4330baa103c6068c1d02b624442fc46a58bbe0a0c14b8c1f11ee1a923b2c4a91535091e123809a8ec315a4278831b0a251d7e13a89888d231a4433f47398d661c2437f8daf09bd1cde01f86608e5b125c0d484bb09bd1b362b7821c8d8f161c6bc446585ba119235bc04d00cd1ac63e58bec8d2713dc6ec8bc30379102e029807d0815188e6128ca88c1f16b45cf45eb8b1635e21e3c3e515190ad62f682b486770f1c19d4465805625d2214c03708c901a621480688a9717ac2a545bf89362a8a2a9c423140515160ea8bce8a6713f429940278be6009a242c1d91501077e0ef8a72890329f405340fb87de03ea14dc3f1053511fe01c8d1488cb128c692817e88b70114163832b175e348a22ac49d1725113e1aa888c87d312746dd43e395e60f8c2b4856d16210f8e578856515dd0f0e06e8836877b250c49d85ad12810ec623a899c851b218c0a28427051a248c199c2810d250a36670812d1411025e34a8c0d183a09945fd809682ab157c094828f019e0f8c0b983e11859029e0aa87db0fb227a4053828d06661ee405a87dd0bda0a2c30d86d30b82109c2aa8007199a1e3a146c7cd0fb20a34053431f8b4e16b43e7886282ab055419985f3063e0dee427832d88722c5218fc7cd0f3e0ccc0aa87d90f860c7c13b85250eba1f0436c8c69136e023c3e286cd0f7d0c7e400875c85970e142754155814e1f640aa87cd051b0c2c3ae4155800e05543ec83330f861f743dc828b135e14f41f9835d08b61bac38c862d0f1d055605387d907e61f0c3ea835d08b61b943de87b8814f1e0c2278129014e282c0aa87cc814f1e0c0538155051a0fa43e640a78f0604a40aa844f014e121423b87df07fe2aa43d7846482ab05543c1429382520b2a0aac33305260554227812907f638ca149c293134a17544e487db0f8a34e43ec429382aa1f641bd8293065a0c7c3c0432d865a0c7c408432d8e021b9c60e832d051208bc3d4432d8b5a1cda18fc5d70aa63042149c48908ee16fc1498b2102ea1d9a0aac32d0f3d046668386c70d7e10c418284430552046438a8155063d059e0a18166873b0fc468386c513f90cfe2118305067e1ce430786e5077a11521c8c2791af90dee386879e8667029c3d8432f814a14bc48c432d8bda2694146822e85c3177c66d4293902616b441041c98b5a0a4a053c0a711161d72096c17502521512053c3c3025a0cb4053843d03920b8440b87fb07e20a841fd877f0762109c08587ab05350b861e1812d065a029c0e4843d05420fec62385a705c20cbc2e684d30f7d0cbe0088021003e00643968c450e020eea170c12d0f99072621e881b102a0a841fd877d12c20ec2053c12d0786029c40483890fb2120415081c90ff2203440182a916ee13643cc41c9825a0f0c053880907121f6424087bf0542134c5bb87c105521f12053c3c30fb212043e1848508fe0b843fa880d09a6029c2b0832f1025029e3dc812d065a0f0c3ec843f05c2202c1bd880d0666113c3fa84d304be0a8400882a50042007c00c860d0bc2029c1ce86b702821c0421386e70dd6303438c815d0392339a199c80b04be1e241408623102611343b242e18f7e04b43dc83c3065a1f6445687c305c21ac4210835908aa1b9437587190ebe029c3be8c2316fa1f0c1ac843f04be0a8415284d303920ccc052876a8393121400f85090a5e2ca42bc81c9042a14f453c87ac814f10fc1508011054a007c1c880a68ebf1ee409687d90f861ac41ac88ad08aa1bc43538e470ed11ac6096877a85c30cb409682e08a8b0a3c6b8432f8a862e2a170c7cd028a10fc3e183591366023c358852f0f3d0b2e0ba8d70822b0d7469a86e90d721b9c35f842107e20b2c18282a905c20452196c12d078612043e1832d065e1d7c40b87fb0a8a207c407835d1b2e1b9c6068c1d18661d8426b879a8ec30a845bd83a510921dfa3afc48908ee04b41e1832d0b7e12043af87f710322a84405475f891211dc09687c307860cb419785bf09020a843af87fd1022134c5bd8b8d074a2b8c1268b628ebf1f0c1e1812d065a0cbc1ae88ad084a11543738c1d1866154e2d687c4865f1fe440d8815103a20341ac8d350b5a154c373432d800e1f0c15082a5065e205c3fd881f06ba365c2ec84250dce30745fd85fb100a14243d3843b0d620cb40528390865f0cbc50a814509021f0c1c48809153e2e043fb84d30ffa1fc42ec8914865f120454e843b0ef61dcc3f98389170104b61e18481025a001c12f848908ee0cbc4c885bf0ebe1f6234dc5d908860c1434d475f8f7e134c3af8aa10f891d7e12f832f0fb504b61e1812d103611943c5830b0ec104b609687d888cb1124509412d890a0f0c23f856109021f0c232875f0a8604b40bd830b0fa61e1a3afc78d06161d9a232c485078611fc2b084810f860a843af87ff09a62dec3b3817908ca3654403475f8a8604b40bc8b1e825b150c096875e87870f0c3b1875c8ecb17840a94763870e119a308c5f3109d0f0e3df87b90f861f341f8876313d205141e187dd0fb20a84308827f136a1f6c32a836b0b4e1f3c3e2461187e230a21e1ce190dca308c2ef82830c220f0c56d47638f821f0c3e68a8906b20fc44f48145084e116c3738c0d18820574085808f1506) (ReplayFast.packedGroup 6 0x1a7c0e3ce47107905c60b8817b10b105c60bd89910eb210d40e3896c80a301440b8465b8b8a3352244c43506410146434805102d710d446e4169849a093c6a840978866050c1428b7f0bae169c6a8810b17fd0146506886902d231a40b4816b125212240288799084e025c39f8a190f96115c1df86d10d2e197a244c051139505a6028816888ef0fec08f896d054a090c5fe40b5860a196a028c05102e231a437680b51419014650d8d3700a10a96094817510ae1d9a0b8c097140901ce23b848905490146028817114361ffc506842700e624a205ac929016a2862028c171012e04046348a0d0dda286c4e58051143105ae09480c502ea05ac58284110e2b093c4b646ed8e9221a20b8c1710fe2283421389cb066624a20b8ca0d05161b4c4d780070b8a025c080811f18d20fec3eb8a190e7a05c42de8c4d13e91a960bd8e428ce309ec5ab46638b4e1c9a32ec3f108ad16d60df85b48cb70d4c64a4171884e05c2222c73d0e9906360c6845d0f3909ce0a6828904e603321a1c355088a0d0a028c5d7084e0a0c3e5805110aa1a5c3a3461388220504338445982ea198a222ccfd08b10c460d58b3482e30d8c22c86e7181a1afc60e8db10b4e14342fd8731194a0a9c3904169812e0a32095c027140104661488b56812f046443486a502f626ec4038285028605842228097085a04ac1488169070e196c58389cb13ea28642ef81710dda0c4438a4169900e04ac4e587f502d104ae352817b029e04ac1c382270cb6201c21687d914321f5c376808f132603fc230c27510090dc60538d8882571a940bd88070fea1d2c50c87fd1325046640588690d4a0ffc0bd865d02320e1c32d84611992254208cc65d0d4a05ec4dd83ff100e04ac498894b129e25442ef8439198211844a4835106e204644a6412b8d4a201c095829304fe001c4e587f50c2627fa32ec6a502f60ffc403842d0cba0e1c23084110cc624a232ec17b0cba332446e480b8d4a3154494465d9376252c4a7865d003a2532221c4431a1520262088c608feb1fd400347ff850a24a2352c8690d4a283440387ff12511a965068807085a1d2435289ca900f025c50d43918a4a0e42402c0c31b1226a40ca872a90070d7c65f46d98a4e1b62152c413054a34f40534801837e09d40ca81e28c27150c30947ff850a30aa08cc54302311f062f987c08ffb09e41118aec8ff705341448d4e8ff3033c05144e983de2cda1f5c4a909d1025e1f58097082a05ec43447f784f6213a3edc84f04f61f6c49940978fee28641f58097000e1d8c434409793961fc43cc87f5012d1fde4c983eb04ea34dc003886902f6088c57687f5842e258a3f9c52d1b8516ce2d989ac8a9b38e458e43eb90d210b43f88993141a0fac22b86e7181a088c2a68799185515362f6828b0ab609d455281bf0c5208dc137814102ba023c2a6873d0b6b16d470a47f1825a21a23edc5b91c721f6c30347df895e0bea3edc7450a3631da3cac03914de02a23c9c1b512a51dc609c8b048e7b157c0538c3686f710440b540978bb2051414c869d012e1a7a170c2750e7905b6190841102d9040e2f9837a8203001c502810302021dc462a8922852b0a2c4d78e391615040608189d710c61dc44e289bb13de10c40bd81450202248c094812d018a0a4c6ab816b04fe104466082950d3a1a8461186f316fa319c52e4101937627bc0bd8215042e241c3ca8793025a04ac0628101130225fc1a882e08ee30c2c43141038206218c14687491245040e4eb81030fb61dc450047db851a17b450083630d9625723e0c70d109d0b862ef844505c10a364e2828d14011cf611187c08d2f1a5c39e4013924e1662004c00900251f56705838e8fa7103420b86048207280401388c080d70dfc11480a502ea040c09b852706fe08a450b8175137201aa013c28d004d1cfe3298c0d17621b9c39f406b8fa6040c07f8dab00d51f4e5dd81e48f971b943738695181a1cf660e8230851b0a344eb40279182009c4e2432f86fe01b2013c02712461d24431402793de050c0b0842708a2275c19787cb0da617045028a070e02009c373817d181a0574047895d199a001c4c682750e791dc63b88ca314091f2e50480b5140d0cbe431832f13191f160be8b048f8712342968be28db3029436c47c1814a15346e186d88f7b0c9c0f5479b84ea06fc58d426b80ee1e6a118c26b178221241188d4a8c9307ac0f084ad1c410b8617083050c91153e1ff8177025204fa0c2c54f030906d65608b2d036a2d8a225c0a70f7a112c06381528f7f013c25d8d7a8f5b09c420c87ad02a11ef615287ac8f63131402d434785460a941a380a68f5f08d45ea45e38b3212fc2ce45b1887a178c2d886048f5b0a8c1a480a68827155c05384128f5714946c6401b888638fa006c01b001a02ba1b9c3850f550d261b983488f57356c275455b8ab6171c3a647a98036251a3d3c2fd07191e7e21d896c8f3710044d346cb8e021bac38c8427042e333431686cb184d1e6658489288667051c19945fd8aca17f23c6c49b00620aaa3c5c497036a2e4a3c4c04f034e019a3c3c4711bfd1e0e03f81a70d25133601284cc8f0312ac273477f814e361c2b0467d955619f410e4157884e27940ab477d828a10cc6438bc084c32d5c1308b548ee700dc5ef476b99122f023b4c8dd10b5118e2aa80068643))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c20c810d01f204443c740f98ab6179c0df8b9701f1044666683b90b82169c222852b17350436404810d12cd027e04b80a300e2001c0ae827f045e0a1408886d30b82028c32c86e90de601441f985d10b9e027c2d385ad12da0402088c12512cd01c603880970222377c1ee80a28223006c4894071812e057405186590dd21bcc02884270036020413f845d046e09d4314814f07e604442f686d3135e0f5c1f085c10abe1cf42e880a7032e133c277807105fa0bfc15984af10960e3a088c007120238d44964097812e05740978285132e32e405180970cb204bc0ae8285132e1ba4379805107e6006c04081110da60f5c1f085c10ba2133c08c895309b2262a097c231012f057413f814f01d6028c32c86e51846014400d808104ea117404b82250c5208dc0b28b0502fa04bc14287dd100a08d454a820d0aa204ec2e44165844a14940b2412f84fe09d43148b0502fa24ac3c2892d025e32a2118c01b121d05c6003821712010596124812282bb197c0514125842e0f72091c27910122e8a088c17d15f5028e08880a300a20a140a185c30102307c14b8ddb05c6095c20185dd0bb61a7434f83bf024604941438da5181a123c0ae8493097200b403e87c70d61052e111844d0aaa337c292851f0b320f5c1f283db06e60962088c11101460994634808100a2052c43287cd0f92257c4e386c3000e089c2aa8cdf0a2a09642cc8385133216e453b898e829702040288143051616cc65c82770c5204041f7842d10ca257c0a5800709aa0a7434f86a10d463034379871902ba174404785c10e9a111429e855f0afa15ec4fd835b0a120c644f385ff13e1044604080a302ca0994507808102e2271c1408111052d05c6040814b8ab60a2c4af814b042e118a0b2c081014628445078165138e0a0414c81118d3a1a7c34a8c0d183a04420b2c0810da617040288a0f0f921f3414e86a10de600cc5008165000e0ad463385bd13ce0adc3e741658516020411f411180a20444118414b842a16d44c7411980ee16ba07cc54d1a0902d61d2810081470204492801b8232006c05a8c69014601442138699138a05940b840b5814601442138699139a219c0b840a387a61d2432c86e7183a1b94362842700a221ac0a780a301661fe405387490252175c1b4831f1a82169c43183fb023e25b4626840f04e60ae442e8861016a217a00dc119052a006c22c8411052609fc04080510f461e9423b814b13562c344ca401b88b205240a08411052609fc062874902ea04a442b80510102088c3e687c9138e31ec23b85df16fa257c07c8a010e8e02941f789f10562006c26784d913f609ac4f34119865a01441bd812d02aa046466385e1000e21841ae86cb108104661bd828f02aa04b41a386590dce303437286c5084e04a4040805110b221ac430814506d604642ec8655051a217c2d383fb0886184c1e081730166302a1bdc65f04fe0a4c436434786f60d1a1e9c70d02950dee3a4879b10890d1e3a4886c865b099409682948547149c1fa429581022192132c081142108fe04b898e82a708fc5fe41198cb21b9c60684271882042c0288c1d0102044432a828d0b4e31fa086c5a70771025e2ad8555044a16d2040c051021a0c2c04085f3109e020413d8097021a054c142860d02c2046204bc15300a2043404b86c11081054e086816104ca020421c8449052a17840a985f30eb21f6a14ac265010217cc427810d02c20a4438b867101010996040886d0eba1d6414a4097812e001a127cb7905822b42086c10d0102043e21c88dc821b0204650883c812f020419686110103025c028830b0102025c4aa886a812f025c4958081012e315415189cc812f0204086809707a6248a086c081012e31541e982a313890206028824f010224ac087810d02df05e414780c502dd093e185810f810221aa086ca1d01030d1c028824f04ca0c2c02883ef028616b432b810d021e111c21683951abe21643ad87570bb20202132c051068e16b4127830b10da34dc003837b1081020608886dd0efa1cd40408bb10d2a3484132812509f2189a1bdc21706f5093e1a3824f0b6e26ec3b1812d0afd16de476883c8aff01442d6891f000e36c439d86f307722402244cd37000d0dee64b83b8849f0d1c02885ad125a05dc590824f16090d1e04b834686430dec190434790c61d8c08041718526216204bc051012e05c40a1830b1abe15fc12b4171886a1224081c8dd1079025e04b81710205025e04b805102060c2c436875d0eb216da081c347086a040c660883c82071c843938051068e040c41e86a512422474364891e8e43025c1a384350e7e2374390473f868e24b2393c347137620f2390c7530ea216da081c0070206025a1a3c7c1012d0cfe1aa833e85ab0d1c16a406d80e601b22fec4910bf90f4e1e980508bd7038c2f545298ad614a21eec9a100a10f1e1ee83c68ddb06bc4bb42a399060142039c2a300e51b56014878a8d2f0c6c3c6447f81a611fa2dfc02b0b7d197e651805089bb011426e46598e020142038c62900e11946185892a825f14f411a4097812e3652043c087025d08d622e8275037e08d440282128b93172402e4171850a01443e8829702e2196204bc0970ca105c608586a1077e354437986d4812f05c40bb817b107a025c436417182e219460bd886a82e305dc0bd81710ca2) (ReplayFast.packedGroup 6 0x2e4c0da84a90b122f2a1c5ca63166d0dee16b831c86e712c40ed8e0486d3160c6bc435b80620c5c695809a868f06dc37e86331ba6019c35b8b67065b013c191c5f915a50c8616b831d16ca12c40c38031054e2d8417d8317013618f431c8bb5066a0aac235849f16d2298c59b85031632075429c84e10f42150218ec03106361a5c5db809a8613076c15382fb0b1e31ba171c0f1001a11441718b630daa199433683350c7e2f7456985eb03de2d9c6ea8b3685c703c4049863d0cd236ec0d38bf116690b5618b8dbc85672cb4560803106361a5c21486b5034e190459a8bdd03ea2b4a151c0dd00f10a6616c82aa850b2cdc03f8dd4850337545b3424796ca126c59e8031001a11441c5824715a62f74320862b0ec2155c5b34247807a015403c423b81e62c12114c4bf0ea9057e5668025167a2cb40d884a302be026a0ddcb61004a0034228849b0636026c31e86390c822ed4321862b0c421d845b18b670b0e0e2419b834515a6013403e80ba830b0a145ab4171836e36d459b802505ba12546e987bf0dfe2cd431a897d04022b4a02cc05906c6381a0aec1fd15a5052e04d8bb914d903d62b18ac1001a114407a8b610b26162c5b18b6702960cdc1c5822901c62b4c03e815d16ba2ef43c9415d89220c6c57b414b89e22d8c25c8ac1001a052c5ae8bbd165a06d41f484070cc9052e27884b90922009418d82dd12161fbc35586b315b21b8438486ff0a8e143c26d85c3084a16a46aa40f5863203d4113888081eb0c642b1802505be0b6c5b18b5d0b122ef45b38b2d09e2127412340f180fe01f4140406f88a20e4c5b0831900b322241b28880801b20a40a588e900de03c459e815d001a016445580f503be2cb40d981a516c6379c59a40f5870a2d845b28af5062a369c5ae405981e22cf4037814b1582016445581df03622cb202ccac102ba20a4006838501e22cf4037814b02e2166445581b103562cb459a819104120904134400d82ba03c4037814b0ef223a43bd882902e2237c07a80e901a600e45b08cad030a06ec6918b5d05b22d8c25285810bde1c1416a8059001a075c493823b0f5906ee5b08b650b3a0c540dd4297895e33aa07acac1105201bc0a588df01ea09de16f82db16c606ee20e8b5c82bb03c459e806f029620a447c82b716c215d42bb856f16ca2d8c5b384a5179504ee56980d5160903d615b8b6081e3052c41480f1045222ca078c06f105203bc5b080e701ae052c4748a95153223e41b0835711be23bc64c840d082e106418480f103ba0ea419182fa81e3052c5b28607027501be0a588e910522b3407a815d00de22ac0788b3d037623e41c28b61062e2d746d38b630b3606b46fb8b34837722ac10b88d481e3057441480f1160903d6566814b02ba22cc414814b11d209dc5b080f5037605c213bc319062e2d9418e8b5c82bb052c566817111660a5c560414b90521d8c41482a3167a0a640a5815d198235ac1c1843501ca2d84566827711d6234410b88a882bb0a64414815d159a0394582415d85320a8c59e817103762d840ae82b511d62d942bb856f16c60acc5b3429990520a64160c17b1ad50ae62988b0f0fbd0ad618c857511d50a665608299159a20a41518b3d056a0ade0768b04856b1c4c5b082c116ba0b6c47085770ade15d45b18b6716ca0ace25f84e485330a640a542a390520a8c158c0f716090a8e233882884ef09dc18b8b650e6e2d720ddc1bf011e06ec0f080311b6e2d7214ec6b71c12354a14ccac102e20a5e01281bb84be06fc59b807f03762efc0494295811e2d940f5831b04910a062748ad284ef0c6418d8b6105d22d72139c1db036909ae569826583ea2cd20a5c61102950576389815d16c1096618c882e84af081c5694249977a2d720aec319062e05720b8c171118605dc582423f9172351445b4235946a2d8a118c129064108be5278a5506c229820b8c17111861d8c41441c983ee2cd20b8c171118610e40c6c8dd105105c60c6889d104623740bd8d6b086a05c20c6c8c3105205ec03188fd105205ec03188ff1052237420f801d02f6018c54988bd119e23cc0a3869a829711cc0a58b6482e3227c44b88a31136225413188a082cb16b4644415d96ca1aec5ae4159926e14344a1414b916a22c4427413b91f63934474412f8b86175c0e44125803610c42198a328233291c0318942822306ac593410d80362562051c6d70c1d021e1cd8086813f006c4ee409789b21daa040c01b0616216a038c01b1379014600d89da8077277c00dc01b00a2028c03883f3007608c200dc10d0446028c0388051012e0fcc040827b029600ec051801b02e20f72040c051014601c41f9803b00a2028c038810d012e19643738c1d084e0fcc00d890112560f7461485d902e209fc2fd85550a12020426784d90b2e0e1448e4071813e01c44ab8051021a088c04b80710146196437886a707ba0a5c10b827f000e15544da89cd0102133c26c81b7137e0564151838500ee270c4e083551595020604b80710146196437486f300a20fcc04085d10b9a17042d385ad0c3e0a34207896c821b0144051810d07e600ec00d883c821b01c442c409f80e2261a04bc01b00e2028c32c86f10d4e1ddc14b407180e2025c05180071bbe0f72038c15d00e20a140518659012e09fc37486f3084e014413a845d045e06340038237013e)) (q (ReplayFast.packedGroup 6 0x310c5b38ba1067223941b188f0831f010c037814b16c22b04006827711b60d8c470858f036a229a0a5cac1165a00a4037804301262b3407783c116ba128c17140ef80de010c2c8800d08a20ac41c940df8052377436a409381de0774056406f95822cf403780df159a024c5b0814b16c606dc2bb813b05ae0efc0dd414b81262d840a58ac100de037c566813b064205c65d98b5c82972b0403780df159a024c5b0813b004a010c258818703aa052c1908b370c722d7403f8335054233fc6ea8b670b0212fc6d685b1172d04ee5de8b5d062e0b6c46d409395822cf406f8acd004a01bc09d82d701262d8c0db824915822cf403780df159a009409d809316c606dc16b8827004a010c006845103aa052c1e98b370c722b4c03f833506d20a02049c2d706a22b340218509001a133c2c682e716322d7459b807f012618f431c8bb5066a298c6ea846b055a34d437587190af2001a09dcac1167a037c5668025008601bc2588bbd16ba04ec5b18a35092a0d1c31e814b083a2d9c2b6817082970754049807f166d04ee56680430b1a2c6459b807f012618e419a8dd502632f6c5b340df80de077c021406f967a2b0459681b101be0b5c0378acd077e19b46df406f958201bc06f8b3d05ae2cb40d88029031e19b431a813a81bf2b0406f8b6102622b3459e8b2d036200340a588db077e0d8c0ddc68d0439052e0d8800d06be22a2098c0df16c22b0413b88ba81bf0034228804300de037c5668ac1167a2cb40d88029048e063a06fcac1052e036456980df08062d8a06fc04d052e2d7459e8b2d03621634178838903ae0cdc0bf8b370cca020c6fe406f95822cf459681b11049010e0378b6100862b345b28319117902a606f8b0480df1dc405482b100dd03d61738bbc80df052c0218acd158200940548b6500de2b4c3a7882f06362d745d981cb04a209045ee8b3715c22d5431c8107081101be56080a900de2d8c07a81af04c903d607a82d716ca01bc5b184910152003422885eb16ce0bac37d86e1097215942788131071e0cdc2a4413192a6089405440f58152010c5668b65001a114407a839280df052c0548043159a2d940068a951532164c03782ef160a04c43dd414b80862b340548b65001a052c07a82b100dd052e0548043159a2d9416b814b05662d72054c043159a2d940068b3d03762d8418c82b50b3216740548da716ba126c1ad83590aae2392054c043159a2d9459e81bb16c20c6415a859901522b0407e820b166a06ac45441bb815206ec11d8ac084b3161c11441bb86a202a40218acd16ca2cf412c81bb05ae0c745ae82e716c606dc124c0ab07a62b4a0ddc043159a2d940dd824884b32b340128b65167a2cb40d88ae5048f19b431f8bdd15a602ae0708b048153010c5668b65015209645b040a981522b040218acd16ca0034228882703d636dc5ae837b048e0e4a054c043159a2d9459e802504b220bc4138b6106360a540f38b5d05ae0b9c5b18573092206dc3df8833166a080c2ca404396ca010c05480ef01ce2d8456080ab03b212145b182df17662d7417d831511b502a60218b65001a1dc403dc0ad03b22cb40e68b3708a22b040558b61020a0fa4332833504d602b40ec8b2d07d2199419a8675039a2cdc2f58b6714b60992021c77116ca2cf4560832303222cdc021807b056e0ec40d58b3504a609041288b6916aa2b8408380a915a61a4455540a9841602a21d8cb65167a2b041918191166e010c03d82b716c215d433e8ad30152082c59a804f07ba087416b86890d0a18cc19a806700063792054cb65167a2d842ba800d0b3223ac1aa80c911e101ee0068451015201ec0428ad3009a2aac3408647017205843e2432395822cf45b28b2d005206c41f4866d0d6618d419182b707620b5c09dc6b702750c8e5608b65167a2cb40d883e90cde1b8c33686350d6600a40068451015a078c04480a9008a2d742df8b61083e2d9c2188b630ae628d439686b7064510c62c386c707262b4c16b86b6883f2b040d883e90cce1a1c2b4821c883b160c6784403965a2b040268b3d03622d7451a89ea85e32cb459e84a50b1a137429a8cf116ba140c5b384a3166e37a45fb4079826601e417884ca87eb00e40748df487cf0c5421443dd977a09dc5ae802b1b3616fa1e3c44f11110ec659e8b6516c209dc2df86b716ba2b4c20e8b0516c6167406a888283e7069c0f68b34820b2cb45608a95153206d40d38593166a0e3c1c981f5098a29941e382cd07ce0ec46d081f703e60412175c5651ba109ae5558ad281572cb45608a9515320f745ae804504d606d40d3841d09520bac59a84c5078e139c2658227044a02aa135c49d158200a41f4866d0cde18d4371826b09522d8c16f85710dda137c59a84b907b509ae5608ceb05ae019c026804f04d50f76596849d15820b6c18a85bf08521acc0d38709166a29b41edc1f716cd0efe01283be87a700945ee86310d6d0f0656084af05ae2b340788b2d004a024c31e86390cd218cc19a86d516c60f0456981f50f122cd21e0c58f12062cdc5968acd12fa26c40d381c916cd052e560802505ae2cb40a58b3d03620fa433683bf8c7e18d4049800500cd052e5968ac1004a0b5c006845102962d841738b63036a1b54336863f17ba2b4c2f58b670aca1c720a5cb2d093a2b0401283190296026c5b3863d0cd2) (q (ReplayFast.packedGroup 6 0x73602980310086076c2588d268017014c018804303b612c40cc800b0b1e00342a28e29087e179c12986048377125c186832906562d845ae8037053106162518037034e013c16d86ad1b8902666f38ac080a72cb404c8b6300a62cdc0188185036b1dc45604185801a0c3436a866d0c7e1acc0af862116ba0cac5664099965a06d40188b6700860034186858f00a62cdc27b895301322cd40d38ac103762b3407881848377039c115409980621294021858f16ce003418681f518ca2b4c16b89b10cfe1a045da863f02be2b341958b5d006e128c1554053808600c45968b67001a0c340f78ad3037607b459a80530be22b34078802f013218f431c864303962d741928b61067202ea0e5c6690946064a0ddcb2d036a010c56081f312a506d60188b670086003418681dd039e2b3459b80f109ee061657f815e80ab0944120818515c100c65b38b6500860034186803116c617f43818707066a2ed402a81b5158206ec59b89b11baa2b4c03f8acd03b211fa0ddc909096a12dc5b48b5d0d1e094457041b580aa2d9c006830d0bfa1c2431f8707176a1c0c33a862116ba06d41198b34836b010c006830d03da2ecc59b81d9159a01fc012809880ab2d9c006830d0bfa1c0c19a867500862cb402a8b3713622b4c0fa8b350352296a0afc02f17c10156006830d0bfa1c1c3348b2d0daa2b0438186750086057c59a81a915ca373c5668ad3039a11fa018cb6516ce010c006830d00aa12142558acd036a2b044848b3700fe3754340863f013200b40188ae116ba096c3cf8daa836b010c2428acd16ce00341868025036a12ac27881ed03962cd40cc8bb3030212f40238b5d15c20a7c24d825304822da40c2cb5502e31a3c2cf846e80ab2d945b38043001a0c34596817115820154566802f030a06d65808b36833727cc04c4185801a010c5b38b6502e206145604055965a1274278830d030a2cdc02a8ad313621a0c3158a6d0a262d842b18e3080ab127402a873307ea0b5c1768b6116ba29b401b86af05550616596849d09e20c340f781ed15a62cd425e818516c2159c5368339080e1c0a0c2c5931c6105c6596849d16ce010c0c28b3702e2063e014849d03ea2b4c4d8867f0cd2064a0c2c49d02be05c659a81a70c89057e0f6804281b7036c582413b80aa0a8a098c2f304b1010e3b8804281df15d4125821d179236ba057cb2d006e2d9459e849d01362cd40d284550cca19bc33a83350c560abc5b380af166e37940028dc8815f081c6e68ad28137015c1fa4043815e010c5608b3d001a0c340778b6103be2b34012809b0c7a18e43128633066a04c409d8b63036e0b7c4bc83d3065904ee0068043015e2cf456080ef03be2b34012830d013618f43128639066a04c409d8b3714c611b40af8b35009e06ac0cf415f8b0212fc27e84b1030e082c5ed8ba5029708243bf413b815e00340218b3d158203bc0ef8acd004a0c345b0809b0c7a189431c83350262160432181d5040e151456980fd040617cc026807d166a213c0d5885107a60d6405d4131959a2b0459e8b670c9a2cd41428b6716c207541008ad301fa0c1c19c884c81df0034186832506522d74566802b013618f431c8625176a0cd43108b6302622cd402781ab0c9a2d9c0778b3714c611b40cf41318b1a2fba057c04315822cf4006830d16ca02bc5668025013618f431c86410c4a0cd431588c5166e04c409d8acd004a0034186809b0c8218ac31c863d0c4a0cd44628b3702622d842ba8daf04062cd40d58dcb04ad04ee5b08b6516ce29b424c825316d104c618680b916ce03be1038ad3009a080c59a81ab033502e6157864d0bfa126c59a8b6316ba13141738a58815f2d9459e80af16c215d405c88b50b3a2a0402140b9967a2b040578b6116ca15d4021800d014a074c4198b370b3203bc569804d1556020c33e8681066a06ac32386850aaa2cd405c821f107208240c240ef95822cf41058b3503562092057cb6500862b0459e800d061a0c9c5ae849b015e2a045b18573036e28d439c8620815f00341938b5d0936010c5608b3d061a074c59b84f5015e2d8c2b9871f0c4102be021800d167a2b040448b670956161c5e54089864e2d7424d830d055e1c0c3838675066a2ed43268621166a2d8c54081d3166e2aac3d88ad280872b0459e800d061a2cb401481b100860224566815f16ba026c192863d0c7218fc5b086690c4a0cd43468dbb08d211ac3668b670716081c1018ad31b962cd2044cb3d165a06c4186832906562d845ae82db0851010e006830d167a2d94596849d158200a40d884550cde18ac1578b670cca0cd433a808915a601345558043166d02265968b3d158206c401484550cca19d41058b3500df013c0cd40438406066c59a400d8ee2010c560806f0112076c0ef8acd001a2d8409d830902e10036021806f011212c40ed85911c3a14d427f80af05620032057cc7119fd003603780430b2202240ed800d08a203bc3c38781080233da044c06f1582010c596814b16c2022456680f102622d8c05782d707822d7425182d482632b040448acd00de03c406f8b2c815f163c2528c6512062cd459b8783026102260a58b6115822cb4014806f0086077405680d715a601340c782d703762d8c0da82fb00ce0114257862f015e14ec370808916ce14a459b41bb95a62d84021800d0b1e) (ReplayFast.packedGroup 6 0x254c24e820316ce13c42b4801b15262a5c10d8511037e1a2434389690cd21bdc0a285d91a961aa41578653061e055a01bcb65167a12741018b670ad2002c00d8036800b001459640378b2a166426e877316b900160028b3c806b000c0f6800080072d940008b370006158c01a8037167a15d42b9856916c22d8c5b381310452082c56082d705ce2b4c0268b5d155600ac33f863300c900de01a8003166e2d9400083db0ac613d42b2856716c62d8426281f5090a1d545698acd05ae0b9c0418b5d037a19ec34b403580062d940008b2d006a2cf40f1857316c6254c0d88098806b002c00d898903d200041ed8b3716ca2cb400180010aca159c5b18b610136063c560402f8d1219a45fb4005836206cc01e4003966e002c00d8b65000200dc59e800304162b4c27d8aaa800700d401b800b003626240f38b3d166e2d940008b67005e290402180a5043e28bc34486850c660cd46ea8aab0006001456980d901a62d84560835f00c9010e005801b000200d401b898910f200be5b381e7167a2d9454c8a950b2a166426284ab005e2b046f980890596002201ec09916c500de0378051001500d6005801b000226240f181f70016006c59b8b2d1312078c0f48b6716ca1274005801b13122d9427a800103ea088c1128ad3148226c43418b050c5604e4289830d00f5000603f8b3500022d8c01a8771167a06b45b285730016006c560803712a6011c5b3803d03ce305c12b403d835a254c0278b650ae61e5c24884bb0302074c1298b370c062da427a8679130a0eac1d3403795822d942488b3d0ae600f2000c07f166a00d459e8b6500022b0401b80070aea15a45b0813116cd00de0008ac116ca2cf400580350086254c59681eb006e2d8417980e909ba1e545ae830d015d00de2ba8983006e0b5c17683e716b900de2ba897b0e660d7c0778ad2800300d40058b3d00862d9400d807900022d840238b6704520b5c1738b5d006e2b3404a86370d2d00de0008b610036010c0238b6704520b9c5ae802b09360b5c027895303a62cdc27a8db315a60d1406c838f061a0aac6e386aa8003010c00d8575006e08845b38689045218cc16b800080f32d9459e800b0086006c59680b107d1011e2b48036808706940d58b2d1582094c1288ae116d213b417682f516ba0ed405a40358ee2158c01a8b63167a06b4560804f0016006c11086890c4a2cfa01ec00b00362cb40148bde806b2cf45b2800b003600d40218ac1007a12fc2c38a8516c22d7418a80ef15a6036c03c403d967a254c2b1800b003616645b382f315622b4c09d8733007a07aa021c9530ac6013c01b8b6704421a2434286690c660cd41f48b2d00860b5c0238067159a000c0e98de5166d00d659e8b65034a06ac5968ac104a20904255825315c22d545b481070932039c2f18b61150a2d7418a83a50069039e54c8a9505e613ac09e81331ab501fe073807f00f301e40054095809e25e203fc095159a2d940ae815f166a01fc0da8187035e2d8c2c9858909562d842408b671b3e102c0fc8ad282bb05740afcb35036a2a6454a81a7035e2cb45b18781098613045738b0482bb089c59a81b50016006c0d7887b10fe21dc1f98ccf0e0101fe59a807f1659025604a80e78016006c305409580de2cd4005822b03b22cb403c807f834e06d203cc01b108501be112800b00af006c4c4405580aa2d6c16f8aba80ab0b6416d8abe80a709042d24043897e12ac275403982ee08c201bcbc70c9900be02b803901d201e2006c2d70585002e021800b006e161401783731582014c5b1800d035e0722006c043001600dc2c2802f00a62d8c1b98ac1001a0c340ef8acd01e200940fb8b35009e01541928b6105be0254318806680ab00341868043001600dc0178373158216140298b6303ee01fc59a4053897e1e02017c00b008600dc596802f03ee2cd40d48b2316c500c659681a7039100be59680370016010c006830d00622b040b88b3700a62b34017815f0c7a19a45c9817f092e2d745b182ed17b5014e0fb8b35165a077407381fd15a637ec5b184bb037619cc0ce4031965a00dc006830d00622cd40298b6102e22cdc02a8acd02be18f4312806e80ab013c014830d06562d7425182db1b360aaa029cb2d006e0034186832506522d7456684a302e22cdc0af8d611b7500de0da803716c600c459a800d0086002c5b28053159a0094186805515a601f404a863d0c4a08ca02ac04303fa002a029c491061a07c459b818309ea014c59681d914ea2ecc5b48b5d053e07dc59a84bb00a901fe2328b5c80a707dc59a81a903ee2cd425d81f1166e13d4556815c806f2d940058043001a162425f8031166a00dc56681990eaa014c021800b03e22cdc03f800d061a00940cd4199801a010c0058031166a00dc5668b65061a2cb40b88b03166d05c602181f10015014e560813105da0cc2023c2d70c6625e201bc4bf0b122d942428b2d03e22cdc27a8053034e2b040fe8ad30dea19fc02380370395014e2428b2d03e22cdc25f858903fa2b4c58b866507d205fc560804796ba0bb41f54031801607dc021400b80162d8c021803100a60dcc0ed800d061a077c5d98acd16ba28d407884951b79002e021803100a612c40ed8b67001a0c340cc8bb3008e2d74570829f00162cdc0c184f7039a2cd425e825304822da45aa849f02e1)))) (q (q (ReplayFast.packedGroup 6 0x324c1e2839913aa278c08980b71739017e2d3879f0779010e00d80338006276200ec0031185005e2688e648027001c4e884d313b9000e001809f002d000e00b80810026005c0018101086a040c6ca81790039000e00980170036000c05d83a30086017c160817b082a00cc058401d812a005a009c01700261d8c03440138ec6036c001801700ea006c4c4827b017609d400e80630ec604941b7801310ea0e5400d830510de21c466986cf0c1d004e00b80750036262413d82750ec6058400940758ec6010e021809a80d3006c43d406380361d8c43e401d803a005a02fc16f000500ce044893e802f02d400b805f00c600ca02fc82b002e29ec0194017816a05ec00b80b9117200cc02f8161017601d4419405f8052235a00bc17b0132017c06b827d119222e4001836f006605842aa8225002e029c06c80bb106a024c66a85c70b8a249c034409381b200cc001836f106a10bc0b08555044a005c05d85d501ba01a62ca8169099e1d94418809310c60c7c03440dd800615541b780a70a1214842fd8d9f0e8209fc36f40d78006155413e83ff044a117c2cd8599081e266c29084ea813300cc0b0805f002731d4207838100060dbc053855504fa335411285c70b8a005c009405f9a6e000a019c03311221c44001404391da000a019c177112100be2ec81450db5007600d80d68007000c04c801b10f6043c04c801b000621ec05d8a311492291c00d817b0ec600746b58043147611e45134003816a00bc0018099003602ec4fb8a4b02d228fc0bd87631ad629141318a28805f000c04c802f006605ec3b18d95020100ce2eb801b006500be0018099003600bc0b58a3c805f026400d87eb0fda000c05d83a302f6119c6b5805f0e5200ba001c099003621fc00180db82d2218a001c01b000621f204cc8c701ba036c05d8099086a23744178823107220ac217870b1831026606e80db0176039c233876306160e0c04c889e81cf208c41c882b120a218a06ec0db0fee194441b40db82d2036c574816d007200bc13f80dd0e1e20e206dcca115d200e41e1802e81b302ec45e40d793a602ee05d801b086e1da2069c147119902ee21b818c817309d445740b584f61842058c9430036228a057c7771bd502b600d88cb161a2302055c117021100ce012873b0de6368c01940998132028c13188968113022449b403180622772054c01b116d028e49d801b1135026e41f801b1045026649a801b1129025600d885a812721c400d882c811324d44a082631275020e0a1892e80ff05940124079803622ea03ac01b00ea071c45b4075803622dc34f8c1d00362fec45e406f854e1afc60e873080c7018c4634067803622f202fc063023224d449d89370bae017a032c01b1121017e051802480ab006c414404d8036232a023c01b115d00c600d88c6805f09342a7402980362322012c42b1a81002e00d88a4800710ac2d683ef156d0006560802f000607bc59b802516c6002c5b38001045607d406b8b3500de2b32000c00b16ce00bc000800303de2cdc56081dd03b62b34596878304c900960178001000607bc59b8ac103ea2cd40058b67004a2d840328acd0f062cb40ed80a91bf500960058b67005e000c0fa8b35000207bc59b8ac100be038c566822b0f06076c596400b805e07f4001c02f1582002c00d8ad3004a2d840018b6305be00a45b383390ad6011a014c1f703e22cd459b81af0051000e0128b6115a6002c00d803116ce0ce4001887710ea2e8429f4003804a2d84569803116ce0ce4000802f0016006c111800313a900c6560802f0016006c000804d03b6088c0188842809b12fc5ed84fd0a66310c1b380750ac10096017800b003600040128055045609cc4214025958200bc000800b00be2b340128ad3003601345b380550456210c0e781db020a2cdc18689b1177e256a02ac2b1005d01360178ac10016006c000804d0456210c0ed8030809b2f6c27e837904460ea2023ca25174228e2014c2df09760134000819d099a19dc56681df0c6a2cb40148066805f2cf4560800b003600bc0238b3504162d9c02a8b63036e15b44b94055805e011c3d88b34808f002c00d8ac1167a06ac421897112e600bc0238b6106ba03244b740478016006c0558842805f2cf4560800b00360004569804d00aa01fc5b181b712e615b45b384fd0406132401784b103be011c5668561066e01e203fc00117de01565608ad3009a2cf4005801b166a06ac03f805516c501fe5608b3d166a06ac0008b2300fd015625d805480ff2cf45698b6715820134005801b166a12f402a402f965a2cf4005801b166e36cc10c846b005d01ee16b84ea80f301f405d864317a101be0d780f10d25019600080d703be07741d780ad165a0114186818516b9017e194809280ab2f4c0cf403780aa00da002cb97000901461e3888e801f003c1af83551441013e02f845a808f13240c4855f0295010e521801b11f900f65288a5f14ce0d4c535403796be2af416e8b58806b2934117400f94460d4c51b4005801e14640564003894a0d2c71b8e0080030004001820316ca0004001800503da2cf45b38569000e2d940f68b3d16ce15a4005801b0b2a16646f38ac1043e1a2434386250dee02e4186819101ea245a002cb2d16ca00d459e80030002080c5b38569000a254c0f5808f006e260c0058427167a) (q (ReplayFast.packedGroup 6 0x2da02cc05510b501461a88051174201620b4c5930b1a043a0b2c42315bd05861f8880282bf1d8c02a402781ce044c013415d826a090c6a8415b87fe117a086c9d9001e22e204cc8d911ae234446a809911a502a60db829c813f006c45f409b8ac60d8c1ae80a90e5e0d745154035821a041c15c8034807b00f404d8573013d055e007801280af35dc02b4025804a015a03fc07f00ad03d607a80568247048c02b406b80d6015a0aac20d00ad054e400805681e303c402b41518ff6015a0a5c6d900ad0246048805681df03bc02b402f805e015a073c0e700ad048609080568293212c02b41478e56015a09ec30300ad04ee53b8056826737e402b41318a3a015a097c51b00ad04b60ca8056824f074c02b412583ae015a08ec1d500ad046e0e180568233070402b41178a2e015a089c22500ad04462938056821f07ac02b410d8a5a015a083c52b00ad041629080568207065c02b40fb83c2015a04ec09d00ad0286050805681f314bc02b40118022015a052c64900ad02560528056804f009c02b401180220252013c011004d00960088024800b004400240f5802203e2078c0110fe503be00882e081cf004449340dd8022150206dc0111c1d0366008815081af00446c540cf802231da066c01118a5032e008848c8047004401140c7821a2292028c0510e36031c1ae8886818f1c6c44240c18a4a015a05ec7b500361db205cce2700ad02de0f18056811b00440c5808c816b088c02b402185b22b1a00fc1bf00ad00660f3805680230044010801f00321ee400d83ba80af015c45740b1884a0cca04dc2150136027a056ca2d003623a2054c01b11c9029e4cf8b53171615dc5c2403d807a2d045a48567169500f601e85710ad62d3a01ec03d1685027e538856f0aea2e1a04dc56d0aee2e0a04cc5d7067d025e0648370812b17946c94093898a0202048c0c9014e1182044c251076d0206044808114a6044202cc05910c902260408aaf034a2ad2040cab914a62caa03fc3250f7901d6311870080df1084666403b86c6143447186e7181a307441d84a10b4e042c03783b4805b1f9c3318032804f07ac0f3819717f1009600187c2802f000c3d7400f801e006c3a4885a801f006c4de801b10b6003c00b811f1371005e0948175001e04741fd809f023e005c66584f2802f047c63483fb003610ec50a8c4d08ee169c3f08791012e1faa007c00f025205d403b89b9080200ec1c288570036049c08d80170eea1ed431d4017801e26e412a80030216027c01d801b061a009c0e2802d0fd6148c4238458801f006c3da812d00ea027c1f9812902ea215c01d825f084e006c22c8da30822106420d8149089631ec007810b023602f413f8c93002e00944e98d8518a228fa007c4590832006c04f800302ea00ec1ea808113a6275c228801b001e368c2138d550b4e202403f4081818e0d2203fc01b13be006c2ec830100fd01d6016803a8003000c000406d80062d8201dc09500ea000c04f8129084e006c0ba8857137201b4085811f0236045c12a80a70202071401d80810fd2008c40480c0810304a40ba806d014e01dc42b84010102133c26a87910c76008c17f82fd01820de43308846810326e4085812d08b2368c40485a701f501d604f8003003613b45b18c8d072e2892039c45306ca135c35e406d818e214a01ec565168900d601a803c80d708941c8402f844a00ba034c01b1a8901960018a6880c7000c638404780060972021c423068500be13c87aa805b01cc1974029819e029c06540038052000c13d804680531c8c001402586a20d643f1806c802f0a4c13f8a270fc2287c5148da300da177c0124003802e006c00188c8802f000c4ef4013805a2762001c0030026230c0218013802609d402380168027004c05480178ebe26f4009c013002e013400b89e10027004c141801b00c5004e017885b1312004c014806519961c52032c06b13a617d44ee401d927a006c44e40138026007402180138026017e01d88c8804b0d446a340138026009402f406395ba231a02fc01b017222da012c013002e013400b8025084a34c403240258506006c463876d0ede20a401280ac8067273c72d402f923630bc45c4013805e097c00b80131bd6278456e89dc8027005c21288b913c227743da87b907e6216c0148025002604bc080402d8036230a00bc02d0036005c463402f8ebe26f2016c01713b900a612689b8804b0fec08f81530549005e00b80250052005c01289de802f005c00d828f052620a200bc03313be26243cd89bd07e6396c3738c1d0dca1a541478293084a26242ec8d41002e14244158425183a30cc2d385d9181a0a3c1498129028a21246a588630216023c1fd87cf02b6184c30c8173005e00b40c3818b03c900be0fe861a805b05540538129051e091408480cd032a0af40f281c3080900960168065004900b6012802d084a006c4578275066622da016c01b0039009601984250882262442d822304ea399437286e7181a0094449892f0caa0dac6a588490bb216ac02f802d002e24dc0ac850b01220c4c01783990226192c32783350cd61a2c0de8193043e2a1c0e88a7e804b00cc42d898904ea26f473286e7183a303437284250882000c2ec8c33002e00942d388b90f6e1ecc1468d4b1092047c1fd896d005a313420689d317f602441898007005e) (ReplayFast.packedGroup 6 0xae0d7801b00560fec4eb402b884e003c00d803107e61c0437286e70d2a30340d8805f007a01c401587e7006617646a585370b4e042c0478509020200b41da8613017a001c0ac803b00cd02f605e81130032043c0dc804b096e099c006822d0212034c08c813900460654061809e820314240478427088204040958113061a0c6c189810f0db633fc0ba403d803600f20d8c01b036201c401ec03d13ad06c6007801b18d2040449d87e5015e30bc51f402d807a01c401683f3006106be00d89d8812b025403c41ad864a00320d5c199026e05320d4c54319f105560aa808700f1069e0cc81370699068e0be8bea81b7065406d419d832a001a09fc557000d03fe0208077027d016607f8058826f04dc02c4195833a016203bc07700b102d605a805882fb0df402c40e181c20162076c0ed00b103de07b805881ab035402c40e381c60162079c0f300b103a607480588193032402c40c5818a0162061c0c300b102860508058817f02fc02c403d801e00f20bdc2d7057d05ae16b82c482bb0b5c276407985fe01e20aac2f700f1053617c807882970ba403c413786da01e2099c4e100f104c6271807882370bb403c410d87f201e2077c2d100f10256167807880cf019c4e9404d809a278202ec2d30ab9010e00f815c807b109c1cd801b02362cc402f810d0286122400380ef029a14f42ab85510262052c0be8043073a02cc03c83f9026e007c13f803d02aa04cc04a805c8297046c003814b01dd053608d8b31021a12240a1805f084e006c0a6810d023605ec09880ef000e044c213814b02fa0d5437c8143060a0d5467d80b302d505f600d89d282f703bc08d8b31021a122400381130286017c213801b019204dc13f816b803e084a0a6c27f026f24344f040ef88a203ba098c01b13a9046e2b18451000204e4069410d88a203e2082c0b502f903f603c838300b1039e073859681f3006c086813a81e3169c2d6805f087e03e430040d18826001a04fc0fd00b102766348cfe812f027402c4087807e021c2598c691799021e06c8737026e0eca012c0251b4502160bd8058800b046c0024051813e2752020c40100f100e60898e408053040c08280b680130654564400580520024003800502d6029a014c00908f62fd405b4005800a03ec07480ed010d002608b80b6800b03ec028813100121ea42438005005200e2002c0b701f60144098800909061ea427f814d047a010402285f70009002607d8131001202dc23d816b010a03c46f84087954e031a002c0fb026200243d48487090602dc23d800502d6385c02380971be1021607d8131001211ec04281a302f1021607d80b709fe014409883ff010e0b1c0424087889210d4043408581f604c4004816b01a202146f9821081a303ec05b811702620024028816b08f637cc10880d107fa1392098c131016d014605b8131016e045c280816b034e1f54028806c834f03ec05b8117000203c60988a56812f0104241848708f6021404b80f1172104ee448801b1235037606e813a8043008406d40ad87e60fbc47a409b813602b41ab8a37003623ba0d2c37700f102261298088833f0f64545406597b204d40328ae682b3056449f4145828a06320cec38500f1066e0878e2101f506661668078832f24e400d8898832b2dbc16d8b72832706240c381798dde031a0b7c237007901de03b8078806f00dc06dc2fb00f10336206841702dd02be06085550e8a036c05781490b8e10340bc80cb02360332096c12d021d01e603c89d0828b16340a24177870e01620a2c177028a0b6c036418f840602da012c01b1ae5002e02686c10015000e001802482d7000c0b54169800605a2013c003004d052e001814a831b000c11a40b9800602e2008c003002101fe001807e8317000c3e94185800620220c1c0030b61029600180a48303000c130401980060062087c003021d05fe001826c81b7000c06d4133800604ca0bcc0031a7d03ee00180fa82ef000c5ae417580062a420b9c003167505c6001860882df000c30340b7800602da0b6c00304dd05760018270807b000c1344035807a00d20a6c003029a0a24137415b80062bf2038c071116d055e0018b5682a313541f989a312d505262f4865a828f04f40018311028b000c560413d80062cf207ac00316c903be0be80d2806f000c01b40e580062d8a06cc0030c05034e0018b04815f044c6b640a98226001a04ac4c71c5d02460ba80588107020c5c58b890ad22d32041c9f916a215942b98b5280c3025402c405786fe016202ac0af02ae08fa010c021158a2dac16e8b708043008456182df16d9008616d8020806b165c003402b80560514041402b81a6224a012c187031602da00bc28b000618a42f680170ab604f400f805704de08dc20c80f50ba61cf40818025016a03bc04881470292023c07280ed0ab2155415c8b0f003e157c12f86d307ae12b422f8035168e093c5c08ad715962ce416e802b0151009636980030bda05440be83ff0516015c11b86290ba61cf408185590abe155409e801f04de106407a855b07ca0f842e0815b02ba04e402a8025042a07f40fb806101b205b405d838c82db05f40ad835107fe0dd415d82fd099e21e44ee887d10c621cc1f78cc2804b000c07d80b7004a2c8c16387a6819f0f5c1f082f913310336066854b019e185a0b5c50509fa))) (q (ReplayFast.packedGroup 6 0xc01f807880330a6c00140178c5a000a00accef0005004626a8002801f085c00140098a1a000a003c3610005001601f80668007034c018800700be001473286e90de6000c09c803d004a0fcc054801b0052031c2e884cf09b2064c0ce80a5006a005c0688179041201c2003c03f027200142288003000e00bc03f8031002e239c00780c7004a115c37486f30ba2133c04580a4800b02f404380128007021401f8011000611f424584830012027400b80050a7a118c030813f013200b40348156802304e401380a9000605e400880490142025c00a80a902f201240c98463003e080c10481810472020c011804f0041004604a80110031009e09c80170031000e05481390006064c01380d10052040c04440278272000c0028019831a029200ac005006d000e054800301aa02e4013805d0029000e0548019000601845754019827202a4063801501a200a4081806e802b0014004c13900120674054804b014e033c00c802b013e01d40018015012e008c0778044802b02a409c80c7002a37cc0a3402b815201d400180bf018603540118027021e08e4055841b00a50066063813901d602a403180610032031406a80b9004e016c040811d041e023c02a4019813e2bac09281df019608441cf8064801304e40498019005600ec04880c701aa03b409c8039010601540044039807e02a401c8191010100ee00a8df2805704e400c80d50142025c0548003005601ec23a8103094e04d401d402b8152017426184c5011a084200cc139015202e401580b1003201ec26184c5016e046403a808d811a2a3c01140b78982130c07583a115cd02c609c8092808f01ac00d821280770f2402340078076001a057c5631bc100ae0158006815b158c0ae40a78262001a052c0db000d00e601c8006813b0374003407182de01c2014c029000d024e0a28006811f0524003408782be001a013c027000d00062b180008107097c060407f966201c2017c071005e001a03ec563179501e62b189ec80db17b40384063822e001a030c581000d01762a8800680af05b4038405584be0a4201fc03f00ae05f40568000807f015405a803f0222001c09e80e50aee01b202ac03f094a04445fa815d1796130c0028045808201dc0a6403f80c202d41988017021d001605a8004806b166c0034005801a0014053800d0b360016063800d006a005c002803f00ba369c5e6839b00aa01140c480cb00c601e41ef819e80f30e6c07582e480c7168c2d08047075a25b202ac05500bb005c02e815d02220184087405d801a00d402e84e70222166202ec11b002e024c0634045802e020201fc0c7001a005c01f804480ab031c00b8da70125012e0998006808b0204022803f009303ec100809e806b12bc2548034805b07ec016401f83ee063a006c011001a03f2008c00d0296012a006c017001a034c07680f701e6038403f80fb0172043c257808302f6012400f801102d205e40ff80d700aa01f2008c0ed01ee043c257817b0172038403c8de1087a060c008805d082e018a041c4af035901f65978acf15aa2dd4564807d01b1003600b808302ee001c05a807f010e003408780b70142068c076808e801b020c00b80b500fe12bc006817b009216ea041c083012b05dc003408f82f2080c1f140838ac6005c0be8083001a05ec022843507ee02d40524083802e12bc25480b5021e02dc04180e90113080c0bc407981da03dc08784af0335012e0ca8000802f034c025801701220412025c08f009633fa00bc08f19fe005c025c4350111005e00b808f096e012c0068cff023e024409480fe802f034c0478cff096e012c006810d013a061c03b80c70062005c26784d5000e065404a807907c2022420780530826039a00bc05f006202f400983f31cca1ba437985d1004a04ec00b80b100e1023e0578077096e012c0b5808f01bd02be05d80010222044c0788599015e018400c40af824e02ba078c04b096e023c07881a480a7094c02940f182d6037e129825118990236061808c815b03cc06940a7814e001a007c00f01590266007809881b3003c06f40c1801e08fa05ec00f117102be103809e811f01041fd816a811713640184075814204b2037c203010101ae1458070801f003c021c08501a500f600b8070805711c423a80268037007c038400f801e017c01580310b5a0fbc01e8041085a0e5400d80f913b2111c0a1808b12ca2f1437286e70dd201c415386f301a601dc00b81ab19ba368c4f089d507a2175c19d8074807b003c02f802b006216b41f6801b035e022c1b586e900e21bcc01e85cb09b2031a01ec5c10b861b4c4f0400f80362764007803b006200ac04586e90de61b943628bb1000e006c063806f077203e42e083cf079603c469089d304fe1d0c30e403b8226030400180ae801f00ec0a785e7003e003c08980c1005e01ac014800302a6034c06a809704a606140198043046e104c10885070342032a007c01b006200ec6d181af000e04840338363001e169c0a880c6801f06bc01d812100ce001c00d80311b46179c015808b0dca308c007818501b2062c091817f008604bc083827f046e032c01e89450c2a150c49c80c900b900f61b1802b01161b943628bb1085a006c0a181671862278405981a900ba014201dc1af00e20134015842d1a6203e2019c40d082e05c2016c205016d) (q (ReplayFast.packedGroup 4 0x3c00680190dd21ae400a802d0076169c06380370116009c01280050a7a14241648033069e038c0b940118002007400880a30042065c00780e1018e002400c86e90d72005401b808b004e0094002853d0a120b24066834e800301dc000400b808600d4009802b0062002c018801f0dd61c6437886a70dca1b145d880b5002e14f4028802300360d04059803c80370f3419e802f0036058a00bc017018d00d60218035001600c201ac013002a003c09b865d0de21a9c3728035016a032401ec03d008d006e0a0801a806b00d405e400b801602f2002c161000900860108004802f005c05e403d9c8e02f201dc553000900be36880bc805b0aa40024023860a001200ac423000900460088c6900bd001e00280070029003e05a8011001e066402f802d00820114069802f0952035401181a6805b032402c8139013d003e063802d000a02f4003800f01162d02014c09101a5007e0148004803701b400d806b00ad000e001815a802317cc004c01100be002407a40118022007c0724011806200440634039800e001201bc00f017900260048004806b14f42af82870099000e001803f015d00be01f8154805b02b4001402b800600fc04d400b8016000a014c1650005009e0398002804b1c9400140018002000a011c07d0005008608a8002803f) (ReplayFast.packedGroup 1 0x2c0218029000200e400880030012000400e80190dd20014051843d07f6001c01840058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21183 : (runProg 6 (evenMask 217) (s21183,get4 s21183 0) p21183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h76 h78 h87 h90 h91 h92 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u96 := (R u92 (R u90 (R u76 Z1451 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1453 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1455 76) 90) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4624,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1186 87),(R (R Z5693 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 (R u76 Z2277 76) 107),(R Z3205 u128 128)⟩,⟨⟨(R u1 Z201 1),(R Z4868 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1575,Z6320,Z1575,Z1575⟩,(R u113 Z2514 113),Z3524⟩,⟨⟨Z404,(R (R (R Z5196 u27 27) u84 84) u91 91),Z404,Z404⟩,⟨Z1889,(R (R Z7366 u16 16) u30 30),Z1889,Z1889⟩,(R u113 Z2713 113),Z3800⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5407 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2092,(R (R Z7836 u64 64) u128 128),Z2092,Z2092⟩,Z2867,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5754 u96 96),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u45 Z2330 45),Z3317⟩,⟨⟨Z285,(R (R Z5070 u78 78) u124 124),Z285,Z285⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6688 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3616⟩,⟨⟨Z512,(R (R Z5251 u27 27) u91 91),Z512,Z512⟩,⟨Z1967,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1967,Z1967⟩,Z2773,Z3854⟩,⟨⟨(R u87 Z981 87),(R Z5463 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u113 Z2921 113),(R Z4340 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4787 u8 8) u27 27) u84 84) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5779 u96 96),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3380⟩,⟨⟨Z331,(R (R (R Z5132 u27 27) u78 78) u91 91),Z331,Z331⟩,⟨Z1779,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1779,Z1779⟩,(R u113 Z2603 113),Z3674⟩,⟨⟨Z618,(R (R Z5274 u96 96) u124 124),Z618,Z618⟩,⟨Z2018,Z7673,Z2018,Z2018⟩,Z2793,Z3879⟩,⟨⟨(R u87 Z1071 87),(R (R Z5655 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2216 43),Z2999,(R (R Z4484 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4842 u8 8) u27 27) u91 91),Z139,Z139⟩,⟨Z1477,Z5818,Z1477,Z1477⟩,Z2483,Z3465⟩,⟨⟨Z388,(R Z5161 u78 78),Z388,Z388⟩,⟨Z1858,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1858,Z1858⟩,Z2660,Z3741⟩,⟨⟨Z724,(R (R (R Z5359 u27 27) u84 84) u91 91),Z724,Z724⟩,⟨Z2061,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2061,Z2061⟩,Z2834,(R Z4036 u8 8)⟩,⟨⟨Z1142,(R (R (R Z5671 u27 27) u91 91) u96 96),Z1142,Z1142⟩,(R u107 Z2238 107),(R u109 Z3134 109),(R Z4554 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1192 87),(R (R Z5697 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2311 45),Z3209⟩,⟨⟨(R u65 Z226 65),(R Z4879 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1612 87),(R (R Z6492 u64 64) u128 128),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2518 113),Z3547⟩,⟨⟨Z455,(R Z5204 u84 84),Z455,Z455⟩,⟨(R u109 Z1930 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734,Z3816⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5444 u22 22) u27 27) u91 91) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2096,(R (R Z7845 u64 64) u128 128),Z2096,Z2096⟩,Z2873,Z4232⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1243,(R Z5760 u96 96),Z1243,Z1243⟩,(R u45 Z2334 45),Z3326⟩,⟨⟨(R Z295 u78 78),(R (R Z5080 u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1742,Z6779,Z1742,Z1742⟩,(R u113 Z2551 113),Z3620⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z5255 u27 27) u91 91) u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1985,Z7429,Z1985,Z1985⟩,Z2777,Z3861⟩,⟨⟨Z993,(R Z5480 u22 22),Z993,Z993⟩,Z2177,Z2947,(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4804 u8 8) u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1342 90),(R (R Z5787 u96 96) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3390⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1784,(R (R Z6862 u64 64) u128 128),Z1784,Z1784⟩,(R u113 Z2614 113),Z3683⟩,⟨⟨(R u109 Z657 109),(R Z5282 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2044,Z7678,Z2044,Z2044⟩,(R Z2810 u23 23),Z3883⟩,⟨⟨Z1093,(R (R Z5659 u27 27) u91 91),Z1093,Z1093⟩,(R u43 Z2221 43),(R (R Z3047 u91 91) u124 124),(R (R Z4494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (R (R Z4846 u8 8) u27 27) u91 91) u124 124),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1513,Z5839,Z1513,Z1513⟩,(R u49 Z2490 49),Z3491⟩,⟨⟨Z392,(R Z5167 u78 78),Z392,Z392⟩,⟨Z1876,(R Z7303 u16 16),Z1876,Z1876⟩,(R Z2677 u84 84),Z3760⟩,⟨⟨(R Z749 u16 16),(R Z5369 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2079,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2079,Z2079⟩,Z2844,(R Z4124 u78 78)⟩,⟨⟨Z1146,(R (R Z5676 u27 27) u91 91),Z1146,Z1146⟩,Z2242,(R u109 Z3143 109),(R Z4574 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1197 87),(R (R Z5701 u27 27) u91 91),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 Z2317 109),(R Z3234 u64 64)⟩,⟨⟨Z256,(R (R (R Z5061 u27 27) u78 78) u91 91),Z256,Z256⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z6573 u30 30),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u49 Z2523 49),Z3557⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5211 u22 22),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1947,(R Z7388 u16 16),Z1947,Z1947⟩,(R Z2756 u22 22),Z3823⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2100,Z2882,(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4761 u8 8) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5765 u96 96) u124 124),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u45 Z2338 45),Z3352⟩,⟨⟨(R Z299 u78 78),(R (R Z5094 u22 22) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1768,Z6794,Z1768,Z1768⟩,(R u113 Z2555 113),Z3637⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R Z5265 u124 124),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1992,Z7507,Z1992,Z1992⟩,Z2781,Z3866⟩,⟨⟨Z1001,(R Z5499 u22 22),Z1001,Z1001⟩,Z2203,Z2978,(R (R Z4472 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4808 u8 8) u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5792,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,Z2435,Z3418⟩,⟨⟨Z348,(R (R Z5149 u78 78) u96 96),Z348,Z348⟩,⟨(R u107 Z1819 107),(R (R Z7026 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2639,Z3708⟩,⟨⟨(R u109 Z664 109),(R Z5310 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2049,(R (R Z7684 u64 64) u128 128),Z2049,Z2049⟩,(R u87 Z2820 87),(R Z3982 u8 8)⟩,⟨⟨Z1126,(R (R (R Z5663 u27 27) u91 91) u96 96),Z1126,Z1126⟩,(R u43 Z2225 43),(R (R Z3077 u28 28) u64 64),(R (R Z4498 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4859 u8 8) u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1517,(R (R Z6028 u64 64) u128 128),Z1517,Z1517⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨Z396,(R Z5174 u78 78),Z396,Z396⟩,⟨Z1881,(R Z7339 u16 16),Z1881,Z1881⟩,(R u49 Z2682 49),Z3764⟩,⟨⟨Z775,(R (R Z5377 u84 84) u96 96),Z775,Z775⟩,⟨Z2084,Z7803,Z2084,Z2084⟩,Z2852,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u87 Z1178 87),(R (R Z5682 u27 27) u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u43 Z2247 43),(R u109 Z3151 109),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z5705 u27 27) u91 91) u124 124),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,(R u109 Z2326 109),(R Z3260 u128 128)⟩,⟨⟨(R Z272 u22 22),(R Z5066 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2527 49),Z3596⟩,⟨⟨(R u76 Z489 76),(R (R Z5247 u27 27) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1959,(R Z7392 u16 16),Z1959,Z1959⟩,Z2768,Z3829⟩,⟨⟨(R Z932 u84 84),(R Z5455 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u45 (R u43 Z2115 43) 45),(R Z2890 u128 128),(R Z4300 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4767 u8 8) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1290 90),(R Z5770 u96 96),(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u109 Z2358 109),Z3372⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1772,(R (R Z6828 u64 64) u128 128),Z1772,Z1772⟩,(R u49 Z2576 49),Z3654⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z5270 u96 96),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z2006,(R (R Z7622 u64 64) u128 128),Z2006,Z2006⟩,Z2785,Z3875⟩,⟨⟨Z1042,(R Z5505 u22 22),Z1042,Z1042⟩,(R u43 Z2210 43),(R u90 Z2990 90),(R (R (R Z4476 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4838 u8 8) u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1352 90),Z5802,(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R (R Z2459 u16 16) u64 64),Z3456⟩,⟨⟨Z383,(R (R Z5156 u78 78) u96 96),Z383,Z383⟩,⟨Z1849,(R (R Z7179 u16 16) u30 30),Z1849,Z1849⟩,Z2648,Z3716⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z5353 u27 27) u84 84) u91 91) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2054,(R Z7776 u30 30),Z2054,Z2054⟩,(R u87 Z2828 87),(R (R (R Z4002 u8 8) u27 27) u91 91)⟩,⟨⟨Z1133,(R (R (R Z5667 u27 27) u91 91) u96 96),Z1133,Z1133⟩,(R u107 Z2230 107),(R u45 Z3115 45),(R (R (R Z4504 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4864 u8 8) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1554,(R Z6261 u16 16),Z1554,Z1554⟩,(R u113 Z2510 113),Z3506⟩,⟨⟨Z400,(R Z5183 u78 78),Z400,Z400⟩,⟨Z1885,(R Z7349 u16 16),Z1885,Z1885⟩,(R u49 Z2699 49),Z3774⟩,⟨⟨Z812,(R Z5383 u84 84),Z812,Z812⟩,⟨Z2088,(R (R Z7822 u64 64) u128 128),Z2088,Z2088⟩,(R Z2861 u64 64),(R Z4170 u78 78)⟩,⟨⟨(R u87 Z1182 87),(R (R Z5687 u27 27) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u107 Z2270 107),(R (R Z3181 u30 30) u64 64),Z4608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4636,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1187 87),(R (R Z5694 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2300 45),(R Z3206 u128 128)⟩,⟨⟨(R u1 Z206 1),(R Z4872 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1576,(R (R Z6348 u64 64) u128 128),Z1576,Z1576⟩,(R u113 Z2515 113),Z3525⟩,⟨⟨Z405,(R (R Z5198 u84 84) u96 96),Z405,Z405⟩,⟨Z1890,(R (R Z7368 u16 16) u30 30),Z1890,Z1890⟩,(R u113 Z2714 113),Z3810⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5408 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2093,Z7837,Z2093,Z2093⟩,Z2869,(R (R Z4206 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4751 u8 8) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1230 87),(R Z5756 u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u45 Z2331 45),Z3321⟩,⟨⟨Z286,(R Z5071 u78 78),Z286,Z286⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6712 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3617⟩,⟨⟨(R u43 Z525 43),(R (R Z5252 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1976,Z7399,Z1976,Z1976⟩,Z2774,Z3858⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5476 u22 22),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,Z2155,(R u113 Z2934 113),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4789 u8 8) u84 84) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5783 u96 96) u124 124),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3382⟩,⟨⟨(R u87 Z332 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1780,Z6856,Z1780,Z1780⟩,(R u113 Z2604 113),Z3677⟩,⟨⟨(R u45 Z622 45),(R Z5275 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2020,Z7674,Z2020,Z2020⟩,Z2795,Z3880⟩,⟨⟨(R u87 Z1072 87),(R (R Z5656 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2217 43),(R u43 Z3005 43),(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4843 u8 8) u27 27) u91 91),Z141,Z141⟩,⟨(R Z1489 u30 30),Z5819,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R Z2484 u128 128),Z3467⟩,⟨⟨Z389,(R Z5164 u78 78),Z389,Z389⟩,⟨Z1862,(R (R Z7286 u64 64) u128 128),Z1862,Z1862⟩,Z2666,Z3756⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5360 u27 27) u84 84) u91 91) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2063,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2063,Z2063⟩,Z2840,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z1143,(R (R Z5673 u27 27) u91 91),Z1143,Z1143⟩,(R u107 Z2239 107),(R u109 Z3137 109),(R Z4562 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4676,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1193 87),(R (R Z5698 u27 27) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2312 45),(R Z3210 u128 128)⟩,⟨⟨(R u65 Z227 65),(R Z4884 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1613 87),Z6504,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2519 113),Z3548⟩,⟨⟨Z459,(R (R Z5205 u84 84) u124 124),Z459,Z459⟩,⟨(R u109 Z1931 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2742,Z3817⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2097,(R (R Z7847 u64 64) u128 128),Z2097,Z2097⟩,Z2876,Z4240⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4758 u8 8) u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5761 u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,(R u45 Z2335 45),Z3328⟩,⟨⟨Z296,(R (R Z5083 u78 78) u84 84),Z296,Z296⟩,⟨Z1754,Z6781,Z1754,Z1754⟩,(R u113 Z2552 113),Z3632⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5256 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1988,(R (R Z7433 u64 64) u128 128),Z1988,Z1988⟩,Z2778,Z3862⟩,⟨⟨Z995,(R Z5494 u22 22),Z995,Z995⟩,Z2178,Z2957,(R Z4366 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4805 u8 8) u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5788 u96 96),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3412⟩,⟨⟨(R u87 Z340 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u43 Z1789 43),(R (R Z6873 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3684⟩,⟨⟨(R u109 Z659 109),(R Z5289 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2046,Z7679,Z2046,Z2046⟩,Z2815,Z3884⟩,⟨⟨Z1122,(R (R (R Z5660 u27 27) u91 91) u124 124),Z1122,Z1122⟩,(R u43 Z2222 43),(R Z3073 u64 64),(R (R Z4495 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R (R Z4847 u8 8) u27 27) u91 91),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1514,Z5843,Z1514,Z1514⟩,(R u49 Z2491 49),Z3493⟩,⟨⟨Z393,(R Z5168 u78 78),Z393,Z393⟩,⟨Z1877,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1877,Z1877⟩,(R (R Z2678 u84 84) u124 124),Z3761⟩,⟨⟨Z772,(R (R Z5373 u84 84) u96 96),Z772,Z772⟩,⟨Z2080,Z7797,Z2080,Z2080⟩,Z2846,(R (R Z4132 u22 22) u78 78)⟩,⟨⟨Z1147,(R (R Z5678 u27 27) u91 91),Z1147,Z1147⟩,(R u43 Z2243 43),(R u109 Z3145 109),(R Z4582 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1198 87),(R (R (R Z5702 u27 27) u91 91) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u109 Z2320 109),(R Z3235 u64 64)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z5063 u78 78) u96 96),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z6597 u30 30) u64 64) u128 128),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u49 Z2524 49),Z3560⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5218 u22 22),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1953,(R Z7389 u16 16),Z1953,Z1953⟩,(R Z2757 u22 22),Z3825⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R (R Z5451 u22 22) u27 27) u91 91) u124 124),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2101,Z2885,(R Z4290 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4764 u8 8) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1279 u26 26),(R Z5766 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u45 Z2339 45),Z3353⟩,⟨⟨Z300,(R (R Z5097 u22 22) u78 78),Z300,Z300⟩,⟨Z1769,Z6801,Z1769,Z1769⟩,(R u113 Z2556 113),Z3639⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z5267,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1994,(R (R Z7511 u64 64) u128 128),Z1994,Z1994⟩,Z2782,Z3868⟩,⟨⟨Z1002,(R (R Z5500 u22 22) u124 124),Z1002,Z1002⟩,Z2204,(R u90 Z2979 90),(R (R (R Z4473 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4809 u8 8) u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5796,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R Z2456 u64 64),Z3451⟩,⟨⟨Z380,(R (R Z5150 u78 78) u96 96),Z380,Z380⟩,⟨(R u107 Z1827 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3710⟩,⟨⟨(R Z665 u78 78),(R (R (R (R Z5315 u22 22) u27 27) u84 84) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2050,(R (R Z7686 u64 64) u128 128),Z2050,Z2050⟩,Z2821,(R Z3984 u8 8)⟩,⟨⟨Z1127,(R (R (R Z5664 u27 27) u91 91) u96 96),Z1127,Z1127⟩,(R u107 Z2227 107),(R (R Z3078 u28 28) u64 64),(R (R Z4499 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4860 u8 8) u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1518,(R (R Z6100 u64 64) u128 128),Z1518,Z1518⟩,(R u113 Z2507 113),Z3500⟩,⟨⟨Z397,(R (R Z5175 u78 78) u124 124),Z397,Z397⟩,⟨Z1882,(R Z7340 u16 16),Z1882,Z1882⟩,(R u49 Z2687 49),Z3765⟩,⟨⟨Z776,(R (R Z5378 u84 84) u96 96),Z776,Z776⟩,⟨Z2085,(R (R Z7807 u64 64) u128 128),Z2085,Z2085⟩,Z2853,(R Z4156 u78 78)⟩,⟨⟨(R u87 Z1179 87),(R (R Z5683 u27 27) u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u43 Z2248 43),Z3158,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4712 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z5706 u27 27) u91 91) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u109 Z2327 109),(R Z3261 u128 128)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z5067 u78 78),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6624,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2528 49),Z3613⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R (R Z5248 u27 27) u91 91) u96 96),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1962,(R Z7393 u16 16),Z1962,Z1962⟩,Z2769,Z3830⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5459 u22 22),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2891 u128 128),(R (R Z4304 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4769 u8 8) u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1299,(R (R Z5771 u96 96) u124 124),Z1299,Z1299⟩,(R u109 Z2360 109),Z3373⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1773,(R Z6849 u30 30),Z1773,Z1773⟩,(R u49 Z2579 49),Z3656⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z5271 u96 96),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z2008,(R Z7653 u30 30),Z2008,Z2008⟩,Z2786,Z3876⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z5507 u22 22) u124 124),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u43 Z2212 43),(R u90 Z2991 90),(R (R Z4477 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4839 u8 8) u27 27) u91 91) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1353 90),Z5803,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R (R Z2460 u16 16) u64 64),Z3458⟩,⟨⟨Z384,(R Z5157 u78 78),Z384,Z384⟩,⟨Z1850,(R Z7183 u16 16),Z1850,Z1850⟩,Z2649,Z3733⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5355 u27 27) u84 84) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2055,(R Z7777 u30 30),Z2055,Z2055⟩,(R u87 Z2831 87),(R (R (R Z4003 u8 8) u27 27) u91 91)⟩,⟨⟨Z1134,(R (R (R Z5668 u27 27) u91 91) u96 96),Z1134,Z1134⟩,(R u107 Z2233 107),(R u45 Z3117 45),(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4865 u8 8) u96 96) u124 124),Z194,Z194⟩,⟨(R u90 Z1563 90),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2511 113),Z3517⟩,⟨⟨Z401,(R Z5185 u78 78),Z401,Z401⟩,⟨Z1886,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1886,Z1886⟩,(R u49 Z2700 49),Z3793⟩,⟨⟨(R u76 Z821 76),(R Z5386 u84 84),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2089,(R (R Z7826 u64 64) u128 128),Z2089,Z2089⟩,(R Z2862 u64 64),(R Z4172 u78 78)⟩,⟨⟨(R u87 Z1183 87),(R (R Z5688 u27 27) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 (R u76 Z2272 76) 107),(R (R Z3182 u30 30) u64 64),(R Z4612 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4640 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1189 87),(R (R (R Z5695 u27 27) u91 91) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2301 45),(R Z3207 u128 128)⟩,⟨⟨(R u65 Z221 65),(R Z4876 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1582,(R (R Z6400 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2516 113),Z3545⟩,⟨⟨(R u1 Z408 1),(R Z5199 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u45 Z1892 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3811⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5413 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2094,(R (R Z7841 u64 64) u128 128),Z2094,Z2094⟩,Z2870,(R (R Z4208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4752 u8 8) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1231 87),(R Z5757 u96 96),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2332 45),Z3322⟩,⟨⟨Z289,(R (R (R (R Z5076 u27 27) u78 78) u84 84) u91 91),Z289,Z289⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6770 u16 16) u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3618⟩,⟨⟨(R u43 Z530 43),(R (R Z5253 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1981,Z7406,Z1981,Z1981⟩,Z2775,Z3859⟩,⟨⟨Z990,(R Z5477 u22 22),Z990,Z990⟩,Z2175,Z2942,(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1338 90),(R Z5785 u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3385⟩,⟨⟨(R u87 Z334 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1781,Z6857,Z1781,Z1781⟩,(R u113 Z2605 113),Z3680⟩,⟨⟨(R u45 Z628 45),(R Z5276 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2032,Z7675,Z2032,Z2032⟩,Z2804,Z3881⟩,⟨⟨Z1076,(R (R Z5657 u27 27) u91 91),Z1076,Z1076⟩,(R u43 Z2218 43),(R u107 Z3037 107),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4844 u8 8) u27 27) u91 91),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1490 u30 30),Z5827,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2485 u128 128),Z3488⟩,⟨⟨Z390,(R Z5165 u78 78),Z390,Z390⟩,⟨Z1866,(R Z7296 u16 16),Z1866,Z1866⟩,(R Z2675 u124 124),Z3758⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5361 u27 27) u84 84) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2066,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2066,Z2066⟩,Z2841,(R Z4044 u8 8)⟩,⟨⟨Z1144,(R (R Z5674 u27 27) u91 91),Z1144,Z1144⟩,(R u107 Z2240 107),(R u109 Z3139 109),(R Z4566 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1195 87),(R (R (R Z5699 u27 27) u91 91) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u109 Z2315 109),Z3211⟩,⟨⟨(R u65 Z232 65),(R Z4885 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1614,(R (R Z6532 u64 64) u128 128),Z1614,Z1614⟩,(R u113 Z2521 113),Z3550⟩,⟨⟨Z466,(R Z5207 u84 84),Z466,Z466⟩,⟨Z1943,(R Z7384 u16 16),Z1943,Z1943⟩,Z2748,Z3818⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2098,(R (R Z7848 u64 64) u128 128),Z2098,Z2098⟩,Z2878,Z4252⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4759 u8 8) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,(R Z5763 u96 96),Z1254,Z1254⟩,(R u45 Z2336 45),Z3337⟩,⟨⟨(R Z297 u78 78),(R (R Z5084 u78 78) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1755,Z6788,Z1755,Z1755⟩,(R u113 Z2553 113),Z3633⟩,⟨⟨(R u107 Z551 107),(R (R Z5257 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1990,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1990,Z1990⟩,Z2779,Z3863⟩,⟨⟨Z996,(R Z5495 u22 22),Z996,Z996⟩,Z2199,Z2958,(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4806 u8 8) u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5789,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3415⟩,⟨⟨(R u87 Z343 87),(R (R Z5138 u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u107 Z1815 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3686⟩,⟨⟨(R u109 Z660 109),(R Z5295 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2047,(R (R Z7681 u64 64) u128 128),Z2047,Z2047⟩,(R u87 Z2817 87),Z3885⟩,⟨⟨Z1124,(R (R Z5661 u27 27) u91 91),Z1124,Z1124⟩,(R u43 Z2223 43),(R (R Z3074 u28 28) u64 64),(R (R Z4496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4848 u8 8) u27 27) u91 91),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1515,Z5859,Z1515,Z1515⟩,(R u49 Z2495 49),Z3495⟩,⟨⟨Z394,(R Z5171 u78 78),Z394,Z394⟩,⟨Z1879,(R (R Z7334 u16 16) u30 30),Z1879,Z1879⟩,(R (R Z2679 u84 84) u124 124),Z3762⟩,⟨⟨Z773,(R (R Z5374 u84 84) u96 96),Z773,Z773⟩,⟨Z2082,Z7798,Z2082,Z2082⟩,Z2847,(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z1175 87),(R (R Z5679 u27 27) u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u43 Z2244 43),(R u109 Z3147 109),(R Z4584 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,(R (R Z5703 u27 27) u91 91),Z1201,Z1201⟩,(R u109 Z2321 109),(R Z3236 u64 64)⟩,⟨⟨(R Z269 u8 8),(R Z5064 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3589⟩,⟨⟨(R Z484 u26 26),(R (R Z5219 u22 22) u124 124),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1955,(R Z7390 u16 16),Z1955,Z1955⟩,Z2762,Z3826⟩,⟨⟨(R u90 Z926 90),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u45 (R u43 Z2103 43) 45),(R Z2888 u128 128),(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4765 u8 8) u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1286 90),(R Z5767 u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2356 109),Z3357⟩,⟨⟨Z315,(R (R Z5098 u22 22) u78 78),Z315,Z315⟩,⟨Z1770,(R (R Z6805 u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2557 113),Z3641⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z5268 u96 96),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1995,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1995,Z1995⟩,Z2783,Z3873⟩,⟨⟨Z1005,(R Z5502 u22 22),Z1005,Z1005⟩,Z2205,(R u90 Z2982 90),(R (R (R Z4474 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4810 u8 8) u22 22) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5797,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R Z2457 u16 16),Z3452⟩,⟨⟨Z381,(R (R Z5152 u78 78) u96 96),Z381,Z381⟩,⟨(R u107 Z1828 107),(R (R Z7151 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2646,Z3712⟩,⟨⟨Z676,(R (R (R Z5324 u22 22) u84 84) u124 124),Z676,Z676⟩,⟨Z2051,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2051,Z2051⟩,(R u87 Z2822 87),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨Z1128,(R (R (R Z5665 u27 27) u91 91) u96 96),Z1128,Z1128⟩,(R u107 Z2228 107),Z3105,(R (R Z4500 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4861 u8 8) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u90 Z1550 90),Z6204,(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u113 Z2508 113),Z3501⟩,⟨⟨Z398,(R Z5178 u78 78),Z398,Z398⟩,⟨Z1883,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1883,Z1883⟩,(R u49 Z2688 49),Z3769⟩,⟨⟨(R u76 Z808 76),(R (R Z5381 u84 84) u96 96),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z2086,(R (R Z7811 u64 64) u128 128),Z2086,Z2086⟩,Z2856,(R Z4166 u78 78)⟩,⟨⟨(R u87 Z1180 87),(R (R (R Z5684 u27 27) u91 91) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u43 Z2250 43),(R Z3179 u64 64),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5707 u27 27) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,(R u109 Z2328 109),(R Z3262 u128 128)⟩,⟨⟨Z276,(R Z5068 u78 78),Z276,Z276⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6628 u64 64) u128 128),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3614⟩,⟨⟨(R u76 Z500 76),(R (R Z5249 u27 27) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1964,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1964,Z1964⟩,Z2770,Z3831⟩,⟨⟨(R Z959 u23 23),(R Z5460 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 (R u107 Z2139 107) 109),(R Z2892 u128 128),(R (R (R Z4322 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4772 u8 8) u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1306 u91 91),(R Z5777 u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2361 109),Z3375⟩,⟨⟨Z328,(R (R (R Z5130 u27 27) u78 78) u91 91),Z328,Z328⟩,⟨Z1777,(R Z6850 u30 30),Z1777,Z1777⟩,(R u49 Z2588 49),Z3658⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z5272 u96 96),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z2015,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2015,Z2015⟩,Z2787,Z3877⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5653 u27 27) u91 91) u96 96),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2213 43),(R u90 Z2992 90),(R (R Z4479 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4840 u8 8) u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1358 90),Z5806,(R u90 Z1358 90),(R u90 Z1358 90)⟩,Z2479,Z3460⟩,⟨⟨Z386,(R Z5158 u78 78),Z386,Z386⟩,⟨Z1853,(R Z7184 u16 16),Z1853,Z1853⟩,Z2650,Z3735⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5357 u27 27) u84 84) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2057,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2057,Z2057⟩,(R u87 Z2832 87),(R (R (R Z4004 u8 8) u27 27) u91 91)⟩,⟨⟨Z1137,(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124),Z1137,Z1137⟩,(R u107 Z2234 107),(R u45 Z3119 45),(R (R Z4512 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4866 u8 8) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,(R u113 Z2512 113),Z3519⟩,⟨⟨Z402,(R (R Z5187 u78 78) u124 124),Z402,Z402⟩,⟨Z1887,(R (R Z7364 u16 16) u30 30),Z1887,Z1887⟩,(R u113 Z2708 113),Z3795⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5389 u84 84),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2090,Z7833,Z2090,Z2090⟩,(R Z2865 u64 64),(R Z4176 u78 78)⟩,⟨⟨(R u87 Z1184 87),(R (R Z5689 u27 27) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2273 107),(R Z3183 u30 30),Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4648,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1190 87),(R (R Z5696 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2309 45),(R Z3208 u128 128)⟩,⟨⟨(R u65 Z225 65),(R Z4878 u8 8),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1588,Z6401,Z1588,Z1588⟩,(R u113 Z2517 113),Z3546⟩,⟨⟨(R u1 Z414 1),(R Z5202 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u109 Z1918 109),(R Z7371 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2731,Z3813⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2095,Z7843,Z2095,Z2095⟩,Z2872,Z4220⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4753 u8 8) u22 22) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1237 87),(R (R Z5758 u96 96) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u45 Z2333 45),Z3325⟩,⟨⟨(R Z294 u78 78),(R (R Z5079 u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1731,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2550 113),Z3619⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5254 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1982,(R (R Z7410 u64 64) u128 128),Z1982,Z1982⟩,Z2776,Z3860⟩,⟨⟨Z992,(R (R Z5478 u22 22) u124 124),Z992,Z992⟩,Z2176,Z2946,(R (R Z4360 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4802 u8 8) u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1340 90),(R (R Z5786 u96 96) u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3388⟩,⟨⟨Z335,(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),Z335,Z335⟩,⟨Z1782,Z6858,Z1782,Z1782⟩,(R u113 Z2612 113),Z3682⟩,⟨⟨(R u45 Z634 45),Z5281,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2043,(R (R Z7677 u64 64) u128 128),Z2043,Z2043⟩,Z2808,Z3882⟩,⟨⟨(R u87 Z1083 87),(R (R Z5658 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2219 43),(R u107 Z3042 107),(R (R Z4493 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4845 u8 8) u27 27) u91 91),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1491 u30 30),Z5828,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R Z2486 u128 128),Z3489⟩,⟨⟨Z391,(R Z5166 u78 78),Z391,Z391⟩,⟨Z1875,(R (R Z7298 u16 16) u30 30),Z1875,Z1875⟩,(R (R Z2676 u84 84) u124 124),Z3759⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5362 u27 27) u84 84) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2076,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2076,Z2076⟩,Z2843,(R Z4048 u8 8)⟩,⟨⟨Z1145,(R (R Z5675 u27 27) u91 91),Z1145,Z1145⟩,(R u107 Z2241 107),(R u109 Z3141 109),(R Z4570 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4684 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1196 87),(R (R Z5700 u27 27) u91 91),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 Z2316 109),(R Z3232 u64 64)⟩,⟨⟨Z247,(R Z4894 u8 8),Z247,Z247⟩,⟨(R u87 Z1618 87),(R Z6572 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2522,Z3553⟩,⟨⟨Z477,(R (R (R Z5210 u22 22) u27 27) u91 91),Z477,Z477⟩,⟨Z1946,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1946,Z1946⟩,Z2755,Z3821⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z5449 u22 22) u27 27) u91 91),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z2099,(R (R Z7850 u64 64) u128 128),Z2099,Z2099⟩,Z2879,(R (R (R Z4268 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4760 u8 8) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5764 u96 96),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u45 Z2337 45),Z3351⟩,⟨⟨(R Z298 u78 78),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1756,(R (R Z6792 u64 64) u128 128),Z1756,Z1756⟩,(R u113 Z2554 113),Z3635⟩,⟨⟨(R u107 Z556 107),(R Z5258 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1991,(R (R Z7467 u64 64) u128 128),Z1991,Z1991⟩,Z2780,Z3864⟩,⟨⟨Z999,(R Z5498 u22 22),Z999,Z999⟩,Z2202,(R Z2971 u26 26),(R (R Z4470 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4807 u8 8) u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5791,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3417⟩,⟨⟨(R u87 Z346 87),(R (R Z5145 u78 78) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u107 Z1818 107),(R (R Z7015 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3707⟩,⟨⟨(R u109 Z663 109),(R Z5307 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2048,Z7682,Z2048,Z2048⟩,Z2819,(R (R Z3979 u8 8) u78 78)⟩,⟨⟨Z1125,(R (R Z5662 u27 27) u91 91),Z1125,Z1125⟩,(R u43 Z2224 43),(R (R Z3075 u28 28) u64 64),(R (R Z4497 u27 27) u91 91)⟩⟩,⟨⟨⟨Z174,(R (R Z4849 u8 8) u96 96),Z174,Z174⟩,⟨Z1516,(R Z5860 u124 124),Z1516,Z1516⟩,(R u49 Z2505 49),Z3496⟩,⟨⟨Z395,(R Z5173 u78 78),Z395,Z395⟩,⟨Z1880,(R Z7338 u16 16),Z1880,Z1880⟩,(R (R Z2680 u84 84) u124 124),Z3763⟩,⟨⟨Z774,(R (R Z5375 u84 84) u96 96),Z774,Z774⟩,⟨Z2083,(R (R Z7802 u64 64) u128 128),Z2083,Z2083⟩,Z2850,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z1177 87),(R (R Z5681 u27 27) u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u43 Z2245 43),(R u109 Z3150 109),Z4589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4700 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1219,(R (R Z5704 u27 27) u91 91),Z1219,Z1219⟩,(R u109 Z2325 109),(R Z3258 u128 128)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z5065 u78 78),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2526 49),Z3591⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5221 u22 22),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1956,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1956,Z1956⟩,Z2764,Z3828⟩,⟨⟨(R u90 Z927 90),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u45 (R u43 Z2114 43) 45),Z2889,(R Z4299 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4766 u8 8) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1287 90),(R Z5769 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2357 109),Z3359⟩,⟨⟨Z318,(R (R (R Z5127 u27 27) u78 78) u91 91),Z318,Z318⟩,⟨Z1771,Z6824,Z1771,Z1771⟩,(R u113 Z2558 113),Z3653⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5269 u96 96),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1996,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1996,Z1996⟩,Z2784,Z3874⟩,⟨⟨Z1008,(R (R Z5503 u22 22) u124 124),Z1008,Z1008⟩,Z2206,Z2989,(R (R (R Z4475 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4812 u8 8) u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1351 90),Z5798,(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R (R Z2458 u16 16) u64 64),Z3454⟩,⟨⟨Z382,(R (R Z5155 u78 78) u96 96),Z382,Z382⟩,⟨Z1837,(R (R Z7162 u64 64) u128 128),Z1837,Z1837⟩,Z2647,Z3713⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5352 u27 27) u84 84) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2052,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2052,Z2052⟩,(R u87 Z2823 87),(R (R (R Z4001 u8 8) u27 27) u91 91)⟩,⟨⟨Z1131,(R (R (R Z5666 u27 27) u91 91) u96 96),Z1131,Z1131⟩,(R u107 Z2229 107),(R u45 Z3108 45),(R (R (R Z4502 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4863 u8 8) u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u90 Z1552 90),(R (R Z6232 u64 64) u128 128),(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R u113 Z2509 113),Z3505⟩,⟨⟨Z399,(R Z5182 u78 78),Z399,Z399⟩,⟨Z1884,(R (R Z7344 u16 16) u30 30),Z1884,Z1884⟩,(R u49 Z2694 49),Z3773⟩,⟨⟨(R u76 Z810 76),(R Z5382 u84 84),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2087,Z7818,Z2087,Z2087⟩,Z2859,(R Z4168 u78 78)⟩,⟨⟨(R u87 Z1181 87),(R (R Z5686 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2269 107),(R (R Z3180 u30 30) u64 64),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4724 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z5708 u96 96),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,Z2329,Z3263⟩,⟨⟨Z277,(R Z5069 u78 78),Z277,Z277⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6669 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2530 49),Z3615⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R Z5250 u27 27) u91 91),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1965,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1965,Z1965⟩,Z2771,Z3848⟩,⟨⟨(R Z960 u27 27),(R (R Z5461 u22 22) u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u109 (R u107 Z2140 107) 109),(R u49 Z2902 49),(R (R (R Z4324 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4774 u8 8) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5778 u96 96),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,(R u109 Z2363 109),Z3378⟩,⟨⟨(R u87 Z329 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1778,(R Z6851 u30 30),Z1778,Z1778⟩,(R u113 Z2602 113),Z3672⟩,⟨⟨(R u76 Z613 76),(R Z5273 u96 96),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2017,(R (R Z7666 u64 64) u128 128),Z2017,Z2017⟩,Z2790,Z3878⟩,⟨⟨(R u87 Z1070 87),(R (R Z5654 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2214 43),(R Z2993 u124 124),(R (R Z4480 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4841 u8 8) u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1466,Z5807,Z1466,Z1466⟩,(R Z2482 u128 128),Z3462⟩,⟨⟨Z387,(R Z5160 u78 78),Z387,Z387⟩,⟨Z1856,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1856,Z1856⟩,Z2651,Z3739⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5358 u27 27) u84 84) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2060,(R Z7782 u30 30),Z2060,Z2060⟩,(R u87 Z2833 87),(R Z4016 u8 8)⟩,⟨⟨Z1140,(R (R (R Z5670 u27 27) u91 91) u96 96),Z1140,Z1140⟩,(R u107 Z2237 107),(R u45 Z3121 45),Z4536⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4867 u8 8) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1572,Z6301,Z1572,Z1572⟩,(R u113 Z2513 113),Z3521⟩,⟨⟨Z403,(R (R Z5190 u78 78) u124 124),Z403,Z403⟩,⟨Z1888,(R (R Z7365 u16 16) u30 30),Z1888,Z1888⟩,(R u113 Z2712 113),Z3799⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5397 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2091,Z7834,Z2091,Z2091⟩,(R Z2866 u64 64),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u87 Z1185 87),(R (R (R Z5690 u27 27) u91 91) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 (R u76 Z2275 76) 107),(R (R Z3184 u30 30) u64 64),Z4620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21183 ok21183)
