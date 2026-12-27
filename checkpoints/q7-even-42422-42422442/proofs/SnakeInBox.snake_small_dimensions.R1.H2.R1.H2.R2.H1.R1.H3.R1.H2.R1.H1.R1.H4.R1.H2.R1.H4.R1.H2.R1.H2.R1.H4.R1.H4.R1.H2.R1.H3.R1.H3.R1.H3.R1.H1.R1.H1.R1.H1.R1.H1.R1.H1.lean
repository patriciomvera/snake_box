import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 8781496949281563050026) (lf 57349)) (node (lf 8486322024707295297670) (lf 9371765728147973521432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 131953073061934) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 140750105501756) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 9002866895261339729980) (lf 79791760605869320014209028)) (node (lf 35737416622121) (lf 11677417518) (lf 35737416622121) (lf 35737416622121)) (node (lf 990906280989720716) (lf 1044951121154342920) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9372026984762366017710) (lf 7674584199774221926408) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140957193) (lf 12885426211) (lf 1140957193) (lf 1140957193)) (node (lf 12282388647) (lf 16107798604) (lf 12282388647) (lf 12282388647)) (node (lf 974937) (lf 122605479002132) (lf 974937) (lf 974937)) (node (lf 1693419988130267224) (lf 91262686642190) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14563877001) (lf 7084261372214724771856) (lf 14563877001) (lf 14563877001)) (node (lf 69823216705567) (lf 1134993975838441502) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 140752454991910) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 6936777502612443775012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3408193) (lf 1098976173398310960) (lf 1597575)) (node (lf 10994736881380117200906) (lf 1144046256949018648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035271) (lf 98964100350004) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004648) (lf 140751649882174) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1812045835) (lf 3309941) (lf 140750105706556) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 113261777895476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 1004396184787566604) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986896947) (lf 1153019370268934152) (lf 7986896947) (lf 7986896947))) (node (node (lf 114358941221000) (lf 1966243) (lf 114358941221000) (lf 114358941221000)) (node (lf 105565331554456) (lf 983136) (lf 105565331554456) (lf 105565331554456)) (node (lf 2023647) (lf 950350791846445092) (lf 2023647) (lf 2023647)) (node (lf 14020088513050675347548) (lf 140750105313294) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080579601) (lf 783705508053106704) (lf 2080579601) (lf 2080579601)) (node (lf 864796144030826654) (lf 100059450884136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942181) (lf 116010422517808) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 1153035864822644772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 936856480001851440) (lf 4630683653)) (node (lf 103365704237196) (lf 139648580960286) (lf 103365704237196) (lf 103365704237196)) (node (lf 8560262142083443753096) (lf 7822347334334842257472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1071979320820219984) (lf 7315742763) (lf 7315742763))) (node (node (lf 1207006482650996740) (lf 3539325) (lf 1098992666073202768) (lf 1207006482650996740)) (node (lf 64325524299797) (lf 138550679928886) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858284177) (lf 140751649472524) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329169461) (lf 1044909887589253128) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235091) (lf 139649520787582) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026805) (lf 918828892587393054) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901657) (lf 1044957720103157796) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902529118) (lf 801722100888240148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 139654083887144) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 14966161456) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 1098969576328527910) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 7674692309255023198258) (lf 2617368583)) (node (lf 34637770743823) (lf 11678351406) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551661581) (lf 1004392885984198664) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182222) (lf 140753864745076) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 81604190059559036492267526) (lf 10603487262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16443154597) (lf 12885688384) (lf 16443154597) (lf 16443154597)) (node (lf 1728659) (lf 122609505796110) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 1098955282677366796) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 98965710602256) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 864777994169171998) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 950363986120392742) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 1153055654958497812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682161262724) (lf 139648178307096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311429) (lf 109962706288712) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1098994319501459506) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 8560226090190170095654) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 7674728333653995716650) (lf 155655)) (node (lf 26940786663433) (lf 7527136356769936703512) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 98962489425972) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 950367286265937982) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432581) (lf 3260781) (lf 882808888305942588) (lf 84122371432581)) (node (lf 11215908654132681310224) (lf 113261375242286) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100949364644900102929465414) (lf 1071972718918615048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372022478413690945710) (lf 6936723444023752441864) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957261) (lf 13423108168) (lf 5435957261) (lf 5435957261)) (node (lf 12819292311) (lf 116562057658446) (lf 12819292311) (lf 12819292311)) (node (lf 581655) (lf 1004407180440879124) (lf 581655) (lf 581655)) (node (lf 8523833459) (lf 846770192460890126) (lf 8523833459) (lf 8523833459))) (node (node (lf 10671579283) (lf 9371657637358869921808) (lf 10671579283) (lf 10671579283)) (node (lf 69823216607263) (lf 927837185984806952) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353237) (lf 950362886877184042) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 1153019372147982372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3547567) (lf 936852081955274800) (lf 1335443)) (node (lf 783720904639398026) (lf 98966650126366) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455598217) (lf 100062001053750) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 1044951125180874820) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3424633) (lf 1153029269497610302) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 12080578612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 846753701330124812) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846348531) (lf 8560136001704948105224) (lf 16846348531) (lf 16846348531))) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399027) (lf 16913399932) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 122606552743972) (lf 2023575) (lf 2023575)) (node (lf 141304224768189) (lf 140751447654414) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6509813777) (lf 864770297587777552) (lf 6509813777) (lf 6509813777)) (node (lf 9371810785588483047582) (lf 6442926120) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843843) (lf 122608163455024) (lf 843843) (lf 843843)) (node (lf 3293461) (lf 765703199339659302) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 140750642249776) (lf 11074084997)) (node (lf 34637904994347) (lf 12214255656) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772262603) (lf 1135012667536113728) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1071984268823871592) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 3441023) (lf 1099005860212736104) (lf 95117487743109)) (node (lf 11363716799950764670996) (lf 13690830906) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132505178579089) (lf 116009617113102) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104664576213) (lf 1153055654153191432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 138554572824700) (lf 117110136283269) (lf 117110136283269)) (node (lf 1423172670715281460) (lf 9297942726354516951070) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 761931) (lf 1071979317867429924) (lf 761931) (lf 761931)) (node (lf 141304358985975) (lf 6936777493816350752788) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 95669054816302) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 17180549168) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 801732000385220646) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 855781792983531570) (lf 11208302727)) (node (lf 61026049777679) (lf 12886310976) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1004396184519131144) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090831) (lf 7010393326728413020168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723245044590043142) (lf 548904) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702859460757) (lf 139650862661696) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 14966161422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 8560136003903971360780) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 109960827043856) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 7379562407478526738462) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 950373881725190182) (lf 1826971) (lf 1826971)) (node (lf 141304224686273) (lf 7010510435711887654948) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 56628540203047) (lf 711652310450946072) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 16107536504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 950363987596787772) (lf 15638241477) (lf 15638241477)) (node (lf 3326257) (lf 140748629311526) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3195197) (lf 1153035865225297962) (lf 1106053)) (node (lf 57727649128485) (lf 864774699392434200) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 9298023803242437673012) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1044951124778221630) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3211631) (lf 936852083834486844) (lf 684626317392527492)) (node (lf 11215908654132681310224) (lf 11677925422) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100949364644899552838074382) (lf 140751649439752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314385) (lf 7674611221371986198536) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44533509398537) (lf 13825761358) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642841255) (lf 138552290541646) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 1044957719029415956) (lf 1827033) (lf 1827033)) (node (lf 16980599027) (lf 114354578391054) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080563215) (lf 927820693310341136) (lf 2080563215) (lf 2080563215)) (node (lf 140200686117047) (lf 1135002771930857512) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 950367284923760682) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 846766897147379748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1098981670956531760) (lf 872488965)) (node (lf 1053937981793255562) (lf 109961766567966) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311039013001) (lf 9371810780636921724982) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 1071972722945146948) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3539321) (lf 1153055657777070142) (lf 13624254603)) (node (lf 33538661834789) (lf 105565330604086) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395921) (lf 1004407179904008204) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 7674701293364533772296) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67624059232307) (lf 139654889193596) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 1004406082002976804) (lf 5973385289) (lf 5973385289)) (node (lf 139104664395965) (lf 738671705970737172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092313) (lf 9371810759746200797200) (lf 6510092313) (lf 6510092313)) (node (lf 4362592317) (lf 927853678659469352) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 116011630624816) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 8560054953404329705510) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 127550597431344) (lf 13221601413)) (node (lf 26941189316623) (lf 13690830888) (lf 26941189316623) (lf 26941189316623)) (node (lf 8634004080183119200394) (lf 16107110496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517284) (lf 130856044576876) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 774698310208405636) (lf 10939924496) (lf 140753863868524) (lf 774698310208405636)) (node (lf 16443154611) (lf 1966138) (lf 16443154611) (lf 16443154611)) (node (lf 1080978823360118928) (lf 14965669902) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104664461493) (lf 666609713886167052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 684626312090026000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557138605) (lf 1080962877219045406) (lf 106115557138605) (lf 106115557138605)) (node (lf 1007699) (lf 140752454975524) (lf 1007699) (lf 1007699)) (node (lf 141304358953151) (lf 7674692292762348781588) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414891845003001860) (lf 109961363914776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 900818893063913524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1004406082942500914) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 8560136018197622521894) (lf 3457321) (lf 3457321)))) (node (node (node (lf 891803995751907463) (lf 3162467) (lf 9002947954557074407474) (lf 891803995751907463)) (node (lf 131403384971431) (lf 14228488276) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 846751502306869256) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 846751500762988552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 26939175854093) (lf 11678277678) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680295) (lf 13422559304) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 17181597710) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 1153029266142167052) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 9664462864) (lf 12282159239) (lf 12282159239)) (node (lf 35738356146207) (lf 864777996316704798) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 116009617686566) (lf 2056395) (lf 2056395)) (node (lf 141304157569216) (lf 1153012775078117412) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 88859811120682653817520134) (lf 954857689203769368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 9371765740242601426990) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 950373883201585212) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 140748897255466) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3326269) (lf 855781789896425520) (lf 1597573)) (node (lf 1400875) (lf 918817893310365720) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 918833286473154612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1071972722542493758) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609030) (lf 3482023) (lf 8781695117560772362300) (lf 900803498022609030)) (node (lf 32439150206995) (lf 12080070708) (lf 32439150206995) (lf 32439150206995)) (node (lf 1071978771065200842) (lf 1004384090159480844) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153054011731804368) (lf 936823494652854280) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114358941221000) (lf 786467) (lf 114358941221000) (lf 114358941221000)) (node (lf 12282405017) (lf 14228062292) (lf 12282405017) (lf 12282405017)) (node (lf 1728711) (lf 1098994317488193556) (lf 1728711) (lf 1728711)) (node (lf 1144052860663513322) (lf 936852081955274766) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 999903581552459926) (lf 1143993478645350416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015642808479) (lf 954862082686615592) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826975) (lf 122606955888682) (lf 1826975) (lf 1826975)) (node (lf 3293453) (lf 8560145024297365651492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1044939574134423600) (lf 1409392645)) (node (lf 103915460010125) (lf 10603986974) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 1144019866924613690) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 140751649931332) (lf 1925227) (lf 1925227))) (node (node (lf 1206973497100812292) (lf 3391869) (lf 1153049061109858372) (lf 1206973497100812292)) (node (lf 64324987412517) (lf 116560447045686) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 116007872856076) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727597867093) (lf 936823496532164616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182836929063844724740) (lf 95669055676462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 864777994169024542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 1004410480049553444) (lf 8120967257) (lf 8120967257)) (node (lf 1153060609606779068) (lf 8560027921910960783380) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 303139) (lf 131951059795984) (lf 303139) (lf 303139)) (node (lf 12953575613) (lf 1144027563506122792) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 122609505796144) (lf 1876131) (lf 1876131)) (node (lf 3277089) (lf 855775192826642470) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 17180753968) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 1966120) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 116007603650568) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399468108) (lf 17181597804) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 918828891447050372) (lf 13087473688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685058213) (lf 109964048269376) (lf 12685058213) (lf 12685058213)) (node (lf 696403) (lf 116011227922446) (lf 696403) (lf 696403)) (node (lf 1135041812513980596) (lf 846753699786522636) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080579607) (lf 86871082516496) (lf 2080579607) (lf 2080579607)) (node (lf 105565801316524) (lf 819742000042917918) (lf 105565801316524) (lf 105565801316524)) (node (lf 104576584825608356753915930) (lf 950357389050527782) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099734106334) (lf 1153025968144105492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692565637) (lf 10201333784) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 109962706092090) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 950373882530496562) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 1153024869840420902) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 7674701321951836094524) (lf 40134926082057)) (node (lf 1071961176664260774) (lf 16912842876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117504253868195217548) (lf 1004407179635572744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 1153002877594271752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898505) (lf 12215148598) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503578662) (lf 139651399532616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 950350790772703252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583272) (lf 1153055654421626892) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268893333) (lf 139647641436176) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148511) (lf 954849990474891294) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 1098994318696153126) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 936838887815643172) (lf 3227907) (lf 3227907))) (node (node (lf 819750800901554310) (lf 7084333434206809341976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165191) (lf 7379562416274619760686) (lf 13893165191) (lf 13893165191)) (node (lf 7986815079) (lf 122608163848252) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 7010609518202224869418) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 1153024870108856362) (lf 90117)) (node (lf 26940786663461) (lf 864774695634288664) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1135002771931267118) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 140751649865788) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432583) (lf 3178861) (lf 1153025970828460092) (lf 84122371432583)) (node (lf 26941189333009) (lf 105564793733166) (lf 26941189333009) (lf 26941189333009)) (node (lf 1695823) (lf 1044957718224109576) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8560027915313891016712) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175837705) (lf 12886237248) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388631) (lf 13691191372) (lf 12282388631) (lf 12282388631)) (node (lf 729111) (lf 950357387842568212) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 846767993437601806) (lf 2056315) (lf 2056315))) (node (node (lf 972861642219094152) (lf 7526983229984559317008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307647519) (lf 9372080983420424912926) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369941) (lf 116009885630506) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 7674647265562168016932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3440961) (lf 140749434142768) (lf 1204363)) (node (lf 96218878664843) (lf 10603528222) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 1135006070466150452) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 140752455188542) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3252619) (lf 9003083068043453907004) (lf 2885787659)) (node (lf 133602945163411) (lf 116560312827956) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 76971384373260) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 7010609499510527197192) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1966275) (lf 1204243) (lf 1204243)) (node (lf 12215287960) (lf 16912449632) (lf 12215287960) (lf 12215287960)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967)) (node (lf 14020088513050675216444) (lf 1098982770468175886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4362330137) (lf 9297942718657935556624) (lf 4362330137) (lf 4362330137)) (node (lf 1144019871287656622) (lf 100062001020968) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 827459) (lf 122607492284464) (lf 827459) (lf 827459)) (node (lf 3293455) (lf 9003056033251550101540) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 1044942872669356080) (lf 4630814725)) (node (lf 103365704188044) (lf 1409064) (lf 103365704188044) (lf 103365704188044)) (node (lf 1663051) (lf 954868682172563520) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1098994321514725456) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 3359103) (lf 140751447883856) (lf 95117487743115)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595473) (lf 116008409006094) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434676557187077582389300) (lf 9003056017858387312648) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516071190661) (lf 1135002771931029550) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723839311931) (lf 6715398556030482104350) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 116009483468836) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 81371108605972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 10200875032) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 138546787581992) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 130856849883184) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 140748628820006) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 846774593728774194) (lf 2617434119)) (node (lf 61026049810447) (lf 12081004596) (lf 61026049810447) (lf 61026049810447)) (node (lf 59929625468941) (lf 950350789967396872) (lf 59929625468941) (lf 59929625468941)) (node (lf 13503584176538450182190) (lf 630578715562180616) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 81605370651179753903570950) (lf 10940039198) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16443154581) (lf 16107700288) (lf 16443154581) (lf 16443154581)) (node (lf 1744981) (lf 127557509644302) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 140746883989516) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 100065222246416) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 86867861520414) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 1004407181648838694) (lf 1810587) (lf 1810587)) (node (lf 141304359002353) (lf 747687701318516772) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113556504708) (lf 711652306692849688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 131954818515016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 140751649783858) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 9003056034351061729318) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 9002893906963499352106) (lf 155659)) (node (lf 57727649128487) (lf 7600923333064909127704) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 7379562419573154644020) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1004410481794383934) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499205) (lf 3309933) (lf 8781532987974186729532) (lf 110510650499205)) (node (lf 1369129474381430824) (lf 116559910174766) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 100948774286038799349235726) (lf 1071979315988381704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363561) (lf 7674593206973476683784) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44533509398541) (lf 13423370312) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577454263) (lf 13825212494) (lf 16577454263) (lf 16577454263)) (node (lf 974871) (lf 950367283447365652) (lf 974871) (lf 974871)) (node (lf 8523833451) (lf 140748897206286) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579275) (lf 783705503087001616) (lf 10671579275) (lf 10671579275)) (node (lf 96111964126363120197550110) (lf 95663954444328) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16980353229) (lf 1004406082405629994) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 7010609514903689986084) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1044938474622779440) (lf 1597587)) (node (lf 1053937981860438178) (lf 100066161770526) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 128107668906181) (lf 1135007169977466934) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 1044957722250641476) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5033287691) (lf 3449251) (lf 1153049060707205182) (lf 5033287691)) (node (lf 1089970077883973778) (lf 138550545711156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750412305) (lf 950362884863918092) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 846751503984590856) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 17047617662) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 950357388916310052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139105067245757) (lf 140753058463758) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6510092319) (lf 79171280125968) (lf 6510092319) (lf 6510092319)) (node (lf 1144019320927797406) (lf 139646432919592) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942187) (lf 104459175182384) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 6567806593440074252326) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 1044949469739221040) (lf 13221568645)) (node (lf 26941189349391) (lf 475176) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 954873078608461896) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 1099005866588143720) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 3473791) (lf 140753058496616) (lf 112709673787525)) (node (lf 12685058227) (lf 13825065018) (lf 12685058227) (lf 12685058227)) (node (lf 132505178546321) (lf 122606686879758) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104664576181) (lf 76969035284492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11658900736126696767540) (lf 9371729702649489375262) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007709) (lf 1098994318561935396) (lf 1007709) (lf 1007709)) (node (lf 141304358985967) (lf 7674647256766074994708) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773132748219717271556) (lf 100065759117336) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 95669055127598) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 17181597744) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 1153019372282200102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 8781505960878864318514) (lf 13355786375)) (node (lf 61027123585039) (lf 13423181896) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724082829) (lf 122604673695752) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 7674476113383164837896) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 1597480) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 112163608428616) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 130856044576782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 846753703007846412) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 112159850332176) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 7527136360068471586846) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 1004417077253636134) (lf 1728715) (lf 1728715)) (node (lf 141304291885296) (lf 7674593222366639472676) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88858040197222780681601030) (lf 83569326489624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 138554572636284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1004407183125233724) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 801734195516145706) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 1098971775352274986) (lf 1138821)) (node (lf 57727112224777) (lf 9298023787849274884120) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1080973873811882036) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1044957721847988286) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 8781587031169715273788) (lf 7379382255801213173892)) (node (lf 1369129474381381648) (lf 138550143057966) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 131405666967751) (lf 140752454746120) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541480) (lf 846751500763267080) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5436219409) (lf 13826023502) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322675) (lf 139651802185806) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 116008409726996) (lf 1777863) (lf 1777863)) (node (lf 16980599019) (lf 17180262414) (lf 16980599019) (lf 16980599019))) (node (node (lf 4228112399) (lf 79171279978512) (lf 4228112399) (lf 4228112399)) (node (lf 106115691307167) (lf 1144009971319816232) (lf 106115691307167) (lf 106115691307167)) (node (lf 778271) (lf 950373881993625642) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 8781496945983028166692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 140750105313328) (lf 1409359877)) (node (lf 103915460059301) (lf 112160789856286) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035209) (lf 1144014369366736950) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 1071979320014913604) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476885643) (lf 3187075) (lf 936856481880997956) (lf 11476885643)) (node (lf 33538661834773) (lf 109963377180726) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750363153) (lf 950367282910494732) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867123) (lf 1153025967338799112) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 95662008287272) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 783713199668396062) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 950363985986175012) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975708) (lf 6567779561946705330196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092305) (lf 918813496874467344) (lf 6510092305) (lf 6510092305)) (node (lf 4362592305) (lf 954875276826345512) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 122608700391472) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1153014974235623462) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 1099005860212703280) (lf 11074183301)) (node (lf 61026184060967) (lf 13825065000) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 116009617580070) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933196) (lf 130856849883244) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 918813498284261508) (lf 9664225296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460787) (lf 983098) (lf 134702859460787) (lf 134702859460787)) (node (lf 1080978823360086160) (lf 116010422517774) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 139104664330421) (lf 1153002877862707212) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 7084234350616960499728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139101174472885) (lf 810734802398773278) (lf 139101174472885) (lf 139101174472885)) (node (lf 679963) (lf 950352991003951142) (lf 679963) (lf 679963)) (node (lf 141304358887615) (lf 846758101054357524) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927598900822020) (lf 112160387203096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 918833291573428276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 855781791305809970) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 846767996659007526) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1153035865762168882) (lf 1122313)) (node (lf 131404458746027) (lf 1409120) (lf 131404458746027) (lf 131404458746027)) (node (lf 121510062301325) (lf 950362884595482632) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203907735759) (lf 936823494652575752) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898509) (lf 13087653934) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307680279) (lf 16107765832) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 17181696014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 9002947933666353479692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 16107307024) (lf 1253401) (lf 1253401)) (node (lf 69823350956079) (lf 864777997927317534) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 122606687453222) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 801730896981262372) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 94568201322520) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503794375) (lf 864786790262194222) (lf 15503794375) (lf 15503794375)) (node (lf 1099005867796758692) (lf 1044951124644003900) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309875) (lf 7010564482205951082538) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3162431) (lf 1044932977064558640) (lf 1138823)) (node (lf 10994520702000933650442) (lf 954846690329395224) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485861384) (lf 954862083492184116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500754985) (lf 1071979319612260414) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900803498022609028) (lf 3178869) (lf 1153049060572987452) (lf 900803498022609028)) (node (lf 32439284424723) (lf 105565196386356) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978771065200838) (lf 1004392886252634124) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140753663492304) (lf 1044909887320358920) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 114358941221000) (lf 1335392) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953510041) (lf 138552693194836) (lf 12953510041) (lf 12953510041)) (node (lf 2023635) (lf 1099000914557960212) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 1044938474622779406) (lf 2072701) (lf 2072701))) (node (node (lf 122058542669978) (lf 918828891647868944) (lf 122058542669978) (lf 122058542669978)) (node (lf 140200551833775) (lf 98962489376808) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517712) (lf 1071972721200316458) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 1153025969217847332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 104460852903984) (lf 2483134469)) (node (lf 846771849111306380) (lf 16107421726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 116554675683386) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1044951125986181200) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 140750642577476) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 12214599734) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595533) (lf 1071979316256817164) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727597867061) (lf 8781587002582412951560) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645083369476) (lf 11544059962) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550600218) (lf 86867861372958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288921) (lf 950373881590972452) (lf 6510288921) (lf 6510288921)) (node (lf 1139548161054572732) (lf 9002749779680795328532) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 79172891050000) (lf 319523) (lf 319523)) (node (lf 141300197744829) (lf 138546787385384) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925351) (lf 127557509644336) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 936839987327270950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3359067) (lf 140753461166128) (lf 1105927)) (node (lf 34637770743847) (lf 983080) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 122604673417224) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 17181696108) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 94568939978776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685058197) (lf 112163071557696) (lf 12685058197) (lf 12685058197)) (node (lf 1745107) (lf 122608297689102) (lf 1745107) (lf 1745107)) (node (lf 1135041812513849524) (lf 855760899175481356) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677910023) (lf 9664004112) (lf 1677910023) (lf 1677910023)) (node (lf 138551351550132) (lf 1080963976730689566) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827037) (lf 1004400584578973734) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 936830093601931284) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810742502000967812) (lf 16107372568) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 112161729380410) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1044951123972915250) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 8560145025396877279270) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 8560145037491505184828) (lf 79790579942186610048679940)) (node (lf 130853629149350) (lf 17047060606) (lf 130853629149350) (lf 130853629149350)) (node (lf 936861435992506508) (lf 950367282642059272) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473615) (lf 13087719478) (lf 3288473615) (lf 3288473615)) (node (lf 11437512784544503578646) (lf 113263388508236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 1004393986301149204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583256) (lf 140747420631054) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10268893321) (lf 711647908646338576) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705591) (lf 9298113863140357341214) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 1099000915765919782) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 1044925280483147812) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981531652258) (lf 9297942723055982067736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503777927) (lf 7822284274044454305838) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 1071972722408276028) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 7674692304856976687146) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 855777394937020458) (lf 155653)) (node (lf 22542605918217) (lf 83569326637080) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 819754094670823476) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 140750105600060) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499207) (lf 3195245) (lf 7674728343549600366652) (lf 110510650499207)) (node (lf 35737416622097) (lf 109962840309806) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028331806735) (lf 116007604420616) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762365821102) (lf 1153011673687425032) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 44531361882121) (lf 12885450816) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388723) (lf 138552156323916) (lf 16577388723) (lf 16577388723)) (node (lf 974931) (lf 950362885400789012) (lf 974931) (lf 974931)) (node (lf 8523849851) (lf 855775192826560526) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 711647912404434960) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 95661404307496) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 122606955397162) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 8560090981101837107236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3506497) (lf 855787287454646320) (lf 1335435)) (node (lf 129204361732267) (lf 11544018974) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147913) (lf 131953475911732) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757367775272) (lf 950373883738456132) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5033271307) (lf 3375481) (lf 1153052359107919932) (lf 5033271307)) (node (lf 819754100241744018) (lf 12080382004) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 44535523155985) (lf 122604942131212) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 7231970428395444469768) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 1335416) (lf 1812111379) (lf 1812111379)) (node (lf 12886392984) (lf 17046683744) (lf 12886392984) (lf 12886392984)) (node (lf 2023623) (lf 950352990869733412) (lf 2023623) (lf 2023623)) (node (lf 14020088513050138345532) (lf 140750239547406) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6509813785) (lf 7084360451406527102992) (lf 6509813785) (lf 6509813785)) (node (lf 1144019871287656606) (lf 1144014369366392872) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 103359663538224) (lf 876647) (lf 876647)) (node (lf 3227925) (lf 1153049058962374692) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 107759387836464) (lf 9463472261)) (node (lf 1433647) (lf 11677319208) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 9298113881832055013440) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 127557509677160) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 3383707) (lf 1153052360450097232) (lf 112709673787531)) (node (lf 11363464594523139899412) (lf 12885426234) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 132505178579145) (lf 116009482878990) (lf 132505178579145) (lf 132505178579145)) (node (lf 112434676543674628493180980) (lf 1153049057083326472) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108257235077) (lf 138554572242979) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723570860085) (lf 783713200473751582) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368537) (lf 122606553235492) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544365527102) (lf 1098959680723877908) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 11543969816) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 810743601981456430) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 134154579509296) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 7010564480006927826982) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 9002857882564526833714) (lf 4765048839)) (node (lf 34637770711055) (lf 12215222326) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 1004393985495842824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 630578717843881992) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723237347941498886) (lf 13087522846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 12885884992) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 127558314950670) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1153019370537369612) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 9664151568) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244527) (lf 1134993975837933598) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827019) (lf 950367284655325222) (lf 1827019) (lf 1827019)) (node (lf 141304359002305) (lf 6567788577942053109796) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 711652307900809240) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 954875282731991116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 140752455090226) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 1153049059096592422) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 1153029268155433002) (lf 548875)) (node (lf 57727112241161) (lf 7822284261949826400280) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 7822284277342989189172) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 950373883335802942) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370117) (lf 3342701) (lf 1153029269363392572) (lf 110511187370117)) (node (lf 1369121227842846736) (lf 11677728814) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100949364644900102929465358) (lf 1098994316682887176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 8560036922513145774088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473609) (lf 13691543628) (lf 3288473609) (lf 3288473609)) (node (lf 12282290327) (lf 16107814990) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038938879508502) (lf 950373880517230612) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 103358119936014) (lf 8523833403) (lf 8523833403))) (node (node (lf 86871821664394) (lf 864770297587630096) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691372719) (lf 131953072652328) (lf 106115691372719) (lf 106115691372719)) (node (lf 794719) (lf 950363986388828202) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 7674692301558441803812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 103361341259824) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 10603675678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 1144014369366425654) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 116011630952516) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3473785) (lf 1098982770468552766) (lf 10403029131)) (node (lf 1089971177395601554) (lf 139650057355316) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395977) (lf 1004406080392364044) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 8781496930589865377800) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 16912449656) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 1004400584444756004) (lf 1777753) (lf 1777753)) (node (lf 141304224719037) (lf 17180753934) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362280977) (lf 1143993478645497872) (lf 4362280977) (lf 4362280977)) (node (lf 1581121) (lf 131954280759336) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 116011227922480) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 6936741474914936373286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 1098992666072973360) (lf 10000375941)) (node (lf 61026184060971) (lf 12885426216) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 954876377143345230) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498567338) (lf 1099005867393450088) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112711552868493) (lf 3506559) (lf 1099009158747635820) (lf 112711552868493)) (node (lf 12148170917) (lf 14227767354) (lf 12148170917) (lf 12148170917)) (node (lf 1080978823360118984) (lf 116009885581326) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 134706483601589) (lf 846753699786244108) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954846693886673028) (lf 5829855753602429288464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423205656064114740) (lf 7822230222052832739358) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 761883) (lf 1099000915631702052) (lf 761883) (lf 761883)) (node (lf 141304358985919) (lf 9002812830075578630164) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10773348927599102173218) (lf 10201022488) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 46734412161093) (lf 95669055324206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 17181696048) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 7010609516003201613862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 1153025970157371442) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 13691617356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 950357387037261832) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 1152998479547695112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9346855575561) (lf 1409187) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 113263120072776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 130856849883150) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 1153024868095590412) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 113259361976336) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 7600923336363444011038) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 1044951123167608870) (lf 2056403) (lf 2056403)) (node (lf 141304291885248) (lf 8560036937906308562980) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 88859811120685952419553314) (lf 94568201011224) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 950367286131720252) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 846770192460939306) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 140748897746986) (lf 1204357)) (node (lf 57727649128457) (lf 9371810764144247308312) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 9298059832039456702516) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 116011228299326) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3285391) (lf 1153035866433257532) (lf 900799099506311300)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 122604941852684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124957392) (lf 855758700152225800) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 114908697043081) (lf 14228414548) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 14227865684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 122605479493652) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 140749434142734) (lf 17114816755) (lf 17114816755))) (node (node (lf 86441664369572064459407374) (lf 131951059337232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117039) (lf 864790088797028392) (lf 140200686117039) (lf 140200686117039)) (node (lf 1827023) (lf 1044951123436044330) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 9002857874867945439268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 882809985133166640) (lf 2483101701)) (node (lf 95119232770189) (lf 113260301500446) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 9372080996614564446262) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582792) (lf 1098994320709419076) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624500363) (lf 3219847) (lf 8781587035567761784900) (lf 13624500363)) (node (lf 64325524299827) (lf 112162400469046) (lf 64325524299827) (lf 64325524299827)) (node (lf 12396644407632502259728) (lf 1004410478438940684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 66528306159669) (lf 7674728314962298044424) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46732801155093) (lf 105564055535656) (lf 46732801155093) (lf 46732801155093)) (node (lf 94902964506261946789871642) (lf 819741997224230942) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385241) (lf 1004407181514620964) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975676) (lf 6936714443421567451156) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1297071879068254224) (lf 9298077826646756917264) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 4362575921) (lf 131955086164008) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 114354779979824) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 801731996492890150) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 140753058463792) (lf 13221666949)) (node (lf 34637904994319) (lf 14227767336) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921925) (lf 116009886015530) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441399517260) (lf 134154579509356) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 7527046280383705464964) (lf 13087408144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 16912449594) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823225868432) (lf 116011093688334) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 134705544077493) (lf 7674611223571009454092) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087250813060) (lf 684626314640162832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139101174472877) (lf 9297969747952281223198) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007691) (lf 1004396186532397094) (lf 1007691) (lf 1007691)) (node (lf 140204578824383) (lf 9002857866071852417044) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413499013) (lf 113259898847256) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 131953476337716) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1004407182454145074) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 8781496947082539794470) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 1153055656971763762) (lf 40133852274697)) (node (lf 131404458746023) (lf 1966252) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 1004406080123928584) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735727) (lf 7674512142180183867400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973577) (lf 12080930868) (lf 1140973577) (lf 1140973577)) (node (lf 34638307581975) (lf 13422755912) (lf 34638307581975) (lf 34638307581975)) (node (lf 8117540287063797563540) (lf 950349691261059092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280365750) (lf 9003056020057410568204) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1677893641) (lf 9664659472) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956063) (lf 9371810767442782191646) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 1071972720931880998) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 846766893926055972) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 94568201519128) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 1135002771930955822) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1044957721713770556) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 801734199408476202) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 97863783039024) (lf 1204359)) (node (lf 10994736881380318601250) (lf 954846691940007960) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128106595147973) (lf 9298113875234985246772) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 1098994320306765886) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 3228021) (lf 1071960072790048828) (lf 1138699)) (node (lf 92484965266054652776169490) (lf 109963242962996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998051014) (lf 1004393985764278284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 140746615554056) (lf 1990771) (lf 1990771))) (node (node (lf 13959831692) (lf 786499) (lf 13959831692) (lf 13959831692)) (node (lf 12953493657) (lf 139652204838996) (lf 12953493657) (lf 12953493657)) (node (lf 1728663) (lf 140751649538068) (lf 1728663) (lf 1728663)) (node (lf 68727732084845) (lf 103361341259790) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122058542669974) (lf 7084333429808762830864) (lf 122058542669974) (lf 122058542669974)) (node (lf 140200551833759) (lf 131953475354664) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 1098994318964588586) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 8560226089090658467876) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 1071961172301299760) (lf 4630618117)) (node (lf 103365704237220) (lf 10604183582) (lf 103365704237220) (lf 103365704237220)) (node (lf 8560262138234951729288) (lf 1144052852273938490) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255283307) (lf 1044957723055947856) (lf 8255283307) (lf 8255283307))) (node (node (lf 1207006482650996746) (lf 3441021) (lf 9003083072441500418116) (lf 1207006482650996746)) (node (lf 33538661720085) (lf 16107618358) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 1098994316951322636) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306044981) (lf 9002947931467330224136) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10182981059645284720644) (lf 13087637562) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124557991190806554) (lf 131951998861342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 1004417077119418404) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609204125884) (lf 1153011674492731412) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 352291) (lf 131951059992592) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 139646433230888) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 127558314950704) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 1044926379994775590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 140753863868464) (lf 1006706695)) (node (lf 25841409253391) (lf 16912449576) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 950340894362599432) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 1099009165123027054) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43433863553039) (lf 864780748853870616) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443220149) (lf 113262583201856) (lf 16443220149) (lf 16443220149)) (node (lf 1728707) (lf 116011630624782) (lf 1728707) (lf 1728707)) (node (lf 1103514964915290292) (lf 882782497342357516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3691192343) (lf 11543904272) (lf 3691192343) (lf 3691192343)) (node (lf 138551351550124) (lf 9297978755151535980574) (lf 138551351550124) (lf 138551351550124)) (node (lf 1810643) (lf 950362886608748582) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 9002947938064399990804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026919682631049378) (lf 10201530392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377247941) (lf 113261241024570) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 116010422992946) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 1153025969352065062) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 855787290541670460) (lf 79791760605864921497911300)) (node (lf 130854635823274) (lf 98967723868206) (lf 130854635823274) (lf 130854635823274)) (node (lf 990906280989769868) (lf 950373879711924232) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773255855) (lf 738665108900970504) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5435957263) (lf 1335354) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544503480342) (lf 116561923440716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729171) (lf 950352989795991572) (lf 729171) (lf 729171)) (node (lf 13872496543863466164312) (lf 846766893925957646) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268876937) (lf 6420178585559972954128) (lf 10268876937) (lf 10268876937)) (node (lf 34638576082975) (lf 86869472444446) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 140748629106726) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 1098968476816900132) (lf 3260675) (lf 3260675))) (node (node (lf 1035923583015338118) (lf 819738698957897752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 864786792409727022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1071979319478042684) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 8560136020396645777450) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 1153025969620500522) (lf 90119)) (node (lf 57727112241189) (lf 7379562404179991855128) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9371765743541136310324) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 140752455172156) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370119) (lf 3244397) (lf 8560172059089269456956) (lf 110511187370119)) (node (lf 35737416572945) (lf 112161863598126) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028197556239) (lf 122604674187272) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762097385646) (lf 747672308155727880) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473613) (lf 13087801408) (lf 3288473613) (lf 3288473613)) (node (lf 12819292327) (lf 139651667968076) (lf 12819292327) (lf 12819292327)) (node (lf 974919) (lf 950363984912433172) (lf 974919) (lf 974919)) (node (lf 8389615675) (lf 140748628738062) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959676955) (lf 711647914015047696) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 918829986595848232) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 950357389318963242) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 9002812838871671652388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3522881) (lf 882808885621522480) (lf 1597579)) (node (lf 129204361715851) (lf 95668115193886) (lf 129204361715851) (lf 129204361715851)) (node (lf 128107132035269) (lf 1135006070466347060) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757233557544) (lf 1004417079266902084) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812062219) (lf 3408249) (lf 1153055657642852412) (lf 1812062219)) (node (lf 1089971177462849698) (lf 16107601972) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 53331750412361) (lf 950357387305697292) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 7674692286165279014920) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 1597560) (lf 3422724115) (lf 3422724115)) (node (lf 12886376600) (lf 1966200) (lf 12886376600) (lf 12886376600)) (node (lf 1630359) (lf 1004396186398179364) (lf 1630359) (lf 1630359)) (node (lf 141304224768245) (lf 140750642249742) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 4362330129) (lf 1080962876279521296) (lf 4362330129) (lf 4362330129)) (node (lf 1144019871287591070) (lf 105557411708968) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 942183) (lf 116011093688368) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 1153055656032239652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 1098986069003108400) (lf 10000343173)) (node (lf 26941189349415) (lf 12080021544) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893214411) (lf 105561170116672) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 127558314983528) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 3408255) (lf 1153055658985029712) (lf 112711552835723)) (node (lf 11363716799950764785684) (lf 13422362682) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912724066449) (lf 122606552645646) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676557187076642734132) (lf 140746616045576) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117110136316053) (lf 138554572243011) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311925) (lf 7084333437505344225310) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564270233) (lf 1071972720797663268) (lf 14564270233) (lf 14564270233)) (node (lf 14093884494345342271550) (lf 140747420860436) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1466531) (lf 95667712540696) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 819750801236213806) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 134155384815664) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8560090982201348735014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 1153024870645727282) (lf 10134560903)) (node (lf 61027123585063) (lf 1409082) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 950352988990685192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735787) (lf 6936606350433440595976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723245044590043146) (lf 1335336) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 14160855054) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896951) (lf 7674692288364302270476) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 105562780467216) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 1144001175226892318) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 1004410480183771174) (lf 2056415) (lf 2056415)) (node (lf 141304358904001) (lf 6936723459416915230756) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 30239724216359) (lf 7084261376612771282968) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 1144026467081896012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 855787288863948860) (lf 16443580645) (lf 16443580645)) (node (lf 3309873) (lf 1098969576329019430) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 936842188229836842) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 864774697781821464) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 864790092555223092) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1004417078864248894) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 3162479) (lf 8560226102284798001212) (lf 110511187435657)) (node (lf 1369129474381430800) (lf 16107552814) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100949364644900102929432590) (lf 1099000913752653832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363537) (lf 1153012773199069192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435957257) (lf 13691805772) (lf 5435957257) (lf 5435957257)) (node (lf 16577388711) (lf 13825409102) (lf 16577388711) (lf 16577388711)) (node (lf 1777875) (lf 1044951121959649300) (lf 1777875) (lf 1777875)) (node (lf 17114833147) (lf 104457765781518) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 918813493921382416) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 95665565057064) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 1004407181917274154) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 8560136017098110894116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1071960072789655600) (lf 1089541)) (node (lf 1053936882281627786) (lf 105563719991326) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582820) (lf 122608700719172) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476770955) (lf 3506553) (lf 140750239924286) (lf 11476770955)) (node (lf 1482805) (lf 12214288438) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 950363984375562252) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 1153024867827154952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 17046986878) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487963) (lf 17046683768) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288981) (lf 950362886474530852) (lf 6510288981) (lf 6510288981)) (node (lf 141304224522429) (lf 6125057704176870785044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509764625) (lf 864770301345923088) (lf 6509764625) (lf 6509764625)) (node (lf 35738356260913) (lf 1144019866924613672) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 122608297689136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 7010528451209908797478) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 140751447654448) (lf 11074117765)) (node (lf 34637904994343) (lf 13422362664) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 116556286394452) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478797) (lf 140753059438696) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835717) (lf 3539327) (lf 140753461166188) (lf 112711552835717)) (node (lf 12148170901) (lf 786490) (lf 12148170901) (lf 12148170901)) (node (lf 941365585509941392) (lf 122606955347982) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664461525) (lf 936825693675831308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813074) (lf 684626310882066448) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1423205656265465908) (lf 810734800788160542) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 680011) (lf 140751649669156) (lf 680011) (lf 680011)) (node (lf 141304358953199) (lf 1153019371074240532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348921001831055364) (lf 105563317338136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 98967589699636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 950362887414054962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7674692302657953431590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 882803390747803698) (lf 13356032135)) (node (lf 105015105904807) (lf 13825835086) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301381) (lf 1004400582565707784) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058063) (lf 74770012028936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140973581) (lf 1597612) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 134154579509262) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 9002893890470824935436) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 116557896908816) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 7822284265248361283614) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 1044957720237375526) (lf 1728667) (lf 1728667)) (node (lf 141304291786944) (lf 9002758795676143108132) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 88859811084653856798556166) (lf 900814493675225112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302198343) (lf 819750793585803310) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 936852082156765244) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 855777391849898026) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 1153055656434892842) (lf 1335429)) (node (lf 10920940892388331929608) (lf 900803494800850968) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135164195684672269221896) (lf 7822338320538517733428) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 122608298065982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 3342703) (lf 1044938474891575356) (lf 900803497552822404)) (node (lf 32439284441139) (lf 100067638165556) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728646) (lf 950340894631034892) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140753663541456) (lf 882780298319101960) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9731932296) (lf 14228676692) (lf 9731932296) (lf 9731932296)) (node (lf 12953510069) (lf 16107864148) (lf 12953510069) (lf 12953510069)) (node (lf 1777815) (lf 1071972719723921428) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 855787287454646286) (lf 17114816747) (lf 17114816747))) (node (node (lf 122056462254230) (lf 79172890591248) (lf 122056462254230) (lf 122056462254230)) (node (lf 140200686117023) (lf 900818886352863272) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 116009886122026) (lf 2089183) (lf 2089183)) (node (lf 3260685) (lf 1153024869706203172) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 936853181466918960) (lf 4630585349)) (node (lf 103915460059277) (lf 116558836432926) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 1135012667535654970) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957033566408) (lf 1099000917779185732) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1155085) (lf 3375485) (lf 9002947964452679057476) (lf 1155085)) (node (lf 29140480991253) (lf 113261912113206) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632368042000) (lf 1044957718492545036) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727597867109) (lf 8560226073697495678984) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46732801122309) (lf 138546787147816) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178124558541550665770) (lf 86865311236126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 950367284521107492) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 7674584206371291693076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1297089471254298640) (lf 9371864802941729341456) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1441187619047702576) (lf 131955220398120) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 116012436029488) (lf 1876163) (lf 1876163)) (node (lf 3178785) (lf 846767993437683750) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 134148204101680) (lf 13221798021)) (node (lf 61027123601455) (lf 786472) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 1004379691844468744) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 134155384815724) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891648401546) (lf 10939990040) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573461) (lf 17046683706) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 122608163454990) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 9002776796880513089548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 1080947483116503056) (lf 1237015) (lf 1237015)) (node (lf 139100905971885) (lf 819741997492781086) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007643) (lf 122606686961702) (lf 1007643) (lf 1007643)) (node (lf 140204310388927) (lf 1153024868632461332) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1144013272942362676) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 950367285460631602) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 9002857875967457067046) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 7231979464182001549372) (lf 40134926016521)) (node (lf 104465350082726) (lf 1409144) (lf 104465350082726) (lf 104465350082726)) (node (lf 990906280989769924) (lf 950363984107126792) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507191861423) (lf 8559955857719852957704) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 26939175854089) (lf 13087703092) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437260579116744491030) (lf 138551887888456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406036) (lf 1004392886789505044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 1098955282677858316) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573011789929414664) (lf 138548129792016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576148527) (lf 1080976071358775326) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 1071979318001647654) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 855774093315014692) (lf 3195139) (lf 3195139))) (node (node (lf 127005338427527) (lf 783709901938868248) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503843527) (lf 1144009971319914542) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 116011094081596) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 1153019372550635562) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1071954575231434800) (lf 1335431)) (node (lf 10994736874783047434250) (lf 83570937561112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 131953475715124) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 1099000917376532542) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1006739467) (lf 3277173) (lf 1098981670956924988) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 112162266251316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 950352989259120652) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 7674647250169005228040) (lf 7852679219) (lf 7852679219))) (node (node (lf 13959831688) (lf 1597536) (lf 13959831688) (lf 13959831688)) (node (lf 12886393012) (lf 1966176) (lf 12886393012) (lf 12886393012)) (node (lf 1827015) (lf 140752454844436) (lf 1827015) (lf 1827015)) (node (lf 68727329366077) (lf 1071960072789655566) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581552459926) (lf 7600842263873569800208) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551768223) (lf 1135006070465789992) (lf 140200551768223) (lf 140200551768223)) (node (lf 876645) (lf 140751649718314) (lf 876645) (lf 876645)) (node (lf 3211535) (lf 9002947946860493013028) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 140750239547440) (lf 2483200005)) (node (lf 95119165653132) (lf 138549069316126) (lf 95119165653132) (lf 95119165653132)) (node (lf 8560262142083443769480) (lf 7600959383852160712768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742795) (lf 116012436258896) (lf 7315742795) (lf 7315742795))) (node (node (lf 1207006482449645572) (lf 3506557) (lf 1153055658179723332) (lf 1207006482449645572)) (node (lf 64325524299813) (lf 12214796342) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595529) (lf 1099000914021089292) (lf 132505178595529) (lf 132505178595529)) (node (lf 66528305913909) (lf 1153035862943596552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516071190675) (lf 11544060024) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548349) (lf 1144001175226744862) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 1044951123033391140) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 8560036929110215540756) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 1135039057157390352) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 138554572242984) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 14160855088) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 1071947978161651750) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 7010609522600271380530) (lf 2617319431)) (node (lf 61026049810471) (lf 17046683688) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 950349690455752712) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 140753462091886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 878307490654584856) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148056213) (lf 116561118134336) (lf 12148056213) (lf 12148056213)) (node (lf 1990867) (lf 122608700391438) (lf 1990867) (lf 1990867)) (node (lf 1135041811574325428) (lf 936825693676109836) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3691241495) (lf 95667175669776) (lf 3691241495) (lf 3691241495)) (node (lf 138551150149804) (lf 9371765731446508404766) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810635) (lf 1004406082137194534) (lf 1810635) (lf 1810635)) (node (lf 9445881518900173848766) (lf 1153035863748902932) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026915284114751620) (lf 138548666662936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 139649520484410) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1071972721737187378) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 1153029267886997542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 8781505966376422457404) (lf 79791760605869320014209030)) (node (lf 130854635823270) (lf 100067235512366) (lf 130854635823270) (lf 130854635823270)) (node (lf 990904631520952460) (lf 1004417075240370184) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017742) (lf 6936714436824497684488) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398543) (lf 1597498) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819292339) (lf 13690994764) (lf 12819292339) (lf 12819292339)) (node (lf 729159) (lf 116008409235476) (lf 729159) (lf 729159)) (node (lf 1693419988264484952) (lf 140748494503950) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14563877013) (lf 711647909854298128) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 1135039058096914462) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402717) (lf 140751649685542) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 140748494602276) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 7084369463003828371480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 9371810776238875213870) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1098994320172548156) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 846770195682263082) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4542184c73d1cea2f4c75382e71d7a076474c8eb90bb61c7c1848b911d6e2e544a38beb128a2efc4a482cd03ae082c74f8e8b0d3e049c5e18ebb173e1fac3ba888311361964605c6c508a6455a5cfc61103b20704150829f065a2e7a5e1c63b0bee1b0a5c8c30905ce3af45e98ea71d721c7c2ed81c10bd6078431782cd0bea181474f8ebb037e1a7c31d89470d87194430dc5af110622cc438430985ce3af45e98ea71d721c7c2ed873d1cea07640e083091d6e17ac34581df03c23aec166863b1d3e19440df869f024e220c44387750ef61fac3d282a1053e0cb419482ef1d223ac411a83bd1cd60c9401c817302710c261738ebd17a63a9c75c871f1cea076474c86190d2a2e541668e9f037e1a7c09386c306123ac419483af05420d2c8a787ea86130b9c75e869f17a63a9c38f85db1d32070463f83bd0ea62f0c30d864907460e9c11883091337062c0cb461b85ce3af434f81bf17a63a9c38f85db1d22266c1968b911286186c89f4bc3837e091413982751d223a2c196820b0bfa24dc89f46c385ce3af434f81bf17a63a9c38f85db03b23a640e08bc30d86082c44d889d1d161dd43bd86110fd6221c150829f21b22e7e19482ef1d223ac413981fa972b18640ec9147173e10ec605473d97a63a9c1738ebd03b2070416f914703c217ac75b843b1d721c7c39e869b172a2e7c605cc150c3a309a5cec2751d612e5616f8bd31d4e076474c8769076a2e54607861d18151cf616f81d918262e7430e8c248e6b1cd42b0873ca2b3041c05c515789c613941f58eb4a2ab0f141f5515380de14aa8a8c2e71d7a2f4c7538eb90e3e176c32c482f87860f4c362882f112a227a895d12b0695453e459880ea29b114c06951498ca20a2c87cd13711092f4e16c82e71d7a07648a38eb50bc23ae48a28e6b08f611845e982331d22266c87c51458382013c11c81daa1f319040de80a308c243e28a1c28f22771e4c89bc8b50fc544360fc81fb003616ec11842e785ce44dc11a85ef038244347358eb903b2015c0ea8eb508f6118454f51378bde070489b42e78bde0704173913785c20772173c5ef03820b9c120804f221b0b840f042e79d223ae4320899b037a0b9c11c91471cd63ad405184610bba43e6884821e93373a4474c824b1ce51e0e3c880b883b307643c18ebc83b30abc0e081d903c2014c73a804f1cd600bc00a899b228e3ad48a482bb05823a7c75382a5046644ec7488eb9228a028c230821f0fda44320ecc99b229244dc0e091431d22076473582391d4e0cb48a68e9e83b3266c8a18e911d7217bc75e914503b217442d882af228e3ad41e19149038200f405184610ca6220c44387750ef61f4c416821f07a6091487c84e309ca07f473a801d02a54536157832b1d620bfc15382a50d4e04ac75e82c11ce91e163c2888ca29722cc3e35149837a3a448a1c7831336450c75e5137855e451c75a81c11d721e0c75e91451336450c748913703c200bc0278e6b0146118488687ed044144de3c18ebd1336450c74891451d72176c15791471d6a07042da91491cd608e475382b505821c7c74f8e7521b2435c441913b0eea1f4c89b5149814611848848220a28f070402b85f103c1266e75c82af1d3207044cd51458f063af475c82af1d3207043208e912286266e88c81db1d6a013c735847b08c2266a8a1c2af038208cc75382b505823a7c73a8053025607842da82aa8f073ae415781c10bde07740f08015005e013c02b80531cd63ad473a87830c823a441198ea70566443c74f47998c0a18ba3c1ceb90bba11841e185ef0ca6221c445877b0f0620b43cc83d309c602fc0518e9104663a9c15982d51d3d45063bd87caa27f44cc32087dd10f316bc3c288788f7322543dc513d876a0a2a89dce911d3243e412483111d6144e63e388b30fc144de10e86411d7144d639686d8a267190410e5131916a1f52897c12705391fc63bf87f0a25b028c1a4821b22571fb44075129878a015c2f883e6a24f1d4c3b75125878a015c2f883e88f531e0c3d447ed91661f4a240c7c9116a1fb2004c1bf0012016c14f82ef03fd11ee240855f08f5448e32b80bf2243222c88fc8610f3144763ca911b914620b288cc1c100ae17c40ef5117809e034288ac8872227228c3df51118bbe00fc0e9510f8d4e0aaa886c791017d21d63bd88750b5d442e324822ca213194c883c7d31166220a4cdce6b1ce6046c078899aa20b06f4030825d03dd1eb646287ac85ab1a9c16a86dca2073a0475382bd1ce9440605a8576a1ff1a9c2f386d6a1fb22a44558822a1f722b441dc899107543e67458e99048e3a4231bc6910c6b18dc2d886349d07082c1018e82a1ef165486e50f584e243c2879c42b083a14aa878c6490d0543be6d98db10a5532be6578cb10a5543b62cb83a91a694396872867ea1d714ac2bb86a90b9e1c5c37a50e9988e067c220c18b005910ee22085130875439e1e284f10bda0faa872c6470c8a15da871c8650c4f22ec42546258c4e167431250e1888a119286fc59507e2111c25c8496a1bb0fc424d50db888e11da343c64904611a1634385bb0d0943663208650988f05a40c4819e96fb179c3164b73852e0bea4ddc5410df5261e5b9898716fa069c4dd4987835606cc4c34b7396e6311c0d489ae815b02b40588576a1af04ac15450d58372073a869c04d01a5) (ReplayFast.packedGroup 6 0xabc15b82b91cea3af410e82970f96228c3eb821f0006001c0e7913f03d51f2e0dc87bf0f96073c00081ea843b076474085df037231f463f9133043a1f5c45988a30f761f2c0e7802f0002010c01d81ef03d63ad473585f50bfa0bbc1e285ed09e2439c23a8eb707d205542368153085610740bc8029025243aa609c82f1d22076474091651ce520be1398ebb0bfe20bc3e388b311061eec75d81d11d3e076474081b922ae3ae42ef863b0ca6073c22980431825455e0ec8e8103721cf40e65137a26e1ef206dc1c722ad035e06b801301b545b638d835aa2c7071c8b1516b8bda1b628b4cebb1ce6459e32182630152087a8b2c06104ba06e48b281ef0b3a16940e6915b22c145960dc87c70f9222cc45a87bb0faa07342cf9160902b225440a516382560b5c88751618152097410f515f80de07f28aec3c308c20f4a8adc7ed0f7520c64308830a27f452c3dd4c278b7618ba5cec4750aed227630385ce8fa70fd401641d1838e076474081b918fa31fc74c81d1040608447458eb70602182c0ff801d00da0a9415682af059e0b442da86ab1cea3af401f85e303a61f0c319886107fe43cc4188eb50b4f0f0c27283d083a3074418081c70b4e1f4c2de81fa8fa7071c18082ad003a07e2362c1c70b76170c100801d0559169e74c81d10602309c0e386c5113a00741528e7305963a9c2d387bb11661f4c5ce8e9104de44fc75846c59d3207441808c27038e076474081b90b7a182c1538eb70d8a0abc16585d91d22073475387bb11661f4c7398b9d81522e7244ec1d10602071c0ff46c59d3207443628301184e09c41378eb1113a44fc753489d9d3239cc0e381d91d020b2c15382a50b861a9c095822f1d7a39d411b82c30d2a2274735513f8b4e0ebc3de913705151b161808c27038e0764740801b0046027415282ad059e0b2c2de8e751d4e080401f85a70f761efc45988a30fa61e545ce8e91015e1b125cec1d91d0206e410f913f0c860cac5ce8eba984f071c1228c2722af006c01182010b7a0ab2613c245038e455c100801d055a39cc2e1824b184d455e12285bb0c2208c475d824d1d21074674c8e8b03a2094473941d1838e076474081b918fa31fc0e888b30f76169c75382cb113e073c0178043007e00ec75a8e751cd60f14095814b02a605fc0bc84ef229e16d435686ab015a14ac01683f507ce11b42bb818d054a0bfc0ce514f8256440e0e382aa913f0764740873d8bbe3ae22d3c1d91d0206e419f83eb1d7a0b443538eb90bbe07340e7910300863ad42f684f10db90fae0dc85e3057e07320e8ce8b038e1f1c3e983eb03a20abc16782cb05a239d475e85a71d22076474081b91d7219048a745a783b23a040dc8ea7007e072c3df88a3110e178c2d386490e7a302a2d3c1d91d0206e474c8ea7007e072c3df88a30f2a169c362ce6b0efe39ca2d3c1d91d0206e474c803f03961f0444a889f0f7e228c44387bd116a1f8c2f180af04623ae438f8c0b04e63ac473983af00c20a240f780eb0b4a169c32b86c508a6139406980511d69302e75c8ebb0fd718ec328477f813e03c405c43eb8f8e076474081b905de1dfc0f541d1838e0744152421d8fa61f1c10e821b0b4a001c0f741d1838e076474081b9002a00ac0958e75007e1fac15385b50d3a1a9c75e85e3058607443df87c111462254443889f18163a9c75c83eb0d8a1c6c75f83bf06b50fae0ec8e810bc6138c2728eb507d6454622986529817076474082c30bc63ae438f8c0b0cad453e10f80a91ce51fae0ec8e810f8e3a2c0dc85a50fd544fe0dc821a984f08c47484c258a8614aa609cc131d69305603781fe9827076474082b7057239d475e8beb80aa439a5e9c2af038607647408ea722060ac415f8e9f1d7a0c0435390d690fb228c43e4bbf9d4e2e7e1df8ebe973306f419583af22591e4e45a8792972b23144524b918fae450488247738ee6003a4a4c0f10511251e3bb800e913b046c07889a690271e94451881291370eb4190434d8e3e0d32417c1bb048a1fae0f7877f80c239ca3bdc8a3110d0b9e02781c105cd0a4689c82908eeb03ec73943098786178427283d285cf0b640f141d985ce3af45e98ea706120054017804f00ae014c7358eb51cea076439ec71f1d711b1e45987ea8b5b0bfc18f41d989ca17840ec8e99038216b41a783af1d621b1c45081271d3e0b3417f82a48d8f070434e869f1d3e0b3417f82a88b5b139440988150ef61dfc3d287970276002c8ac43099d7e0b9c75e8bd31d4e3ae438f85db0e7a39d40ec81c118fa0c243ba85ab0b5a1a7c74f82cd228e078475a85eb09ca010475b8651110e1dec416889d07a21b1c30e8b990b1213ea3bac2e71d7a2f4c7538eb90e3e176c39e8e7503b207043ba8e9f059a451c0ed8eb509ca010441786c508c22274735877b046a221c86c8e908eeb0c241738ebd17a63a9c75c871f0bb61cf473a81d9037e049c44d87750fd60a8414f832d06520bbc7488eb1077a251c2f585f11d6e3ad41e18bc31d7609cc3a983a2928f2f4c75381d90e7a39d409381bf11361dd43f582a1065a3a441738ebd1d721c7c2ed81c103be08d473580391142138c2728eb5078a0fac2c5873b128b15c423e48a18d8a04ec3d488a091370b9c75e8bd31d4e3ae438f85db0e7a39d40ec888311361b1427184e51d6a0f142f883eb08a6)) (q (ReplayFast.packedGroup 6 0x23c265811ea3ab060c0b3831ea2bf0fc48af51d3887247462938182909f21b4427483f918a20fa8e7c385237d3efe2cb8fbea39b0bf43fd881ea397140c28082fc9d7b136c75e47c789b61f1a8e4c61d0a7a01dc1f784a908313efe3b186750eb93c067d48f0104c63efa8e3c58b0e6513ce1ec84f2a38b3a547dc82051eed470e2df802ca3830a040f38fb8a2fb136c2c4917ca37f079c17e51bd897e43da3efc8990fbd46ee2c5873aa3731b342e751b789b645f28d5c6fb117346ac45c51b5a33a1bea8d9c4470aed46c62b9847ea35f19d43b851ad8d92173a8d5c8bb114d46a638386bb234f0d1439151a58de2460e2cb87652305468e26c86b909d5468616d8326a33f151487341998ac6156c0cc519d8c4e229a8cdc089010600b28ccc6bf0df5465e3718bbea32b0bec8c9c3390ffa201e45d8806a32313641e684e6a31f1c1473547fb918a1fea8c6c679230d462e37d8b95972a1fea8c4ce8b1149214646288510a19461e37586ef0b9d13de2a284f6904f20a441351859196210e44c8842a3071c3c3ad51818da6162439b517f8d761bea5b9c6e516e545f60a384f6a2f702b401651798e221cda8bbc4c3093545d62838418a2e717ac0ee51718b320e3c0ce47b590521ed28b7c5750e6d45b615f8f88a2d30bec3ffc8ab0ffd1eae45587aa913f227c461515f8ce61252609c597072e304c3ad51578e2e1c542e7515189be1c54357513584c640ba873c4db21cd442e1f6852aa1cf161c27b4ebf89b613da75ec3d509e53aee26d84f290d721b4435412b82560a9204dc597073e19d43af40998132004404d467b8cf219ec2e74eb98e0e0d0c3914eb7852e417a75ac6670cda173a0ccc16f0331200e41488029d23218c745c8c5118539d62c587389ce71644374836f0e8539ae2c886e9070e1d0a63fc6e906de2efa426c8bb1171212e4268723115622f2163c297058d20de42588bb106d305614b833897a722ac4264bbf8b221c144468743173f22e445d88c6936f18143ac47b390da1eca4c1c86b10da22ba44fc8c5103d223638287229037062c0cc41cf8086073a3e3c58707aa13d23c3c0af04e2442a30ac07d0f8e22cc3c346138c2a184c29547d58c921a023dfc6f10eb51e860e1861518291dde0e1831f061e14ac30a915e8557170c2e3812f05551dd62e385bb00d207f210ec2250b9d001600287751d31001674c821d1d620ecc002438b8d8e1eea002c0051ce50a663ea88b50fc60a3a002ce99043a3ac412281d11d3e076474081b9000a3a2c178820300c20a2489c81ea800b0e2c74c821d03a23a7c0ec8e81037231fc75f829911461efc00282af056e0ae45e98e751d7a1cb43d08eb50bca010c0e78211063e3adc0fa87768f4317b427886de8eef179c18f862f0db20c3c34586a50ec21db214cce99048a1f9414740058532074474f81d91d0206e43df87ef000a074474f81d91d023ae42ef888d05de227a002cebd0bc61a7c0e9800505410e2e74c81d91d021ddc3d087e50fc2228c45987bf1036455c10182111d163adc30581c305320874758824518fe047c0c9838b05de07fc036819d12fd1e8674c8245051d1dde0e88e9f03b23a041588bbe8e7b179c3174299843a3ac40e88e9f06523a9c5cf821d1d62074474f83331d220a641388ebb0eee3a640ec8e811cd639cc0788eb90c76177c01d83291d4e09140dc873d051e1f943f188a3116a1efc44281d30ca20abc8b6473d83b23a0410e82991d62074474f83331d221ddc08d8e991cd639cc078873d04223adc3058eb90bbe027c01d8271038a09140dc836706d2260c0ff831f00b60abc07081d322261e824c1ceb90c1639ac63e8c7f061a0c3c8758eb508f611844c190e7136d43ae2f490f30c65439e3b08c138aea067a39ec7771cd60764740803b0372304c39e81ce98273a6473987771cd603c41228c0b8f7a22d43e5c7e305191dde10e8eb103a23a7c1998e9106523a9c0ec8e8118163ae431c85df0eee1efc45188870ca6114c11b811f01ad1dde0ec8e81043a3ac40e88e9f06663a4475c85df06523a9c60585c30b7616cc11b80af053209c40dc87770f96074c017811f01a11f2e74c81d91d02084475b81d11d3e0abc15c8ebd226a1a5c31747779d320764740821d1d62074474f83331d223ae42ef83291d4e302c31c8237048a06e43e581cd110a0abc45a87e305160eb41ac42999ce63a640ec8e811d16080c0e88e9f043a3ac417883291d4e0ccc74882450372018413f81eb0c921f1c3e488b3116a1eec3bb91570532302c735803b013e073c2d1800e981707140578237045d227e0dc829d000a074a417c1b9066644ca10ec21d105e3a4210ec21d03b23a041378e9904063a2a417c21d03b23a040dc882f11461f5c74c82031d1609d48b4488d83b23a040dc8c12905f227c3df821d03b23a040dc8e99040608447458eb7060e09d43058ebb1ce6459c3ee881d111a3ae4605882f1d7a179c3178697077a304e18f82af05c6444473a482f83a23a7c0ec8e8103720ae438f91111d7e3a9c73a83bd05b60c7a10ec1d91d0206e410e8e8b04de09d47488ebb1ce6190c8b387d70fba228c40e87bf111a1cf43e5c1d11d3e0764740915705723af415b8e750372073c01780431d6a3ae48a890e6843b09140e88e9f03b23a040dc882f1d223ae42ef86411826) (q (ReplayFast.packedGroup 6 0x4a763398494a5371b048d35299879a421294bc1f300594a5630285e70b9d4a4e8ab8758a5231b8c37d51a78e0e469a947c8330f894a361fe852aa4034804273528b8e0e2162944c853115d4a1e42a88c8a50b16f436c52838bda0f8a406c339101a2302940c6a50db149fe292843ea4fb0fc424a527b888a216293cc5150a52060a93bc4c90d3549d602883e4a4e715cc23e527187de44b2919c57b0a5e12b41e69232a4df18748ef526da4ae1cea86dc4bb21b548b6374922ca4d717c48aa5269908621a2933c4a3225949961e586b11d75498e292849ca4c30e740cf525f898a11dc2b8873aa4bb46d4275525b80a20f9a922d2451195461624491850e814966294819ea47712fc91d52578ae211fa92ac6f1073a1d82929c8430f6149468f98576a49f142c37d524d8096011423d524b889211da924c5550e81491e2e7844d0cd2125243dc63b0ba6188c329887310f54916421848ca4871c14371874096fb179c5be85bd0dad20de41b84e6a483461c3ac523f8e1a48f63718742a4770fc424b5239889611e291bc3ef091505c602583e482d705c40b550e3a1c6139a91ac7fb16e548862bd86bf244148ce274862710ca166a918c169005948be371922d8e0a1d0a915c3a3033948a62f683e6a33b467427346df87de123a36dc6df0b6a1b6a913d0d5226e0a4a912c4450915488e2ec90d4a443166c87184eaa43f05a40984331866221628ffc38b053d47ee378875aa39f17a41f351778c9208ba8b8c6b92431458602b85f103c5457e387875aa2bb19cc899c70f0eb144be9058758a25b1114244511180aa0f9a886c0bb21db1de43ca50e98f86447c0604e83808e012c27a406b80d614aa0b5c16b00592e662bf91fa928f05bc8b8400983860022462c1bd225922ee2cc90e8916b151c8ff441b8a62106a459c6e9239d22ae1248b989153166487648a3897e457a44cc59522ed073e2f281ce912f071488647eb8ba61faa44ac1bb22c1223e2ee915c910b08247414881837e44ba436c1bd226520a60dc911083d706ec0f5429f837e0a7a150c1bf05410a760df829c83df06ec0f741ed837607b210fc1bd043d086e0de821a844306f411043cf87860f3a1e8c3c307a10f4e1e183d2839b06e40e641d38372074a245c58f091513ae26c84ea89cf1364273459b8b1a166a3a1c5910e8506562c981948e8b16443a247418b221d02248c58f0921123e2c7848e8913163c244448d8b1e12320e5c1b903952036414880c8ab321b42ac485390da214a3bcc8a30ef11e9645187a48f17228c3c5485b916a216a43bc8b5128d204645a88108f7b22d43de4873916a22123e8c8990fa12156455885490e322ac45447f991561fe242bc8bb10ad20f645d883c90b3231442c4805918a201240ec81d112d218640e888090672074419484790c2211a3d1c8610f451e36430878c8f4f22543d345af916616ba3b9c8b30ee5217e459888e8f3b22cc3ce45af90e216ba42ec8770b5d216e43985ae8ab3217c2ac485990b6156242bc85d0ab1143642b850c90ab2154286485390b214323bec8530a19003e3be800e8ef31de400741f1837607c290ec2d10d4e04b418182a89d7b150c2c38ebca437058c0cf47478b221d1a90cc6e5137513ce2c484f2936f165c4db51ef8a8e47ba86ec4bf21b93efe3878fbe9037166440d412b838e04aa184c0410611459e0de91668f0f07143c342d58bde0b52887c1c7221d43d630890f48d0f071434341e38382078a0f0c1c103c10f8e1e283e287d30f141f446af89be1aba098c4e1026107760e081dc83bf07040ef41db8382076a0ffc1c303fd08060e182008453071411441fd838607f20fdc1c303f507e60e181f889f7136c27d44f589b613d227cc4db09f111461e4845087cb0f141f243e7878a0f9a24bc595092d0ff61e383fc84630714118422b838a08aa117c1c5045d08b60e2822c8933165424c44958b2a125224dc595093512762ca849c8ec3165c3b047598b2e1d623aec5970eb93a060ec8e809d3f074474f42ad838e0ab2154c1c705510a960e382a4854f071c15350d7838e435a0cec5990339065e2cc81968eb7165c3ad475f8b2e1d7a8d2c391234945463759150988f166462344af82c2060a20dc4af0835485e0b78399033f16640cf521587e614aa0cdc5990335484e8c486fa83330e740cc52118b7a18ba907c57f0e0a1b8c8fd520d82ba0bf2279c4db0d9e13ca4dbc6ef136d482e36786c91d6948263038632a40f16541f8852a933716644cd520589ca3712416c6530ef71dec41652038bd618c2900d19d0df947fe265808f0306149c21f51fb8a7247ea8fec6e50df547ee8d58722a3f3129c8ec50fda1fa0eda8b9c1c122e547de41383b6913f227c1db51f58a7a187437f51f38e261c442e751f18ac615d439d4839915620e28f7c163011e060a86ec67721b947b6387839f1f7d47ae371870d06d247a637f88a5118723142c888c30e851fbe45187eea3cf1c342c8837b0dd21d0a8f2c1630b32047c0cb80830112478e0c48440a3bb165c8ee51e18b320fc42608496a3bf1b9437f441b8c3a01dc1e6841aa2fb15148be47bf8b320e743df51dd8ce61d642929176a1bb166486e51db819600b2274c4d909d12f8e30e8be280f301e48ecc3ef08311e0600788610f0145f6369917c89ef136c2c484f6a3af) (ReplayFast.packedGroup 6 0x35429dfc5ff27814ef69df93bca7831654030913901d603dc07f8c611a7a10cc26986911aa14efe9da8d491a524efc66353bda77a331c9db8d291a924efe12c8a44a76f16542cb93b6a77b331c6918d411a5203ec9cd4dd193d637445dc53b78c92184434453b58b2a165c32486050d112ee62ca85970b322cfc5dc8b9301be331a6e8c9eb0b2e166459f82451a8a37449da8d489ba309cc6e853b58c764ed469185ff0cc6224c8a081ef00c2331a9dac26f1ba334d40c98cc697430e1c5d04d8b90c21f3a4f5c9e313d637446c583b5063a29326e8cd85046a32926c5c9eb05b232b411a8d8a93d7165c2cc93b51496278c16682e1063a0c641d282d90ace165c2ad8dd10e761db41998e2293c7278c9db8a5693c71664511494f929e2cec4f181af12f5253e4f581a50352253a4f5c9eb0342264a9daca4b065a4ed41da8a4d2777166452b8a23034a4ee618e89c2a76f06944e153b5859a368a68dcd1b0e3e34529d9c71f14b94ec601d81caa75f0954676450b944a0be64e281a514e50bde17c850b05ed4eb601a90d4a75701bc24b53a98bbe4e849d3d1150ca54e962fb93a38bb24ccc9d0c03b21a94e7e2149128a73b190c126828d2262087a9cdc0610bfa44e6128828d227207ba9ccc59d0b4a194a9cbc8330f1d4e560518247043d4e4e1c9819aa723197c3a2538f87de129c245538d8d4e0aa29c5c66f07ee12521eec3dd08ed49462c59250a71310bc2f4804b07d14e1e29b84a70b354e1629b93838afe166a5e1c5d317854e062618694a6ff1b9430e86fc89ff232c466884310d6122427f859aa6df15140448145030508ae1158231015e090a9b5c04b0bd210bc1f34ff3846a013c06c4feb96424dbc51e4fab8c3a290a7b1c5890b164552743c1c50386071c9b58ff31f56093c7f54e7d8bda1cd273dce7d0422082c10a8e7a9cfb39f410982071d0d39f67b18e7ca6fb17bc17086dca54700540694be98c924a8a5f1ca4317c62fa29bdc047012d4de60c98a26a6ef081c1058f749eef081c1058f76935706a45124951935625440d781a512fd07762f781dca6eb45b431746798cf21d941e04f6185723d82966d2cd0dfd4dce324822aa6e325940d48a2c8cf30d54533867906aa0d4c8d2937114c93d8e1068f62a6e30a5c531536f834a27729b6cabf15a60a5c55451838046054a33cc35323061bbc29485150eca1c3c3ae91a526da070c0fd81ff0cf2004400e802100d2461c191818326c6054a9b6d36d23060d4c8d28765269a0d4c1aa936f0eca3e24521902304063f2a9b7c5290a2a076c024805303054db68d2835306454dae9b5824904b63ed29b5d019048e3f129b4cebb02a54d9e294819ca6cb01340a953638b121b3c39953618eba1d7c3779156a6bf16e41f3535d8afa166a9adc39708814d662be84ad0b35153e2a78854a6af02bc069535580a6015c27a5353898a1a6a9a8c7a702754d3e0ce85730a4e12729a5cebb26963afa9a6c2a70d5a1aac3ad534b80aa052a9a4c0cd04814d1e8f99280a68b311c0b6819f117615cc993416d8a4e05b424b9343889e00b29a0c49b0932149c2b9819e8f8f150c3e3533f8ece0e5c1e0533d809a014427a4441988e06740cd816d08814cee8c3875ea6731c1c391518d8eb646343ae5337897e19cc34c53358b6a0a9a999c62310c21f12998c70d11854cbe2b88476a65b145c293843ca657131c21d532988ee15c48e3532787f2125a4f2c1a5145125464f281a912a14c960d4894aa647170c36e53218dc64b5a98fc15f256d4c7637482faa51f4a3c1e7531b8996048290fc189243d4c660c383450e0e4c2a98bc37902be4bec0c388010f66065298ac62300fa4c4e3c6887ea6230114069530f888a1232986c5710eb948c60b69230a6170a5c1bc919325f54c260ae815914554c1e37286e315854c1628a851718254a2694486fea6070e5c3ad53018726067297fc6750d254bee0af92faa5fb11442bb525381be494c0ca52fb86f22dca97cc57f25794bde37292c2a5eb1c5c3b052f3a2261e52978c445107e123295ec6bb25794bbe35d92ed868a483a975c5bd0db9078e2f781e2a5d34b9c5a1cb4317df0e241bf8b5696872d0c1c08beea5cf4b941bd838716894b961c18377070a2d9a96ec53925b94b8e02a9154a5c31d1c8c486fea5bf1ffc46491e6a5bb14cc2a08a1aa5b71824303852a989f15ec2754a1d943a14ec62752c58bde1b728b6c5e70e692d8e5b192c522da419a962c2b505723e5a5b1cfa7258a429a502c6e91187230c2cd49ab96c628140d089aaa5b316642cb83aaa5af15ec92e52d58a661afc2c0925c9cc3396c38f8e60a5a714cc2c086bf0dca4972968c6bb24271c149098742a59f1bec966c9830b35280637186e5140130ce37186e518654b2e054824b04354b2607d8292a58f354470382b11bc94b1615890749007200c46752c38a661ae42c1925c8fef479c74587f6858f0d1416352c1a4324afe8c491e6a57b46ac8d452bba3ce0dec0ae829725731ba48b452b78dca479c1bd829722d345a44645131a2621f8a95ac3f1097e10fa959c6d10e694ac63c28652a55f19d43af52ad8cea1d72461c8c310c505562c58476829f055400a814ea5571ae437d52a98992046a953c64904e208b2929d253091d4a96386837f0e854a8e057822ca54319dc94fc4bb0931)))) (q (q (ReplayFast.packedGroup 6 0x385a1a5c1070519073615785970b320d2c1a6835109a20fac11b81cd0f761fb441789eb13c6366470b83a719d245948b38d7304ea394a4f5cd85175636ba4f1c1cd0f7a1f8c3e287850f761fb411b89eb13c6190410f80a9013a177c146865301d6114c069804518b5278e14680fb199d20be15781cd0f7a1f8c4f18cad105d07360dc81cf039632d40e6482f9b8236142ef864119a207348ad882e93c727ac64a8d8487d732944f187bb0f7a452c3f18caf19422cd46588cad18ae0fac65d4b358b2e16641d383a5048a09bc1778b34995f329428f85210b2e148c2cc8511196e32bc1d3824505160a340d38dd1836628e265bc249195b0ecc145482f84c202a410f44d189a2329426882af069600d40e587bb0fda0d341a882371b8236145d58daf105e32561308cd0905f0abc01a81cb0f761fb441782cb1b452eae2cb859917560e9a268c2af069600d40e587bd0fc60d341a884d1277e27ae2cb8599048a0e9c4f5824904aa333a5dcc5970b320dcc1b8836516cd27ae6c7824b19b5134611b84d11976315c9df44d187d60a3407b8c9487d7165c2cc8245276e0e9c64e824f19610d361a5834d09a20fac157803503961ef43f185950b2e4efc12289eb01ee4ef467686850d1e33ca4f5c34d07d60abc1a5803503961eec8a587bd0fc627ac11e93bf048a16542cb8599177219249db86890bea0a4c1d68cad196e388c1d482ef1b0207c602f81f0996f192412285950b2e1a242fa8685276a0abc01a81cb0f8a21843478cb71c2e384c70785df19af104c3114cb7848a165c2cc8b3d075132b62cb859906e60dc459f4bb9869a13441f582af069600d40e587bd0fc637f41da8292970b165c3b743eb93d608f4268834d069627ac157824307d61ef43f18b85048a2ee4676825104aa35dc70d92c90b2e16641d68dd0977302bc122868687d707341f585df1bf12e1614582af0b2a165c2cc83ad07662e141da8df91bfa37ac2ef8649276e1a241d481cd1abe17d417787bb229607b25c2c3b3076a37f41398dea89a30abc1a5834d195a32dc5c284d1229a0a2c5dc8cd7076644fc6af826f1bd544fe9e183b501f60a2266bccd7278244fc1f553c3999609bc14583af19b54f0632d85970b3207942ff81ed04fe0bbc1d283ad05152ee61a5834d195a0abc65b8b8509a245349e0828b076a335a1f5c1b9039e072c0e683eb007e17645dc4cd79bf2335c2ef8d27227e07329e0c34b069a32b41578cb7170a13448a6828b051a0d3407d8cd7075e4f0a8a6c0af055e0914129825904ae4f0c62d8ce9008a177c31d8293039a03ac3e28785229a194a268c2af196e4f04122825304b2095c9e1803503961f143c2859519d2177c31d82930ca633cc07593bd08a6133c26883ff0d224ba467253c38b2e16641d68ccb1ba2336a9e0c2af196e4efe086828ca667165499984cea77b0444670539d8c86087a999c0eb05194ba62ec85f7266607328dcc5f70c4544f607580d2996f06e43f29113039e072c0e68035196b00fc2ec85e31773177c5dc8e46995b0d341a582af195a315c89e87e52226278e0e589e3039932661d6876e98af096464a49e38bc632fc2ec8cb70bca32d401a803f18ae278c64c51498b2e1daa6e8c3070751349e0308269102134562cb8599074d0d364f5834d04792eae5d58dc304ea355c8b28cd09757459c668434d869a36bc1a582af1b82177c0e687bb22962eac122826f04e633446ab8dc300c220425dec06900592eae6d78ba18b2e16641d38b93862e4b6259acc9d192a01840f54b3386f22fda1a6cb8506960abc6528da91b82177c0e687bb0f82452c40a8b33166a355c59b8b9305e2368c168834d1b8d2e4e2cb859906f60de459f4b37848a2e4c0f54b35855e37042ef81cd0f762ccc12287c50f0a217c1388dc319a22eac2cc8b351742064c59b4ba19b520ca41808da2966b18ec2cc81ff174217d4331837b07022cd25d5cdc10c7636a400e81f317420ca46d182ad0d4e371c38f86509743165c2cc8b3717422eaa599c0af0d0e370c668826b16652e4e0308cd0970b27ac11e4b338b2e16645c28b9307022cca5d3cba7166e0dd45d54bb9990e345472b8e2f13c713c49c449998b2e1db46a848118bfe07ba33fc0a927390d2e33f85970b320d2c59f8bbd035226621a5c9eb069619fc5dc82451a4e34a440880eb0c820a343f087ed043e02a4663467f93d619fc4f1831d13c60c644548d398b2e1664974467f93d60d2c33f881193d6351233fcd270b2e166433f8d3106a234a440883a5167b0c644f148118b3234d4408837506d22cda408c2450b320a2c3f087ed10da0e0459c467f867e08f21a5c9eb19360abc11b8d311a8a34a46e893bd044a0d2c1da8d451a82174c6948245046e34c42ca828b0fca1f8c43e914110e619fc4088d490d2a18ec2fb86530c46114c1ff84cf0192045463084111a720f9c3f585ed0e3e3532408c24504e2331c69180610bfa07ba33fcd311aa20a2c3f188110b2e1dac38d834e869709140e282af0b3219fc691827104de182c6a48d35198e18ec1d7828b1aa21f843f1885f1022452433284851a7a1a448dc834b07022cf28dcc5970e361daa8a4c28b0fc621cc2cb859d27324524229871b0e3e35342f3876b0d2234f422d8d39078a01448dc91548cff16542cb8cc7277e3524302867f0d16) (q (ReplayFast.packedGroup 6 0x2edc157855b0a220b3417082df1d7e27ec5998d631c3e34246ea820904161a7c0938c791c264e24705804109ca178445049fb8b2e16644fd4bb78b2e16640fd81f90c1601a41708bb713f70ea42b3855b063a0ef439b89fa976f2ccc6c24b49862e2eda4fdc59918062d240d289fa9943166451d89db034a2c7a649c59917fb277c51f81a516452ede5fe8bb7060e0d2c62b4bfd86322ee62cc89cf145e06945704bb79152148429182cd1a2a0c52454c267039a32845dc8ce911520c5c18c8c9304062edc1da859917f9324e0e6826711520c5c5dc85970b320e9c1a58d62915307341338bb91942165c2cc88a9040635dc64983a91961324e13381cd177222a41018ca11aee324c658cd6304ae2cca454c1cd04ce2ee46748ca1176e348c4548c93166634d2454cd7b1151324e1de8c9297732ee40fd81f90c1601a46588d4118c308546304cb18422083c65d4bb9862e0c1c1a58d350422083c7098cb118f11a1601d81d284cf099c14e81cd055e159c2cb855b1b9a1db439d8dc105c20b8c6508d291a02370c2ef88290c761f14268c7850ca10d2e2cb859906622ee4268834a84cf099c6d48317053a07342ca85971b861a1465082cd1b4637341de87691b5e0ca469c8c3c98b718440fd4267839a0c5c6688c5b1aae37341de8daf04ce2cca668cdcd077a36bc1358d6a999736bc5f8c3bd1b992e4e1a780b9102f447c40b429d853a07345f88c5b19a2332c18b8b9319b6093c5994cd1853a334262dccd118b63394305831703f5316e10a8c5b062e32d26c2cc79042a384a6bdc3af049e0d2a6b7c5971acf1db46e64bb99ace0cc65dc83309acf165c2cc834b16c233ce1c48c38994b31946ab8c6b040a34a2632cc65040608246304c6598ca083c6914bf1853a1c6c2cb876d19e52e860d58a8c93ef18ec32943318b2e16641988bf706ea2d12198c5970b320d9c1b48b4a853b2e841988ca5053a27dc6d7429d97420cc4652829d13ef2ccc38d8597062e1db44fb4b338b2e166469c8b4b16662fc214ecba1039a37ac14e8d630406359c69a429d97420cc46c78deb039a35bc70d91670fae1fbc14e8e1f0e3e385a14ec2af05c234d417182d10422083c6848dd51976049c19682ef053935be6f581cd1942359e70b871f05c2387a652cca504aa092c6c74ca59b5e09846c243319742329419893b71ace358c12a8d569acf09941288dae994b329438d85970eda0c746b34d6b8b324de26b3c599151a32de4e381a5144d32965d081cd194a32841988cb713ef0c5c18c89f70b32359c5fecb4717fa06944fc4d678686381a4fbc59917e62d140d189f69a9336046e68ced84063542674cd311b52080c6af49eb807227aa670cd730e3e35ea66fce470e3e3932667c06903f932ee0fd81f90c1601a46414cb79b9a324e6a88203041e36046498cb580d207e2658c069195f182c0fe4cad9cc2381a652ce0705c23982650c23d276a4edc64acc951942348c1088d6e9943082c1018d40992b34a46de82071aad2f062b3855b0e712ede69182531a912e362ca859717822e3432f8bb6839b4eec0e649e385fe0e921a6c3b1076636a2198c331069a095c4f1434d869a36ba198cced1c3609546e141cd839a2932197c32f06612cfe2cc8a2e967b28e40d98958905f069c0d58970839b07344178b3d167d322e2cc8999144520be4178c579b5e0ed46f54baf86ea0dbc1b48b5697574bcc05c4b3f8b2e16641d24b358042173a4f5d11f017126660d58a56905f165c2cc8ba70b2e16644178b3907022eba417c5970b320d9c1b48b3e8697165c2cc8bf3168e0e045ff41cd85b207341ab8351133107361a581cd039202dc11f434b86960abc0e693b10f761e748a58351105e27ac59a8daf19a2027c02e80ed0326038259bc05f10212cd62cb8599074e0e9413782ef166e355a4f5c5950b2e166412283a71b5e4b944f18dc30c921a249db85f503e2355a4f1c26b19a120be1a582af039a4ec43de87e306a2165c2cc8103181609141d3824505262ee41a68e1b276a4edc7098d632736336a1a6c25919b50d2e15781cd27621ef43f181c906a202dc417823f13c60d3404e809f0696165c2cc8245074e1a1c66d825719d9278e3de87e313c6041c4f58c0b18f2091412b8687191527ae2cb8599074e091414649e38b2e16641118c5b020e0e9c5d58c78869b073405b81c9069a0d4401d82af27621f0c88f823f105e1ef43f185970b3227ac11183a7017e114c22f8461020e2cd45d58e0f1c1610a44f14bab84aa0a324f1c5990b2e0d4411183a7266609544f18e0a966b338466f842913c527ae15793b10f86447c01d80bf055e4ec43de87e308a6117c23089eb1c4e4dac0258e3d166a0ffc1f385b30462091414680f119c12cd69d293a31c8217f434382711ad527ae230845313d60ffc21984291c564e949d18e330bfa1a1c1388d6693d716542cb85992666133c12280eb074e1a1c1498bb919b6096470d482f839a00ec15793b10f86447c1a685950a3e1484291851118d620bc05f845308be11846dc90ef0852133c07580b893c7156c288801307ca0f9c2f682db1d7d20be04f8cd089a30df41bf8b7487d718440fe434d9b820abc0e693b103920d4405b823f020e1ef43f1834d1ca60a342cb8599048a0e9c9db8e17049e35ca1a6c5970b320a341228257074e) (ReplayFast.packedGroup 6 0xb3c091834d062e27ec13381cd0ad2159c2908523038207540eb82cd05be1abc098881318ea082459f8d5e902715a416789fb05be148c16681310a42159c35781d703aa07045db8123069a0c7418b8267039a204c59fc241166b08941118d151669204e409820919c2324a409cc8f190e1c7c64942cf976e048c1a6831713f6099c1d68245039a0abc16781c103ae0b3411a8b83042a2cfc1048d5b1abe35546b9832d19c2204a59fc5210ace1abc1a6831713f6099c59f8df50c1607fc31780211742173a59fc5210ace1abc5db834d062e27ec1338b3f195a337c8a4860b17422cd659a81fe967f2edc59f4b8398ea323c6348c8718de1c7c1968812859f319411e826f059e083c63a8c79191e2e0c64342cf9a620b3c69a49fd93fa320c1078d40976f27ec5db49fd84223182091c34d063a27ec4fe81230ace156c6498c350e6d048e4fe81231b8e27ec6d4871f1b812d5e55c8acd06f62c72091c9fd13f62d5c0918cac987b236447281a5123d048e5ab871b069a0c5c0918267077a315c8a44b57869a0c745ab8b3f186b1da46504b5793fa27ec2ad85670e6e2cfe1a6831d1925048e4fe834d063a27ec2b3855b02460ef439b8c9313fa0d3409183bd13f632b2091cb3f13fa0d3418b8267039a15a42918b57041630f40918d35186a358a61ec34d062e27ec13385690a4634c46af8c358382075416682df00d204c40ff8c3504463452091cb3f13fa0d3418b89fb04ce048c1678c3504ed21b630881fe859f159c2ad82351a9a1cec5c18d44824707344fe8b3f16ae082c1a68317075a27ec1338245187a0714111886d192a326c03481ff198e16fc078828f0fca1f8c3f7879302460b3c6588b5d80721dfa091cd4d055e0bb469680470d3e0ca40168123054121b61338223038a27f41a683170ace15a44fd85230ab614440ea82cd05be3afc098873b16ba33844368bbc987b0d3418b8267055e30d464e88ab1aa930d603481ff0c2209f25abc34d062e27ec61e8df4967f27f41a6831713f6073461a81c904222cfc5ab83bd187b30f47094cbfa5e61dfa61ec5670ab6337c39d8b5c986b07341a68317039230d41de8b56986b0d3418b89fb04ce0c741e08c5719412cfe67488a91be927f61a6831713f6073417089fd1b5233a469888a9167d27f617089fd187a30d2658ccf70406084467d88a91a2130f617185230ad20b4409882e1069a0c7418b89fb04ce07342ad8511077a30f43b48c57192a070c0348cdb03fe08ec2d885bd0b7e088c36b8e830059315e454868b04fd30f61a683bd05c6148c2b482d102620b8418e831713f6099c0e691490da208f412181c519b632543cc827e986b0d3418b81cd16af354410182111b0222a472749fd85c60b44170834d063a0c5c1d682af1b4634046658599065230d44548d5705e227f45ab81a5185130d6694803f1b7a17640e987c1102a0d22615c1a512952ee66d78dc71b822e0e38f8b5c96cb10cc04a4b5d8b2e16645ae8c2b187a0e1c5b24b5d8b2e16645ae8c3506f22e0a5aec38106f62d725d0c5670aca19ac326486d9a36156c2b283c508fe21b472b8cbf1c6e1184487486d878a1c7c71784e5122d204e895886c869b0d344fd81cd1a92204c16f82e30b2e2edc3b685970b32388c6a883a5060e2e82409cd49069a27ec2cb859910262edc3b68e23074a0c646588bb890270b846a4834d13f60734676871b10260c945dc83b518ae0c1c674481385a20b844fd82af0b2e16640b98319074a37ac6848d351baa049c01f83b50272204c1a74ced9a920d340e685970b321db46768319074a388a676c5970eda0c9467683071c4533b62cb876d19da165c3b68d809a930d344fd81cd0b2e16646d48daf074a0c1c17f8d571b46352417082e3192a34a46808205024e31ac6b3803f055e166438d86d3271236cc2f281d30f821e9c40a8139069e06c40d18a389a932edc6b74bab9756074a69ccae11a4706944e74d158b7e07dc0164ce59a5231ac1098dbc99b70114034809103fe030c8e14cd18c1607fa65dc06904f532c61da8e06967f08446fa434d93f60d3459f4c3984464a5a5dbc5670ab61cea4fdc35106ae27ec5db8b3f8b2e2cfc5b7cae907022b125b4cb6f079a2da25dbc5970766359a4d6c98906ce26b24fdc9fb05b216642cb8351074a0d5c0e68307176d300e01c911f0efd2ede2cb876d1a912e861018d8096931a7c093829e93f727ec16c8d3493f7073415782db05960b746848dd51c3e00fc34f81270bc6074c3dd86c7053e0bbc6d782110406083c7098d6318f222a6305833180d207fa14ec641043d099e1338351039a0abc16c82db05960b7414e8a830b322e84513429d8b32165c1d3829d05de0cc469a8e1f1a1237542f1803f07531a7c09391ff03a50cc62cc833107520e241bf8b608753165c2cc8b7506fa30e214ec5990b2e0e9c14e92e51a720cc4618429d9a6a387c6848dd50bc600fc34f812703a61eec363829f03ce358c62d88971c36363c1318cda84cf07341338b4913f60a740fd81f9176e182c03492d91b090a7645482e1059a27ec5a48267053a07342b385970b32156c60183a9077a0c7439b8c929807300c6b1820b04a6091c7098e1b276a363a601c5970b32093c9728d391abe356c1948c2c976f095c62d93ae966706944ed49fb969222a4133829d039a))) (q (ReplayFast.packedGroup 6 0x1ae439153c18dde1d828d7c75b235e1d829dfc70f0ec61ce29dec39b1f7d4a2e339928aa777172c36c53b7809e4a62942c5b125094ed630981fe9edb16fc2e486f51ed94ebe71a84611ca91a062df83c70b8a0f2434053a58b624b8a92ec53324b94c6e24e868f092d115e2c981870e0e115a6f2c08f2635347e6a88d1f056e3792935c05724d54e8e30e9378a73739f41f153798dc61c341c091e8a6eb26dc9ba4c278b66309a9a1c2df266f014c0f0533383f207ec0368612a64b1dac1e040b5816a08c2991c1c1038a08ea985c70d26154c863b29260a617462491e51cf884e473a979c53323454ba602185e507a24b9e41887c3039d4b963528718a5a30e448fd4ba58dca1b8c5d24dc38b26370a625c5330a7a312a5d4d31917514b2622284a30cbe13fc3a352bf89464d728e1c7672385035605780d4a53317bc0f052978dc64b42945c4c30931470e33991c2a4c31c3c39c525f847a1c4c11552418cee1262910c59507e230928ffc7670781474630e8581079a371a8e1c8a3266e15c4226862b248146d629c857d0d7e4302390c721116d46ae4488664a33b0dfc461518b83aa090a8adc6b9218145361c0923e987309fc61c827c9bd712fc6f551498962230a89fc397033544e60fa8616a2571c1446150ef87e2326a871c0690129115e42686270b0a14cc35c84e708ae37d2860c4ad079a438c2cd50b38bde1b62390ce8b245d115e22b8720a0d312b4461505189624d7281dc5b3264513ae35f84eaa06b0e5433c500587024cc27f9ce83030530b645c86f8975f0db41b38c2c93d32ebc4f48b669ef70d1c35d87229eb743047ad84e5216531162a086fe986319d41cd827e98231b943718c30981b304435d86b91819304660886bf18890cae195900520d20cb483e432b86563ffc1948ff486570ccc19590629edb0f1c26e852a9da3394c2518aec9d1b23540d9891e9ce72bcc30e8a589cc323940d5891e9caf030c064802c895f15140a084ae9ca712842568b0a9c9b246c0d588e29b8f14cc6e34b3d905e2cf2720d0590d22414271ec50f0a3a060a71bd0411dba117c8224e339dc213947684e2f8b6616ec3194e2b82c204c2713d043076a421a711c16500e1387e261811e9c37386c1d983b1204e40a422d902c9c37386c1da90372076116c81a4e1ba0fa41dc22d90789a37144c8e84cfb811e346c67d49e986ce27a270bc43f087217a48aa4e0f8e1e19d43b187589c1714cc8cc4dfd918e201c19c4df589b2160442b4837922a245c016455191f623e40164191906e1052040c6e3107e06442a8407f80fe000404046f98df214043804deb8cee49f26eac8a51d1635526e3d19d0e01370e0c3928a9b831b948c592fa9b7b059404381829a8314f42c083cd0d7e35026d4c369068636a26dcc70f073e1d6a0c8c191091536ce37886eb055136a637185810d722efa6d1c585079a35126ccc36906c62b0a6c7c16f1b0b0e640ce45518b223a2c428855124792d7e2b9819693d30d8c1b48b5e92ab06b40d88970929b25340d381ab12a925364f481b3129935ee10892e89aef082c9cd4d738a724c826b7c187261535ae2c5925e9acf14e49104d15838634526b1c169032d287696e8a1c96872d0c39f92e6992715ec64943378bda0cda6afc7051ce5356e0578ff29aaf05bc93048a38b2e228a0e7c1b9039d223e01e888e89e7150c2794d558e1a0da491e4d4d893612641fc93429a931bbc37591571d6a1d72612c4db1849351635c8d41a36a139a698c4a707de1222696c6e323562232694c6910241346e2df85b70c6632b4317484b8d82212a688c52f0b061ae4425c84b09d534261e285c90b6e151427a8ebb028e1b62680c6e326611a06340849c99bf15d439c4cad8996337a442ce7b195a22147b6820f1d1933ee1e283c70a8e10f267bc91f03522352676c019004e034406c815589920552674c22b047933962cb84dd078e32863788ca099c312ec0aac3c50792055266fc3c5078e023c2a38438998f130c6634cdb878a0f242c5847e9997128494c4cc787920f1c94e4cb186ae1cd2656ce7b1d363dec1028fbc9943059c2954c9d972a4bea64dc44f092d324e297859a89e31864349433789e20fa219ac3370aae0cd2647c6050c8a173a643c59b1d221d12641c541257e477a4a9c1a912a52db65b68b7109462daa63cc6710cd6173a63ac1a5264931be32685ce98d7018489c438b87160a82634c069012131962918511030527f64fe8ce498c316cc0ef4c578bd6013c0ef4c358b3228945f8c1ab14e52ee68ad93b0976f0c1c5d0c60b03f52e0e34f82a0967f084452149fb8cb61a52409c5eb0092077a34ec69d0f85203e22f8a6c8d3b1e3403d468580fa1e343e1434d83462892167c4e51635099e2f18684839b06a4570412393f607341a6831d02460b3c17082d10d3a31944fe860b0bce18bc133881313fa0f0440789518d22047a409cc75041e34c2407c5991026083c69a880f1a59204e2cc8c6f18f2203e194895084cf073416782e102461a7463289fb04ce09bc11e469d859e0b8c291856905a204c41708123069a0c5c1d689fb04ce07341578c6b1a5233946d18d01040a179c6ab8bf10c1607fc00881c3024e36a46d78329047a2cd434e82a10a431b1c4078348859f0d3418b89fb176e0b3c5f88bb91b510b3e4fd82cf0486) (q (ReplayFast.packedGroup 6 0x18741ff8763234e2b3c5528367237e26dc855831f07362a341409054a37f16242c58b1515fe1afc8e849b78ec61c3c4db86330bce1cca8d3c4550ec606aca03915b0c3a063c5678367234e42ac18c92ff0741469e3b1870f07fe26dc319916d11230d5c539487390e6224202cc547028a01628d1c1c703860c528add4071a4606aca0e4dc3a312382a6e0c5330d7e37025d7c375175d348e0d58af0966f082459b4bd3898e4ffa434c67711311bde41d886888ab4f5457393d515c611549f48d2327aa2f4c56c91d3099214cc35c85831b86229c43286f7270e2b7422386e325162ba26e1c5830c4e139c1e5941e97a74fbc9f493d51a4614cc35c8583011e151c6e18ab102ce0c640c18a9b0266468c5e988bd234d370e35c8dc29a474f549f78adf237e1154264915b27be4f549f48ab115b2348c54d93191589348e2bf8539284622944578e8b10d6348c9c3940115b9456e3e38145028e3af4995915b0bce4eea9efc16726de0c6422a84c927aa4fa44818a9b149a15fc35d915b15b23f5ca1488a6a2b715142c384db0f8e0f5404793fd028210e428f87d3015a112c9ef4d239562463c574441787de128420b4455a7d2348c9ea93ef08aa2b6c56f915b15621ae40478dc38dca370a22ad3ef1a464f5456d93d506322a6c56f84551589456e2bf853915be456c56c53efa8324f544e74d23a7d2509c9ea8d2315b62a6c9f78ae2a85321348d3d1a715894fbe35d857f0a7250a455886e523fa4b3c45284ad09463a2c56c8add231e4fbc57454298afe14e4a1488af10d6166c25691d715b150a62a28a4d02ce4dbc35d89071206136c37c86fb1fae18643718ad915d2132c04788b50b2e10fc21d84af07e61f4c1ec84ef22ae02b46f25427a84e46fe9ea8ae28707057c1c191bea84f50649ea93e9139e2b6c29c857f0632508c55888a5115e3a2c435918f0b362ba425684a315b24fbc56e54258d7647f2a11c319028e293455891df24de186445a8ad8a83f11eca0dc0cd14d150660d293e8a51315043729288a8271d6c3ac867507414fae3e382e31d794fa69ea8ae097ff0df45ff4d23a7aa348a8e9c61d1499370e2a3857f0a724b0c6a292cf02660f2c24f91d288ab136435d857f0a72115222bd1a90c3a30b222ad1a908ae22dc45f88651b86213c2cd845527c9212e2c1884aa7bf131c1ea8478a7ab4fac164c82f27be4f544638627034606ac164818f1cc239344ec93e9028e504a9f4d3d5119221c452b8319157649bc5788547011e36f40c1816114e64fa42658b1e9b4714f46d153dfa80e50640d58abb164a4f7c58a85330b061ae48fe88a7109a3ae456753df83564f7c57f815f06da1b940c78e4d1cc20b242a281470f8e295c8738af10daa1b3493788a50ff60bf40f38a8d0cf62b3c1a1870728354f7e9ef836d0356507c1db942186862b3aa0fc1ab031e2cf452b882310e249bc578941da3ae2c7a9efc5850dca063c59e81ab27be2c542998da32586351457881330796151c0478b1f1a364f9e2658438a7bf0ed40c78e4d1cc22cf40d582c9028e295c1408a73163e2a3433a8acf0a8a057c1b686e5030e1c1c9ef91950d620a5475f85631c56506c452926f15e236f49f3526f8a7a49baa0dc18702be1fec40282fd0676079410c827aa833501c18c82c898c311c493a422d809e02bc11a8c610459505e04194159cae0472a09c13325e62c52a08c6b91d71503e2db802ca81b132408e540b888e12f423e54058bb2074a9f9c2a10b42074a955c533255501661ed8e83267a4d5402c534985022962938c4a124e10b2616493f2a5e7160c97942c985924faa7ebc61d0df10b26a0382c90d7606ac7eb93d52692232443886f90c3220bc29e8533162a2bfc578932b87aa023c9954fd783563f5c592534986ea4a5a7ebd3f303562c8c7eb81ab159e428e98c8aba880310049444fd783564d2436d83470d760eb41ad8b15159e429c2c1836723524204460875307360c1c41390a3151a3f5c12983b6a693501ca0483470d760b24a02882f099206ac1d6835b159e295c0c3836726921be430c861d15e20f54047843aa6931c1c4528805067608649a48a72a81306ac58f5407834606ac4ec540583562bfaa01c5831d715006223928aa7ff033409053fd8ae215849fdc3d508ed4fe62bf92cf8a724b3a9fbc67527994fd635f86f8a49f140c9274493892614aa164d3f3105e06ac0d18acf164627641b383430e0e161435d8f7b117a23043fc8871104e266437c83b70c3a084430c8b1f15e20b2409988b4a2d713d48b58ebea7e706ac55253f189961a6a9f7c4cb0ce643da9f6ca45050e257a9e9c50327a54fae0d58b22a7d3023c72b8120a7cf395c6f25225894648929e8c44527a14f96299858109cd4f8e74e80ed1e254856379921481ab08d406a53e1876e084437c53df8dca0d0c75c88b7117a23043fd8871104e0bf437c820b076d47763b191dc9c1f1c3c3b18e0f07421d6a9eec5851d7141b68368f59056e3e6a9edc6d10d96173a316c9b70c5948062999200a7b345043ca53d7910a290a9eac375245d4f4e438924ea7a312942454303860614aa9e7c1d704791f4e1e387d2a4cb47cc39c47898f261e22380c87110721c049328414a79b1bc41cd8760a7971bc41cd92aea79319dc34a53c78de21d62425c13510954f162228df4a787) (ReplayFast.packedGroup 6 0x2f4c5a88e2319f64f9c0b281611cae5094090849f1bca059c2cd886710e22c5c29c8abd13320c7455354258af615f457e54238f4207fc305843ca7cf023c2a38b51030604cc18d831d23ae2f4c5938aa7157a2c049698b16a65b0d1455352cd86aa1d9439a4e2396a2023c5e985470b72170400b802922aa0c7471181530305388e04785470a4e4cb49f3862e97d71b945d74b51a3ae2d440e081c30b8216e4047862f110a239a5a8ccfb16a12d6e47f88fb06f223925a8c08f095e2f4c2a3942f0192030c72b87d30c96051ca168b5106aa13cc2c4942317d62d6c68ac23d0e761c4c1184b5b86aa023c72b80c901861f4c7118d1523e61cea5a8c08f095e50bc72b831b0c96051ca198b5116b64b3455d8b23154a4c6456752cda3ae50a455e4b7f8a724b325adc08f16ed2d46a19808f095e50bc72b85470c96051c06480c30fa6059418d84db17a62d6ca188b5096ef127c08f44c18982047a5adc31b011e4c045a8c11f23ae127c51c8b7716fe14e49ae886710e22d6ca128b50a867475c59354318b324ccc711542f811e045aa16d147285707842f5843ca8532ca437293f90d762a9aa13c6bb27f1508e0478547087210f4265862f0c16388a9cbc5d7082201fc9cb83ce980f1b8c3728c06a83f22fc4358c92a83b22f443892aaa81f0704a0781e0a15740fc7ee820b0412080c8558eb31f36506e02494198bd60782a05c4e109b6054a7f9c545028a3fcaa00c6a7054d4ef60658120a6c7061c0af837903294cde38787630f7d46b62c49363235a1cca175c2eb266d46de2a291b6a6ff1b4c1a987349d233a446aa448d907e3a2c246426d83ce09b2995c03901714bf61709298a5f308449d052f180c209440f752d780d2025a964c4e50586305a956c6e905f94a862c7857d24f54a7e2c4870f0e6549261d6808087071b941c1448f8de21d82246c48f091a141c924529d8a4e065a2a9c5530329498e0b1819ca3a700c42e984611beb10441e74dbd854a0a9c00e85bd04012ebe29c92f893d32ebc4f44d638a7a4dfa627c3951be9312e2978c4e89cf14bc27346c58a72312a325c5471b790c460c48d62816b192c05a40db862209bc06d86c504612cd60e18b3482db05a40b651b38a664b5a8d5d2630ebd46a6224864ca2f71a4423d45658aca14aa897c4c508f943be1f984368e4b1c143924ecf9d9e040c78850c389c2137c1544df58ece4ab2275c53909d537ae26090ee988318ac6204d73809e03521c4c389245d33962bf91a8988318a42e749058ce6241261fc57f11193046262847697f319cc3b84bad888e12624ccc6bf23f913ae2bd84ea89cf15ec2734983888e12ec23e4935898a1a52482c447253d24062ca91b287bf0f7c27a4869888e37aa42dc44725411eb684a871f21851c2e22384b924f91c0637883910ebd1af622384bb2539155e1f888688103155c0408999281a2b8a2abc0811332506a22ac6bf1926260c7eb4443a776231a040c08113322b820c6c51d02ca45ea040c99915b6110c040818d133246d456f408193322b6c380818d133212b42be844308aa304429c859b10ce21c44318e8b0ff61eb45748ab1120a24041c38e6b02be47f43a382fd0aae155438587090d7a17fc0ca808110b609a48d544558a7215f40c684ad0b36266422a870110ce1c3c43885890a722ac48fe86b115c61d8c39944439332110c54d470193322b6c2be89992656063422a870115d21b8c25685390b36219c43891d30dfd1c062c4854502ce136c2cb86f119ca14ac1f6893515b614e4256857d0b361c0443349358e1e162430e8935175a1d8c89787328e031514380418d933206345704beda5b618ba0c6c18d17f22fb2617c6bf1ae52fe64cc8adb13322b8c995808f0a8e26645748bf915892fee2be92c897f31b8c2be8539200a37d49bc4bed93322b620c6c99915c22664995818d011e2b620c6c18d13322b6a0c6c443031a2664571418d831a0bbc18f418d88aa14e44cc818d17f62ac422a87630a721c3c99589990de24ef43ac91dd0cb62fe42a391d5026630bc2be85390946359c2cd8bed10c6037c9784c2f93322b725fcc57d17f24bf461f4bfb8ec615f43878c2f0de24ef43ac91dd17f6196c62092fd81be128c98792690b35063622a932b1332063c55884af0a8a162426d87630e1e165c3788ce50eb21d6c8ee866705fe482c012818d25f9482e387876326c6482c9fed1511d69110e4cc844315c14b8e30e92b58e1a46fa221c4430a7a4cac4cc923b15b612b49ae886710e249bc526523b86322ac2707c161027e060a221c99915c611544cc932b27fa14cc7078ae90dc6110a6fac61909464ad456e4443a7fa164c56c831915b62b845628ab10b02061c386900523ce128c4638add1bea110c91d4e0f88aa2664995818f22fa383c28a852515b2023c265843f087249e431592e29c1f0c6470753fda2fa2b7a9f7c70f0ec639d29f4c0b7022d477638791dca7bf1c3c3b193631a914f5675f84fb0a8644a26a4cd490eb54eee403833aa657266469c433780aa0cda914cab9079a2ad28f4d31f1649222640a8888a3a320743e749b789ea48a475f47cb90b61f2a4ccc9b71331020629e83ef0101456e1b3837515ad26de4db915b0c3a14f40d58b2526f22b3a8dfc6e323d126de0d589b7163d469e2c580cd281526de0d5845522b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f941de8fdb04923ef25b1c1632602522438d82ef038651740fd81f91b7a0ef41dc85b1250a00440ef8b6317a92f165e58bc9179a2fac5e2548994f23084a42d48514f229cc53a8a7b0992522453b8539291e2714a3293010ed2299c34d8a610c324a82a47c8ed11de523626491e4a91305bc0b18a65138a522495d8a66a913298c53b94890ed25192a44c53b0dd2522435886fb114a3a2ca45d1e714cd522639a835328c9521653b948514e6299453d8a6d0a72363c0b786e30afa2984533870d06fe4d444618a6f095a29aca43c1970ae64782a42ca7314ea29ec5338a6d0afa14e437291e70e1a0dec46488c30ffe128c2568a6f14d647842ab857314c2290c0cb81e702ae0bf2834c57d20d1520e465884324e152062b98476a8ff051c27c51b38d7e1b948d9547d873e498aa3dc6b1236d4fa62508417882e01cc9f441e3a6aa078a0c8c531079a12841f78190a8f3162c86d42d78d4e0b5aa3bc15d116551d61c2837b179151ce0d7895ca8e306a44ae546f8dd60a9a6fac0371be91936333864ca8db3edc786825d1fd951ae0f383771f5e0cb47e64f6984223da27e2c1e71f8951a60d889c4a8cf0c1c62d5465836229a2a31c397189e026c92cc57524b1464e8c982f6a8c305fc0bc852aa8bf07ec62d86ef22654c0e0ce819b0a5215d4981545d83f607e42df801108813f161bb8fc4a8b716f431941dd83ba1cd275bc3631d6d49862c49260a8b30b2c153545781c21e8c3e6545588e2473aa29c4970d1151462f4925aa20b14ac18793b49b1717f43118d8b2209513e2a28eba8b4f01042d3544d80ce05ec0484b83824e2e0aa25c9610d7625da450c4e50082049c34f82bb114151263b483550e71511e6ab857524a94fa69f490e08e8b1c343a2448d891a324aa22c7690e6947de8fb886ea88714e437185550a92230aa20c53924271ae43719212a87f36fc986cda70e3e37128d5d30d235550f62c48576a877058c980543982c6266c60d919aa8071c1c26c86b90ab222fca01543786e62fea323c64708a14d462be84a326a149b62c5926c97db17ac5f642eb8bde0baa6fac5d71be922568a587ed220a169444a543583de362c31053fb8dc61d1a9e9c61d0dc62dfa970c3730cbe1b8c97053c183f6316c9e0525d8b0e4fea12fd0a52006097c7ec5235873e1d842b88575093a149c0cf4c498dc631228cbc5830d72465a8cac76727950b2638d82c884db0a0c1364ca1847629a2624c6bf24b92de62fe864117212d365bc8b4c9703137c8814b7ba1f647225aac163032d202638386bb068e0a5c37288090a9a3dec95e88b70a0648d2404c6e5067246549e9880896a72de45a94b4d969a2d525bccb7b17021b045bc4b7b8d761afc5bd40ef81ea03bc7324b4d8d722d32621c5971941303e7bb8fb89757177c5d54c0d981a312462186c1181d3b2e0e181c504f539be73781011d9550ce0b38163074106360b0818c9c171b8c70550f38c0e43cc31a53758e1e4dd2a18c66924f94a36041808f02f64a323bbd333061a1dda9d0c5df274150be1298664a48b197c06e92450e8150b641f8e8b225a141c3a053f3808e054a929c3ef24a54f9e1c983c0a74b18742538b7e9bfb1c341bd82971bfa479a710ce2126663f729adc3b9077e40fa9a8c65f088a13fc9c848458f7e1ed62ba8d568aa7164c420884510aa1ed42a952d580de07f2406c707101a1c8a969c1e7103e1fec17b448d891a218a741ce83136d4b0e06380cf00594ad60b7819ea5430dfc95a506589464d74950886297232e4444a438b8b3e16ac1c581d298df137426f856b0ada31ba7cac5e907d13e1e22d840b079d0f8e21383e29f03145c18687a09eab1f5c88987ef27e53d3632082208f431e840ff806d0a553d2616188289e7710bc614499f81fe12144cf41cd9e7620bc0e689669e772cf45174f338036004c04a42bf9e6641947a482bf05623d3279ac961154a06a45144f339e663cd47ca82bb1f013cd615982c11f0d3cce7998f35056a3cea7a4d0651e920ae47aa506585860af415b9064a4731a8c35582eca1af060421a8098801f4d440074e238d3e0a7a61dc01b002607f411181de98671f3c3ee81ef000e087a614c5e90c65308e2a387d3005a021c21c4c21872e19e260fc4c323c9306e0c48196983305940cb4059811e151c2c383d50f8e131c02c843902821f4c062923898130ee41904a0f85fe0a924f3c1270271254e102820f1f8525364a689e712a6283a602cc0518123cf41598f8898130af41588f4e980b3e5c7ab82b720cd2f4e757841121190b5e16b90d696a3004400e81530c952d3e67d831b063a4f9c7118b51011e2f4c2a3942f0192295c619813302a600749d28c29183e30146108c1918361b942c08c09169e11041b08c2298130c7461493e7011e2f4c5a88e23285e032452b8cfb186604cc60f8c091832306c2c0831b180a3084372854702a600749d2837918473084961925d2156308c35883b90e69307e18d831d180a308460d86e52586308c3b48c1e98534f9c0478bd315fe50bc5a88e2319f630cc09993e7063630a2619c08f0a8e192c0c181611cad30a66148b2118664b5458a4c2981924d6c590942d18524b4c61d542d957628e46e08b14a8530a5c55d5423868a2b4a9d2c1ff274a508a9f3ce2319f64f9c0b081651cae37945938539011e) (ReplayFast.packedGroup 6 0x12497e4cc7998e0062670cce1003130e67658c389a8b14cc6a24f9d8a8245fa7bcc0cd0485266629989989823162c60843d380860f4a7b6d2d9040201b48a94f6b82c64dbc2204f618772067279ec5e5251e073a76fc3a312720eaa750c5df21a93a3612580a9053939e601d845f01e602ea169c2d31c4304bc8874d39963e33de4ed81af12e533b615b82bb1f4d0f7e2c383de99b7336c6768f7904163e72676c2070406412a66dcfe11f7608447b54c3d9ec23cf25e4cc4722052d6e114818b033524c62ef93ac9227151c0468182921f04340808ede92170b0c82e48f3948e079c54b483787fe0ff23a3c747280e34e23a3ca2f138206c451c454f8b6a4842283c67d2469140638787630eb913fe1e286b10d761ae447b8d7d122d122e04081cc8033006447f41558cbe0dcc3a3414b86e6465a03ac4a30afa1404283859b24d244b2015c0730c324762013c57d088a13fca16874110c614042cd402189ca3d4a00cc9271246247c2a7848b078a00641e485c90056009c01088d902aa15e42be857b0afe2d6c4878837125a235466d8c110ed233b4485809326fe0d5403a9103029623dc7578ea1056639e20aac54f11b2122c4898155035e23523d7c6e31c41055646c80190056009c01081550dc21b94371855112620e443b3875b0aea355c80f41558f5e242c0aa88f3187a132c29c83c5003200ac1e3802700423a346c793011792154428b893106f610dc475c619237d05561e287af1216132c29c83c7187a2f244988e2125420dfc2518619121e10dc0aa8543125a484c48b47af894e2dfc30e88ea8a9f122c4898cf7195a247c29c890b07de129c2a789310dc61ebc4798b5b200a50ec4724b5b8afa15fc8fc47af8dc61c34710865f0a9246122a7ccad121614e400c802b004e008418d85510dca153c2a9c163072e06722a7c0190056009c01085510b7e23945ad854f01be23cc33a839503fe09fa2a7c15f07de163c9b185530f5e153c9c74e218a721c348ce4cf799ee122c5e481630b3200642df85b700420c7418d81e11eda07fc2a381810c663882944c39724353a363868707126230844964e21910a23aa67dd41d282124fe251893e8917122c7468e2119f62362710ce21120d3a3674689068917122c491518982ba4a22730c369232d122e485891f2312244c48389271cc214dc95f88631d163554498883f24e2196c433887110ca213400c85c50056009c2df8021288e15448fe929b125a47b4118848b11e54a6e35883c5003200ac013802119ca1ae40d888f7106e35f446c5189920e462474651f9921e05544965189878a243c47791778992033423d511586d246fa621c4dd078e1514621448b8402122a7d4c5450b1213d2245c4a1088a0fbc9388fa909154306262925c9f5309a412c82631f511ad635a8bc2a0a314bc860501f834a23927d8d02f065a407a67bccf711c93ebe2ba87329e0b06cc4b74e218362247a6dec54509e935f62a2947e99bf15b42b3852a97c314dc8fc4bdf8196022e045812097bb18ec2ef8651222a4eb25ecc56319bd2f5e9aa941897ab162475d4bd1903a1f725e6c6f10edd0b9602982e503b52f2e3209394978b11c40694b638afe507c94d493992720e4c54749f5835e25ba4f9ce9313e303ec73849ef950a2a1c1e68a8a927324e41c98a80927327bc1c98a8d12720e3c1c98397063a27cc3b489f1152927ce1b08a950e1a2a444af8a450a7248f48df88cd0c3218744358a8526a6414454349f194fe479c463884d15222a4c6728a7c93df24e41c98a8d13db271c0d7895e8efb06bc4e3441789420fbc26c8581079a1df4428883d106a105a49cc93907260e5c1b083bd152214e45478a81152a291438691bf0c3218749f88a84928314cc8f39189133124fe35892ce92730e4c54648dba66a07823d0ce7f04123d9a095c12b0f420e4c53047a182560bbc53082f38b324e4c98082f30ade062c28b85290f4216ec308822f04f90bce9c9827704fe062c8bb412b91b6290c1778245025651741798938927b1d9c53a493983ce3ee4122819b1e0a062c12582291f5d0bce1bb8a668257290c0958361072e0bcc49c493b8092025a49cc9ed17be057445987ff119248b4a4242f3872e29ec1b08a4303ce04ac37491e711921ffc17e815d13ea091452181e70dd20d848f388c90ffe0bf40ab899b04520bdc095815d052a21c41cb82ef0b3249bc4f789f3290a51044f884db0a864ccc1de82f291b704ac52188db02ba24fc372835f1272079c49e8361072e0bf44a092df127524f61af8939148607140e181c712763f1417983bf28d50d7e0e281c3072609da179c1e706ee3f2c7d98fdd065a0ee47ec412b8256475ca44831d1486058c9808bc503ce29dc372812b05de16641af893d12762f3c5ec8c1f24de14f45ee88a5115e163c1f787fb16c60bcc94b8bdf0ece0e5c9828e2085e724ec177836128ea0bcca2e8bdf10a61d9c6be4b6392760bbc17b836128ea311ca2e8bdf054a1d9c7e5435f86be079c1bb8bcb052e2d8a5e5cbd10a7a4a845eb8bc98ece0e5c9814b6385ee1fec452926f14d50d7e30e8be117b22fac5e8412b863a290c0b1930129122f140f3871b133608a41778b63179247bc0958bcb1f963ecc1af8fd9065a299a5e5c16326022f144cd8229077a0efc533946b1f892f2631a8be31f62)) (q (ReplayFast.packedGroup 6 0x11c2fb87dd103a198a150cd330072028c13a8832853b0a84690829d19e920ce1c58d46853b00e40518855048e028c14e8d428fe31d4c6a747a9841634fa150c2210666028c15782d905c234146ae8de91bfe049c12387a905420bbc71187f10fb20a746fb47a9877a380a150c2d90072028c150838b90aa011a150cdfb1bd215bc28e8e030ea6065c1d242218542028c15787a90072049c110838b1a5e1f5c16e87ef1706352a1c5d2cb198908861c58f5504411ea605182af1a0a33d416e803b1a32178c0e988330f750a8615082d91a090a8605180390f52049c01c80a3055e0a842d5822110ab0b9c3ed484785b231ca420c03922b120ce3f686c704424b2c2d582a1024e330a3d4c7f305cf447c8ac42a989be136c2f3872d0dad08e605b855d079615ac23f84db190a2f9462e41358e3e31ca023c24d273900fe01f8d25008e04d411c82d9283508e601f8d25026a011c6c1856b09be136c270855d1b2a08e46c887a9193e3e9c6ce939505b233f42728d9708fe11845d98c1704160aec6a98d8706020aa211cc03f1a4a011c2f8883304720b9a419c4db007e34948928135085249ac2b5855d08f904d60238d83007e34942b584df09b6157463382d9026a05cc4198d95042a1ea464f8d97020621046c8926b224a11f426284c726fa26f44d3896f0d7e3672420c46123f120ce01f8d25008e0b6463388331b0504d601f8d25008e0b646338d83026a20ce2f584d7283236748a29147268600bc64f8d9119fa040c6cb846106122066419879b018104d601f8d25008e0b646338d831b2a08543d48c9f0206365c2e981351b2210448e9846102a320c4445887f2732188a09ac03f1a4a15ac26d84e10aba49ac892805708fa054426284c719fa255c4d3813512dd1ea601f8d25008e17ee16c9144808f00fc692804705be360c6c483b5007e349402382e11b3a0b346c385fb19f918961d78329186d148629088808bf7362401f8d251b2e1c7c2ed8047055e136c450834f1b222064935878508a619620a6c34315a1011e26f84e12206361c6c4803f1a4a136c2fd84df09c2440c6c38625193e011c633803f1a4a013c6c194191b2a08540a6407f89b61464287843d087e11c493540479b1201fc6cb8d89007e34942b684db0aba3e9c02391471b3a1cec67e8d910e3e139460e462589be13848818d871b1201fc05b824114c517ee15a937d1b3905366ca8073007e349428c850f228e364421e8411172d01fe01f8d2505660ad467e82eb1b39011e02484db09c20b7c0be8150807f00fc67e814d00fd00fe0238d950bb201fc5e781c90ade1374270851d007e33340cb8d83047e084407d8045272e1eec3e2914b10c212dc6a981c300d200b472b8f3312f60ffc0c991b91b1a46146cd44b78bfa4bc225ac5d9040e17ea023c07f09b64e246c880430bca12d40238cfd096e135c6ce84e50586074c3e188310f52169c1ff809902e604f226bc2dd1b3d011e25a807f0ade14740be8047012201a46a98d83032e080c4a744b7979e072411e44b5979e072426b823b03922f3c03f84b7096a364a25bc07f09ae053467e8c9f09b64e246c8856b0aba127c22e8479096e2bf416e9352829b136c270817d008e053226bc07f179e033408a84d71b2517e627283090b4e12b458a44d780fe136c9c48d910bca010c5e781c91b2e08f422d939519fa12dc15782dd03a636743e18831061112de03f84db271236446cf92c91b3912d608a823e82b70ffc04c407f9b06319c25a8d93022200d410793970f7a1f8c3e288610f86211c3c68c5509ae12dc6ca841302b60a4c0d8807e896f319c25a8d93022200d410793970f7a1f8c3e1878d10622f3c0e484db09c214642878d97047e3e1c6c882930bd201447ca83ad07d2385c0b980cd029a48d225acc670c4a0ffc2fc8d95096e319c6cd84b501ee3332312cc67006a083c9cb87c30f1a4cd466645fb8bfa188a2fccbcf0392318411f44b78d1a18d225ac035041e4e5c3de87e3051a0964666449184a62cda0adc111041e00d42ec8413266a188c31284b500fa01fc25b85f70bf617e42a0844502b621544208490a72f43540e585e30bb20abc6ce8d9f1b29318626d8c6097cb13942308be4a72b136c27082db27e54e3e16d9304a6ff137c26d86dca46b319c67e851d0a1e060c0ba8955139d367e26f84db24692f3e6c18a43179e367c1df8a690422080c1078d951aa6319c4548307076636325e7cbcf167e36525e7cbcf1aa6080c5214bcf9b12290c1078c6711520c1c1808d8d1b0e0ebc158832914d20c5c5e74c6187fe10442098d9118c2364a9a9c4e51b394cd602e80f700f93e5626d80511f2a51541ff8d93022201fa982c04d28154c0e38f8a78a603161c23e52d98bfe349c8e88664a5af117c71651918a62464294dc5250eae1252947c3a1278e0e9a91ac5e70db948468a08886913b1bb444e4edd95c225564aa89d90366252a719ce331db93e062948f80975700ec5d5499f84b2267a8fcc037272d35162c18d449e7b010c79e490f821e243a5efc4c717bd22862f088a0832316040c8464d8e2e19328cec76728c53e1e2ee8f868983021426050518afa41421e9c5e507a5461613a946697070aec5c1515d85fe5162226c44d2861169e2f085a6a03f012496b500584e61a1a7f0c76322b91a0634080189f4f) (q (ReplayFast.packedGroup 6 0x74c3e1911f071602ea10dc009007e0a8410d8cf50692080c1078cf918ba18441388cce86930a84199821b19ea330c15783488903080c3d4421b8542002401f8481067e086c2d485ab198a3324107861104e2333c62c45ab8542002401f80b7055e027c07882430b5634845d58d708b53086c1508333001200fc15785a90efe1e5488993b10bc634822d4c5e31991086e19f82a10666002401f8649038a02dc157856d0aba16a410181cb0f86447c3bf87d90436090c39d8ce7260633ba3ecc2a10666002401f81c50c9216a410182af03961f0c88f877f016e0cfc6718243167d16a605b8cc50efe1e548a085a91a7e1e0610584b68b530cfc2b6855d0436090c39d8d432606352a240c2a10666002401f84db09021e040dd87d9198a34bc1658d2b013e03c403081271a8616a4104820b18be34fc9c48d370786118488645a9813e16a43c88b5c8b5301840dd914b0ee616a497847d9855e080c0e587bb0f861b1c88f877f19aa0d4416582dd19a633bc0938e2305de0bc466c827307461d4c678478189020a841998009007e02dc121864905960b742f18d211af235646648d71013e03c47a487bb0f861ef43ce86c7223e1e343f18b83017639e422984611ad235943c08013009608c4631824504e6083c02e89491ac20d9c070478189b6473c1f28d6d07fe10a4108933518c5178e30882710b47168c343448185420ccc004803f0902178c2d58d5c8bc70abc16582dd0b5635e46ac8d21024e35fc2f183bf03a629a43dd86c71c462e0c1b1937304e635822d5c61104e24a9c2d1c01b03f9120615080b70ad6136c2ae8a43040608241058d2f1a7e317c16e93891a96350c23f8be51a6d0d2665f81ca8543002401f8649038a1e0416682d9054209cc8c283491b9e34146f98d5d037e049c01c820b0bfa335404f825100c24bc43e4893310ed0d261508009007e0d2413982d905c207143248781090215b42ae873b0b46082c7228ce30e3e094454945a3948a2974128871f19cd12066778e4b04a2082c522434985424614004803f04e60b641708cf900720abc2b6855d0fb21a1c6bc8cc9013a03c439d8d710e3e2a4c52e828117250a8616c82e1059a002401f81c50c921e04157851b0a3a1f6418a84810692358467c8d5919920ebc01c832905421dfa1a4c5a3069216aa2d1ccd91c22168c10593d9096d0d261a48cd306520bc45574349849e0ebc01c877f0f2e447c40a87e706922524194820b1bb512066e78dff1a0a37cc6f48cd5090235723ecc649038a137c26e861104e2173c0eb93728903049c178820b096e1204711478189be137430285eb0b9d16ae66185a11a1d168e6838b5d19b116860788d768717344c2308d0a84cf0ccc67a8cc51a8634ac69b80f1024e118405d87950f361fbc3c2829f0b56194a10dc4df09ba4a52004c0090596002410d82af09be13841668d2f115634cc17f82ac847750140e985e31c95086e00482cb07160724133821b043202dc11d8a750d1e39621c5c03b039200240518219016e0abc26f84e10bbe074c3dd87c50fda1e147a68e8d21b20ab41658cd506860c5c650426780120b2c1334333807600e467a42678666343405b855d043215ac12082671a250cce2ae80b70ad611f410c824114da0ccc6f8845f1bed0cce05b855d043209042b5847d14da00241578333059a0e2a26bc45d25ad0e2e01c80a309b60e2c085845d08be4cac6a18e2d1c8a1e549c49113190a083c0e5438b89b638ec71f8d3b175611840818e25271231f2199c2af016e157410c82410ad611f453680090ada0b34168873b14f20ccc71f871f1c850cce01c80a30216117c9958d430f2a444ca02426788fa203a004c0091a06028c083932b0f221fb46ee8e8d19a5086e00480a30436377c1338d0284370b34051821b19ea351c133c0390715086e05b821904360abc0048333059608ec26d82d104ce290c1018211041e35e46b68c63271229c42728d648667028c6ef8d591a56011c1018bb885cf0abc16c82dd1a560b9c6f042678012028c1578d031a2e011c16682d10fae33d468c911304cd0b9e2f181d284430b3467a421b8012088401c80a30436377c02387db223e1dfc66942218012340c10dc4df09c20c04156400980120cb410d80a3055e08841258cc28437028c1578a4b04360a0c140932b0543205c1a4421b8146086c46287db050e27aa110c21b0fb220541da83488013028c15782210666002401d82a11a0a341c16e8d190bc6074c3dd87ed008e345c8c28cf90406459466142a1801200ec05181bd055e049c15080470fae1f6c88987ef0396074c10882030b42168c2f1829f0f020bbc02d84d705ba0b9a26bcd5d19a237ca173ce4b19a235e2150c0090fe200ec05182af054200ec0518211040635b46ae84d705ce35e23f8c0090076088419980a3055e1fc46f482dd05ce38723f8c009230a1fc2150c2a127611fc601d80a3055e37ec16e8e5d05cf178c0e982a185ce1f0a100c61104ea080214ec5ff03d90026051829d05421fc432180470fae1f6c0518219037a02dc15782d905c234146ff8039024e00246f682412231002634f87ef078617843c088750bea00223f8c22106660b646f491851bf50a8614e82210666028c6978cf51a660c1c1dc82a107461fc41258cc48fe32edc69f873f103a1fc46a3481d8c86) (ReplayFast.packedGroup 6 0x1cec26d82391a26395471684e515fa135c72c8e3f047710cc31b4239837608e468b8d0b1a0634642ff863b078617740ff869f0c3508e601c82271cba38d42ee81ff1116447c3bf8cee844f06ec38f85db12562c142308e311bae17fc31d869f0d8508860ef820b0376086c05b82d91a0a37dc6fd8df3059a0b8431d85ff0b52373c6ff8ded0d3e176c27283c310ba20c444741df8442077c05b856b09b61574113926b224a16a423e8d6d08520854631422783be35c467c8039043635d46b285dd08c207fc445911f020e0302110c1df19f200e410d8d75055e136c6908211041e35b463193891aca17940e987c50f0a35c40ffc63b08c2194a0efc21b001200fc15784db044200e40ef823903fe089c107823b11524e2417782a11052099c3e18ceb1c62447c04f80f108c202ea150c2af1c5a0b2c16e85e51bba0ea472a426789b64e2415785df105218ec3e187c5223e1e14329846116ba337211dc2af18b2321404f80f11755089e01c82af09b6351c66280f104b2089c44587c30fce1fcc6a1863b051e08ec69b938905960b741738d4b024e2e0c711836305de0b3c1378896847708ec2ee8652844f03c404f8039223e089c69b80bb047711846a142278f46447c12c80f1013e136c9c485e918be01740728485017634ec22983e283ff077c15080690472088401c8009007e071415784df09ba0ebc0ff82ef044e173c2e8823b198a0b2c16e8d2b1a96049c7118c030fe508ee157821103a61eec16582dd0d8e376c5a48e4a844f0ebc11c82210476077c15084dd09c201a4004803f038a333c113802d009607fc1778239055e34fc6628d43013e174c1658266875f077c1508239044200e410d8009007e15b426d851b0476351c16e8d4b075e07d418383170ec234cc12b8a6115162a545418a9106ae0da435c8bf4875f15bc2b6851b0a3a32d4662824504de03c43bf87611a66067c88f87e713d20a3a11dc039055e084416e823b0f86447c3bf8ce28473077c110821b001200fc15782390b62182c30f82a1007215b428d8521196a091413787610c4a331469980f10efe0ebc8a146258a3a15bc65a826f033e137c270821119c638443bf85ab0f2a2cd4889804b03a61794714461f9a5e08446f9452185de187c18083071a561484699461f85de084418083071bb63844290c329075e1482150c2a10422083c64042a198be085469f423983be086c11c8ccf03f60a8430f8307059d187e1d786250c3e351a312c20f1912187e18b8257150508e60ef856f016e086c004803f0ada146c28e826f0ec2067c11c81ff00d20b3c12185aa85430a8469745ab94ca29ec1c38a24859f34cc1078c7684731474004803f0ade09bc0cf81df016e090c18c831704710a861078c72847327141a68a6883bf0884004803f038a02dc2b584db0aba077c1508239199e187c1118c3b223217bc23f82d91bee37fc5f28dec84730a84004803f05c20b3c6398c8d0466446411c8c7a859f0a841708221042a0b6401c80b71bee37fc6f982cd0b52373c66a8ded037e049c04f805d078613943b9882b111d0a86004803f03be088410d82cf05c20cfc0e2856d09be13742ae873b0b56173c61d861f1912321464682a10e3e0894549825918b1187e26e84e100922ef22d5c55d0ada0cfc39d80b70ad6136c2f881d708fe29c453c8a6d275e139438f8e2c87171c7c72542cf842a0b8401c80b7059e392c16685a91bc233bc71a81bf024e027c02e877f078643b2167c55d0ada0cfc39d8103016e0e2c2d484db059a16ac6ee8dd70e3e0b3a2d5c10300e600e405b84db037e049c2d584e5022e25ba2d5ce2d19ba1c7c04f805d0efe24ac87645a98ad6136c2ae926b224a109c23e438b89b63914166871f1bb6228459489771c521a54264926a83bf086c2fa860b03be085472482cd05c20b646ed8e4b037e0d2634f8df31c9615b42ae873b1c8a18ec38f85db0ca224ac30d41df8c16086c2b6855d03be32246408847067e0b341708c6d191a06fc34f8c850e761c7c4958bc28543136c88c8a7109ca31ea0efc60b0b62086c004803f038a1374270804900d2077c0168223112e0a847288ce704b203c41a442a1801200fc2d8804903be137427081c500d200b41118897046615b42ae82a119aa0b341708307062e334c39d8cef19b21c7c31242a1801200fc2d8804903be137427081c500d200b411188970c16086c07882a11c9209641a4c95f151e1a542658319203d0a86004803f0b6201240ef84dd09c20714034802d0446225c04e85f50442086c17782af059a0b8418c8317203e0ffc2e980f109b64cac3ca87910f361fbc43e885f0f0a187c1508ddf16923972150c5d30c76096433187eb0ca62a0c5458da91501088610d8009007e0714157856d09ba13842ae8d17054207241a485b10c16343c10a822118ba0b8416c8d03009201a468c8d05037e1a7c0ef802d0446344c39d8cc30e3e09644a18bc286930abc004803f0542072410d8d17038a15b426f84dd0aba0d2462e82150442343c17082d91a0617ac68c8d051986173c12c8d130e761c7c53c8225176e2fd41948d068693071405b856f0ada15ac26e84e10a3614742ae8049199e01a4016826f04461d840cf8d0722320e2c23f8bdb16820e045f342a189b60ccc67a8211041e343c62e93891986342c04f80f10bca)))) (q (q (ReplayFast.packedGroup 6 0x7a60b981df014a15d40f48ae5158a2a6c5f58ab11aae1d1a0f4c1e913ca095e3da8173064507a629d817303d2069419181df0d7615fc2ba8d57145a339445f88bd10d621c42cd86f9093e186451d87670d3507a60f485751aae05cc7f541e983be2b4c1a281e90afe1c5438785750e06158455f81a5147a0e5c12b86b1033e145c8b58133058e1fe445e872284af05cc2ba8561033e311c28b934a83d305cc191857503d206946ab8a2883d3077c2ba8257034a07a212bc53b0aea1c0c1a2884b034a355c51b41df8e1e077c4ef82e704ad0c260d28a3e85cf2c8c3878575034a355c51f42d9835e25da12bc32303bf1c3c56a80a515ce095c38a85750e064a2451f81df06c20e443aa8395054e2b045498b2d052e061c98b92fb1ade1ff419f8807067a098c1258fb083bf02943878ae703be15d49448a3f04ae1c0c18d8b2d15aa2b046b7833f0781077e3878575014a2b9c9448a3f04ae1c542b685610b2e1d245968b230a720c6c596859315aa0a9c560815f06f20a5c6e086e525f6374c58d88010a8a077c0bc910b10a50aa6349829f8bd2179c75d42578e1e2aaa0d3c0150129029638780a5034e2aaa10dc21b1549069e05281a70aea2a945aa821b835628a20d3c89b0aea355c0528aa9059228a209dc0610bfa0944a1a40a5875a02942ba8d57063d0296052813b043628b209dc1a7014a0d1c38783ad06b6095c3a6829f035628f45f58a2b073604ec5134257834e029438783ad06b61c5412b829f9642099e1648a3884af0d1c0d58a3d0d76339484088bd118242cc438882714464f847c54227945a06ac56741b9a336060a0d3c575034e355c0dc83ad0e8d088630783fc8397299c1b28a60837302940e581b904370b2456941e99aae28b20efc54522d5072e1b381b98aea069c6ab80a5068e0eb41d981b90d7628f20dcc70f06b640c4387835b0e2a158436d86d9216617b42f384e30a8a45ac0be902b1d263dd4813841104264ba20d3c361014a0d1c38783ad06b61c542ba82a7034e06e475b889b243628aa0dcc1b9034e28b20dcc361075a15d40cf81630641069e1b68367155d05d67db8269205d029638780a1075a0d6c38a8ad5014a0a9c5608363052e417c3a6906682e3201440f40a58e1e0294050870f15aa2a4c1b283ad06b604ec3a5874d20fe3c5c12c9024827b06cc4bb413ba1060c1c3aa8fd9214a09a479040a58e1e29741cd80a50e1e15d456a80a1075a0d6c95a8a3f06ce02ee7e690250406082c1048f8b20f6506c75140a587361c3c1d68575061a067c51f80a501022cb2052c70f0aea0e6c186819f147e069c4bb40a186822b52006c3431531002e2708b80801308841a48009007e0c2415781df044e0ccc13381cb0f7a1f8c3e1911f043602dc1ab800b020e0a4c1468245023a157405b856b08fa146424a84db12de25cc34a82a9001a26d405d829f1365003626d896f0b0202e44b6896512ee25d405080a50b1e500a005c309069204f41dd82af03be089c199826703961ef43f1821b020e0a34122800b1ca2094c0ba8d7080170abc0ef82270666099c0e587bd0fc6002401f821b020e0a341228309069204f41dd87c3223e1eec36381b90bbe04ec8ac809d001a002c16582dd02ea08c46ef8e5d1aea18e434f8e2303d216ba09dc21b027a077c15782270666099c0e587bd0fc6002401f87c50f0a041c14687c3223e091405d817108c611642ef863b0ca20abc0ef82270666099c0e587bd0fc61f14083828d04a609141498309069204f41dd88610f86447c3e087a70f761b1c16582dd02ea35b46298cf91af235648ac85f7024e2e0c0508621280604ea0bac56f0a3a0c1c0cb83a082e31184229824509b60b9c16c8253176e359205dd3a9017618e404e8230827b0abc0ef82270666099c0e587c510c21e143e087a70436136c12b8e151a0e38641d785df0c7619449d4845308be383416c8e111af617dc31083ff250605c470e8c770d7205d409e425784360abc0ef82270666099c0e587bd0fc60ecc12b828a875f385470c8e090bbe07fa12bc25504ae33aa1a4c1df044e02dc1a443a9820603021a4c24314850c2615781df044e0ccc13381cb0f86447c3bf8cf0853b094c14e42e789b6114c2308e3105b317a41f14267844e086c19981df1a8e099c66242cf81e20a8612c828c84cf03c4133422783be296c2ae82d903be15b452181d7044e0a84170873a8543136c52a84df0dae297414fc6b91ca9089e0ef855d05b2089c10d82af0ada136c16682e10e760b3c1508e5d1c9637842fb85d3024e295452c88e914ba1a5424f829f0d424fe452b429f837e18ec43a8879110e1fd40ff829f0dca3512150d3b31bf6373c6f9869f037e136c15086b914a90b3e68b8d0f1a0a340c68c81bf0d3e1c7c150c9371785099e12c877f22760a3211ccd131caa1394716422783be296405b85a9044e135c11c8e250d2238e211cc0b70b52135c2308e3f0d223962113c0b70aba15ac2d4847f03be2942110ca4303bf077c1048203043602dc2b584db0aba088467a84811a8e317c6a1938908fe34dc2ee846103fe221c88d83091a960b741218a6c8443088419f81df041608240dd821b059a0b841138e491bb6392c2ff8348844f15742b6833f0e7602dc2b585a908fe08e46428227191908e605b855d0ad616a423f856d067e) (q (ReplayFast.packedGroup 6 0xc7406c83c1063608bc34d84c300320b9439a8739264215b42b387110dea16e408b93b70ed208bc34981dd01b20f0434d84c30e721c4c18e831b00320b9499086890ada159c38886f50b72045c139823d040116e60c0928c85cb1da434987350b6216f42e086710cda1b742c485450e720eac0b18874845f1da406c8735049e077418d822f063a45b4904863325d618242c4854517ae1ce4a008cdf02f226dc27a805104863014531424f845e1da42649277102e21e206cc0d906aa1da40ee83b9063605e40be867905ca290c0ce85ab1d664d6c1078f9a83b70b0c81040d991021da412786930b7213240ee8355063a076c8a2811501b221b49eb41db8ed2077418e83550b7222041dc86790986045c0bd80890302076c0ce8a630fd6430c15394010d5616f4380928c91030c6c0ee424f83ba0c6c3b481dd045e0c741aa9173077219e41278a630fd60a9c43fc5b528b51fae2d5906c849f50ec5ad812b049e2f1a2dcc1dd06aa08bc3b4831d0d361a5c40b86331c5e16dc2dc83b9063619e43f58a43215616ac60f943b0d1121e62c586331852179c994422fa3ae07760ee8355045e08f43b487350482032497e44b7996a045a148c20b04a20a4425b40d98022006c06c420780be17f498a4201948621e443f9055040e084c7e182011d3921fe108820f04063b141008fe490f33e947bf821504163a147b88201822a01a41e082010d3121d69a386930c1e183466f485da0020964784480f8792203a0eec1dd082d093e1228ba1049e3fc47e1825b207d093e1278fdd04923eca127c247049e401a332c7a30fcd16762ce859f0cc91fae454811e8f630f1c1e484950031105e1a4850a845f105c3b487eb06a64acc39a86cb0f621a5c34984cb1c5e08ba3f5c1dd064508be11787eb015e08ba425c4a314691ec60e2880b26e5105e1aa876917b21cd435881c503ba1ec419192b30d960b843698f7904860eec05788290d2e1a4c24f84cb09861864717884727263fac42585910dc61bf445388af0c4e21ac20b94250b35105e20b8a1b1432285c42ac5812321105e984841690971ed459244178fe22c2c57f841715e1211e67482351f4e045a419c80b0d2d1ec63b483550e6a077481a8cc706464acc36582e11d6a1ec46744829838a202c34348178d2e181434d48158b121c443648736901f0f1c3ec8018901719dc00c8c788feb163c9e247ef8ae24e2c8f941dd8fde0ee43f787f50ed2077439a8fa725fa032408b47f984a23eb20eec3b9062e07723fac7ef071a1fd41c7850a8feb1da41aa8bc117b21cd411e831719d240ec05a87130fe7136ca1e42a38b961bb4151802c8fe3275c51b81a516290a8e15186ae8fdf1da41e08355234a1c6ca42850a8f6b1ed452047eb823a045c00d80130996025a3ecc4c3092d1ed60d289e083c715140f147b18d2e1a4c2658e2e845308a43d4c0b3032d1dee223938a83c716248b081e317a91d262c484fa8e474b6c31947178026460a380c55b0ace1cca36cc11101ee3b3a363c7150d461d82361c613199d1a8601192a28d3f14e48fe4637932a12c45da461f9446295c52d818f0e3606ac0d2861f27722932312ca570356293230fc61f148e292c5248beb14b9187e5cd8ba317762ea459d4479a2ee03342648f790482449405a930081971d9c34b869b0cda3cea025c5730ac6032c25e84790096046230dc6b920a117961e584e68b271d8c658455986de281229ac5dd090e1dec32b44d795520d0456941ad929a135c0d681af03422dc20d6c94d035a135a290c1b312b9137614083b689af25344b381b103462612243c5dd007a0f3a240c5d90426435222ccadb15fe06c44e943fd8b1611f21f1c58712010f7607b824b1d1a44c414643bb943a4b742978535143d0ebe2b8856107b90d9e38a87170cf64cea1a4c12b14c90c860e181c504f10b9e38a87171d6a4cea163c29706ee079c8c941df819a11f20acd3bb0ff902960ef8159014a0b1c54c89cd159e2b4456982e706362aba173c6bb0ece1c0c37293f91732127c19f83c10eaa1a5a163c0a503be1c542ba82c705ce0a9c190928906920d9c5158abf03521aec6728963117a21c45328b4f15663f5c52443678afe16341a285710e060a5c5f58a3d164e061c1bc83390352202c4ba87b326c64a2c58780df15220e5433a906b1ba6121c2ac43499642428c51c432185ce077c163815913b2272c5f589dc85cf02940ac85750722355c17389c113b61d9c8ca8701138e19cc1be89d501be3c92173c31b01490b1e052815913920b1c0528aa9154e291c2ba815913924a2419082e714f90c8605288f511ee2a940ef86e50ece1c5c3818561072a19d4957933b07821454154833f15461ae45cc42e7955228a41c187fb1e6a298c4528b4f24de2a72163c31b152d0296052857503be2b1454d8ae515c22fac5588d5704af122c51741e9834a28aa0cac1af12c905660ac81e91549056612b82c703d2077c38a870f164228e4567815926322aec17383210db2179c0ca8b1e866706844b84195959e061c2b88767232a1c04546865b0ce60df458580df032a1ec4421869b093e494c9878af121822bfa190c2c703d2077c5678b2114724c6455d83910d762c7c3b391950e022a34339837d1616037c79142e783d2077c5678b21068a1504381884b16290b1e0f480a515c1) (ReplayFast.packedGroup 6 0x295c819838318ce0562639ca3314620f3451b4c6d960e0f3457c4b438756420c5a18ad706f22b0a633c24b1e410aae155857696df456c5b74c6395062b141bf8ae898c328e462fc48b1641317657286b9172d30b635c8c2c92ff0da44bf4c598b0a1c925b5cbab12e92da65b48b6a98ab08247b8448b831e122a629c44724b930de4019476984703749e84b3586fe2cd240ac815054e419a5bdcb7b1fad2e0625f8b812441306e1c9934f2725305e1018f96980702949fb4bf5a0460adc7bf4be78c3a46fa340c80f0d012f9626e8a42929f253c9ed4bdf83de474433142cb8596487a5edd0231f96091c7fb429f853e18ba19ac33511492f5e0f382f6979f132434a4bc7819a4aa25e2d417023d2f0e14090fd24dd25364a693fe978343f48fe40278946009a5dec05117892eee2c18cfa96a717fca174b4d969a2d4a3d8c7b11a992ee62db91e4814316c4975400d814200325dac5d313ed0bce1c982f29767160ca084bab8a66484a5d4c51d1f0116de1e385b6890300d4240448788c2121a5d1c0371f0d2e6e2ec92f8972f032c56f43df8a8a0f7a5c9c05128a9113625f844c971f19b433386730032173a0c6c52303190bce6c782f29707070ca2e487b8bee21ea404c36310110b7616e91b68f8f1f4c21f42e98f8e0ba475e4b818a4a1bb49234a198dd6504a0aac65f29060552282c50514312dc60b38d8496bb487c0dc42d18a8a051c8db81b905a2487a5adc60b19492d2622587c707aa13140a08c2293f711145a441b982c6266c0dc45b78b6e17244fd475d873e19d43ae4b578ec6498224ec3c709390d9e1b3918c8a0b14143a141df8992077a5a4c4a1246d0f7e0a283de968309c43444b3ba2a219ea1edc3db09f12cde64d8096966b197ca419390943f197c03a9436943b125c00c43d987b213e250dc1c3038a09da50cc58f24f5285e60d8096940b196c42349fb901612761e4849c891b197c24649f5830a065a4f5c52b0c264b524f4c7a301c10cd63fd8805066926f633991bc936b0d5c73a49b393660a141438b8e9367268414089968ebf0e7c28380190881141e1cf93670a0d07763af81dd0ec1269e78691351fd905d60ba8f0c8ebb1d7c92c875c8f531ea4343499588d611cc2bb4985847a04641204937847a4edc120467b8cfa006433d433585ee091c19a49178ade065a44dc563032d1306261934083bb1c3c3b840cb83ba130451b8acd01962bf458c8b1711362c6c610831b01b22c5458e8b57260e25bc2be85390e1a452244dcb1903ba2b3448b8ab9126e2c52260c4c1162a2c5c06c889a898313044c2896e8983077458b8b151636032c57e8b1923ae2bbc256938510ce21c448b84c0930b06a458a4949a6ae08f248bc31b03b922ae26192408fe314f48df44c191562ae2173c0a525a1077658a82e7162e275c58d81dd13e90b9e58a82e7159a2c642608aa3068a1aec9078b170ece2c72260cacd0e0e2c644eb8915122e0b9c58a80cb15fa16141dd8317157206943728a37162e1d9c5ab8b1d035e230c538896f093e12b42518aef16121304188941485cf2c544eb8acd1632252455183450d762fac5d7920f0fe22ae437082e71639252618b8ab902ba069451b8a7106a21b941e08a5506c20e5c49c81e7163a0bf4401923e8fdf12eca3c8e7d0fdd0b9e0b78c12849f0b9c6a440cb88a62c5457e8acd01962c5a0b8c36306820a5c0b883b68197032c56f8f0512ae29c2065c0cb0636032c1278b1b15722c6449bcbeb126d22ae9378a548197032c4eb81a5128e28da065c9d70fe222ac4fa80cb14e122ae55c824f16362c6448a8917163a2d5c91681af119225bc43887ff14aa51dc9378a8b11562bba127c985049e275c4a48a70849f093c4fa4985849e25bc0d48a3682e305c419c4933998e24ca4abc0cd2819253e11291a88027004c11849498ed20d5418e93e712912536264917727121a6a4a4c58b28920d543898711288a4b1467448ab872622aa4a1c58b06aa4c82065c4c922ee0334065811a926f0c7455149338992110404493bc9257033c8c548f7819a08fa474d177228e3de224ec49d003123169e785ce8e8327ec3a040c5818a476a455cbdf088122862388242913706a44b747d98cea0e7c3ae4757a5ce0f4a2adc8fd12520d0c48142e5801a2a6a08cc04f283102861a380a0801b003455540978986220442386730232203c2618757012e05bc17240978986203c3ab8119032e15cc8f0801f012e047a08cc55b101e130c0b18847032e15cc3ec81190eae130c2b987d902324c9c33b8687281e08f4476411981124dbc08c93651a35156e40784c310ea156c3ab8881823e011408e48758ce6211a2adc4c3023a156c43a852702de058c3ec85731812066a43cc1b111ad21d60cb819d0ae60d641b091e1019a249448d892f11fa243448486e30a721c34834455b901e130c08f811d008a1d5c42386730ab5211e2618499113215cc94e4757805a05b4380cb5f264d156e2ad81631ec1156e4a384c3023a047c02282e5803e23d42a888d7125e4aec47e422f8dca2dfa100c54502fa3a0a06cc1dd01b20c6c3b483c1063a1cd4117869b0d26130c00c82e50e02156c2ae82010eae16e408b47578eae1fae35186f484031da406c873503ba0c74380858920760f0418d822f0d264edc100823d04e6211a380c1dd0ed2))) (q (ReplayFast.packedGroup 6 0x426c4168df481c7029c05890331d5e038c85285eb0d1a1e62071c471211a177422989f71106221c3f6911b1bea426c62b823520063a3479040ab9e424bc47ec40a79d5e40cc7cb820f006a02c422990a11d421f0c88f80a707523bb2053c0b108a640cc8508f970bbe3abc01a820f1d421f143c287bd0fc6029c84a81110ca60a3431c8641048a08ac80140a78162114c81990a11f2e177c7578035041e3a843e2878513ee42943de87e30f8620c43dd879d0fda452c7008e05093e11c484683cf081e10140538f2101ee017474690030f0e2fa47ec824504e64bc40f582892106180417a836d0a1a0384074884301561222053c0b108a640cc8508f970bbe00d41078ea10f8620c4238908d1bea426c1e783ff07a61e340668f2101ee017403d89710162114c3e2878501ae138c24f8e011c0a15ec64984d310c6120c07180ab014e2164381863d1cea195c38e8b7d214d038e3dd879d034a038a06bc68d0ca618ec85240d5835628ea069ca6d094629ba058c0b11dda428481980d5212a117c6508a6d0d36205c12185eb01a64dac8468cd90c65034e05880d50236034a06ac0d301d602c477690a1206603547578f2101ae4e7c846803d0bba118466c84870efe1e6c3c281ff214a2944076909b0c3a2c0a076c68d198d035e06a8eaf1e4202c477690a120663e5c121803b14da1dfc2308795211a444c9b58b9b2135035624f80d301d602c477690a12066056406a80d707fe132c243908d084e2d9484d40d781623bb485084cd19110356776803101d642848198f970bbe083c9d087c3223e1e3405c800700f606c491340d3a06602c477690a101a642541be845f12d5034e0698eaf206602c477690a101aa090c9cf908d19b231f426a40d581623bb48198cd312b9034e0588eed214240cc081810512d6257484a8461193e42341ff8427213608540768f20816342840ac903305263c8405880eb022a42540698f971ab6400c3208e8d0152092c3ed87dd0fda1e8c3c287e1051e06ac7d380e7214e128c2ed865281a7425481990a101a60844101909b1fb24dac034860b03fa33448468d8f060e116c84181931465034e850909501a61a6c52c40d3a6d6423422d8a5081630a4c7908045206642840ac80d701a602bc0589003047a092c12f80d5212a0df44b5895f12e6128c920896c852740cc85081591d5e0a4c6ad804f20062d4c59e4b65842a29625a9c0eb1e42017474680a904961f6c3f687a30fc203840d5828e967b034c04e8f2101ee0174746824b0fb61fb43d187e101c2063c59e828e85273abc81990a102b23e5c01a820f12621f0c3de878d0fc62d4c0758f2100ba01ec0d8829296a73abc85090331f2e083c49887c30f1a20c401a80d7047a02bc0698051211a2e8c84a8b53214a2d9484d8bd319992d9634684d51e420ffc99a4b539d5e083c49887bd0fc60a84790498f806e175c99a931323710c3e187852a8c6f1f1443091b8871b0f3c0208f5681ab01147018e07022a0354801838d2136082c7ec80690b4b513404a8423086244121c6c641022a10cc3c484d5099e01a434684831e423f648528e8d17a22d4a12fc25f212a011406a9003071a1a6c31b438da12a40cc850936b211a18dc22d8697131e319c2558b870cee2ec212fd033008a045406a900304be0ffc219909b1e4202a407d85a484bf011408a80d5200640cc85084d5099e120c790825f1d1a426c34987d70cde19dc8a08ccf0719097e40987890d1a08d403490a504be32123c4c045022a2d92150c0f705411696633828d0fca1f8443e87ed043e167c2d2862281db00c40768789266933661ff848719a703c47904ccda66a3c8240cc0a318ce087a243c03d08c220642434cc98f86447c3bf8f2098fb42842ee9033007a133c79080f10efe1e6c3c281ff214a1a3433786772136333c63e4cc78c0a480a266d0950062040c2ee846101821e543c8879b22361e743c28df503fe426c852868d099a120c790805d013e0394122825104aa3f645db9082998b0dd48414cbf890a2c32650c45f1601327e05b90a1048611846444c9b88524232082c45f020903b604f80ed01710416082896a991344a48464c859fb218ec96c4c8191723dea3dbc3ff099d180e8cb896e80cb180c03281ee871b1e047ec41b7871a275a0accacf190205647908b1f206632146c78abb0eba2c948f388cb1086231c40393e70e1a31ec57f832501d6246c48f818f02e62d548eb8c1f036e06145788b0b0f6e0cec93887ed0152011a642ce03151a0954125825904a2420c80190a51fb21ea430885170a5205bc7b64c81a06625c407d8f2098fb35dc7ec4c7b98f6366456b836f155d31ee5628ae906f62ac263cc0dd15b90dae63c836b15020d8c53f4c79958a2a0c1bb8ab098c7318c63bcc7706ca0dcc56b4c7795020da454a4c5f97a6426a1b5c36506d62aba5a1c08115c9056651c815918bd0df607f8f2082b305641be8a388723296c5d58a5c871b27744f08bab13bd0df65908b25159e1c340c38381229a420c46388c9100e1ffc19d837d071a40cc55d815f1ade4ab4552831d14ae27641058c8286fb2c94567838121062d0c5469033048e0c1c7ec4159963e056406c903512e22a34819828314ad056658f8b23159e28e4590815907224654841837d151905660c3870715760de48418395151a) (q (ReplayFast.packedGroup 6 0x169686b944d25b50db61b6946c8b471b2c5c745a18ac65202102c1d3040a3dd2298c31d1a71135626a87388a1b15844a244d58ac2495a269c1970e8d13362b19272890f1d7c0e64435873e0732218c46d1739109e30885a284bb109c84384131d49096e12d825c884f10242058ea884b7109c781825b1e11109e13282611f59097678b8fcd04ba3fe2211c71122da323a20cc27306cd103e52e8a9303ce2b02206c1b113bd08161028e92880f049c3bc40f981f23c32009d03b0025101694c8013126d100e32490f11bd608c21eeca8f26922b8a1e9c3d327da0a14140895a87a72a0c526828312cd0f1662e8ae6875341847c682b71ea10e36918819e86fb446c2d3436d86da3c241238f0286db092c3fc429d8c9202d4a2940ab81563a9c07f8e70852719243088b40851b012463440c18bfe2f7a05ec61f14b9000e05e800301810a2e0048caa85130bac144419195b62b6456e8191172d0a26170937d1f520c9a12fc10d13e107fe42e824d04963c7a0f8c069008a04542d241ef83de39fc10a8f8e83df08441078ea883d725cc1418a8e83a71e8410782031d1105461298810824b1ef43f180fb05190416241866081db09bc5db40e5961a129c58f40e38bbe4e9c49840d787fe0f9a058c411131d02ae08880f71e3102764b98a8f050a2b8a049d137054101ee07b828c80c7028c05f404380ba03e4072403b8076425485080432136174c819807b0162114c03180931fb2082c0924093a14240cc3088f21199e09c40824063813a00ee8508043213640cc01d807b0162018c77680930156429406b8fd90b423c8206bc04900d2184404a8ccf09922f8c138824081574284058807b0076010c0318eed012640cc84d8453176a220c445914b223e02ac7ec87811e4102ae02480b108a601a404a8f2101d6027c05e409380f640cc66c8c9a80c7428484d845308e2018c08a85d32066114c0498fd9041617f40a89003046a290a049c0491c06381c034886d012a02440b3842308620c3a031d08d2142426c8198e011c0a42940498fd904a6082c0dd85f70c760f0c2e9887b176a10342018883110e1e148a5885f0b5e21f43f4829d03de198c37387090c420a2c1b78063250e48f2049c11500924284034809501220ffc2e98bb5110e446c0be838c808700ec03d80b10086024c30280651e7611ea049d0a5214240cc0218eed00f600ec05884531e42027c07880bd0f361e147d389f70bb6429a021c07b0076204c2f590a10162114c0668235200619040218065212a3e9c9a190d7214e439c7ab85db2712194c8468887223617e2032c43301d9010e819803b00f6204c11a90031c0e380c0e080490bd602c406680431fb2091c8508065212a1a5c0494065a14a400c03d80b108a61e242388cbb211a3c8454785dd22ce441c06b404380d202ac30588a9199e02540488425086a059c295862f0dda20ca01dd0330162114c7cb8043212a038c84d80651dda042c01d90e9173501967cb903301c6426c108804321424254058845300ca04947ec41518c82091c9588c328127044c4b9406581c6010c34d8065012619243c3827119d104e61ff809481c742848198043212a02c47cb845301c63f6410181259e4203fc1288c6b051a43e49cc40e3a14240cc7cb85df00f602c4229860b199e038c1388f21020b400c32091091d19038e021809d8d2e0192049c23d14e90196852909501623c845d68cbe808742848198f970162114c0218eed048600ec0498fd900ca426c1088b9b27521f0c31d8641223e429480180bf013a4a9a049c03b2066080c6648ea080cb01ec2198f97007640cc2ef806911520c040328c051992074a032c17d26f5010e85090331f2e177c03d80b108a63804702804508e20454846804300ca426c1088ea11e7a1d5c3dd87c10f8a0ffc271914b0f4e1e1443093990cb2194c310871b0b0618f431f86b92786429c45b88bf0db63c8442c884f055e1e049798fd9024a04e40348173012501967cb8043214240cc2ef861901563f641018ea11e7a1d5c3dd87c50a62452c3c289f7214a019411e8a4280cb127c0398e011c0a02bc790825100c24bc403281eb0c02106441a885105ea401484140ab80d21e22053c3ff0c6901ee0538eaf206602c422990a101c63bb4018810301821e543c8879b223e21f48a0878b0fda1e143f38105200602ac84a847b00ae4e640a8807b2136174c10a8cd680f73bb401880b108a6040c060879b0f0a1e443ca91410f16447c3f387ed020a400c05590952732380c7008e051c0e18640ff8fd900be08240f8807b00fa101c8c48a5a83ff07042f883c50c92181402b8271174230ec0b5889d21d5054685090a513ee176c97e90a6820b190440c40ab88a60414852810302a2426c10a9399051a02ac790825502b3461484141518f3a040c018868d1e42017404f81511fb20824128807b0512068c07041518c0a17ac87a90df0c6104164fb8491176a17747ec909b211a182c2138c2881c7038c0828a750d36315c0534105a0663abc07190950222428405380b1019a08d44b990030d2e3c8402e8e8d049602a41ee87db0fda257c10487a30fc219d47ec80e1051e25e413a8cc481c742840538eaf206602c42298471211a17740718c57213608545e981511be9038e0588471211a17740538eaf08a608d4801864101c6) (ReplayFast.packedGroup 6 0x4ae0958b2892630d4453c412b92620c6409549319262276c0d88ae2926304ac4a382f2924f266c340919a91f7066c574412b82562b42451c1b1139522360d889cc911706cc4bc485983622782095c19b02562cac3fc8b27124624840d58a3b06d20cfc8cb81b3162e06e44b9483395ea0b6c4ba4321835629020cac19513990bce5998a3a825704ac1a88a74825704ac12bc25715c904ae09582f306a2299a179cac502570c840958707033615fc19f8ae31066479c463884d111a1ac459393c3019614c41a882f30d02275c4ed4833863a28823c6c19b067e28443c686e682570c845718351025651ca190cab106a229920cdc32103362c823fcc1b113b50c86190819b0ff2208e0d989748ff30c840cd8b2d14ee1fe44a6857f124e249416d81b915ea2c6429b882310ca219c41e8839164e255c43a8b03161e0f349f448238a6e166c2568b2712ae2c0a3fcc3210336187e0d889dc86430c8418e861e8fa328fc0d489768f0f3d0c82284e520ad0c86190861f83362b92184c9c1035e2562133c9cd034a28b20d1c30913bd066e0d1831904ce187c0d1888b03360cfc5468b231236247c55d8a57159e0dac37281e709ba2eec40f8823162a1fec41f88710a8a051c1c191cb05fa47f49378a390a121ac45788b1f037246dc87389710abe2bfc4518c231615068e445819b04ce187c3c389d90346263c51c4787867e2a344ec8abb14ae0dac0ae86e509ba079c8e6461f9116099c5704217a4de187403b88ad0fa2085a27fc4c91065099e0cd833f04ce13fc56a8a9306ca06ac0d881b3147e277c4bb831905b62b0457b8bc314b913fe133888b15cd0b6e16d91ee84cf066c445859704ce13fc3a3848b0ff2289c5168365067e0bbc37283a1106228dc26d85450c3e4ccc8e044ff84ce14e40cd888b036206cc498835d134e13fc3c3833f063223ec47c836b14fe06e442c88c1104e137452444ff82c61c1c19f86e517322eec35884ff12de226c8db44ff8e0e0cfc3728b9909fe1ac45dd89d715161b945dd89150e0e2e6427f83630a722c5c4ab8c1f15fa2c2495f886f104e137452a49d782c615140a381b91afa4dbc87391ef26bd269e445819b0a72099c0d881b31262271c4d3898f1395269e1b281b112aa1c1c2bf8539067e1b945cc8bbb0d62275c4ed887513aa265c437882709ba270a4cbd2bf270e274c75e89d092630cfc54089cd11fe23f44b281b906322b34557836b0d722f041408a4a84cf222c12b888b158a099c91d833f0dca24c416ec16311360b72133c88b0336099c558898f873a0b2e0b7819c84cf273c0d78967158a1c1c5418539067e1b941bb883117322e5c3588a4d03ce1e2c40087fb10d622949378ad915c63af443a8459257e2b720dcc545028e0b2c0dc419b8336099c445848b147d24c64188b968337222c0cd48b787ee259a0cdc39f033606742ba8529235d099e4cb88b71116263c133857f067e28b438381cd063228ac3728831173228dc35881470a8a46dc873855f0c3e28cc51d88ab146a128c5bf86190c3a24c24d2c61d0d39265e4c781ab04cd263e44582569303132434b497f95ca2c844a6c1ab147925161b284dc926322d451848b984ce2b8245bc74711170c7419042a9989e0aa42b08d0886430d4453989c514ea1d9c0d28a25035e0c844ae43db835e29ca0a4c1490a860f6a190c845082d0aa633a839506420aa21b3c25504c23fc2154c7670cea313c1ca92af06ce158415443d98a860f6233ec39f0cfa46aa43ecefb1e2a0adc77f4683a0760284341487b8d7e2e5a428cee310a2416242ec24713dd21665578bb3157121462309048909f1c143868ad4906b201c4164833929a0d72418c6b90b064aac45c9338905b1c3419d4819850e0eda409c13f1c5520468fe831915791fe618c8a2a8fab280c8f389fe8f8b2cbc569838114790fb61f684888d3b30b434e47c38e1a2cd2077c7c301de39ba3e1c10d01f6041c73147c187020dfc5a341018202041c0868e6882033b6c0808e9488871c342214725973e1c923d3ca0306f627fa3d0c71d13611e764d7896f0d7e269238ec71d13011e3650482e9140d1e2e372920c8f0f0c644b1475786ea25fa38ec38113511c464878e990e13042473247038e0a1b8c640917e8ddb275c73089cc821703fc0858e628dcf2854509919714191a762c193c28d0b2b744b384a515b519860a58a848cb32a44597865f161d052e57c8af515ee052c5774657932e0b244bd46378b061ae42998d2c8bb3176431b84808c7b104c3428480861f0ffc319425d84ba18f2186c30d061d0aa628a82a88c7f137c38a863f0eb5106633e8019038a106231fc5970eaa17e21fbc95507ee273a31ed08f1d4e104484244958c7a125431f4655809207821e3c3c70792287231ec63d1d9918fe78680f3205118f676c80ff1dcd18e600a82a4892b042c0788f1887ef06bc76e428b8516369a102c49525360fdc94941d3840a074c7db421398b607ba0ffc61104e21f520f7c1ff134d03e60f78f751d26084c81540ab815603e47494631886601248714289a5fa015c144459f8caa167c32c462184d218ec0604601815e08d488b45f98aee02cc34340f581ea27ca12fc7592352461a07cc0f9205103d612f80f51e1916be2d789728ba71c3c73a45af83662b8a035c0350d3a24c2033c06700d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13248bb869b102e0f5461442e78ece0b9a10ec2430482075c10e41a7803a069a44fc08b118922460be812087c70f8c1fc91e286af0d5c860488b811624aa3e9d1ef0282023c2658cad02c64dbc2a2899b1ed62ee43e983070da904fe04791ef0a8e058c4cd8143027e0c6436a87d290670d6c3b8803a903b1bbc387808b136a46ec3a7894e8fdf252412147d3805a1f4c03847d597b2065a3e5c53925411f0e1c984408f4f18d42a38bec8f1b0124a0741f982c607e40fd86d5183216c42de85450dba12f23abcff301951c7644292db0c5e16cc67446d58b32245c99946cd85d6451c029936887c7136c1f1416989861b342938169166d1b364cd8a1684bf3af486086cd0daa15c405a8b8f04bd1bb68bb83d508f112f62b1916e86bf0d7c25e839301161ada373c08b0b66075c67446b788821ace064918a8427225c10943c9a2ae123c324823c878f1d5c38e435787920d5a1a9c3531ce905b61e3816c8cc30f1c9a243f781d60fda058c2150161193e0458c0883c745f40f145cd8116440a291c5231751172604592b28b6f022c91c453581164602176c08b05d90d66045835886b7022c1ad44bd8b9a16da24ec49d18710d5e1ef8b4886a733843f74207841a081a151c5c905450d462308534849b093440e42dd86823ada09dc20b02750b6e045925f136904ae992808b811604ac448404b888e12f4993890103160624025802c82ab14a4a19875a827b0d847df836a8257022c095813d03560d5c512413d81160d4c12b812b81160d5c09581b312ba022c0aa917d06a20b748f6812b0366363c16d840d0c9e1acc330886310ce3a2c43886b7027a283452f46b7955e2b4c9378a4a827b1c346aa813c8d67203c2bd9425122a5232330c537270e166c488849f177104f629b8b19157e04f4587464f96aa061440782db011645f48f6883315f22b1c4848aef15da14e4386948d09b24194575440d8cee211a16ec35102aa51f409581b305ba25ca1a8c08b06ae04ac0d5835114490d7644f8d5486a3022c1ab8a67025606cc045835712ba022c095815503660d441ae933706ae45f416d91dd081a29945388a6b14de1b942bd84a70a033eac5bf440d81160d5c53b435d867e31dc16e895f12f225d46aa88cf104e13744ad435181160d5c53a42dd81160d5c38d948483371d8c387928f0a010556045835728d204aa0a5d2bf13a504ae045835306ae29a2045c08b1646066c095808b166104f62bd84a70ab104ae206808b025606ac51f412b881a022c56a835102562a4c5968d55119221c409e808b1b1e0b6c5608af724de2972095c40d01160eb41ae892d12520d44095819b067e193c4bb82db05ba255c60f8b2d02962c1458886e302a9193e0d9840d81162b9c18e835186a2022c206435181162b9c498808b8336022c592808b06a227bc0458acf01160d4419f8b2115c235541b488cf104e193c4b8881914ad193e045833f16420d445708369232e2c546aa88cf104e23243ff8871118e2134371891d12320d7409580eb05ba27644dd8c45076e1acc35b8661048a363c4ab8abb08b21e2c62c85fd0416193c3e5466195c20cfc54684dd14ad186e33b8c1a8c070dec1c08b5886a30d440458a7285d3130c08e41b983562892045c2e9011606e427fc1ab14590ba617481b901160c860d9896485d30ba416d81b9075a0b74045812b159a0d7456389571592186c56942e98372022c44641b981162b141a88a670117066c0dc82e90642022c16e82e90372066c445819b142606e4045812b05b61db45978b1d15f213fc30d8b0685d3284c0cd8ae90373066c509876d05d206e4045812b063215fc0d583690e0e28ac51e86e90a721e3446142e985d206e41b4808b067e0b740d9860312e90ba604581b9142604ac0cd82db0dce0b743b683690e0e15fc19f82e909fe2d540c285731156198458c8ab915fa2bbc29c84ad0ab1198626c852f232e2c0c8328b0e85d31a043b683690e0e15fc19f84ff0cc214dc17486e3232e230c2568afc85d324945488b03183e1f0c58741b99426095c509808b033606e44b3831915ca14e437187070afe0cfc5588c7b23ce230c46384b30962213456c8adb187e0ba462e41b98336284c3b689071206022c09582db03722b6427f8b9718ba414456d46e78632022e50987470116066c42c808b142623ea045c08b12aa284c45b808b9426287409586e706d21c1c2bf833f0362235c46c89dd0dc614e43768d55177e230c46686b1093e21ac510899713a2275404591e102da2d7a373c19b14261db450e87070afe04ac373853b15ca1b8c3d38d8f12ae31ec22c88c3094612b456e90dd15b11e9e29d87070afe2a0c63187af0f1b127c47546e78256066c509876d0e0e15fc50886e30a721b9c3d389ff0faa230c464849f10e21a6c30c91de8dcf284c50885390dc6237c46e812b143a066c3b6857f067e05bc6c789f906fe1ebc95286e7093e2334435869b102e28243c68a07257e18ac5c08a0a811703240454a21a70a12b44ab8458941312b44ab8a08943b0d74509c31d06a2284c50ad4731389284e1a88317082d23ae475869a941b2cbc57c8b13260e4e92501ca41035225e24fbd1e7247e2afa4f9ca270352257a4f8c9e1035e25e23e0c3690f81022e265808a93df22e459049d79d1645347f5412b82562c7a4d3c5632361) (ReplayFast.packedGroup 6 0x14e48df8f771ce613cc0f0440f835227cc2078a2a841b07ac0ca81a102921c3436680cb0a5e18dc0b18c471706206c1528fb920324db48df820d1eee39cc74a8b510f1918de4dc8636802702ec00983550b124c82009c0bb128640d41aa92cd126e004c4dd463792ea258c4b08dc112b1186e9b88ace8707272c1c189c686ff2b4c4e68ad515ae2a0448a8aae85e30e041bd8a2a85b323cc1bf8a7e82932b0c0a48a9483f70dec95b8503252d06864798a7f06fe2b0a0caca81155e052647982f08177065405d8b2312e22b3c0a4831706362a943b589d916421aec2a081fb164a1b8c31b81a125224af40658a39115a161441d8aff163e216c58591c915e243042b9921683f70c5c1738b1e8293065455d891b159e247c4b88b2301762c840fd8b2523ce0dec4648bab10e2032c9378af105b20c744ec92c103421ac40a48a3885b32c845918acf1576479c4648871154a1aec92792b683f7065405d81fb0eae2c7a0fdcabb16421b9448d8acf16461c743b583232512058c3af88310c3506560fd831b11f60b6418d8317120206543be81af1257278497789c8920325e44ba896528964bb44b048fb86360c5c1738cf68efb06bc4ee41fb817607ec18e82d9017607ec47d831d032a1df449587070afe27c469c91e706f61ba446481af10e227740db926f0a722744461830927d6437425884ab15f51df60ca897911aa25d44b188d112960dec64192c10efa2eac30e86b1019625a40a4c1490f8523ee05d81fb0eae14c40fd4757872a022c8ff41fb83f61d5c1dc833f064623ec480893116622b0455581a91bfa253c51f4931867e15fc3e88a9715522ab4603853906f64cc4089935a8fa31f4455f8897a60e2eba3e8cbeb052e26d23abc0a5189e2b445938b290fa22a9a0fdc897064623ec48081fb16622b044968b2d155624a48f381a9256e232451f815710e20e4c90d89990882186e2b1875683f723ec480861b12620e4c0d48a031e6a07ec51e493192622aa49b68abf136b2cbc1c38dfd129f061490d49318afe14e49838baf152e2ab41bd93310226409230dc57f02f20d149968aa9155a301c29c81a906f64cc451484ab0c362a82480c97912c60dec48048fb95a6259456a8a99260e2b44a1381a9095628b430d8aca912f0c8c0528c4f15a22ca40528c4f164e1f44a1d8f348fa32fac55e40bb81760c6c4a3830883f71aec90740bb817607ec1dc86cd92e22aec54688fb081f0a0c178c1e705e10bd61098fd883f702ec591897115762a3447d8b2103ce0a0c17883bd20661dac18e89d9122a07ec59242f19f72225c62d82639fde40f41318f0e817702ec04583b905e224c4191926305e90cce5498beb152105e65608aaf068a2a5a05dc0bb06c20ef40bc83971272103c1418901063a0cca207d0330d9a3f0c20781e7155e0d144da831d152d05e60bc893105ea0c743be8283196d1df6615895885eb0bd41418a81152629f4513931915210bd64bb895912ea259498c896082f30ef481983090fa20c7479a834526e102ee17a817901760c7419982830ef90cce4a7894a817724c44798333170602ea498c963050629fa05dc0bb12020a0c5408a93068a29f2480c97712f225d4480896085eb05e417a831d061226d45c188f31f72079c4f648f391e60ddc1c28ad691e72a041bd8a9485eb0ccc5c18c47054a0bd45608aaf158629fc55f8a9706fe240217ac2f51f72406420781e726da2a544808a7c85eb0bd47db8fb506522b5c1c28a8085eb079c17a8a81152a29f495b8a9082f347fc0bc88f312624d6c47dcabb151a0ddc56748f383d60bc61dc83bf01164d6c4798333188e0a94811936d260e0bc45c18fc286670ccc47d48f3814a4d349e0875b20463f0c370936d05e3103c17885390afe2abc95e8a968ed72c8c5678345154907ee1cb830882f32c7c0bc81eb13f234e418e94010ed64a1481181fb07824db47e18edf260e103c4798baf15a127e669c855313df26e44b948df964a2c8c55d8a8d100627620bcc17903d6237c69c49b592c624ae0d789ca91bf0c743b583c120663b7c46f8b2d28462aa246fd05d0d9a3f0c20786bb11e51b3644b8c5b1fe2416c1318f1282f305e41cb83bd0d9a0c2418e871d94722c8c55d8acf154a4c6459046cd83d60c2418e905d20661f4479a83450d762b4a0bccd3902f20c749318b1f154e25cc59386cd0fa206a4a1386e514551b362588b0082f334e41e08597063a02949e0817924c602949e088df154e25cc4958b2315762b3c98c8a3882f3136c2a2858721ce0504366817d02f21c72495c9f3035224ac515499785be4f52498c9311801254e4da899712a631524ddd2fd0fdd26e60d48a3a870f28f41c38abe936b265c74282031d1d265e74e89531efd253e4bb896312be25d448a897887230e4452f494993b62ca45478915157924c614189b892571b6c0f3828303522d347e049198dc63e721c3c15f070e4ae48c74917834a272a401d477070a200c9164915a8ee0e143ff88c9245d0e260d289c713960e244018382920314e494b48eb8a7a2f9a199c3330a72280c4f987d111d64a5a47dc8dd164123ae1c28bee91bf1d9c62888dd92ea06a451e42d985b2277a462cabb14720e0c5464333945206a44b04309861231d419989d886130c2451c42938d1e0a4c9d583ea879316cc2dd83c89157)) (q (ReplayFast.packedGroup 6 0x28f459787c502be1ba48b489f681bf02ec009801901b2037c0958edf24c60c8a095c0130032036405d80df03ce0c8c009801901b20d545a7863524c60ef40fc8fe51ce62c9a06fc8f315a2037c54a8a7d144e1ba414b815f25be0bea06fcad111e6079c5538b2b052e4b7c17b40bb8026006406c8b1f0032308400980d914b202ec18e82f2817700648d280bb064502f631c88da8177004c00c80d9184246943b2903528be2b4433c836106aa2d3c9ba8abd164e14e47398a3b23be3f940af88a503ce1fec5b98a7c8033004c05d8179063a0c5c05e8019025606840a480df13be29745608b31165a2a4c61b923e8293237c52b40df817605e418b8019002602f409581a1011615fc06f8a45072208344738a5b14be2e94065833d2662127c52c814b0dda29445fd84ad14a6055c52740df8afe02ec3838179062e006400980bd0256068418e808b01be272c55f88f9158629fc19e9307237e2eac998861d0196127c4a48ab30dda052c55a8bfb02ae2ada06fc01302f202f400c812b063a037c4ee8b2f10062a42095c39306bd037e00c8179062e4c1c29c857f01761c1c00980bd063a022c0d0868101be04ac0a58149077a24e40f388030f1624bc40087fb10d622942cd9171019622ac937849f160e2be42518b1302af05b4a43414997060524220414b81161aca0a4c1c511e251ac743412b8a7227844e381b7247e46fc37688c90c3a274c3ff89d117f622cc4ea8157290d037e095893913b6200c5954019817a05e4045801301be0064494892d0611037e045933f163d00662bf8179011602f499f831701be006455e40df81164cfc59340198026022c99f86e501be0064490830881bf0e5c89f819d0ae6149c8f084971ce6127c5bf40bd82f20c5c18e80bb002602f406f8bfd062e0c74383814916422aec46f8b2513b228e43018591190639ac0c38bab163e187446388c901962bc43ff93eb0aae1e2c57f8b0b0416161422288571b920ef46d54149862e052419e81e9062e0c740d28a3d1482245464182f1247e0bcc513861d1756233451880cb10d6155c9f58a35257e28ca0a4c707062e0c744f089c113ba276c0a482f113ae0e2429c8557036e218c4ea93eb0295037e0bc8317017a0c7405d8bfd062e022c0d18b2101be0e548ff8b1e81bf28e455d8a8d118a20043fd87b3114a4d8c93780df163e2bc44de8b0a83470c5c18e808b03460cf40f4808b034a28f40fd839523fe28ea0fdc1a511ca238c2bf8a2706ee079c3c588010ff621ac452859b24de45c451d8a3101961d9c12f91c3109628ca0d1c9c113ba068c1ca91ff13b5068e4e588d911ae271c1c188010ff61ecc452936324de037c4ed89d1238627520bcc1790646251c0bc8feb02f202ec0fd81a316462a9459289d9147224644eb88a48347068c49589e5068a1aec90787b483f705e419182e7163e05e419182e705e505e605d801306362d3c0ca8179055250ec0fd8abb152e2afc44b8ac083f70c6c0d0819503f62cb45908aa915220d143e881e7077a0ee417a41fb858e2c8c55281fb16490b1e29c82c716624b8c57b42c78a721c1c5f58aad17ce2a72154c71d066614e498382c705522ebc5604333965a4db41c38b2e858f1b9429c82a9175e2cc498f8a3e85532ab451493a3153905e62a9817884cf0a5c7e2833282f30c6c0ca8013169e02ec38e8179152e2afc5608ab30d7615fc22b4179817605e418d871d032a099c5968aa9147a1c1c1a28187058e2a441548b2684cf004c5a786e504ce2aac57b8a3f193a47d2133c6e5002615fc5f58a9d0c3a2dfc55384ad12ae2a7a0bcc31b032a004c5a780cb04ce2afc560817915661c1c4d2426786361c74065857b032a004c5a78267165a2aa49b68a3d068a1b040c383791019099e372857b0a5e13642c68267155628a454e86b91a8a057c30e8401259d099e6e08beb147d02ee0098acf149602ec18e8317139a099c1bf8245034a28b449c835f86be04aa133c31d011623fc47e801304ce0c261cb86b681772b3c56a80bb0646251c13340bb9532004c18d8b4f15a62abc56386e5284e12b456889571591004e0098a570176004c0d7895a8177004c18480bb14910c26184838f0026295c1aa87690e6a1ac44e18a4b063a291c52d85390dca1bec45287fb1d164bec8f38a231842297a1c7c01304190c260098a58841b4ee405d819594b6292c52e8a4714ae2fac52440bb8636270a009c013062e0c7405d83550a621da42e48cb10d620b8436986cb048608f406583bb015e20a434b8693093e1864106819507560e3c1e08309035e4f9c5908abb151a4c1c37e8b9528ed0f064ba92c112c50e3e5698acf260e0e3a1d5c9d913ba28041c7c57b16fd0cf629d854116410836610830883d7258c95d894a832b27c45924149938227441c088ea8027004c19180bb06aa05241c783c10ed234e20a4c309002702ec18d801306aa052412281eb07820d8449c861b032a1cd449b86b1043209cc3498619041a28e455d8b21154a2c940c392fb052e1c343fe88070679083646e93070a721bf44528e8b247e280a0f5c31b0ed250ec0cac61b1e6a27bc51c8abb23d22c820a4c0bb0636004c1aa814907820eac0b187d482930c6c3b483bd03d61b340ca814903421c346d78dad041a16242a2933312e63ee42078163188e3fcc152901926da) (q (ReplayFast.packedGroup 6 0x23b41ac80d114ca06ac3728a2514ea034c0d88bbb138a29c45dc80591ed621d41d140d394ea29e4069819481a329a4a3289c501a206e2069c0cb23ba4fbc06940d194ea034453c9337032903466c78a6106862f94410884d19ca0c64531401994d206c41338a7914d2034453d825f14c627140d58a2528fa058c5338359045229dc29c801914ca4cdc53a40198682298414b82d9076e29d43b1801885b3207c412880510d6166c2a6854b067109b696984dc84cf29a40688a7b04be298c4e280cb11de23b40d58a2514ce2d8c5388f6b073a29945f58a7684bf27140dc80cb11de23b4a3e8319027e29dc5328a6b0dca097c53c917d14e215ec280425f8afe1402068c0d114d106560ca80ca81a306e4173825f05e6034212fc73f290a032a0cad485037103462bf912a819729dc539825f12ba032c0688a7b04da299416c8a250cfa299c0d781b3138a29a40b19289063a0e5c6108c1303122e0c53181951b66099a16cd47114e509b60688a7b019629cc4ae884513550346539895d135629cc0688a65041a148453440d181a22984539895d03660b641c98a6881a329cc29c8a6723ce232c46687df10d629d41c28a7304be25740d789c502c6266c136859b19264d742bc8a7114da0f7c068898284db29cc4ae825f096212cc07e8a6d14d61c2c32d826d14850b66539895d035e498c4e240cb94e614e44ae80cb14da12c49ae88631d160b64534820d14ca0bd4a458a7a85eb0b6449e8a68819729cc29080ca85e32fe43b640cb94e6097c534820d14ca0bc453582f514f229d43b3886914f629840db83851756032a17ac2f514d10bc65398a6912ba12cc1788a7905eb1da453a42f194d2083453285392706219c438926f14850aa618d8a6484bf257453989ab12ba0aa45378a7309560b6453a8a7314d208345328a6111de23b453382f114f6479c466886b05ea324c38d8a7104be16243e181631fe50bd61068a6514ce0dec3748a790afe4cc4179c53914ed0bc68ce8a688553257412283db138a29cc0d48a2514ee148415442e78dc629da16cc52114e50aa64ae8a6f14c229a45338a73041a2994372837705b229ec6108a7917d60aa216cc4ab0e1a510c922405994de23b425584a701a6257402c8a6a85530c7453140cb819629a2144c41f085a14aa100cb29068e2a9a0cdc70f234a310c154820112062b8c9ef933727ee0a240cd42a98e1e469462186f1163e4cdc3b193f703361d6c48d828985fe482a100c6f102ce08048d1839d1c9908068d28c4304020bfc1ce839b01aa482c0cd4201a7be03547b585ae83c701bc186413195c62a9c1a08ad0812b151426d81670de617042df85b1058e45f42c48131063607540f1921525b6184c295860f07f6025427b944f028205f4888802d110a112c100858909b61ca40568577016608fc1ac42018d26296204ac16709b6151437981e30a56183c098872d25b61a4c1fd8613242a45f42c481d5058e296418d85450b8216fc442817d012a08045ae82ff1ed508063498a3b03db122c59081ab15c9078e8be858903aa0c6c09885f505de1c6c0f1872d04020a243028e5b1b9a35446c08e5f0bbe18ec12982030ca248440f64289992a05e2100c6110c161a4c6e682d91aa1078e8be858903aa0c6c27b817d055205e62cc8a5b1916122c59c41318262078c37981670a8a136c18d82010c2607d43058307069634d40bc8b3f1c250806098831b040230d453442018262078c37982c702ce15142c484db242a4b6c295860f07f6290c442809504022f3c53a41318de617042df85b102ce15142c484db026213dca27873b0282159c66f921507f644449619343048504c600985bd058e45f42c482e70ace1ce4144813106020bfc49b85bb05e209fc0d042f1848602bc0098b850b7a16c44144131848624dc057856902ce0bc409885c10b7e00b4009851f0b3201c48cd81cc85e316ec0fa81a085cf0b1c26d854502ce4854379852b07f617042df858905ce090c11e80af005a05044db80cd012a346a173d17d0b12075216cce5f0a3e1bcc30b8e4f03ea08445c642c78b12059c7f942a996b627f2106c20d002629e418d820d234a097e009850b290a285210bc6b90d822aa2106c317041a15fc00982e714ce298c53b8a7b0a721b8c95e420d802629d20fdd40122f20a9a0fcc58924c907a62b6856725b647ca0eac545228e4d5494c944e836f12e462941a58b8a0f22098c1410261068e3908ce48343101467441799b5e36b44f5415f8a6646fa0abd023065a3fc20a4c57d259d04ae0f38283042d037e33d8760817715ec967401998ce400a009c0130032036458f80bb128e004c00c80d901760c6c17940bb8026006406c8b1f0026006406c8abd0026006406c8a590026006406c80bb01be0c741798ad113b60574095837b23ce23243ff9477255a24e44918921164e110464181d51eed04ae00980d91655037e06f80130032036458f40df8176004c00c80d901be292c52f8a49148e1c34374837b052e1d0c95d88c913861ffc5a782fb14b6140c0a440df8176004c00c80d901be2b0c095832315862abc3868013169e50ec55f82d90a72052673991be8257004c06c8a2b122e2abc0098b4f157e14e4739937881bf037c095943b064504ae19180130032036405d8ad1169e04ac29c8e7316564de451d412ba6da) (ReplayFast.packedGroup 6 0x25bc25884a51899165692a876c864716544bd42b9802607320cac19506461f041b286e7169506e60dc81db83b63d0415c8f4483b70adc0ed47ef811645745e442d3a43a1a9c169915d033d1f7e7bf890b1e8d1f5605287be8b2b1b9c4c644938b2a124a3e8c08b025e0a923e2c30105fe09e23e1cbf51e8d1c0e381827c8f6b004c3a3476b81160c7a17ac2f51f121dac83a47b38c0a182c13c42c3a1623e6c1618f588eaf1d5c7cf8f8305763cda3abc75720e20adc7ae478d9f423d7c15b90728efb3e8486382c31ebd1dae1618f4e83d7258c0f587699bfa1d960b189f48eaf0ae41618f4a834715dc0d18dd90572390a3a1cadd0dce28d239cc9590dce259a390c6e716851c76593848b07c51c2e7b78f2f05763d92381c30704f51bb60a0802c8dcf06ac417924916411ace0458aa50d66022c366c01315351ace359808b15511ace35983ad06b51ace0458aa7011606cc4b086b302d22a843668aad0a722a641b4923f119a21ac95f8625153d1b363598539011606c40d989c912c2103c54b86cd0ec647745508501153e15f495f84a310c608bc41f86190d264fc432d927115391b360458aa68d6706ac35946b783662582359c08b14511a061a5875a8cfb4d0c0c1467996465084570463985be054a31bc369159d189628084bc8c2f004c30b461b86f2065a30bc5010edd0d7e2dd844906bd180e3868ad28beb216459245cf836227422e2c1b113a916fe009835a8b5f175c20882068b573b9476982bb1df1164e5198aff03562b6a2c6c73f097b004c0e3c1c715c50f761cc8358838f2b4459583dd038e022c3b784bd16520d0c01d44bd96562c7c1ee81c715a22c9c3b781b113b6355446488710a7206ac51d84bd0d62204225ec08b097a2d521eec36915a1071e58f81b113b62c7c5538b27165606ac51d81c71b1e2b441ee82f6838f2c7c0d58a3b154e2cac0e38abc83430e8c1c34019834200620a5c14b003106960d2801887570eac00c4557911600621cbc3970031077e0ef80188aa71fbc00c4551914200621cac395003115062c980188a631b9c00c42db85b60062290cbc700310e3e1c780188a3f261400c450b926e0062282c8e90031140e47b80188a03255c00c447988f2006224ed1770031115e68a80188887127400c437186e20062220ccb10031048e0918018846b08d400c4237846e0062067c0cf003108ce1198018844b089400c422384460062063c0c7003108fe11f801883af075c00c40c381860062064c0c9003110b67458504819b033400c421d843a0062211c39b23f5105e1b7931c87c70f8c202c01315c50f8e1f18b2b147610141d68770880b00644908b1f080a2a9c5938417157a0f244b9947d027e2bcc372917d162e15ec7398b7f094e12b458691a71601105e2028319154d1016202840f873a498a202c2af08030eb418f43fb8a6603621f1c73f1931071e1d68b5515a204c40e343db933600b21e4c1b3163d0f06a148ace80b3061c02c43bd8d1a047a120c649066907a612081e883f309040fc421d848208721ddc24107c50ee61208b5c8757090496143978482227a09fc241027d0e56120881c8097090402543938482108a102c24104090e461209360871b09041c6438f84822f12168c24105a1031612080c4871309049fe424f8482093a1c3c2411ed50e16120889c8707090460f438184824f6a1bfc24128710de61209230831b09040c64377848246b21bac24118810dc61208e5682d709040b5435f848249421aec241268d0d66120844086ab09048f9434d8482466a1a5c241230d0d261209156867b090445d43358482173a016c24100590cce2f482d883fb09bc0fe424384860062191c7c117fe2dd218ec955116d0c6e0d889c28613189451142f99b62481467f42ab80160aaa0d1cd3b1a7a15da00fc013003e240a014c57f0a721c0a00fc01f125223d448d88fd0356238c18d80290345071e0c28dfc80530be447c88091249007e18488f51242246c0098029004a249447181b311a2025c47e801f125e24440d988d10a7207140e08d55119a21ac95f890d047a255c1ac401f838a00a400b80250386071c00f876323da4cdc47e88f10aa20a5c5ed41a3925e068c492431b86c60da449782f911f10c5e0b38314861306ac48d42fb80260c7a17cc6f10386071c1ce816f06290bde1a0835c85eb33b461e42f3a646006211ec23d00310b9e0d889c885b3158499742a98ec61a6a133d163229e1ab439d425f957e2b4c8f38b2e8483090440789228483235448f81b30026241a114c53726b1004e00980188397090400c41b99ee63df415d8f30832b06545a28bf706ea2fca0cac19506e233ca0cacb6706e62d8206cc29706821afc4cc83351781034e29c8d0081a31b8c8cc40cb8dc6370c8a640598702110c91f401980b227140658a69069a032c534801901a229941b18a6681a3032c53480191b1e072a065c0cb01a22894539820d0691034617c8059803201640688a6901a60c6c2d540d386c2498a068c05914f600641b48a6680b3016451280d117e229a2068ca6700b2289400c83790551016600c947d14ce29841bb836514ca251c534401994ea29dc00c8a73041a299437285390196036453c857f00b24af453340598032298c18e8019019629cc1068416803329cc53b8a670032127c53480cb11de)))) (q (q (ReplayFast.packedGroup 6 0x25e42528b0686a319dc24d43458a2a149421c9208865b151c3e34323869219341a58758813b25dc04e8978862f2b4c525861d158d02ee37180ba807f00fc4d8428b863e0c5c1934239807e2622106c03f12f107ae19181df8ffa29320e3c22b030f192411e415392ca0d0c09ac01312cd04461a28ac481a32eac35c83b1241d02760d583ad063a2564068809d12c6357c464887102c604444b781470a8a25d429c91fd0d62226c75f411192c60dbc5b540d186320276008802912e900fe4b2803f0d660cfc04e81eb12b102764b2803f0d660cfc0c38dfd12c500fe01f896480ff3754068403f807e01fc18e803f0d66259c4ba82f716e20f4a03fc739007f08344b8400986a20b84166808b047201fc26d926b08a615ac2ae8009098a44bc0ef943f046a00fc0888641013a37fc2ed865311061fb4268409d8e3e390c6f0832d12ca03fc677400984720d4404582e1059a17c4009807f09b649ac0e084e1001211c411a80cd075600fca1f809d022337dc6ee8e3f065a259407f8ce6813b022c04e8e430e3e37c204ec08b038e25cc04e8111167632ec09a400986a20b840a9807f05161bd438f8dbf06a20b840a986f500fe0a2c38f800919710d468a3823882a708e402b84db09c218e203fc4e109b601fc045823900ae054c93585fb0ad6157423e84290e1101fe03f84db09be4df203fc23900ae136c935856d00fe506416691bb07120dc46d083511b4d0dc626d823924d601fc2f880130ada46ec1b88389019a070426f838b0c0a134c40583d289a708e42f8862e871731bc3148b28871308e426d926b0ad615748978b2880ff08e42f8801309b649ac0e0856d237601fc2149147059a0e2c49a869b07121db21c5c23909b649ac2b691bb165101fe11c84db24d615ac2ae807f225e08e400984db24d61464287843f098e01fc3b88dcb1922330408189be86e308d42d44351846a00fc1968ad484730d4416f8238826b04d4646423986a20b8411c42f984963a3407b805d13d21f6a11cc1c10ade138428e838b002608e41b884d2847308e41c5864b007e37141a8808b1bfe004c67782cd1bc20ed407d832d135108e61a8823905f2022c6d3856d09b6157439d8dbf0e3e2c6a11cc38b0c9600fc1a8808b047237b471685db0e3e436444187ed1d1a337211cc38b06a2022c1ff82391a0a169c41587ed0c9600fc1a8808b1bee13467468cd4847317841c5864b007e207411c84e50e3e19046618e8d09a21f72325c64b1ab520761c5835103821384384837109b625bc2b6855d01161cec009856f09b614740cb8a37035219e21b8c08506e11c26009856f0a3a134e71e84d28deb32f40048dc48517022c145438b86a2192c045856d0aba1cec26d838b15fa2c6c37a8cb9001236fa37ac6f508c238d438f8dec8deb32ac38f8cbc87170d44384838b0dea0d42384ccbd0deb002417c438b992e13946594351871620743848233007e3e9c37a83ff06a11e2e009831c8e1320747d3838b0dea1c24009881d0092070427081cb0f16023c043802d04460f4a40ec0130dea38f4193435180261acc26f84e106b6440c38d881b103a21a4320835090d3325c65e82bb194d20766898e550576377240dce351a160aec6eb438ba60a004c02785190a1e50ac28c850f283610dc08a864b009e17ec6b9803f07fe15bc9db81e10b621c241c58331199e485c0e6438b8bf64edc02781e10ba2206c04b881d0582344c1c58cc2903b37dc1c58cd48e1315b42ae873b09b633fc6d38dbf261a0be4384481b9caa0e2c67747099b8a0b0460e438b8c8215bc2ae8e8d0fba1e1432887090716082c6c5464b8ad6157423f81c109b613841d5878b0c960b7c5a8478b802615bc28e84d28deb014ca0546cd93b2128c4ea45858b0a2c8a15fc2ed057e025a35bc2690f15145e0a38dbc86270c4c37a44018a3a1464270881c85cf144c28b80708437004454d40c5801614aa04bc6cd0023086c2008aa7003e1acc0088aad18062a940d9881b12c1004655282e70d6e1cfc04b8aa110d205bc00f8d8f070e2a6453e8c7715460d640cf8c4715521c349a8857b0022034c54f80c5093e133204bcaa502de21a435b819f188e062c04b4869954a225c44e88691541227644b839d07322a945568a990e1a29f4359865f004e2a7c0d9850512c113ce1ea8ebd182213cc36484490669225e1ce84bc9117197c9c888cb119a210c4358d310a924e1a434c1690d6d0d7e2d9835e845708ac11e45af806e16ba17bc36905ed2166009808086bb007c1ae4241838a090220ac4a30c3a0f3429c83ef082a15ec41c88670b3518fe0b18926827b04f463d45f984e617e21c8c6eb0c7d081610283909097061490b4831a4d649d4121482fa3fa258a410c36915a5207e63c8a82903b01c401647099ae235e438f8d5c871715b42b5881d071637ca36cceaf1d921c7c76341d983b23b840898ef283b30424083904c834f43dc0d387b08217243c0ec810b0e1118561648a5a8923017c30a84908217042c36c81d8903b391c722857682171b6408542418c0a090240dc16f073a511c1ac8c470f5200441b881ca9023444c75044938bce1c8a110c49304410d9e8078ed508c24022124c3671e160924789480f8a8a513c8888ebe901b1ab438c480384163da2123c247148920061a487608ffb06cc52b47c195fa) (q (ReplayFast.packedGroup 6 0x4614347820d1fce2ee4105824686eb1cb4099864709ee0efc35982c7039a1c845178a39145a28f429786bf20ae0ecc1b88a4126164a421b8c3bf06cf1d8c38e42c7946e1b9c56f42b39e7e3f1c15d8fe285572214184428b9f463ce415d8f8484f313140f6426383662b12120c273071907b62a184f307aa18a487741d1868230520d1c09f01c106463598a8d15760fec58a417f83622b3a0bcc2b31499057e89983bd048202d41c84121828a1bb2080c5dd08c202fe3298053a242000a017c3bf00a602fc01782ff0c9e1f442df876316aa0e92017c101017e1a2c029802f077e022c30c85bf0e5e1ca43b1831f0116002c180812102be1664175827f016a0aac118415f84320cfc02c86e7148228e451e8a2d0a7247aa02ccae915ca2b1402c8a2e8253224427b4121847e1f1409081ed148228e451e8a270f9628b2090c0c90116007c1ac410182420404029887f0fdd04861df81cc820302fc345869100a6114401783bf06b61cbc3b18129039a022c18f8305064e059c2a3920701160c7c19381670b320c142a3852b084a18a4875944f05fe0c040908c11020209e41e98c6304c647145224101841a1acc11b810103b2057c3e083710d0a1afc410415f921e0742094c4e109be1732090c2ff0ae6486a05fc053077e022c3b780a5017e16b409040bf88aa1e62029c455077e014c3b7808b014a02fc18f879924a902fe1df80bf0399014e05f83bf039a1a2c2e183bf08aa022c02981290c16181c18f8399051504a6045801f066a022c112817880a7057c0b185990d161a4405f85c308a200bc1df84550116007c35981290eda1cbc394820d07a606e40be817f0e224e3c056872306ea1acc0dc80530e21057e0c880bf877e022c19383bf0e3a0efc05f81298ec60d6a05fc68b0d22114401783bf08aa1db43978729017e1d1c22a83bf005e1144348868b0eda1cbc39480bf0c32475c09484f704ae1b9c5168a3d14821c34362911482531db439781331122033440781290e4228ba094c6e7058d02fe04580bf23ae0c9a05fc08b064e022c00f8bb90706058c4cd86331c5e0c7c118823f012a1864045801f1772318c2d4816313361664359850106ce02fc0af8ed10eae04a40d145c388a20efc22a808b003e170c8a8876d0e521abc1c2831e8bb71afc58a45a9959e2c945908af10e1a1fc2228c3bf0e5a0d6a175c0ad05d50d9e2dd860911321142175c2eb047d0b1e2718a3c825304a49b24053846e46a4869402f811600bc1639419002a014c05e910302ce244c43f42c78116506400a802f058e153c88142c7811606442fd941b1a5106461df831c82431d84247946e805f00bc22a93428207311c3a340bf95ca2e5c35f8190805f0efc1ad872d077e022c193831f02ce176ca0c82c7228e17ec8bd86b3005e2b6c5728b9715c246d44898ad8805f0efc0458327063e059c2ed876328320b1c8a385fb0d22506c30c802f0242083405f8acd14960a1c71940bf83662c945908369020500be30c808b228e17ec1df8327063e059c2ed917b28320b1c3b1815f0e361a44017823328361acc05f85a907661acc325836715ae2b3456786e30d7e15ec7ad845d2401192e59081b3024225d21b3c6b302062c7459286bf0af63d6c22e8dc68207022c38691bf0a5a475205fc5db0d2202fc051810282bf2c0c5648b0715fa0da4386815e8207117c1b340bf8bb602fc3c8879b0fda1e1408145db8c6a00242ed41038d221a2c2cf846108be38dc8048047216902fe0e480b9017e118422f881b0bb61a4471b81031d01176e5c287a68b6f00f42ee84612245140e2ed8b1d1d222b32271c6b3148228e46178a3688ab0af42f485eb0b6a16cc045801f0d6618641df85b70c8e192c1ba835b0ec6138c5268ae515b22b8422a86bf20a2129c56d947915b9138e359850327ea229445388af1d16189c43584e3164a355456744e38d661afc271857b09ce324c0d9820d0c9a128c9c3849d15d51936373808b0c9a31cca3c87428c9b05a45898d551595140e37381670b66022c00f8b21147a2cbc0d9820d1b1e0e0c4cd823115222c3c2818a1f1605192e1df871d0c8f0efc31cc08b064d17864ee8b2103622b922dbc3bf01160c9c1df85b7163217a42f3944f0e5e0d6a2dbc3bf0bd2179c2da85b30116007c30c85e10b6e0dd41ad83270e5e1d8ca2786c50dfe1b8c58e45b7877e0af404585b7064d17861df808b115e21ac19383bf057a17a42f385b50b66022c00f85b706ea0d6c397944f0bb72bbc5cb8b15045206cc57e849d12dd16de3b7877103362e5c373840f146d0af604583bf063d0ace55881e715050ac61588f4b057a3e0a158c2b305623cda2d4d0571e860aec80e43bd88321d62175c0b32201053e1de801305c64684175817d029e08dc2d48117039916a66c7831e877b0b8c2df8013063e1cac396842309790dde36786c9012a0cd211cd11b111d053e2df814f047d00fe08b80ef007e1b9c11c414f85c6053c0bcc703063d053e398872d0e564e3c171801f0ce219dc3358377029e1c5c9b2817d025217ec18f9217039a1404323857702f20ef44fe45a7803e00b228cc1c1038a08f2156c2ed0b6e0ab2289c5831b8d134e3588440813b06cc04e44d1997602421e3c3c7135a1e821aec6a506ba129604a86dc87171c9c38c43898a2a144c89c43719626) (ReplayFast.packedGroup 6 0xbae2df82e9005e1064343870f0b2e08cc045873126fe0baa18ac0130611057e18a85bf0e1e00bc0af87330aba0ba430282cb0b2e08dc009808b063e1bc421181cd067219cc34685b902350ce630284030c690c5601785bf02be03a45aa82ca82bf0ba432485bf0e1e022c00f802f0e62179c1a5815e85d3022c01785bf0e1e4f1c17d42cb81160b160098326857b00bc34984bc857700bc35982ff05e90ade01e888f223a02e2159c25503260ecc5a342ab805e022c6d98a0f0eb50a8e0458c0d0dce2d32145c08b003e00bc052868084af00bc3598de31a9e0adc68e411182222b9a126c5bd0b6a0d548dd4247806a18f20f1c51524fd07263b1873481d3158c7d740e783923e62003c0e7000e03a20edc6c90d9e0cd20ecc6bf12e906e6118868725e906de0dc81b70e16082c14541c99fb6080c81c41b783b6084410182b2818b031418a41b58cb60fb2094c6772701032e227802c805f16fc065802f077e0dc43a340cb805e0efc3a3802f019608641df833f00b200bc065823704320efc39686b3067e1b9c0da8a2d14820da451e85390392034c03f820d093e04a4163402f877e1dac165830701960b2c1cc8233077e1cb4017808b036e221417f83270116007c359817d030206e41dc83d2836f032c0b782cb07321ea41b081b704320efc017833f0ede1a5424f8a4b14b6297c5268a5701a7355406988c70a9a20d20dbc98f057905a61ce819c81970efc0b480cb04ad051639081cc81970efc0b48ae10c8e032c394872f0e5a022c00f802f02c607644b381e306e21dbc0a2849f095612c4259869515ba2b6c56c84470cde266c33480cf08ee0f5c0db8b5105460cd20a2c169077e1cb43238ae5019607641b88ae90dc62b14386876f12ce166457085fb0e521cbc045801f048e136ca2784f7028a2dc417590d318c62a0c2369443248a2b741dd931a848f2ba45728ae1172e091c05d41e382d20efc323836715622b14359833f0ed22ba20ecc3bf02d22b1432386b3067e0dc457481d90ed22ac20ecc3bf02d22b14323808b003e032c064835906e22ba43868361019a2b6c5708d8f0ede2a0c1c1935115b905a60458169077e0c9a0b4c3710dce032c2fd808b003e00bc0b48a41057a072410680c301920c441ac8307069a221452f41c9836606d20b4c0cb077e022c0e4831f0dce28b40da83bf005e05a43b741c9836a032c1df872d005e0af43b781c902d30aec2fd808b003e363c06180c9019a05a41ac830706220d344428a51148a287c52941c98dce17ec045801f0d6628f429c807f039a0b1c06184db09ee05042a28121069a0aac18489fd03c506d65908b25159e1c341b486e714721acc19f82f7247e231c40381b507821d9419c41b58dce28e46c781c91519032e397808b0d6608fc0ec81b501962b3c5928369049a2c8491f88c910e2382c0ea8b14849b2c9456786e714721acc4ec92bb1576363c5468b25159e1acc59082f703930a0452b40cb836a0764065823f03920efc12682c50ede0c7428087470bea06c422c82e91b1e27344ee857d0d9a318c06943758a7614e44ee42c5826e228c359833f052e06c416287f713c109361df872f01161dbc12682bb03aa1b9c04584e3022e007c1bf424d811609340ea8b18857706cc106424d836608343128de5160648cc57a41b5877e1d8c38e81d9049a06c40da424d8ec62c7a0ecc0cb047e191c1df8ac506e22ba43868ae10e5e00bc3598ae50ede1b8c0ec8b9709d6359c424849f1d161d020ecc08b03a9032e0658646836b1d8c4ed4137911a2b3a065c133077e1cb4359833f09ee0aec3b180cb03b21b9c09b8ab9159a2c743b48a36826f0aec3b180cb0d6604dc5678b21164a250455d41378d6604dc06583bf047e06d415d87630e5a04cc27b81d90dce022c00f802f0a5e15ec0d9820d116a449424e824d165e2afc51e8b0307063b443018558849b06cc12641d98d662b945cb86bf18f62ba45708ac515624c2c34f40cb85761d8c396813309ee0efc045801f0d660dd457281d9041a2e5c5748ae1158a032c3718a2f1b1e18941c18c6315062b6c5fd8adc83b30dd4396813309ee2e5c1df872d06ea2b9415d876315c22ba435986bf0176127c0ec437585761d8c359837503662b3c5908b2514ae0a1c17b4375847e022c396813309ee0aec3b191470dce08341ba8a3723de0e421bac23f036a0aec04581330ec6451c106849d0dce007c3598137049a2b4c5908b2f147a2c0c297857b0e1a0da46c791ef07063b444618b0f0cb201d2126c23f0116451c3b1820d093a1acc396871b005e1afc1268eef1dae3bd42ee90d9110e446c1ba8a510c3a0f3a1bac45b079a3bcc2658c6d01762bc2126c05308c2117c23190471b8e42dc9f2900b0d1e132c42480a3217a0c5c7458d550499014e029859e85770efc38e41b58c8e0dd4396813309ee08fc1df86b3011606d482b8247228e1e1c58c8acd05ee2c743b18b16848f0aec35941b58e5a04cc27b83bf0d6606d412382bb90f62b92123c1b50e5a04cc27b86b3048e0dc410681b30bb62c82123c3710e5a04cc27b86b30576022c12392628723140c58c42478c4a47bc89282fb05fe3fd46c782ff060e41bc42e8fc8836b063c0b983bf0e5a022c00f802f2026432477b80a3020e21043c887970fda1ee402381b5219a0ecc85691270ea6))) (q (ReplayFast.packedGroup 6 0x53c84b902d1aee3c720a7c02f0a0244a4a28824280fb00bc07585af0816425c0a29090806f00bc01b8035006642247c88f530be24d0a02fc02f00be03ac03e878f10c2053c84b85af096a081c8448f910baa451c170909e829f00bc07590a1005e1a2c84e8491205905160178691214102c6058909c82230c6445440e9805e1412069c02f214102fe18c80108167004c3b8408b805e0ac41d4400d85ca00340884053805e090a023c02f047900fe2a2933d031900be01785fb008e00fc08b402f8026022c05f8327008e02cc6c7802f01161f540098c63007e007c02980c9019a0d64183895314ae296c5228a5f14a21b8c5fd858d0706294a062c0a905f102fe009876a8167004c3a3802f002625fc6308539016602fc2df8a2d018a011c01f8b7726ba28ec2908592818b28bc43188671d1621c46aa8a41253e066c35891fd145502fe009835b0166004c359897f18c228dc35f857b008e00fc05f8a2b0dca2ddc96740bf811602cc00986b312fe318429c8a37145e28b403f8a41014a1afc2bd8047007e00bc21193c70cb602fc3a180750b26148434191c680eb128c03a92ce817f02cc51b8013145e31844bf86b30a7228b403f8a41008e477451d40b380260512051d2690451011e0238013039a00bc10688450ed5011e01f802f008e041c9f14047808e00fc0178e6d021a3b8a031c263159d011e0098047039a17ec01f878b01460b4c90f808b003e02cc1d580cf005e1acc3e18163030615142968d1b06b2018c038836101f60c1c4b3820d12ea25944b789630ebe03644af40b3802617ec023802f0d66073401f878b01460b4c3e186b102c6060c2a3854524f216fc059836100c603ec4b3820d12d625d44b2896f12d221146dc9051032102ce01786b320da0ecc5cb8adb15b2414457040a3802617ec3c58047039a058c2df802f0d66022c07482f5033e283c8ae86a10d5a471a023c013039a16fc3c5802f008e03a45aa404780260734026808b003e0d6400981cd0116053c0178047108a0c7a023c0130bf600fc017820d07460c1c4a981de807f004c05f80a3007e011c90f876b0116007c01787d51b1e18fc19340478d66011c05f8115014600bc2fd803f0f1a1d1c0478721147228c425680cd146500fe05f80b301161a9c169915d063e0c0401f8277005e022c18487212156092451340bf808e02cc2fd80a3011600bc359831f039a0b4c3ea820d00c603ec3e140b3808e011405f86b3005e028c2fd87df05ea022c18f830105fe0b0c01f808b003e00bc1ac827703d602cc15982031e0d02fe02385fb0146022c00f802f0d660454066877d0c720e3c0478721062228cc51c84ad146102ce01f802f04ee0acc77f40478146011c01786b30116004c02986551f4e451c2da8ef90b560c9c0c080b30fde13e407482a28167011c051802f1da6022c02991471de23e9c77c84e50d6616ac32a85b522ba004c0c0921b09f20b1a051c08b02fa0b12031c02f10fa1aca023c047016e014e01f823e808f00fc017808b0092506c0f09299228e16c402980a300c603ac0238641017e040485c8f271aee02cc7ef83b30662333c85482750e05011e07580a320b2432c85d803d01721e4488f8f2d0fda1f9c6bb824b008e3fa414790cf199e0ecc13a90ae817f00bc359905d209216dc36082b680c7014c0518049011607842e891472532506c01786b300c6416486590d12176034c01e80b90f2a1e4488d80bf07fe07641e840bfa1c63fa4796820b1129018e02980a30116451c0249299016e00bc3598641017e41744289049007a16dc0628062817f014c320802f011601248a381e10ba2028c2d88107017e11840aa90d911061fb410f8bcb048a333c7ef4155805e022c8a38049253242fc0838013003e1acc35d820d135e261c3af89b2817f190405f40d3820e4162059ce8d04960a62029c0490116451c94c803f005e1acc80a80b3202e4034029803f005e041c7f840538006014c062c7950d8208e2059c03f005e4054229845f08c240449cf900c80b31624741403f816608dc0098155007e05541658233005e1acc0be815f018a41b43e183b300b103160598195057a057c165817b0302022c009831f02aa034c119823700160c041828c95039a0314033808f044204720cac15f0596022c009831f02aa034c0598237005e06dc18090ab039a023c31a819504fe1a3408e41b7859605ec0c0817d02aa08cc009802f0d66347c12b82f5039a023c249415f859605ec0c0817d0116004c18f8155016608cc01786b313c60e9c18582bb1a3e095c139852b057a10942494155859608cc009808b003e00bc3598155063e05f40c0926307320bfc1dc83d30f8505560698233002600bc0458953063e0c1c93182ca80b302cc0098219067e0162069c0130612004c52b82cb01660864017833f02c6296c5268a5f14960da4069849f02aa1a5c2c640b385960ba4059816302ab067413987a88167055405985b502be16fc174870f0b2e0b2c1198013005e1acc0458315110a0c7c0be86f10846457c05a915d036e1cc412b85f882ab178c17440b385d200bc20c868700360fac16585bf0e1e00bc00982e908320554324828b01660aac3d483a08557022c01787d5062902ce175808b0b7e0ba401784190d0e02d4387859701661fcc38b802302be08cc35982ab036d) (q (ReplayFast.packedGroup 6 0x3eda049c02f01250266017803104b23f54049c775045501b6017805b0e7e000c036805f01260004021902f04a200c607d898a800300bc78f8f0d0c7617fc01882530001024e0178efd00863e4a036c07d01221a2c017807d01221a4402d81e50e7e000c04080931eea05d481790290bbe01b4229845b26d6409a049c02f04063bf47c9899f1f1902460178c17206502060178243008a24142a9407d805e4ddc81582031f1d01be0d8899280bf00bc02d81c6806318ec018405b800619d402f806f00b501ee01781d280b700bc39f827f0e9a40cc7cb8fd90406016a037c675002601bc1929447035901be017823d00be15d4137921b0571017e33a805e80db18ec2ff865310e6198a02fc02f0026090c28c805f009a121a02fc02f00260c7428c805f005e090c0229279086a1d8202fc013090d000633180011022224a02dc02f214a3c847ec804380c2188201ec02f1eea40ac2ec8e92806f00bc0e4403184a60302003ca5514b6292c5dd8a5c8007004c01790a10062000c84e8037007a41f40038275205a3c747e991270d1635dc84b4007805e001c1e9902c807b00bc1d9902c806f00c400389668067027c030825128ae1e02018c02f205a03ec78e4003805e00cc7758003212200c4036865b000e3c7404f848501e600dc755902d04b201ec3328042806f07040248036806700bc0019091006201b411a902d1ffe3c7407f867e800700bc0018eab205a00c4003810d12b5000e0178003039637dc6fc805f005e3c747ff8643006217fc5c84003805e40b4018806d046a3bac0198fd30bfe3c7497880f1013e1f243c98002806700bc03682351dd601248168031000e438c31883ff0852425c84485d7237221843f482cf1e39000e017806d0172000c01e8453273e4222018c02f1e3a01b4003902d0062016c755805d01ee08544699097046a147c2f593431ffe0b347a981bd0152459c831803300dd016e017806d0062013c8168f1d0382196c003805b051a02647e9820b212e08d421984d12122069c4cf405b80da00c40038601005e0604003806d0062013ca26902d0cb637dc6fc8fff00b6425c1058fd300d21b0c38193b480b700bc0be8f530302001c0368031009e513497e909f1e3a37dc6fc85eb0b4a459c79d87230fae42241ff837c806300bc03680311d56012478e902d1dd6001c03e865526860abc1668f5320c6049c0df803901e2234c04f877f0f2a1e943bc89e700b605cc048407d805e01b478e902d1dd603c40188eab00263e9c84f80490396001c2d885eb03ae425c6bb8fd300d20a340fe90e302fa41f41ec83b30f3900c60178f1d205a3bac07881cb04b201b402e8215041200c484b8fd30bd6182c0769343005e3d4c78e8eeb013e01b40e0865b000e004c4af8225066a01f41668301017901f6017907d000e234c83181bf024e21dc3cf80e1031e0f1c363915080df101c3eb406d805e3e4478e902d04b201b4755820f00de424424282a10fca1f84889885f0b3a4eb2037c02f1e3a01b47558f9100a600bc816820f012600bc24081cf212e2e4c844406d805e3e44816806f00d23f4c101805b02a21f243de807d00a608f4057800700d901be017807d00a608f40578f1d205a09647c880070f12425c1088bbd00de422203ec02f00a608f48168f1d0cb6001c84880ff090a01f45d6896c80fb02bc003931080df04940e7406d839e2ef4844405f83e23f4a020c3ff066d00de0d38990806b003c58f400781a6001c010c013163e2b8c007c1ab03620f8c4ed4007805e003c84480071d563c7401b81452142425c34780b12059003e0178041212e008402880071d56003c0e1902d042a00d402f869500260fac308886d230a09c433a8523060241f419e832b174d017e0178035000e3aac0209097205a08540108051001e070c28084cb2252496c009823d0b620c240fe8523067900d601780071d56010484b902d042a003c28080eb00b601bc0368f1d00be132c85091290d1e3e4484e80350126488a02fc02f1d56425c81682151bf2424402f82471f21017e894926b03c63092020c145006f001c08f4021800e046c0178501099644a41214007805e003c0e18007099601a408a824312760dfc8168f1d0026008425b82b3060e41f2010c02f001e070c00384cb00d20454121893b06fe140401090891e3a004c0e5902d04de088c83e83b303262da42a281211f4e13e2003c02f001e01a401b8695195e0914454860b2122427481680eb1e3a121438181fd20fa0ecc0c9828f0cca001a01bc02f205a003c03481c30a020fac4368f1d04ea09c433b907d039608f4027811507ba42440c983b300262db2007c02f0a023f4c01b8eab001e42249b59097205a082c2fe80eb18d63c72010c02f022a4e7c121400f805e3f4c007802f212e40b478e802f0416175c2fe80371d5603ac03082510f020a4409d87cd0f9e0eb43d188610c46102484881151dd602040d1400f805e3f4c075800f1f2240b41018f1d04a2302c0e7400f805e05147e980371d5606ec280941b00be3bac11a8f1d1ffe02a4030802f055e0f0c16682df0042418c7a981270082003a02fc02f0026506c84883cb08ba034c3458fa705be008457e8d7d09f61d243da83250ac21652010c02f1f4e0b7c010909e806f00bc01b8209205900de01780eb006e017c1ff807d2112) (ReplayFast.packedGroup 6 0x24245768bb3117e22f40d9886b10e225a495f938323fa2bac0728ab3073a24ca03ac863164e132c5908849124a06c40d589dd147a47bc5dc94870fa604cc09f8b0f1632312c95f857b0d62085c58184e9165a0f2c107400780260c2452c832714ae06cc4ad807514be001c52281eb14a6287c2808a5083d70c9c52b81b312b606c44e188e70705001e00980071492363c1844007864e295c18d8013064e295c525807514be479c46681ab144621ac4648871118e201c37483690e1a239c0d9895b16aa158c0c2857514b6074429c91fd00221ac41688a55000e324c0f5849f17721dba03aca59064e295c18d8013064e295c52d853900ea090c11c942514aa29441788a490dca0c240d991ed12b6292c09e8a4510ea0364529801109464b3c358854085e3004c99b830880eb01d418c832714ba239c52d8a4905e21ae452a85450d6201d40a390e71afa295c0d58a2302c606cc4ad832528fa4dbc29883e685e30c9c52b857f0a7247f4453884d1d72292a03aca5d14b6295c523807514922fac525407580260c9c4738a47062a288c52e8a5b0d760d1c0528a570afe1f541ce92550cb60bc40008a53126601d45284315862a0c9e0098a4c864b51f409f431d87fe114c1e6823303b90c5630a8a5c86170514082840b03b10c1e0098a8285ff004c41942f9808a012402942f580262b9a179c01315b10bae3928d5e842301f40a78211040d0ba67898f2b04163c1a172c01307ed0b7e0ee80b10816030216ec01315b50b4e0d58b20859f05948a940e581ca2bca152ca5700260a941cf8b2515c22b3c1cc8abb23ce233c41388c910e20d844b882cf10310a96009926306390926009821b054a0922167c013063a2b84567867906820044590917d06322c5455d853323fa0b2e35882c784c22d52161c0130c6e2b8215fc01306490af6009848a849b004c572402f805e09320bac02f02e90976017825c857700bc26a42b7805e14620e3c02f038d0ace01782be830f00bc0c342b1805e1b62155c02f10610876017821c854700bc73a42a1805e317a14cc02f08f1069601781a4852300bc9364267805e099a147c02f05e507ee01781fa803300bc00c41f9805e07e2146c02f23750a2e017881484ef00bc2a8403b805e00ea13ac02f092903e601780f884b700bc12d4265805e0e4a0f7c02f03dd03d601780f484c700bc2e94261805e47c212bc02f06a50956017851e84a700bc285424b805e4b1a124c02f05b9072e01781ca848f00bc5ec4245805e0db2121c02f16ad08fe0178456847b00bc3d64239805e4fba11bc02f277d08ce017939a845700bc7134221805e386a10fc02f199508660178e7c842b00bc1154213805e45b2107c02f1ad508360178dee841300bc6544207805e3d9a0fec02f1dd107c60178fd083d700bc39b41e3805e41ea0efc02f20ed0776017908c83b300bc81341d3805e1cea0e7c02f0e6907360178f18839300bc84541bf805e424a0dec02f205d06e60178eac836f00bc84c41ad805e42920d3c02f1e3d068e0178fd4832b00bc83c4193805e31c20c8c02f1bcd05ce0178da482bf00bc7514159805e423a0aac02f1d510546017902a829f00bc7db4145805e40a209dc02f1ccd049e0178ea6824b00bc781410d805e3b62082c02f1d2503fe0178f1a81ef00bc77e40f3805e3b32071c02f1ff90386017900281bf00bc78640d3805e3bb2060c02f212902f6017909a817300bc7ec40b1805e3aba055c02f20cd02a60178f20813300bc8194093805e420a040c02f06aa39d201ec67b007901be0b0802c80db00bc38791bb0d961b441ca80de80d7070c1ac4063a2fa0ddc18f405f819a1e2a02ec5b10b7a129202dc06312c900f61a581dc80631c5450c401b86aa0d243b64001802600bc000866d0cea00c4345868f0ea600f47869029204a006c7db826501fa257a00dc02f0cea19b401e90251e1a333c1f580ab0036257c13086871fd900f601e805b12be0a044b3405b805e082c05580fb199e3c0a01ec02f1e36423c83d80ff04aa0ecc4ce4031805e0004336867520663c8401e803121361a3484a80ff12bd00c6017821504163abc6678fd8800300bc33a800120663c84018803d805e19d4128824b1fb2109c80140018ce619b433a800100061a2c347802f12b61254055822d199e0db45c48b8b09563c647e7908f16f23fea000c02f00b6071c01780030e7e017c03687630ece016c03785df007a3c7c7868e710c76083c00093ad17ba3c0c3dd885f00ba262c33180ab0bee1a4478d405d805e017407a8657131901760179447042500f6017805b00be01b43b18767000601bc01e8ead205e017410780f700d500f6017800300b6017c03687630ece1cfc03785df048608f431d80810d2a03e404993ad01c61eec3de845310be1f8c150803d20560ffc2fb8105099d024e0178e9304b200c2040c02f0ec61d9c0378691015602047498ea704b2267c4c5849b00f60fe46574081815e0174035807b17422edc37881b880df00bc7ba8efd1cfe3e4c07b82591316268c4d0899d01f201ec1648ba1288e25f2035c06b00de2632036c02f1f2e017c7578f2100b640cc1078a4504b2094412a90a502b23f6202fc05b012600bc02f806d00b63f647b38f031f6e08447e8868b0d2202047ea899f1f9d017e017805b00da017c0498f030132))))) (q (q (q (ReplayFast.packedGroup 6 0x233c3588807104e083c5aa81850312062c054882d069a0edc06282b0841f027459041f581ee28f4a3e80aa832303dc6c78a3c81ef0b4c12640ab80261782013cb2700262c8456980ab0ec603dc5728b2f0e1a009c58c857b0a5e07d4581820f00fe414425686b10ab209840c8420f80262b945978269164107d60098b2101562b943b1820e804f2b4c0558763165e1c3459089250b1209b403f81f50cb619ac33b86710d1e2c3c0ed802703a62c0c1d7835484db004c055876301ee2cbc5728b21124a09e458182698afa437458784a315a60da413488630b3606cc1ba91d712e909a6569870d1d1610b4425825e83eb004c56980ab0ec603dc597870d15ca2c84492853704d22c0c2be84ad0ab22afc1cc816f033e09fc13e826103ea08940ed426980262b94590820f8c2e208a055c013124a073c018820f0cd619c41c0897f00262b4c5728b2f09ae0da4049839928024db4055420f80262494018824716421a5c24f80f715ca2cbc093807f041e2c0c4c08822841f004c590853715a61c34572857d0ab2064690b8abe824f004c5728b210996208a07bcb21129a0932018c0130cea4f2c89991ed046e4bfc01886ef0abe084c19a822506450396223927d00fd02fe0938eb106523a7a02dc107013100d6009803500b601fc4c780070322039429e861d01ee2c8c33c8abb0e0e1a741b191df162a22c405f882709ba2a3207bc013006a064403f8007131e03dc02d826915820d0c107857f06d629fc26e81b3104a258c4358875270e2ada134c03503220394003807f0c3a14f407b91df115e21ac11481b304d22c14280897684d3004c03f819101ca14f4003861d23be22c441388af10d6016c1b180f70686083c2bf83b709ba4e1c1e98875151106460098007131e03dc01a807f05ea2ac4128857f0322187411784a7095a09ac48282dc84a3004c57042339646202455d41a384a2068a10dce2f10fe182c2f58334840f187400341918026039457240f7806a016c20280f706862ca20a4c6f717c103de01a82fe81bb03dc1348206806b00d406e8404817f246c1cf8507054a0e1c5858d8f13b2163c1f78abb06c606448c44035817e037401a40bf80260374387805b0f7e02fc29a821b080a0d040a4828a817f004c38d80bf0e1e1efc06e8e7304da01fc29e8263046642e491491df115e21ac58083cd04522c52136c70f042618b20a4c29715790376009871b01ba02fe05f8ae481bb4cdc3b18239048608cc03f80dd04da077417d829515722bf437284ad02910a5600982390ec60f3422c824716a909b606e933704721d8c02d807f284a0a54256826d172e2ae41a086e50022052622086b102910a5606e933704721d8c02d82dd121a2ad41a086e5002211042e486b10d964b3c5c7849f0d2d09b63b1826d06824144269801084db004c99b8ab1079a00dc35884e70c4e229c6b18a4c81bb004c03f91ed266e016c1b58abb151a2b84372891b048608e457f853d0ec62c5406c80110b92110435886cb10aa2e3c31388a709e21bf202dc01300b6052c072807f01ba2b54567826d15962b4411c824315922b3420a800684db4774568426b80262b7210bc013139d052e0098ac481bb2b3c568801301ba0c8456240dd80262b1406e80e5041e0e741368aaf0296211c565414b8afe052c03f40dd841e09b403f84c11596129c072807f0a7a4e0c437882710c620fc06e820f1502085c1f789fb225a096413583b684db15fc03f865b0ce62b2c25383ef270e218c41f912d042f0a64564420f8cea08161cf944724c60afa0f5d26f000d052e253820481bb004c03f80e5068e086c1a180dd073a0e7c55781b30dca054c0a582990a622b241f384ad1b464fe456686b11afa223206ec34303d62b2c03f84a701ca03741a1857f288e2abc102c317045d07ae009871b0ab60d1c10d81b302a6052c261866081bb0d0c32d86750ce615fc03f8a811596129c1f7938710c620fc93386df1592037414c815281cb2c844118b2101ca51f430f40e580fe02fc0f58a9101ca2c8429b8ad306ca08142538b2710ea2c3a102cb2123ee4e0a0f5ca91017e2c842bf807f164e21d458784a707de4e1c14c8863160620fc4fd8259225903961a18ad2817f2c8403f8b2d164e1d8c11c824316062c64828831d0d62110426b407f817e0bcc57a81eb15ee039403f8af315e202fc51882f3036621d44b441eb80260bcc579890900fe090c5778533017e28c499b8ab30dca08e4575858123da2a1409e8763158e036404b85c915e208dc220855f0d621b2c9678b8f093e0814768407f80fe2be205fcd2305e501fe1798af515e206ac00980bf0dc62bc429c890915e62b1c57b8a311aaa232443881eb043601fc0d88aef0df62744358816309ee266c0908261183107ae5638d55119a21ac57881eb13a245f457781b3192625a4484850107063b4457540bf80261cfc578871b01ca1db45798ac714620da41a181b1013a024c4e8840d017e0e8a0f5c1b115e106860f380b881cb2bc451885cf15e207ac0728ab3017f2be401480be81cb004c0f58af90e0a2bc429c857f12121c6c177836f0ab22eac24f80e5013a2bbc5dc81a083d72bc448481eb15de15141078ab3036625a4563947d06862fac1b18a850022051c1dc8007052a09b2107c909073a0e1c0d9896883d72b1c35c8af10a72) (ReplayFast.packedGroup 6 0x4968208411209500f62a78269184e00f208bc43d00fd0446262807e81ff1c3c0e940f9820a04f40a840ef85c2265a06ec11701de0002047ca87095a2a3202cc34b048100860a981c900420adc00381b900b2023c08a808301c603fc06e80f90d160fac03e822d048903e634a81bd034e32bc0d140dd8cb61a540f78caf046a05d406e820304b20492071c1630139023e02c8153000e06e415b81c90042023c11680f901c600740b084af019a49ac06c868f03de027407fca8d144e06ac18340e382a6001c0dc8021011e03e402c822d056e072400180c301c6132c19640f9804225440a94059800e054c01080ff00b2023e4a880f880b3054c07f80c3019a001c15b81c9004204540478bb900fe009c42c861d00b228cc0ac8129094228d202cd36b0d16023c03f82b71772011c42c8a33022201641378221037d016604b88591466023c03f853d010609fc1b082fb1862290437192971a8228fc51b854502420162088ca330d161864088827f0632093c3b18a3f147215fc256814f845e28aa07fc153019a0adc0e48021046a03fc348868b04aa2ee41c7802710b2053c047821a829f28cc70f8e0f095e28d40a782ab146e087c03f40ff846a054c0668007056e07240108003036e07c426580e380fe009c42c861d02a2038c07f80c502a907c61c780d9095e49aa0dbc02102a604a400382b7039204540478bb900fe009c42c861d146a28e4253815882a7072415c8153008a008415b8163000e000404e808700fe037c34881b7026b187401340df81be04d40a240df822603f406f41c98f16008400382b70372030c0f881c909961ed401a92fd06f209240cb41c9856e001c0dc802103921ed41ac86950ea6030c1bc81f10482065c97e82608393047c00381b901860adc10081f1000e06e415b81c90f6a04640cb803505c20926130824083e30084124869103e1092600381b901860adc07c807d0f6a01a4108c379013907c600381b901860adc0f8820182d60afa0f8c007056e06e4023811f0186072471787b50462363c15f41c9810a02743da41b980420be402780f90d2222020dbc15101f603fa0d0c30505d9054e07a8000829f151c3da413d8822076203ec07d042207c209ac0fb039904c60dc81c9082206da06cc43b04ba01fa055c4cb00fd027618883da81230fc403f4011812202e2000c001026a25c404e8027000204d44bc896512e214e46aa88c90f160ae443882cb2521000615c800f026a25c4468803512ca00444b7824312ee009c4aa81530a720d5c4b580d9000204c49ee88bd288e02aa098c163004e150c26d85970d62512c8db8d7d028e158c0c1921b0ea20a2206cc8d10b2e0d5c4b58027048625dc2a184db01b2512c3ae831912be258c00393330341036629c813527ba22f442280ab90e220ba008c965026a25c4468857b0a5e04c411c933723da25ac09e896312be009c37280d9002202ac2a0893f12d904c64b2813512e200d44bb815312aa1c1c09a88d102c6009c5d98d11118204cc41389130ebe001c4a2895e81ab079c0a7400f801e25ca031c2bd037d003e25e892104022c7c2028063164e2b4400782bd0362457c51d89db0de200d46238abd064a0922031c405163e12f4031839f01a9018e2028b1f061204c40d889db0356018a184c405163e248425e8309147600d409f87f8861350242024201963e10143fc82ff1476101425e803512420c94100806285ff0af4013406387c600ea009c01300c5006e009801a807b004c01e41038026040a0bcc01302f10bce009859285e3004c40f42eb80260f12169c0130cf104c60098130827b004c09e42d1802622e2152c01318f50a660098b6e852f004c631429580261162145c013179909f60098b8484f3004c3bb426d80262ac2134c0130edd097e00983a2849f004c1d2421b843609ea126c885000d08f611e90c68483004c3b6420f80260daa0fcc755049d002626d8009224907d600988631d1607d40cd91e7158907d600989cf10ce21c490c86b1006e10120f6c013120506fe0098a2e8337004c5744195802648aa0c8c08f00fd0036009800c824f168c2a0404b8c9209041184027804e2c3c1268925164206cc0d581b112ea28f44ee816316aa521c0ce8ad30ac615bc2ba807f006a0d840258b2f160608a44318e8b0e8a281459340f78026066c04a876f03f102ae01a87631fc211342e4834a80eb26f401a4027849a0b4c0138075147a120c32c865b1642004c01a824d004e24940d981b1288e25d44ee813f063d01d651e8075164e049c05540e98686026203acb27147a02ac590807501d22c0c25180f70ec6093449280c1218a135c33686670702150207bcb21015603a458184a3004e09345488b2d15a60d941a1819501821d4c0df40e9964209340138925036606c44ba89dd027e03a203ac24d147a02ac590802715222cbc1b98a1f160603dc03a874515a503de492857f0af62cb40f68b1880eb23344358e8b049a2c840138a91165e287c58180f7095625d430f8b21049a24941ab8163163214bc03a40f7924a324c2cd8b1906ae0dd2055cb21004e0934548807f006a129c29b8b2f06e602ac69885550a92321a055c83f1086218c46593870a964e42013c01315a624945908027165a15fc055824d068603dc51e8191157e0d8c0fa8b2f0eda097c1758c7f118e)) (q (ReplayFast.packedGroup 6 0x8e011847100bf451c0294023801e0a8c00a81e10d620ca425d86910046009c003813516f636ec143826a80470ca40f0802700460b5402989950b320af46e881be8047162c8b184f4802b078435380150dba151400782e5065100560f080150e4e144428785ef1c42265402940158a22143c353858b048e07ec192910f003a008c00a805f0bce08642f782bb008e033411881e704e20b0202fc2a30dba07e4276805f057507862c5801f005e03fc1468267039e440c1538713002a0a441768201044209a4348868f0712078410a4291839e03fc14882ed822209a2148c58b04ce3afc00f802f220604b400a801d051a159c005820104420c840f48613052203340f082c181d60932100c015003a073c07f82010d2209a2100c097040217c40038291019a03ac03b813502aa3b0c1608e76840309dc2f9408da802443c00e88370401009604680870059005e0128017227a0a3a0a1c1631336069c1768183028644f406e42ed82c60234043809c855b06441564031856e00c2171c55f0ae2074a09bc165026d0b1e17f8a3880631d8c01842ad86060b8a14fc4a909662c2a13cc1ff00fd079e349800e83ab19dc3d841c7951a079c55d41bd8d36003a0dac2b7003646a41cb834b0d4600bc12040af815e44f20d2c2ad001d06661a1808882cf1a54007414b82221a52099c0910d7903de0b5813681a34fec0134095888e04e2044cacf012a022205dc699036a0c72044c089159d01a603480ea8113273404481b3029502d6033852b01d60bb204ac1b1029502260a580d1155e0c64567814b01a22abc0de8a2d0112103c56b40898296034455780271532022456686bf02ce2b3c09980bb1c162b2424f88a7019a11ec31385e481130b1c0a580d1155e009c54c8acf11fa136c2a281bd145a166413c819915ae00a401a8589012a075404480f704d20a7c10c86cf0be502261638a810296001c56780270a72022473d8885008e254c0e392e10d2202d424c8aca833306641ce81d5034902ae055800e82671b8c2be8c491a8204cc1984339818600b2177c677001d0b8e066811a858f0b1c516814b1b1e034455742c7959e06f60d5814a82ff03341fe4089829623f456780d1155e13fc0b38083011202720a6c5ed064104de122852a81a32b3c0d98acf05de2b340de8035026e2b5c0688026826f05fc4e681bd006a2b3c1778acd0af604dc01381ab0dca28b497b92ab02c604cc457833110d605349c38075159506f6567888d058e2b3c0d58a2d02c60b8c56483310452219c43881bd000d0cc60d3819103050b8e56781ab145a033411c8b55099a091c1948268858f2b3c0d889cd159e13fc1778acd06620b8c1634037806e003a198c133159e2a648d9802685df0bbc56783310362273419bd17d05f50cc65678137001a23f40d881ab139a28b40b18545028e060c152c089044f020c0714137804e2b3c0d98227066e04dc2a2816305de0ce415283311502035617780070daa0a0406a42a5806a2b3c29c82a515ae2d5490792970ac651ec04b4339801e04dc1138acf0a720cdc47e81630b123fcc5aa81890316098401686b1010647f408f88af093e0ca4435935d15910cde56784ff159a2b3c29780270362273419b8ad701a200d45aa82610d6202ec948849f114e189c27383cb0006168422d8ac8866f003c5678acd036227343728acf00ea2d545658563046e00d435c8d4527f20f2c24f84a30b422b22198c39f03390cb60c8811e847308e4007c00f07921012195c249060a13d209cc091092d03ae075813882b703ac3db411d81d6056a000c11d0001047e08f800086070c0c00040ab81560002042c085000106460c88000819b0334000432989920002156c4c30001045608a80008187030c00040c981920002041c0830001022604480008097071402541d186c607420d0c1a1055907e61ae928082af055c04c409f84e2027a078c74b03f100ce078803280bb01749424081856e020215dc58b05750c9e352838a86271aac18943258b8e0d7a191c57d0b09095e15b825686430ffc1f4431f87fe0f9203fc43f00fd0c7621b807e863710e403f4317897201fa18ac4bf00fd0c26214807e860b0f5403f4303898e01fa17ac42b00fd0bb620f807e8597107403f42b98c5201fa155c3d700fd0a4e315807e8513109403f425d884201fa127c42f00fd0216042807e810f021c03f408d811a01fa124c54300fd09161fa807e83ff0fcc03f41bb803e0cd204fc29303fd018603081bb013e1dcc3c141a5834a0852116c25f0cc103fe2c580fe84430d540e9421fa4d6015c2f88f6301de451a085c10b0237046c000421b8b2e1bbc295420384fa1fca100c3050605049621d807f0402080c0928e98840710242098e96840310ec03f904b1d36102c82141f196aa085a0f7c2dd0962094201ac0351645072643881bda4de009a09fc7af004d00d659482f50366000428082f5035628fc49481b113be06cc000838316222c142be84a3027e01fc01a85371662287c5498d8f1582213c2ac413f85ea06ac51f89290362277c0d9800107062c4458284a3099637945dc80c1004204fc00641b98682089a0dbc0eb0571069e2a3807e81cf039c4018c0e8347075c02340c1a09e0ed406041759e5203ec8274159844a011a0a9c9531a4e3f0a09ec135000d04a629c85331629) (q (ReplayFast.packedGroup 6 0x48c14f807705ca0014040817b016903c601d804704460adc028808d01ce056417a824f059601c4078862f066a014c34b80cd08da11d400d82e5031a03fc2cc81b681ff14ac2bb80590d460982078c2cb049e0bd415b803b008e0144003808d01ce182c15c895304d200f4059874d0142162c07840718a3a138426f802d066a07dc03840f78572003a078c39b0446100410d818d057d00be1a1802e81df0d2c40040e78bd2059a06fc6a30dad036e15981a10d56440a057c16305c9023604680ae81b307b40d9891a815f01040554063861a4cca02ac34305e1010601d82770082014602880628083015405780410076023406b85ed05660c7c26d91cf038a014c08a824d01b60d643da854518ca49e425782cf0059015601d80468083015402080af80760234061805280ab015423784ef063d0106020808d807609dc046404180aa010401d80a108e22e4c08a831f01ae0adc023824d0b6608c4138826f03ce0d6406c81f3015e0cdc3da40d9805a048408140af80421ed48db800c814300ec029408d80a6011c02880ae807700ec8a3408784a2129c1354057862a003a01dc03b010e070401285f100ae035c935814702c6050c1984087804a49ac01d81470be2015c06b821f0382009c01a82d1057a06fc0d98191066212bc06e8165067101fe00080c30622047c042802c8077009493580ef057e158c3da816f032d00be0138035172e0bac28940258012005606680010652003a004c2e50382005403f8087049e06441848025075617c402b8081024600240b080b5001e059c30685f103821a6c00d874f04820a3418c87ea804b005403f830901b2070423e84cd089600941668812802b0b8403f802f01120704046816502c605841d580150076073c01a82d3068606fc0d483030235005600a80b2811b17c402b80810cf901fe2f8805701020282017c5f100ae0204050808d00ae17c40408111005e1a2c03f402f822200bc046805701b2048c2f880090382052c15c80df099a08d40c681b521d5037e09180090862042a04ac381051900be04680570be202040e08095064200bc0a582b9003500be02b81110a1a08d42f8808103821d2c345864501ce09e4193802f072d023602b80d90be202040e080df012a0c84088808d0d360994073408d80ae17c434b8111011a0c82073c57500ae03642f88081024600240e0864501e220349728719102646dc3548321022204dc1d5850c81bf015c06c85f10102070406f80e70396063433e40e7846a042a06fc0570be20204050811080ff01fc293867c81b311bc23a85870b16036401a8563011209d4169834303522d540df40d98be2015c19082ac81430c8404ad2fd2686439a046c2e1236d022e444834e80bf094481b903f096612ac34580e504d501760af841103bd007e31d8100803b056c34881168033003c2de85b10016007c40b801902ce2e3c1204019902e16ec005824100be046417d8c030429002e07b800b001e00642c580c7003a0ae40b3867100ba11dc18280a1228e08fa02ec0190016003c00e81ff05720b8c23680a104920c7200ec019019a0074172805d05f5007606780190b62002c14682d90642451c14685670ada031c00c85bd0b62003c00580471052059c3048607058a51848cf4019812e002c2c5801f00320a3417182610442143416c817f07c217c42f480c7008e059c013804b057a037c0dc81be8033002c00f8019003a11ec1fe844903b60534031c05700a500762c5800b00c6059c00e8449030e451c23b401d8016018c0b380cf018e033400c858b001e08dc00f81db029a168400e94790d1100760138237012e4f2414f808901160b548879401003a0c04160408b829a14f400f808d068203647d382e502fa022a031c5e7061e0066007809505264dfc07f81bb01ee1a8c06682e50032162c005800f034e007c1498355054603dc067818d01ce001c0138255046a1a2c04b8089025a43ac65282fb01da018c221412d8112069c18d82450756018e01083110682018a073cf3b0512159423b4095801e162c11b80970016007c04a8167025a033c9db8253000e09c4139808900fa039c1a082fb05320f740df412d8016014c7d3810a812b162c00782370016059c07f80950d1103fe005858b20760c1492540f78016017e02f847a8017002c3588007001e044419484bb004e2dec58581b304d502060d385450641002e0e7800b02220052005c007012e073c07f800b026a009c134832909761a440408287033609ac37191c921f647d2046c251172e066c2bd81a90dc64cc40df8361071902060a89053056a406a011c0ff04d2073a00ac0ff04d1002e2c5801504ce0cac0f080230016005408883170d4e0a8c2b38263048e162c36e80a10bce43940f34023802a008c0d382e50605008e0f08727002a0444040802304fa002c4ca408180a600540f0858b0102023423f830505a90236040808d03c217bc00a81110d4e162c00f84690892112c19a81ff04d20b5410d935509ea05ac16b408d8b1615ac004847e810307843938015022211ac011820305a9008e06780c7003e15bc2b4812f271a0eac14580f6802b0784710801503c2162c011856d0ace1c4c387832704ce020427a800f04ae0284046408180460784887812d28021c4c3878327002a007c2f6808103d21bcc66f860f03cd) (ReplayFast.packedGroup 6 0x3c3a98240801f00540db82b7019e0d62005c01902ce00260af80150016002408980fd1e2500260058007000a00d400a808902260424004834300420432005c019002a0014005824102e9002e00a81b70016211404594468017002c4548015003203640db8007001e49343af400f8032005406680a11f75002e0038005006a006400a800b0482022c0378025001e022400d839f019a2e840a28fbb068605e200dc0190016022401d800f000a09042cb82b70116001c01a8619002a02fc03b80f7029a069c00d80ef0ec246a428d8525068a08d4112806307960c14017807a801f003c044402586320e74052848e801f002c0038005006a0064004803b06860082005c027000e001401a861900320054005800f0d621be44528e8b0046196c9218025021e413a012c0cd050e01c40cd400f802a001401a8019021e08f2005c005006a0ac400581a7029a03dc648806f02c6166400c800f063609140a6801908f60b642d080250b0e0f7c1958517015a05042d34025800a43fc36d86d71026172c1d5400f800a0c1406f90ea8017001c30c8e9d002a01dc0028035019a0a1c08b829f00b10026128806f002a0b940b18599000a006425584b304d603dc0998091034e045c0728241052e0a740668dcb001e055c189852a800b00540048005019a001a002c0190076031c0058557056e0054002816700da01941c0809506aa09840d1804b036d001600480190076009c11c800b0b160adc00a8005004a08d417282d90206001c8be924b012a0a1c09487b301ee021c1288b97033602241b0857b1a01001600c800b0aae048c2c5801502b20154032860701ee0554009800700ee0a7c23b82e5000a15ac02e4055856e002c00c806880130064005855702460adc004805500be05640338069812a0ccc1aa40678032005430380f702aa001c03b829f05ca00146db805d8302017202fc0190016155c2c5805e80ab006400585570b16015402fc02508ee4bf41714055842a005400c803b00160024063858b047e001c17280b5047216ec224830f08ee0a5c12783191742097c8e24009803206f40b38239056e002c00a80070012052c0368065070202541aa82e305b2075c0d182ab013e0a7c66d4009802a006400382e502ce08e4005831918b601540928009110901561728319036e05ec0ca4019802a019c067800702be006406680e700aa002c09a805f00d201f40788fbd0632028203ec067000e01540058019019e0b6c97e81ce80bf015400a800701ce01dc00c80cd01d203c474e4055802a001c073807701020064066803502c2015409a8e9a80ab005403380cf000e006404080e7006a0584066815f08e6023424f81b700d20154075808900fa08d40108b55001a0d0c2ba851700be0c1c92a81791e01015602a808882c3001c03b80cd093e186407880590332026202ac035026a01520afc2e50029017e18382f104a22e5c135848d0335003e02f800e806300c4007401d803a003a0adc1d5001d05563bd800e826704cc00740bb8176003a0a6c293001d052e9e4800e8293090c0074127824e003a03ac075001d04de1a8800e825f08dc007412d8552003a090cc03001d04763ec800e8233205c007411790b6003a088d3cb001d042e720800e8207436c007409b8136003a07fc763001d03c6348800e81d71a3c00740a78d1a003a045c68b001d01c633a800e80db19ac00740658ce2003a011c697001d006600a845300ca01b438d800b055e03a400c81110d2201dc0588ec701163a7200cc06500da03a4053806500da03a40058123002a019c17282b7019e11cc06381a704ba008c61380b50e7a006430592fd12a601c4393818d0a5503a6007800b055e1c6c00a8453022201dc09a8e9b02aa3b04045c2870116167a036c01500ca00d400784bb022204d403b849f00b20a1c74e86911d3501960338065006a002c15b80cf002a0b948be81b7011201b40138129001e12ec0888069026a03a4347827f06c20e6498386ff114a22b4745883b247e472458940e980ce033c06382470c3501b6005839f00d9019607380650112019c0678015023a01a403e861900e6127c00a80a7047612ec02c828701d101f604480670e3611cc046849f00fa00341a183190a2e009c5cb826d0c3a160c117825080cb019c0678015046a039c034827b00ca003c34782e9004e187407d905481cf044400740cd85060a1c18340b58da2002a059c2e516aa06da050c1790366071a040c4bb001d01be0db801480cf005403381b680b7016c0694067811a005417289a716a9015605e80551e55017603380ea80b309ac1288149270901460cc8034807f0a843a9803e808f412474e841120a900fe02e81e2807b0bfc0df403b814211ea00cc6070c5d004e0468167000e0234073803b02b2014400c936b22aa035c26d82f5059600f401f81c3066a011c29181c309b643ac66f85970246025c16282fb06021abc12580130481011e1c286ab0d460acc27782bf236e0bea01fc2cb05ea00ec0ac8ca512a60adc02383350036088c01f852b00b21a8c7b181d2807f3294294816b057e04dc037403d80a20234073801922aa136c06b936b000e00ec2e0860b057232944a9826921e600f4059874d279a02847b1803f057d00660288007011a039c01d80f1061e029c19086070ef6136c0298019019a)))) (q (q (ReplayFast.packedGroup 6 0xbe400680e3057d003604182be8017022400a800101fe00d41a18003001601141ac806b038a286c12d88f08017000c147805300920d62001c0030156047a001c0030016006c00681dd01e2008408d400d800a003200dc0050016000c00d800d808217a400680d6803700541da80290001002e0018001002a002c1da801b005300a4824401b8082047a005c003001607640a881050082104c0a2400b802a002c15080bd0162010420980c0801700541d980030002009c103822b03c601043a98166800700041e5801b001600ac01f82a10262000c31d8101005a00840fe402d87960a842088021027500ae00583cb000200541da8047005303fc028400b8796006c00a80010c3200a400583b51d3a40fc20580c1014e042c82d85dd0c7604040cc8ee3006a19440648031006e220c7898bb725fa452c0a9400b800a00a41e5801b00021cfc16f8099012602c40538003035a002c01382bd015203140708d5b01da004402180b88053005400080ff01e200d408d81990041006e00a83b10766026418580f101f10036064811a800300345928005001a00542c88aff123a246c01482c300022c2c222801b1b1e022455d91e70dd2231c46488cb119a20e43d587ff108600ac24f80ab246e0fbc938865b0cba00bc0168073022a0a944ec815d0a7e4ab420b885302ee0a6c651803900c100b6002801b002a363c55d808923ce231c46688c910721ffc2c886e9005602ac465884315fe246c0008b0b088a127c91b92710cb6197401788cf104e1c34161831101ba032400980c30c3600b42b181850fea05c458a80970a2e27640ae92ad076e079416982e70da62f52017c0050156127c40380890e1a00546c78abb1236000458582c315fe00bc06e80c90026030c30d8563030a1fd40e88b15012e145c4ec815d0a7e4ab46bb807918d500be1f7849f15761ba40c7891b0b2201cc08a82a513b2057429f92ad10a6476401983b5041100ae0028d8f1576246c0008b0b15fe005408f82a513b205740178e5307de14fc429820d076a36d200dc03d151900060d2801b000201140b68701005500f648d8027000e00f429e861d2542022201ec0ab005f000408f8045018602141084029858e0036002800d05e600140068295000a00340148afb160e058c01d819d01120d84386802f1b1e222c543402f800a003458380890e1a2d540c28563007614dc0148afb094e243400a8ab5054a479c2ac811f118e509404688070a2e074404b4029834a0034000811f008a00a2015c16d013900a6002890d052a089c179400d802a15f400681ab0f6a290401d84ad000e4f4c013400d801a15f400a80291b1e02240158b13005e2adc38684ad0a6e1562015c311034a006c1778001008a3b2c3d84029802a00ac01481a500360c44022803d0452218c0d88e8b00aa058c5aa8083033a15cc07183610932012c49740558bea235c4e387b106e6012e32d80d0807b069400a8139007615cc22788790c3500a60068029005f005401d85c4805300345448b13095a00a2015c00d000206945898001034a2a2424f80298afa006609f8088801b006400080ab0452218c745800d002a02240138d550be9006600687b5002a003401481b1003100a60c784450afa128c05b8015001a00a401580ab0452219441e8467056e218c4028537022a363c0448d990192030c30d818500b200d413080270d624c1c967402b8056047c0d887b5008a235c03f40298946005401780ab1e220ed40e6400d89461114241857d002a00ec29b8229005e0fbc431886510ce201441f8e8b107a21c441c84890056012c870846707860f2c1e6803d022a0154014816316aa0674044818506c2016401a8261048e009c35880f11aaa47f458e8ac322fa0e640068a9480b31c1c1a190650676064c062817280ab06ac00a4029856e00544708a41146e12bc2a280c9018600b40b28183028e025c01380290dc61bfc35a9290807b14dc01e404b807608a443388390a6e128c05b803d81ba01cc09e91d8805714dc015403b81560cb200ac00504a200ec135801505ba009c29c803d00560cb201ec005007609ac16e8251004e14e495f886710e2009413681eb015500ee01e801503da0a9400d40158f6a001412882170a76009413682dd002a127c0d280ab26ba09ac4318445005e0fbc3fd883f1d16122432d804b03360814013820f0d6e0c1a00ac00504a2085c29d803b03da0b740128015005609ac00d8075062201140ad822c805708a4433883910c620fc25692710cb6047c0158166802b001412882170a760b74012826d00aa09ac95f886710e2009c0fa8015243209241754015800a094402a82dd042e14ec13592bf004a09b400a81f50069015601d81ed003604e41888045010a032a00ac005004a09b437282dd04a215f401d80b704d6005422292bf16fe4b3c43188650c3220fc41e846508ce0f2c38f80210175012e8f3808880770014003802504da0b741288001015608a40e48866805f028c4fd4025804e00f4044816f003e066c6c7830704a2001416e857d0f5e005425681970ae6127c09c401f931e00f200dc1a5023d005600280148033271c50f89e0802b0b74251826a801b025c12c80f9001a0d0407f826b0cbe066a007c28f0439002e0d681dd003e034a004c23304a1001600c803b003200240de800b000a) (q (ReplayFast.packedGroup 4 0xcbc5eb80068037002c00ac1b30001004e00580010366002c0048003011200d41a1800f034e058c55d80d51519004603a8002801b06cc004800115760034546400f85ca0002006c12b000d002e0018075000a007c136802704a214e416e8001001207bc9ae86e510c620fc3fd82f104d648942848179041e0bf2004c001036e009c018803500e20e7c0058097014a04843b086e101122ebc004400b8002002c057800c801700141cf85070016000400b80710aea062c0c487610a2a149437586ef0026003c89e8045009e013400e815901b6059c2f38334801b0e7c0cf400b8006026c08e839f24b1000e0db8001800a005400080030016003407f8027006a0b44164857f14661ed429c8073032208a4256800710ce187441c917516fd0036002800b0006000400a80110132003401a87b505e606441918007004e0a0430e82d10592289c2568111029d004600a8051001b002c0018001006e3e9c0298115025a04643da803b04260c3a005c00300020054044800b001a0d0c1a08035012e00dc15b85c9024e008c7d3811500a5003600680010016211415f400d800a00040058845000600540c8947d0132001c65a8281002202e417d8fa7004e023c5438a8d14fe082c2208323045d002e0018089000203fc00a80350686002c1ce8021051e) (ReplayFast.packedGroup 3 0x479c5b8826c8017001400482dd04a208a44318e8b000206dc001819b0112479c6c7826c8013000400a800300120b4c005824100b60002005c005036e0b940b1899b227a011407a4009800a00040db82e502c6266c00a8003164a02241b4870d004e002489e82f9009a060c29681a7040e46fa004c005002a000c592800101120da4013923f119220e40db82e515fe005c004809722fa050c58a841b000d002604482f70682041c07d80f28007009c001800f02c605a40058001001a001400880090112083c00580010026052401b812f02521ac42bc801b15fe2c2c55d8a8d162a163c22291fd050a13644528bc10ff6))) (q (ReplayFast.packedGroup 2 0x944114886710e247d4003400d800a00240f780008017001400482dd04a215f40058307000600640cd400b8012002c006826b012204da006c001036e001400482dd088a000c0cd85910002003446388cd10d609442be92bf011213f43868857030a02ca006c00d001d00463868088801b0024001819b0112) (q (ReplayFast.packedGroup 1 0x1114006859104a20bfc2be81bf002202248f3837b118e06bc99884fd10ae06140f8400b80120092003c027000a000c004819b0dc60034005805705ba) (ReplayFast.packedGroup 0 0x2800905ba000c0cd8001000e09ac005826d0dd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36948 : (runProg 6 (evenMask 217) (s36948,get4 s36948 0) p36948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h56 h64 h71 h78 h84 h88 h92 h93 h112 h118 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7602,(R u1 Z3 1)⟩,⟨Z988,Z5001,Z988,Z988⟩,⟨Z1838,(R (R Z5577 u56 56) u112 112),Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R Z6597 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z167,Z3800,Z7774,Z167⟩,⟨Z1206,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1206,Z1206⟩,⟨(R Z1995 u118 118),Z6010,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2835,Z6787,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4149 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1388 92),(R (R (R Z5168 u14 14) u56 56) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2213 43),(R Z6188 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7083 u71 71) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u92 Z611 92),Z4774,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1588,(R Z5310 u124 124),Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z6400 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,Z7435,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7641 u88 88),(R u65 Z27 65)⟩,⟨(R Z1067 u22 22),(R Z5053 u56 56),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1869,(R (R Z5644 u112 112) u124 124),Z1869,Z1869⟩,⟨(R Z2650 u56 56),(R Z6626 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u1 Z199 1),Z3848,(R (R Z7793 u64 64) u118 118),(R u1 Z199 1)⟩,⟨Z1279,(R (R Z5120 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2050,Z6052,Z2050,Z2050⟩,⟨(R u49 Z2908 49),(R Z6838 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4174 u14 14) u56 56) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2236 107),Z6294,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3179 u64 64),(R (R Z7144 u64 64) u71 71),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4823 u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1619 u93 93),(R (R Z5352 u84 84) u93 93),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2492 49),(R Z6450 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,(R Z7478 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R Z7667 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z5072 u14 14) u78 78),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1889,Z5768,Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z6664,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3879,(R Z7838 u118 118),(R (R Z273 u14 14) u22 22)⟩,⟨Z1326,(R (R Z5136 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2082,(R Z6098 u64 64),Z2082,Z2082⟩,⟨Z2965,(R Z6874 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z489,(R Z4366 u22 22),Z489,Z489⟩,⟨Z1520,(R Z5214 u22 22),Z1520,Z1520⟩,⟨(R u43 Z2252 43),Z6332,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3232 u64 64),(R Z7227 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4904 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5414 u56 56) u84 84),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z6480 u88 88) u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3493,(R Z7510 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7699,(R u1 Z100 1)⟩,⟨Z1162,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1162,Z1162⟩,⟨Z1962,Z5972,Z1962,Z1962⟩,⟨(R Z2808 u56 56),(R Z6712 u64 64),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z321,(R (R Z4121 u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1348 92),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6148 u71 71),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,(R Z6980 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4755 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,(R Z5258 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6370,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R Z7292 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4920 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1776,(R (R Z5476 u22 22) u112 112),Z1776,Z1776⟩,⟨(R u49 Z2530 49),Z6526,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z7612,(R u1 Z9 1)⟩,⟨Z995,Z5013,Z995,Z995⟩,⟨Z1849,(R (R Z5603 u93 93) u112 112),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6602,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z178,Z3814,(R Z7778 u118 118),Z178⟩,⟨(R Z1222 u22 22),(R (R Z5108 u14 14) u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2017,Z6018,Z2017,Z2017⟩,⟨Z2839,Z6797,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4154 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1392 92),(R (R Z5172 u14 14) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2223 43),Z6204,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3117 45),(R Z7098 u71 71),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4783,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1592,(R Z5333 u84 84),Z1592,Z1592⟩,⟨(R u109 Z2361 109),Z6414,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,(R Z7443 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7654 u88 88),(R u65 Z31 65)⟩,⟨(R Z1089 u93 93),(R (R Z5060 u14 14) u78 78),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1876,(R (R Z5658 u93 93) u112 112),Z1876,Z1876⟩,⟨Z2660,Z6634,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R Z7802 u64 64),(R u1 Z206 1)⟩,⟨Z1304,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2056,Z6065,Z2056,Z2056⟩,⟨(R u113 Z2930 113),Z6851,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4182 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,(R (R (R Z5188 u14 14) u56 56) u78 78),Z1467,Z1467⟩,⟨(R u107 Z2240 107),(R Z6304 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3188,(R (R Z7162 u64 64) u71 71),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z786 16),(R Z4849 u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1623,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1623,Z1623⟩,⟨(R u49 Z2497 49),(R Z6460 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3418,(R Z7489 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R (R Z7672 u64 64) u88 88),(R u65 Z64 65)⟩,⟨Z1150,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1150,Z1150⟩,⟨(R u109 Z1924 109),(R Z5786 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z6678,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z3883,(R Z7844 u118 118),Z285⟩,⟨(R Z1333 u28 28),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2091,(R Z6114 u71 71),Z2091,Z2091⟩,⟨Z2978,(R Z6883 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z505,(R Z4716 u56 56),Z505,Z505⟩,⟨(R (R Z1540 u14 14) u22 22),Z5233,(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u45 Z2299 45),Z6340,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3238,Z7239,Z3238,Z3238⟩⟩,⟨⟨Z883,(R (R Z4908 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5420 u22 22) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,(R Z7518 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7708 u118 118),(R u65 Z117 65)⟩,⟨Z1167,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1167,Z1167⟩,⟨Z1970,Z5980,Z1970,Z1970⟩,⟨Z2816,Z6723,Z2816,Z2816⟩⟩,⟨⟨Z325,(R (R (R Z4127 u14 14) u78 78) u84 84),Z325,Z325⟩,⟨Z1352,(R (R Z5156 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2177,(R (R Z6156 u71 71) u118 118),Z2177,Z2177⟩,⟨(R u43 Z3018 43),Z7004,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4759 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z5268,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z6378,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3305,Z7403,Z3305,Z3305⟩⟩,⟨⟨Z954,(R Z4932 u112 112),Z954,Z954⟩,⟨Z1781,(R (R (R Z5503 u22 22) u56 56) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z6570,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3551,(R (R Z7563 u64 64) u118 118),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3599,(R Z7622 u64 64),(R u65 Z19 65)⟩,⟨Z1002,(R Z5018 u124 124),Z1002,Z1002⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6610,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3820,(R Z7783 u118 118),(R Z188 u84 84)⟩,⟨(R Z1226 u56 56),(R (R (R Z5112 u14 14) u78 78) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2022,(R Z6026 u64 64),Z2022,Z2022⟩,⟨Z2883,Z6812,Z2883,Z2883⟩⟩,⟨⟨Z372,(R (R Z4162 u14 14) u78 78),Z372,Z372⟩,⟨Z1397,(R (R Z5176 u14 14) u78 78),Z1397,Z1397⟩,⟨(R u107 Z2227 107),Z6216,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3137 109),(R (R Z7112 u71 71) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4792 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1605,(R Z5338 u84 84),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6422,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,(R Z7457 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7658 u88 88),(R u1 Z36 1)⟩,⟨(R Z1094 u93 93),(R (R Z5064 u14 14) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1881,Z5671,Z1881,Z1881⟩,⟨(R Z2677 u84 84),Z6642,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7817 u64 64),(R u65 Z227 65)⟩,⟨Z1312,(R (R Z5128 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2064,Z6072,Z2064,Z2064⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4188 u14 14) u78 78),Z455,Z455⟩,⟨Z1473,(R (R Z5192 u14 14) u78 78),Z1473,Z1473⟩,⟨(R u43 Z2244 43),Z6316,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3203,(R Z7190 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z796 16),Z4867,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1628 16),(R Z5390 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2506 113),(R Z6466 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z7496,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7678 u88 88) u118 118),(R u65 Z68 65)⟩,⟨Z1154,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1154,Z1154⟩,⟨Z1939,(R (R (R Z5863 u56 56) u112 112) u124 124),Z1939,Z1939⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z6690 u118 118),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3978 u14 14) u78 78),(R (R Z7851 u64 64) u118 118),(R Z294 u78 78)⟩,⟨(R u92 Z1337 92),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2099 u112 112),(R (R Z6124 u71 71) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2990,(R Z6905 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z509,(R Z4740 u93 93),Z509,Z509⟩,⟨Z1556,(R Z5243 u56 56),Z1556,Z1556⟩,⟨(R u45 Z2307 45),(R Z6348 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3244,Z7259,Z3244,Z3244⟩⟩,⟨⟨Z907,(R (R Z4912 u14 14) u78 78),Z907,Z907⟩,⟨Z1755,(R Z5434 u22 22),Z1755,Z1755⟩,⟨Z2522,Z6500,Z2522,Z2522⟩,⟨Z3512,Z7534,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3765,Z7721,(R Z139 u71 71)⟩,⟨Z1187,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1187,Z1187⟩,⟨Z1982,Z5993,Z1982,Z1982⟩,⟨Z2820,(R Z6739 u71 71),Z2820,Z2820⟩⟩,⟨⟨Z356,(R (R Z4134 u14 14) u78 78),Z356,Z356⟩,⟨Z1371,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1371,Z1371⟩,⟨Z2201,(R (R Z6166 u64 64) u71 71),Z2201,Z2201⟩,⟨(R u107 Z3044 107),(R Z7021 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1580,(R Z5272 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2325 109),(R Z6386 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7410 u64 64),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z960,(R Z4960 u22 22),Z960,Z960⟩,⟨(R u107 Z1815 107),Z5531,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3559,(R (R Z7577 u64 64) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3604,(R Z7635 u88 88),(R u65 Z23 65)⟩,⟨Z1042,(R Z5031 u112 112),Z1042,Z1042⟩,⟨Z1862,(R Z5627 u112 112),Z1862,Z1862⟩,⟨Z2628,Z6618,Z2628,Z2628⟩⟩,⟨⟨(R Z192 u84 84),Z3830,Z7788,(R Z192 u84 84)⟩,⟨Z1260,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1260,Z1260⟩,⟨(R Z2046 u71 71),Z6036,(R Z2046 u71 71),(R Z2046 u71 71)⟩,⟨(R Z2891 u88 88),(R Z6823 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R (R Z4169 u14 14) u78 78) u112 112),(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨(R u92 Z1442 92),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2232 107),Z6226,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3153 u93 93),(R Z7139 u71 71),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4798 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1615,(R Z5346 u84 84),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6436 u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3378,Z7463,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7662 u88 88),(R u1 Z40 1)⟩,⟨Z1138,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1138,Z1138⟩,⟨Z1885,(R Z5716 u93 93),Z1885,Z1885⟩,⟨Z2681,(R Z6650 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3874,(R Z7826 u64 64),(R (R Z268 u14 14) u22 22)⟩,⟨Z1316,(R (R Z5132 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2076,(R Z6086 u118 118),Z2076,Z2076⟩,⟨Z2958,(R Z6870 u118 118),Z2958,Z2958⟩⟩,⟨⟨(R Z480 u14 14),(R Z4314 u22 22),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1489,(R Z5198 u84 84),Z1489,Z1489⟩,⟨(R u43 Z2248 43),Z6324,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3208 u118 118),Z7197,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4894 u56 56) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1652 92),(R Z5402 u84 84),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2510 113),(R Z6472 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3472,(R Z7504 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3722,(R (R (R Z7684 u64 64) u88 88) u118 118),Z87⟩,⟨Z1158,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84),Z1158,Z1158⟩,⟨Z1953,(R Z5958 u71 71),Z1953,Z1953⟩,⟨(R (R Z2760 u22 22) u56 56),(R (R Z6698 u64 64) u118 118),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4052 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1344 92),(R (R Z5148 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6138 u71 71),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2994 u124 124),(R Z6973 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4751 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5253 u112 112),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),Z6358,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3258,(R Z7271 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z928,(R (R (R Z4916 u14 14) u78 78) u112 112),Z928,Z928⟩,⟨Z1771,(R (R Z5455 u22 22) u93 93),Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z6510,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3522,(R Z7538 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,Z3774,Z7770,Z161⟩,⟨(R Z1196 u88 88),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1991,Z6000,Z1991,Z1991⟩,⟨Z2828,(R Z6763 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z360,(R (R Z4142 u14 14) u78 78),Z360,Z360⟩,⟨(R Z1382 u28 28),(R (R Z5164 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2205,Z6178,Z2205,Z2205⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7036 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4767 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1584,(R Z5300 u124 124),Z1584,Z1584⟩,⟨Z2329,Z6394,Z2329,Z2329⟩,⟨Z3321,(R Z7428 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z983 u84 84),Z4969,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u107 Z1828 107),Z5542,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2577 49),(R Z6588 u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3566,Z7597,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨Z990,(R Z5002 u93 93),Z990,Z990⟩,⟨Z1840,(R Z5579 u112 112),Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z6598 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z172,Z3810,(R Z7775 u64 64),Z172⟩,⟨Z1207,(R (R Z5105 u14 14) u78 78),Z1207,Z1207⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨Z2836,Z6788,Z2836,Z2836⟩⟩,⟨⟨Z365,(R (R Z4150 u14 14) u78 78),Z365,Z365⟩,⟨(R u92 Z1389 92),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2214 43),Z6190,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z7086 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),Z4776,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1589,Z5312,Z1589,Z1589⟩,⟨(R u45 Z2335 45),(R Z6402 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,Z7438,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7642 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z1071,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1071,Z1071⟩,⟨Z1870,(R Z5645 u112 112),Z1870,Z1870⟩,⟨(R Z2651 u56 56),(R Z6628 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,Z7794,(R u1 Z200 1)⟩,⟨Z1296,(R (R Z5121 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2051,(R Z6053 u88 88),Z2051,Z2051⟩,⟨(R u113 Z2921 113),Z6848,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,(R (R (R Z4176 u14 14) u56 56) u78 78),Z406,Z406⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (R Z5185 u14 14) u78 78) u112 112),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3181 u64 64),(R Z7150 u71 71),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4824,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1620 u93 93),(R (R Z5358 u84 84) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2493 49),(R Z6452 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3388,Z7481,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7668 u88 88),(R u1 Z45 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1890,(R Z5776 u124 124),Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z6666,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z3880,(R (R Z7839 u64 64) u118 118),Z276⟩,⟨Z1327,(R (R Z5137 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2085,(R Z6102 u71 71),Z2085,Z2085⟩,⟨Z2968,Z6876,Z2968,Z2968⟩⟩,⟨⟨Z499,Z4415,Z499,Z499⟩,⟨Z1523,Z5223,Z1523,Z1523⟩,⟨(R u107 Z2270 107),(R Z6334 u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),(R (R Z7234 u88 88) u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5415 u84 84) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6484 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R (R Z7511 u64 64) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R Z7701 u118 118),(R u1 Z102 1)⟩,⟨Z1164,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1164,Z1164⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R Z2809 u56 56),(R Z6713 u71 71),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z322,(R (R Z4122 u14 14) u78 78),Z322,Z322⟩,⟨(R u92 Z1349 92),(R (R (R Z5153 u14 14) u56 56) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2155,(R Z6150 u71 71),Z2155,Z2155⟩,⟨(R u43 Z3005 43),(R (R Z6981 u64 64) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4756 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1573,(R (R Z5263 u93 93) u112 112),Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z6372,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3292,(R Z7399 u88 88),Z3292,Z3292⟩⟩,⟨⟨Z934,(R Z4921 u84 84),Z934,Z934⟩,⟨Z1778,(R (R Z5477 u22 22) u56 56),Z1778,Z1778⟩,⟨(R u49 Z2531 49),(R Z6530 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,Z7559,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7616,(R u1 Z12 1)⟩,⟨Z996,Z5014,Z996,Z996⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6604,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z180,Z3816,Z7779,Z180⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z5109 u14 14) u78 78),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨Z2871,Z6800,Z2871,Z2871⟩⟩,⟨⟨Z369,(R (R Z4156 u14 14) u78 78),Z369,Z369⟩,⟨(R u92 Z1393 92),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2224 43),Z6206,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3119 45),(R (R Z7106 u64 64) u71 71),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4785 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1593,(R (R Z5335 u84 84) u112 112),Z1593,Z1593⟩,⟨(R u109 Z2363 109),Z6416,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,Z7453,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7655 u88 88),(R u65 Z32 65)⟩,⟨(R Z1090 u93 93),(R (R Z5061 u14 14) u78 78),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1877,(R Z5661 u93 93),Z1877,Z1877⟩,⟨Z2666,Z6636,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R Z7811 u64 64),(R u1 Z207 1)⟩,⟨(R Z1305 u93 93),(R (R Z5125 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2058,Z6066,Z2058,Z2058⟩,⟨(R u113 Z2934 113),(R Z6852 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4183 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R (R (R Z5189 u14 14) u56 56) u78 78),Z1468,Z1468⟩,⟨(R u107 Z2241 107),Z6306,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3191,(R (R Z7166 u64 64) u71 71),Z3191,Z3191⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4854 u93 93) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1624 u93 93),(R (R Z5372 u84 84) u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2499 49),(R Z6461 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,Z7490,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7673 u88 88),(R u65 Z65 65)⟩,⟨Z1151,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),Z1151,Z1151⟩,⟨(R u109 Z1925 109),(R Z5802 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z6682,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z3884,(R (R Z7845 u64 64) u118 118),Z286⟩,⟨(R u92 Z1334 92),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2094,(R Z6116 u71 71),Z2094,Z2094⟩,⟨Z2979,(R (R Z6889 u71 71) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4733 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1541 u22 22),Z5234,(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2300 45),Z6342,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3239,Z7242,Z3239,Z3239⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4909 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1731,(R (R Z5426 u22 22) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,(R Z7521 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z7709,(R u65 Z118 65)⟩,⟨Z1168,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1168,Z1168⟩,⟨Z1973,(R Z5984 u88 88),Z1973,Z1973⟩,⟨Z2817,Z6725,Z2817,Z2817⟩⟩,⟨⟨Z353,(R (R (R Z4128 u14 14) u78 78) u84 84),Z353,Z353⟩,⟨Z1353,(R (R Z5157 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2178,(R Z6158 u71 71),Z2178,Z2178⟩,⟨(R u107 Z3037 107),(R Z7005 u118 118),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4760 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1577,Z5269,Z1577,Z1577⟩,⟨(R u109 Z2322 109),Z6380,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7405,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z957,(R (R Z4947 u84 84) u112 112),Z957,Z957⟩,⟨Z1782,(R (R Z5504 u22 22) u56 56),Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,(R Z7567 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,(R Z7628 u118 118),(R u65 Z20 65)⟩,⟨Z1005,Z5019,Z1005,Z1005⟩,⟨Z1856,(R Z5621 u56 56),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z3821,Z7784,Z189⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5113 u14 14) u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2028,(R Z6028 u64 64),Z2028,Z2028⟩,⟨(R (R Z2888 u88 88) u118 118),(R Z6820 u88 88),(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4164 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1399,(R (R Z5177 u14 14) u78 78),Z1399,Z1399⟩,⟨(R u107 Z2228 107),(R Z6218 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3139 109),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4794 u84 84) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1606,(R Z5339 u84 84),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6426,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,Z7458,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7659 u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1126,(R (R Z5065 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1882,(R Z5701 u112 112),Z1882,Z1882⟩,⟨(R (R Z2678 u84 84) u124 124),Z6644,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R Z7819 u118 118),(R u65 Z237 65)⟩,⟨Z1313,(R (R Z5129 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2067,Z6074,Z2067,Z2067⟩,⟨Z2947,(R Z6862 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z459,(R Z4259 u84 84),Z459,Z459⟩,⟨Z1477,(R Z5194 u84 84),Z1477,Z1477⟩,⟨(R u43 Z2245 43),Z6318,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3205 u118 118),Z7191,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4880 u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1633 16),(R Z5391 u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2507 113),(R Z6468 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7500 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z7680 u88 88),(R u65 Z69 65)⟩,⟨Z1155,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1155,Z1155⟩,⟨Z1943,Z5899,Z1943,Z1943⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6692 u118 118),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3979 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1340,(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),Z1340,Z1340⟩,⟨(R Z2100 u112 112),(R Z6126 u71 71),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2991,(R Z6916 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4741,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1558,(R Z5244 u124 124),Z1558,Z1558⟩,⟨(R u45 Z2308 45),Z6350,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3246,(R Z7261 u118 118),Z3246,Z3246⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4913 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1756,(R Z5435 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6501,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3517,(R Z7535 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7722 u64 64),Z141⟩,⟨Z1189,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1189,Z1189⟩,⟨Z1984,Z5994,Z1984,Z1984⟩,⟨Z2821,(R Z6742 u71 71),Z2821,Z2821⟩⟩,⟨⟨Z357,(R (R Z4136 u14 14) u78 78),Z357,Z357⟩,⟨Z1372,(R (R (R Z5161 u14 14) u56 56) u78 78),Z1372,Z1372⟩,⟨Z2202,(R (R Z6168 u64 64) u71 71),Z2202,Z2202⟩,⟨(R u107 Z3045 107),Z7025,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,(R (R (R Z4764 u14 14) u56 56) u78 78),Z565,Z565⟩,⟨Z1581,(R Z5274 u124 124),Z1581,Z1581⟩,⟨(R u109 Z2326 109),(R Z6388 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z7423 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z979,(R (R Z4961 u22 22) u112 112),Z979,Z979⟩,⟨(R u107 Z1818 107),(R Z5532 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2574 u118 118),Z6582,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3560,Z7580,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3606,(R Z7638 u88 88),(R u65 Z24 65)⟩,⟨(R Z1063 u22 22),(R Z5042 u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1863,(R Z5638 u112 112),Z1863,Z1863⟩,⟨Z2637,Z6620,Z2637,Z2637⟩⟩,⟨⟨(R Z193 u84 84),Z3842,(R Z7790 u64 64),(R Z193 u84 84)⟩,⟨Z1266,(R (R Z5117 u14 14) u78 78),Z1266,Z1266⟩,⟨(R Z2047 u71 71),Z6044,(R Z2047 u71 71),(R Z2047 u71 71)⟩,⟨(R (R Z2892 u88 88) u118 118),(R Z6824 u88 88),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z402 u71 71) u88 88),(R (R (R Z4170 u14 14) u78 78) u112 112),(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,⟨(R u92 Z1445 92),(R (R Z5181 u14 14) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2233 107),Z6228,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R Z7140 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4805 u22 22),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1616,(R (R Z5347 u84 84) u112 112),Z1616,Z1616⟩,⟨(R Z2456 u64 64),Z6438,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3380,(R Z7467 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R (R Z7663 u88 88) u118 118),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5069 u14 14) u56 56) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1886,(R (R Z5738 u93 93) u112 112),Z1886,Z1886⟩,⟨(R u49 Z2682 49),Z6654,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3875,(R (R Z7829 u64 64) u118 118),(R Z270 u22 22)⟩,⟨Z1317,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2078,Z6092,Z2078,Z2078⟩,⟨Z2959,Z6871,Z2959,Z2959⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4326 u22 22) u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1490,(R (R Z5203 u84 84) u112 112),Z1490,Z1490⟩,⟨(R u43 Z2249 43),Z6326,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3209 u118 118),Z7200,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4895 u112 112) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1655,(R (R Z5410 u84 84) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2511 113),(R Z6474 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,(R Z7506 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7686 u64 64) u88 88),Z88⟩,⟨Z1159,(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),Z1159,Z1159⟩,⟨Z1955,(R Z5960 u71 71),Z1955,Z1955⟩,⟨Z2787,(R (R Z6700 u64 64) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z299 u78 78),(R Z4062 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1345 92),(R (R Z5149 u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6140 u71 71),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2995 u124 124),(R Z6974 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5254 u56 56),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),Z6360,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,(R Z7279 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4917 u14 14) u56 56) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1772,(R (R Z5456 u22 22) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z6514,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z162,Z3794,Z7771,Z162⟩,⟨(R (R Z1197 u71 71) u88 88),(R (R (R Z5101 u14 14) u22 22) u78 78),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z1992 u118 118),Z6002,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2831,Z6779,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4144 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1383 u28 28),(R (R Z5165 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2206,Z6180,Z2206,Z2206⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7052 u64 64) u71 71),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4768 u84 84),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1585,Z5301,Z1585,Z1585⟩,⟨(R u45 Z2330 45),Z6396,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3322,(R Z7429 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u84 84),Z4977,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u107 Z1830 107),Z5545,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2578 49),Z6590,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3572,Z7599,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7608 u118 118),(R u1 Z5 1)⟩,⟨Z992,(R (R Z5007 u93 93) u112 112),Z992,Z992⟩,⟨Z1841,(R Z5593 u112 112),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z6599 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z174,Z3811,Z7776,Z174⟩,⟨Z1209,(R (R Z5106 u14 14) u78 78),Z1209,Z1209⟩,⟨Z2006,(R Z6014 u118 118),Z2006,Z2006⟩,⟨Z2837,(R Z6792 u64 64),Z2837,Z2837⟩⟩,⟨⟨Z366,(R (R Z4151 u14 14) u78 78),Z366,Z366⟩,⟨(R u92 Z1390 92),(R (R Z5170 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2217 43),Z6198,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3108 45),(R Z7087 u71 71),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z618,(R Z4779 u112 112),Z618,Z618⟩,⟨Z1590,(R (R Z5329 u84 84) u93 93),Z1590,Z1590⟩,⟨(R u45 Z2337 45),(R Z6404 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,Z7439,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7652 u88 88),(R u65 Z29 65)⟩,⟨Z1072,(R (R (R Z5058 u14 14) u22 22) u78 78),Z1072,Z1072⟩,⟨Z1873,(R (R Z5647 u56 56) u124 124),Z1873,Z1873⟩,⟨(R Z2653 u56 56),Z6630,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R Z7795 u64 64),(R u1 Z201 1)⟩,⟨(R Z1301 u93 93),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2053,(R Z6056 u88 88),Z2053,Z2053⟩,⟨(R u113 Z2924 113),Z6849,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R (R Z5186 u14 14) u78 78) u112 112),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2238 107),Z6298,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3182 u64 64),(R (R Z7151 u64 64) u71 71),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z784 16),Z4828,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1621 u93 93),(R Z5362 u84 84),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2495 49),(R Z6457 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3415,(R Z7482 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R (R Z7669 u88 88) u118 118),(R u65 Z62 65)⟩,⟨Z1148,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1148,Z1148⟩,⟨(R u45 Z1892 45),Z5777,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6674 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,Z3881,(R Z7841 u64 64),Z277⟩,⟨(R Z1328 u28 28),(R (R (R Z5138 u14 14) u78 78) u93 93),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2087,(R Z6110 u71 71),Z2087,Z2087⟩,⟨Z2971,(R Z6877 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z500,(R Z4713 u56 56),Z500,Z500⟩,⟨Z1526,(R Z5224 u93 93),Z1526,Z1526⟩,⟨(R u107 Z2272 107),(R Z6336 u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3235 u64 64),(R Z7236 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5418 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6486 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z7514,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7703,(R u1 Z104 1)⟩,⟨Z1165,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1165,Z1165⟩,⟨Z1965,Z5976,Z1965,Z1965⟩,⟨(R Z2810 u56 56),(R Z6719 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z323,(R (R Z4124 u14 14) u78 78),Z323,Z323⟩,⟨Z1350,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1350,Z1350⟩,⟨Z2175,(R Z6152 u71 71),Z2175,Z2175⟩,⟨(R u43 Z3009 43),(R Z6991 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1574,(R Z5266 u93 93),Z1574,Z1574⟩,⟨(R u109 Z2319 109),Z6374,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3294,Z7400,Z3294,Z3294⟩⟩,⟨⟨Z936,(R Z4926 u93 93),Z936,Z936⟩,⟨Z1779,(R Z5482 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z6532 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,(R Z7560 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R Z7617 u64 64),(R u1 Z14 1)⟩,⟨Z999,Z5015,Z999,Z999⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6606,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z182,Z3817,(R Z7781 u64 64),Z182⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (R Z5110 u14 14) u78 78) u112 112),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,⟨Z2872,Z6801,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4158 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1394 92),(R (R (R Z5174 u14 14) u56 56) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2225 43),Z6210,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),(R (R Z7109 u71 71) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4789 u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1603,(R (R Z5336 u56 56) u84 84),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6418,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,Z7455,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R Z7656 u88 88) u118 118),(R u65 Z34 65)⟩,⟨Z1091,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1091,Z1091⟩,⟨Z1878,(R Z5662 u93 93),Z1878,Z1878⟩,⟨(R Z2675 u124 124),(R Z6638 u118 118),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R Z7813 u118 118),(R u65 Z225 65)⟩,⟨(R Z1306 u93 93),(R (R Z5126 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2060,Z6068,Z2060,Z2060⟩,⟨(R u113 Z2937 113),Z6853,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4184 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1471,Z1471⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨Z3197,(R (R (R Z7169 u64 64) u71 71) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z794 16),(R Z4858 u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1625,(R (R Z5378 u56 56) u84 84),Z1625,Z1625⟩,⟨(R u49 Z2502 49),(R Z6462 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3460,Z7492,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7676 u88 88),(R u65 Z66 65)⟩,⟨Z1152,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1152,Z1152⟩,⟨(R u109 Z1930 109),(R Z5838 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2731 u118 118),Z6684,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z289,Z3885,(R Z7849 u118 118),Z289⟩,⟨(R u92 Z1335 92),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2096 u112 112),(R Z6118 u71 71),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2982,(R Z6892 u71 71),Z2982,Z2982⟩⟩,⟨⟨(R Z507 u78 78),Z4734,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1544 u14 14) u22 22),Z5241,(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u45 Z2301 45),Z6344,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3241,Z7246,Z3241,Z3241⟩⟩,⟨⟨(R Z905 u22 22),(R (R (R Z4910 u14 14) u78 78) u93 93),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1742,(R (R Z5428 u22 22) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3505,Z7531,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7711 u64 64),(R u65 Z128 65)⟩,⟨Z1173,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1173,Z1173⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨Z2818,(R Z6730 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z354,(R (R (R Z4130 u14 14) u22 22) u78 78),Z354,Z354⟩,⟨Z1358,(R (R Z5158 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2195,(R Z6160 u71 71),Z2195,Z2195⟩,⟨(R u107 Z3041 107),(R Z7008 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4761 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u112 112) u124 124),Z7406,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨Z958,(R (R Z4955 u22 22) u93 93),Z958,Z958⟩,⟨Z1784,Z5511,Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3555,(R Z7569 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R (R Z7629 u64 64) u118 118),(R u65 Z21 65)⟩,⟨Z1008,Z5020,Z1008,Z1008⟩,⟨Z1858,Z5623,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z6614 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3823,(R Z7786 u64 64),(R Z190 u84 84)⟩,⟨Z1254,(R (R Z5114 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2043,(R Z6032 u71 71),Z2043,Z2043⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z6821 u88 88),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨Z392,(R (R Z4166 u14 14) u78 78),Z392,Z392⟩,⟨Z1412,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6220 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R (R Z7127 u64 64) u71 71),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z750,(R (R Z4795 u56 56) u84 84),Z750,Z750⟩,⟨Z1607,(R Z5342 u84 84),Z1607,Z1607⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6430,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,Z7459,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R Z7660 u88 88),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5066 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1883,Z5707,Z1883,Z1883⟩,⟨(R (R Z2679 u84 84) u124 124),Z6646,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,Z7820,(R u65 Z239 65)⟩,⟨Z1314,(R (R Z5130 u14 14) u78 78),Z1314,Z1314⟩,⟨(R Z2074 u56 56),Z6076,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2950,Z6863,Z2950,Z2950⟩⟩,⟨⟨Z475,(R Z4274 u84 84),Z475,Z475⟩,⟨Z1487,(R Z5196 u84 84),Z1487,Z1487⟩,⟨(R u43 Z2246 43),Z6320,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3206 u118 118),Z7193,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4881,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u16 Z1639 16),(R (R Z5393 u56 56) u84 84),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2508 113),(R Z6469 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z7501 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z7681 u64 64) u88 88),(R u65 Z70 65)⟩,⟨Z1156,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1156,Z1156⟩,⟨Z1944,Z5903,Z1944,Z1944⟩,⟨(R (R Z2758 u22 22) u56 56),(R Z6694 u118 118),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z296,(R (R Z3980 u14 14) u78 78),Z296,Z296⟩,⟨Z1342,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1342,Z1342⟩,⟨(R Z2101 u112 112),(R Z6134 u71 71),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2992,Z6965,Z2992,Z2992⟩⟩,⟨⟨(R Z511 u78 78),(R Z4746 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1560,Z5245,Z1560,Z1560⟩,⟨(R u45 Z2309 45),Z6352,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3252,Z7263,Z3252,Z3252⟩⟩,⟨⟨Z926,(R (R Z4914 u14 14) u78 78),Z926,Z926⟩,⟨Z1768,(R (R Z5439 u22 22) u56 56),Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z6504,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3519,Z7536,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3769,(R Z7732 u64 64),Z159⟩,⟨Z1192,(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),Z1192,Z1192⟩,⟨Z1987,Z5996,Z1987,Z1987⟩,⟨Z2822,Z6758,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4138 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1377,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1377,Z1377⟩,⟨Z2203,Z6174,Z2203,Z2203⟩,⟨(R Z3047 u124 124),Z7029,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1582,Z5276,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z6390,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,(R Z7425 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z980,(R (R Z4963 u22 22) u124 124),Z980,Z980⟩,⟨(R u107 Z1819 107),(R Z5540 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z6584,Z2575,Z2575⟩,⟨Z3561,(R Z7584 u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7639 u88 88) u118 118),(R u65 Z25 65)⟩,⟨(R Z1064 u22 22),(R Z5044 u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1866,Z5641,Z1866,Z1866⟩,⟨Z2648,Z6622,Z2648,Z2648⟩⟩,⟨⟨Z194,Z3845,(R Z7791 u118 118),Z194⟩,⟨Z1275,(R (R Z5118 u14 14) u78 78),Z1275,Z1275⟩,⟨(R Z2048 u71 71),Z6048,(R Z2048 u71 71),(R Z2048 u71 71)⟩,⟨Z2893,(R (R Z6828 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z4171 u14 14) u78 78) u112 112),(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨(R u92 Z1451 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2234 107),(R Z6230 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3163,(R (R Z7141 u71 71) u118 118),Z3163,Z3163⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4816,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1617,(R (R Z5348 u56 56) u84 84),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7474,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R Z7664 u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R (R Z5070 u14 14) u78 78) u124 124),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1887,(R Z5752 u93 93),Z1887,Z1887⟩,⟨(R u49 Z2686 49),Z6656,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3876,Z7830,(R (R Z271 u14 14) u22 22)⟩,⟨Z1324,(R (R (R Z5134 u14 14) u56 56) u78 78),Z1324,Z1324⟩,⟨Z2079,Z6094,Z2079,Z2079⟩,⟨Z2961,Z6872,Z2961,Z2961⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4328 u22 22) u93 93),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1492,(R (R Z5204 u56 56) u84 84),Z1492,Z1492⟩,⟨(R u43 Z2250 43),Z6328,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3210 u118 118),(R Z7201 u64 64),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4898 u56 56) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1658 92),(R (R Z5411 u84 84) u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2512 113),(R Z6476 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,(R Z7507 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R (R Z7687 u64 64) u88 88),(R u1 Z89 1)⟩,⟨Z1160,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1160,Z1160⟩,⟨Z1956,Z5962,Z1956,Z1956⟩,⟨Z2804,Z6702,Z2804,Z2804⟩⟩,⟨⟨Z310,Z4082,Z310,Z310⟩,⟨(R u92 Z1346 92),(R (R Z5150 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6142 u71 71),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2996 u124 124),(R Z6975 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5256,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),Z6366,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,Z7281,Z3261,Z3261⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1774,(R (R Z5457 u22 22) u93 93),Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z6518 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3525,(R Z7545 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3795,(R Z7772 u118 118),Z164⟩,⟨(R (R Z1198 u71 71) u88 88),(R (R Z5102 u14 14) u78 78),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z1993 u118 118),Z6006,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2833,(R Z6781 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1385 u28 28),(R (R Z5166 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2210 43),Z6182,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3076 u28 28),(R Z7073 u71 71),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u92 Z605 92),Z4770,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1586,(R (R Z5304 u112 112) u124 124),Z1586,Z1586⟩,⟨(R u45 Z2331 45),(R Z6397 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,(R Z7432 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z985 u84 84),(R Z4991 u93 93),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,(R Z5546 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3574,Z7600,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7611 u64 64),(R u1 Z8 1)⟩,⟨Z993,Z5012,Z993,Z993⟩,⟨Z1844,Z5597,Z1844,Z1844⟩,⟨(R u113 Z2603 113),(R Z6600 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z176,Z3813,Z7777,Z176⟩,⟨Z1218,(R (R Z5107 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2012,(R Z6016 u118 118),Z2012,Z2012⟩,⟨Z2838,(R Z6794 u88 88),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4152 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1391 92),(R (R Z5171 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2222 43),Z6202,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3115 45),(R (R Z7094 u64 64) u71 71),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4781 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,(R Z5332 u84 84),Z1591,Z1591⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7653 u88 88),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z5059 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1875,(R Z5650 u124 124),Z1875,Z1875⟩,⟨(R Z2654 u56 56),Z6632,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u1 Z205 1),Z3859,(R Z7796 u64 64),(R u1 Z205 1)⟩,⟨(R Z1302 u93 93),(R (R (R Z5123 u14 14) u56 56) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2054,Z6058,Z2054,Z2054⟩,⟨(R u113 Z2928 113),Z6850,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R (R (R Z5187 u14 14) u56 56) u78 78) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u107 Z2239 107),Z6300,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3185,(R (R Z7157 u64 64) u71 71),Z3185,Z3185⟩⟩,⟨⟨(R u16 Z785 16),(R Z4834 u56 56),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1622 u93 93),(R (R Z5363 u84 84) u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2496 49),(R Z6458 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,(R Z7488 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R Z7671 u88 88),(R u65 Z63 65)⟩,⟨Z1149,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1149,Z1149⟩,⟨(R u109 Z1918 109),(R (R Z5780 u112 112) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z6676 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z3882,(R Z7842 u64 64),Z283⟩,⟨(R Z1330 u28 28),(R (R (R Z5139 u14 14) u78 78) u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2088,(R Z6112 u71 71),Z2088,Z2088⟩,⟨Z2972,(R (R Z6880 u64 64) u118 118),Z2972,Z2972⟩⟩,⟨⟨Z501,(R Z4715 u56 56),Z501,Z501⟩,⟨Z1532,Z5225,Z1532,Z1532⟩,⟨(R u107 Z2277 107),Z6338,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3236 u64 64),(R (R Z7237 u64 64) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4907 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5419 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6488 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R Z7704 u64 64),(R u65 Z116 65)⟩,⟨Z1166,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1166,Z1166⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨Z2815,Z6722,Z2815,Z2815⟩⟩,⟨⟨Z324,(R (R (R Z4126 u14 14) u78 78) u84 84),Z324,Z324⟩,⟨Z1351,(R (R Z5155 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2176,(R (R Z6154 u71 71) u118 118),Z2176,Z2176⟩,⟨(R u43 Z3015 43),Z7003,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4758 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,(R Z5267 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z6376,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3299,Z7402,Z3299,Z3299⟩⟩,⟨⟨Z941,Z4927,Z941,Z941⟩,⟨Z1780,(R Z5487 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z6569,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3550,(R Z7562 u118 118),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R Z7619 u118 118),(R u1 Z18 1)⟩,⟨Z1001,(R Z5016 u112 112),Z1001,Z1001⟩,⟨Z1852,(R Z5614 u124 124),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6608,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z3818,Z7782,Z185⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (R Z5111 u14 14) u56 56) u78 78),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2021,Z6024,Z2021,Z2021⟩,⟨Z2874,(R Z6805 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4160 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1395 92),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2226 107),Z6214,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3134 109),(R (R Z7110 u71 71) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z724,(R Z4791 u84 84),Z724,Z724⟩,⟨Z1604,(R (R Z5337 u84 84) u124 124),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6420,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,Z7456,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7657 u88 88),Z35⟩,⟨(R Z1093 u93 93),(R (R Z5063 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6640 u118 118),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R (R Z7814 u64 64) u118 118),(R u65 Z226 65)⟩,⟨Z1307,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1307,Z1307⟩,⟨Z2062,Z6070,Z2062,Z2062⟩,⟨Z2942,(R Z6855 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4186 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1472,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1472,Z1472⟩,⟨(R u43 Z2243 43),Z6314,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3200,Z7188,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z795 16),(R Z4865 u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1627,(R Z5381 u84 84),Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R Z6464 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,Z7493,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R (R Z7677 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z1153,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1153,Z1153⟩,⟨(R u109 Z1931 109),(R (R Z5854 u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2742,(R Z6688 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z292,Z3886,(R (R Z7850 u64 64) u118 118),Z292⟩,⟨(R u92 Z1336 92),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2097 u112 112),(R Z6120 u71 71),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2989,(R Z6895 u71 71),Z2989,Z2989⟩⟩,⟨⟨(R Z508 u78 78),(R Z4735 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1545 u14 14) u22 22),(R Z5242 u112 112),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u45 Z2306 45),(R Z6346 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3242,(R Z7247 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4911 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1754,(R (R Z5432 u22 22) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6498,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,Z7533,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7714 u118 118),(R u65 Z130 65)⟩,⟨Z1185,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1185,Z1185⟩,⟨Z1980,Z5988,Z1980,Z1980⟩,⟨Z2819,(R (R Z6736 u71 71) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1360,(R (R Z5159 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2199,(R Z6162 u71 71),Z2199,Z2199⟩,⟨(R u107 Z3042 107),Z7020,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4762 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,Z5271,Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3315 u112 112) u124 124),Z7409,(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨Z959,(R Z4957 u22 22),Z959,Z959⟩,⟨(R u43 Z1789 43),(R Z5521 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z6577,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3557,(R Z7570 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,(R Z7632 u64 64),(R u65 Z22 65)⟩,⟨(R Z1014 u28 28),(R Z5024 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1859,Z5626,Z1859,Z1859⟩,⟨Z2626,(R Z6616 u118 118),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),Z3825,(R Z7787 u118 118),(R Z191 u84 84)⟩,⟨Z1255,(R (R Z5115 u14 14) u78 78),Z1255,Z1255⟩,⟨(R Z2044 u71 71),Z6034,(R Z2044 u71 71),(R Z2044 u71 71)⟩,⟨(R (R Z2890 u88 88) u118 118),(R Z6822 u88 88),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R (R Z4168 u14 14) u78 78),(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨(R u92 Z1440 92),(R (R (R Z5179 u14 14) u56 56) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2230 107),Z6222,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R Z7137 u71 71),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z4796 u84 84) u124 124),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1608,(R Z5343 u84 84),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6434 u118 118),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3376,(R Z7460 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7661 u88 88),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z5067 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1884,(R Z5715 u93 93),Z1884,Z1884⟩,⟨(R (R Z2680 u84 84) u124 124),Z6648,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z3873,Z7821,Z247⟩,⟨Z1315,(R (R Z5131 u14 14) u78 78),Z1315,Z1315⟩,⟨(R Z2075 u56 56),Z6084,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2957,Z6869,Z2957,Z2957⟩⟩,⟨⟨Z479,(R Z4307 u84 84),Z479,Z479⟩,⟨Z1488,(R (R Z5197 u84 84) u93 93),Z1488,Z1488⟩,⟨(R u43 Z2247 43),Z6322,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3207,Z7196,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4882,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5399 u56 56) u84 84),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6470 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3469,(R Z7503 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R (R Z7683 u88 88) u118 118),(R u65 Z71 65)⟩,⟨Z1157,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z1157,Z1157⟩,⟨Z1949,Z5956,Z1949,Z1949⟩,⟨(R Z2759 u22 22),(R Z6696 u118 118),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4050 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1343,Z1343⟩,⟨Z2102,(R Z6136 u71 71),Z2102,Z2102⟩,⟨(R Z2993 u124 124),Z6969,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z512,(R Z4747 u56 56),Z512,Z512⟩,⟨Z1563,(R Z5247 u93 93),Z1563,Z1563⟩,⟨(R u45 Z2311 45),(R Z6356 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3255,(R Z7264 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z927,(R (R Z4915 u14 14) u78 78),Z927,Z927⟩,⟨Z1769,(R Z5442 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z6506,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3521,Z7537,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z7769,Z160⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R Z1990 u118 118),Z5998,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2823,Z6759,Z2823,Z2823⟩⟩,⟨⟨Z359,(R (R Z4140 u14 14) u78 78),Z359,Z359⟩,⟨(R Z1381 u28 28),(R (R Z5163 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2204,Z6176,Z2204,Z2204⟩,⟨(R Z3073 u64 64),(R Z7032 u118 118),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4766 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1583,(R Z5288 u56 56),Z1583,Z1583⟩,⟨(R u109 Z2328 109),Z6392,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R Z7426 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z981,(R Z4968 u93 93),Z981,Z981⟩,⟨(R u107 Z1827 107),(R Z5541 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z6586 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,(R Z7587 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7640 u88 88),(R u65 Z26 65)⟩,⟨(R Z1065 u22 22),(R (R Z5048 u112 112) u124 124),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1867,(R (R Z5643 u56 56) u112 112),Z1867,Z1867⟩,⟨(R Z2649 u56 56),Z6624,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R Z7792 u118 118),(R u1 Z195 1)⟩,⟨Z1278,(R (R Z5119 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2049,Z6050,Z2049,Z2049⟩,⟨(R u49 Z2902 49),Z6833,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z4172 u14 14) u78 78) u112 112),(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2235 107),(R Z6232 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3176,(R Z7142 u71 71),Z3176,Z3176⟩⟩,⟨⟨(R Z776 u71 71),Z4819,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1618,(R Z5350 u84 84),Z1618,Z1618⟩,⟨(R u49 Z2491 49),(R Z6446 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3384,Z7477,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R (R Z7666 u64 64) u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z5071 u14 14) u78 78),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨(R u49 Z2687 49),(R Z6658 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3878,(R Z7832 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨Z1325,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2081,Z6096,Z2081,Z2081⟩,⟨Z2962,(R Z6873 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z488,(R (R Z4358 u22 22) u124 124),Z488,Z488⟩,⟨Z1519,(R Z5207 u84 84),Z1519,Z1519⟩,⟨(R u43 Z2251 43),Z6330,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3211,Z7210,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4899 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1664 92),(R (R Z5413 u56 56) u84 84),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2513 113),(R (R Z6478 u88 88) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,(R Z7509 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7697,(R u1 Z91 1)⟩,⟨Z1161,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1161,Z1161⟩,⟨Z1959,Z5970,Z1959,Z1959⟩,⟨Z2807,(R Z6708 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z320,Z4084,Z320,Z320⟩,⟨(R u92 Z1347 92),(R (R Z5151 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6144 u71 71),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2998 u124 124),(R Z6976 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4754 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5257,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2315 109),Z6368,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3262,(R Z7282 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4919 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1775,(R (R Z5463 u22 22) u93 93),Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z6522,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,(R Z7551 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z166,Z3799,Z7773,Z166⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R Z5103 u14 14) u78 78),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z1994 u118 118),Z6008,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2834,Z6784,Z2834,Z2834⟩⟩,⟨⟨Z363,(R (R (R Z4148 u14 14) u78 78) u93 93),Z363,Z363⟩,⟨(R u92 Z1387 92),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2212 43),(R Z6186 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7081 u64 64) u71 71),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4773 u93 93),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1587,(R Z5308 u56 56),Z1587,Z1587⟩,⟨(R u45 Z2332 45),(R Z6398 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3324,(R (R Z7433 u64 64) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z986 u84 84),Z4992,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1837,Z5550,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,(R Z7601 u118 118),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36948 ok36948)
