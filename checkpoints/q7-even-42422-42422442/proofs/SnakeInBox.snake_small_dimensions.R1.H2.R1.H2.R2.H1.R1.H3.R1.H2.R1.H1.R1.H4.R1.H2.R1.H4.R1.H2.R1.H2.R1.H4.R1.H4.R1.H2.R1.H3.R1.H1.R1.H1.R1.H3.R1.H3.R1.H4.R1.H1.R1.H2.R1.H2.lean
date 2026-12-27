import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 8707908131370195288106) (lf 57349)) (node (lf 31338833174537) (lf 8855121781696298680336) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 9298167932724164952142) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 738678308946083848) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7449485351) (lf 9371720692151699734552) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632900) (lf 950362884863918092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 846764700271607820) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 918841536568459288) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819308711) (lf 1008916274136809512) (lf 12819308711) (lf 12819308711)) (node (lf 1810643) (lf 1004396186398179364) (lf 1810643) (lf 1810643)) (node (lf 8523817079) (lf 738678309751390228) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330428896601853558792) (lf 136347495432227) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681079912863791333380) (lf 1135017065582231616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 950362887816708152) (lf 1925283) (lf 1925283)) (node (lf 1720444884563640382) (lf 134151156957264) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3195205) (lf 107763951239216) (lf 1335435)) (node (lf 10994736873683535806474) (lf 900799095143661584) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062962225558880396) (lf 9150666047623862812768) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15772246187) (lf 6494001586253917896712) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3342709) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567661961230) (lf 9371846792941266337816) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 974931) (lf 1004396184921784334) (lf 974931) (lf 974931)) (node (lf 13577312605488510992464) (lf 91268860657676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520417992845) (lf 94568939094056) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524279021593) (lf 1080987063388209192) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389402717) (lf 1071979317867429924) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466033208) (lf 846766900637040676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822186296669536392) (lf 954875276826345507) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5302198343) (lf 1080980466318344256) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1044951124644003900) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 8707746011679214305340) (lf 10000343173)) (node (lf 26941055082509) (lf 8265096187314162008080) (lf 26941055082509) (lf 26941055082509)) (node (lf 999912930287337614) (lf 950349690455752712) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 8707655911099364409352) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446957) (lf 9298113859841822457880) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 8255348851) (lf 7231970430594467725324) (lf 8255348851) (lf 8255348851))) (node (node (lf 1543675923) (lf 138551552344104) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 1116987273641459756) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 1098994318696153126) (lf 1827023) (lf 1827023)) (node (lf 8523833451) (lf 1062942981286101034) (lf 8523833451) (lf 8523833451))) (node (node (lf 10805772432) (lf 1008922875703066708) (lf 10805772432) (lf 10805772432)) (node (lf 99135754527527676485877828) (lf 9371864833728054919240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1098994320709419076) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 1044925280483409956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 129755526299716) (lf 13355786375)) (node (lf 97318390243469) (lf 900803493189976088) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 1071972718918615048) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 1080943082922860560) (lf 5301739535) (lf 5301739535)) (node (lf 1378164161560985618) (lf 954857684640038952) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272277) (lf 14966489108) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 792721504877281294) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108257235077) (lf 109955995164736) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356228145) (lf 9298113870836938735660) (lf 35738356228145) (lf 35738356228145)) (node (lf 942181) (lf 1044957720908464176) (lf 942181) (lf 942181)) (node (lf 14020088513050675216444) (lf 1310770) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348921001831055364) (lf 1117015860944044099) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 9298113888429124780108) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1099008066416705644) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 6936768498711723900970) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3178809) (lf 8560118009296671146032) (lf 548883)) (node (lf 26940786647049) (lf 774698303698042896) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 9372062995410194464846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 87970057682952) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228210727) (lf 954846689523925016) (lf 4228210727) (lf 4228210727)) (node (lf 134704738771141) (lf 1044957718492545036) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144045712696983758) (lf 1062937482385784844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398543) (lf 1080947480969371672) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819161239) (lf 1008918473160097832) (lf 12819161239) (lf 12819161239)) (node (lf 2056415) (lf 950360687451242532) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 87970862743572) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028832560971784) (lf 138549404860480) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112713432342661) (lf 1008918473160097856) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1044957721445335096) (lf 1876069) (lf 1876069)) (node (lf 1148555360443547838) (lf 1099005863165591656) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8707908134668730171440) (lf 1089541)) (node (lf 1417261) (lf 1008885487811166224) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9372063005305799114848) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 6494019600652427411464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9150503878454858579992) (lf 3288702993) (lf 3288702993)) (node (lf 974871) (lf 1004403881503293454) (lf 974871) (lf 974871)) (node (lf 13577312605488242360368) (lf 8560054939110678544396) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97317584773263) (lf 112155286634531) (lf 97317584773263) (lf 97317584773263)) (node (lf 2039993) (lf 1117024657037197352) (lf 2039993) (lf 2039993)) (node (lf 761941) (lf 1004396186532397094) (lf 761941) (lf 761941)) (node (lf 136905641238713) (lf 91270202933286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 1117004865827602467) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 1080987063388209216) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 1071972722408276028) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 792723699739787300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 1071960072789819452) (lf 11074117765)) (node (lf 59926672416781) (lf 9371900831738748370960) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 1004399483054063624) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 101164197019656) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 9298167903037351002136) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002143725928598) (lf 1004399483859370004) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 8781496932788888633356) (lf 2007157) (lf 2007157))) (node (node (lf 945840594210685075) (lf 139651063988264) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1423205656265465900) (lf 9298059827641410191404) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1585320401323098192) (lf 1004410480452206634) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072827) (lf 828759099197292592) (lf 2072827) (lf 2072827))) (node (node (lf 123156108083344) (lf 1080980466318344259) (lf 123156108083344) (lf 123156108083344)) (node (lf 99135754527527676485861384) (lf 9298113886230101524552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 130856044576848) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 127554355527716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 15972810832) (lf 13356032135)) (node (lf 130304812884133) (lf 1008889885857480728) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 14966390792) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 639588118269378572) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 1134996725959720976) (lf 5301723143) (lf 5301723143)) (node (lf 16443187365) (lf 1144008871808172072) (lf 16443187365) (lf 16443187365)) (node (lf 15101272265) (lf 116010289201200) (lf 15101272265) (lf 15101272265)) (node (lf 16443662549) (lf 1098966279539032078) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 112155286855744) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702576) (lf 9371954890327439704108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876611) (lf 1071979318672736304) (lf 876611) (lf 876611)) (node (lf 139104664527069) (lf 1044936279357980728) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1026915284114751620) (lf 1117024662070427760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 15973736558) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326245) (lf 96768432144426) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 8560136023695180660784) (lf 1204357)) (node (lf 57727112224777) (lf 1008885487810969616) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 9298167936022699835476) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235))) (node (node (lf 684626317392527492) (lf 3375473) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600043) (lf 1134990677303099416) (lf 7449600043) (lf 7449600043)) (node (lf 8117540287063797563540) (lf 1071979316256817164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 6272631652368769122316) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398537) (lf 1134990677302861848) (lf 44533509398537) (lf 44533509398537)) (node (lf 135252682408086) (lf 1008919572671741992) (lf 135252682408086) (lf 135252682408086)) (node (lf 1728667) (lf 950363985986175012) (lf 1728667) (lf 1728667)) (node (lf 2023667) (lf 10738630676) (lf 2023667) (lf 2023667))) (node (node (lf 101715631349909) (lf 918844288233209928) (lf 101715631349909) (lf 101715631349909)) (node (lf 125908377247941) (lf 1144026463994478656) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1098994319904112696) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 16375873652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 134152230699056) (lf 4630585349)) (node (lf 59926672416811) (lf 1143993478645547024) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920481182758551622) (lf 9372081028500401651824) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 110016382146554406048989228) (lf 8560054936911655288840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 8265069170114444247064) (lf 7583703081) (lf 7583703081)) (node (lf 1777863) (lf 78070896263182) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 6936768482219049484300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97317584773257) (lf 123156241842216) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819194011) (lf 1144050653250650152) (lf 12819194011) (lf 12819194011)) (node (lf 15101305045) (lf 950360687585460262) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521802424) (lf 11141382182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 156136825651220) (lf 1144026468625399884) (lf 156136825651220) (lf 156136825651220)) (node (lf 8486430125394151096454) (lf 1117024657037197376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 14966816828) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 6936804524210208047140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 127555966140476) (lf 13221798021)) (node (lf 59927477723149) (lf 9150666003643397701648) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412361) (lf 950362884595482632) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 103363220307976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 89619861667856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16107577516) (lf 9372026936926361485336) (lf 16107577516) (lf 16107577516)) (node (lf 8120901717) (lf 950367283447365652) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867109) (lf 107761535320076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677893637) (lf 107213926957100) (lf 1677893637) (lf 1677893637)) (node (lf 16980091053) (lf 9371864818334892130348) (lf 16980091053) (lf 16980091053)) (node (lf 123709890961569) (lf 14966669354) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056435) (lf 1044931881311469616) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1117009263874179139) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 9298239987019668127816) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1062977069569114216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 792724799251415078) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 1143997876691861528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 122606285062156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735787) (lf 720657313635139596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79174434898054) (lf 1143993478645571600) (lf 79174434898054) (lf 79174434898054)) (node (lf 16443220117) (lf 116553870213160) (lf 16443220117) (lf 16443220117)) (node (lf 14564270233) (lf 14966587472) (lf 14564270233) (lf 14564270233)) (node (lf 16712114405) (lf 96766553096206) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 116559171977280) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 9372062976718496792620) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 122607894986802) (lf 1990885) (lf 1990885)) (node (lf 1139548161054572732) (lf 1062952876890751036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 126455045701766) (lf 1135043458626453624) (lf 126455045701766) (lf 126455045701766)) (node (lf 8634004080183119200394) (lf 9298276018015710412876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 6936606350433440595976) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162411) (lf 8707709972986590625834) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 104465416306736) (lf 1204359)) (node (lf 57728185999369) (lf 1143993478645350416) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 9372026969911710318676) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 7231862342004387381256) (lf 16846282987) (lf 16846282987))) (node (node (lf 900803498022609030) (lf 3178869) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449403407) (lf 8265042148516679974936) (lf 7449403407) (lf 7449403407)) (node (lf 729159) (lf 950340894765252622) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 8560027917512914272268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389090457605750796) (lf 1143997876691820568) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515577) (lf 1080980466318344232) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 1044957720103157796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 1044916484390387732) (lf 2039929) (lf 2039929))) (node (node (lf 119309428072601) (lf 1117002671837872200) (lf 119309428072601) (lf 119309428072601)) (node (lf 8412634141899923931268) (lf 1117005965339246656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 950367286131720252) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 91270471270436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 103366441533496) (lf 2483200005)) (node (lf 33538124898317) (lf 9150503874056812068880) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920480632667160590) (lf 950337595827666952) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057873101) (lf 6936768480020026228744) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3020038157) (lf 3391869) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605737) (lf 9371873814539030609944) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023635) (lf 1098994317085540366) (lf 2023635) (lf 2023635)) (node (lf 132507124990128) (lf 8781442889593360089100) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 792721505079378060) (lf 136352529055784) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 137451705696410) (lf 927836086473326636) (lf 137451705696410) (lf 137451705696410)) (node (lf 16980353237) (lf 1044957720237375526) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 846770199171924010) (lf 2056315) (lf 2056315))) (node (node (lf 19193643022) (lf 1117005970372755534) (lf 19193643022) (lf 19193643022)) (node (lf 57729796874309) (lf 1144050653250650176) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 116011630723140) (lf 7449927719) (lf 7449927719)) (node (lf 3227925) (lf 8781496945983028166692) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 134153036005436) (lf 2617319431)) (node (lf 103915460059301) (lf 9372062961325334003728) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 1044951121154342920) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 1044909887320621064) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 79169334018064) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131953275011216) (lf 94562295316520) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510288921) (lf 1062972117538930708) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250681444) (lf 127552744914956) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876947) (lf 1135001675037114412) (lf 10268876947) (lf 10268876947)) (node (lf 8523358271) (lf 9298086849239174463532) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 1004403883784994864) (lf 123709958095008) (lf 123709958095008)) (node (lf 68727732019261) (lf 11812470832) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 9372081006510169096264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 15571083368) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440927) (lf 103365233573926) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259883) (lf 8264916047727113371672) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 1004396184787566604) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 765699906978791436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113259362508934) (lf 774708756306296856) (lf 113259362508934) (lf 113259362508934)) (node (lf 134153036562580) (lf 138546787123240) (lf 134153036562580) (lf 134153036562580)) (node (lf 1007699) (lf 1728672) (lf 1007699) (lf 1007699)) (node (lf 16980549845) (lf 1071934784022380558) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237127) (lf 131948912050211) (lf 1237127) (lf 1237127)) (node (lf 1613893) (lf 954873077803057216) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 129756532932658) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 13154648132) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 6346364587667236257808) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 8855392031758801862734) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803273) (lf 6936615357632695353352) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 107763548586026) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 127554758180906) (lf 155653)) (node (lf 57728185999399) (lf 9150269686876188377104) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 9371954909019137376334) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465800) (lf 765699906710355976) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 84122371432583) (lf 3342697) (lf 84122371432583) (lf 84122371432583)) (node (lf 4228259855) (lf 900803493190172696) (lf 4228259855) (lf 4228259855)) (node (lf 102762089264516544363790356) (lf 1004406080392364044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796814) (lf 855771899526365196) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898509) (lf 927848735823216664) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819308695) (lf 1135017065582231592) (lf 12819308695) (lf 12819308695)) (node (lf 1810635) (lf 950356289404665892) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 747685509006147604) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573011789929414664) (lf 136350381572160) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115941660810297348) (lf 1144024264971190336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1004406083345154104) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529086) (lf 1310800) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1044931877553176624) (lf 1597579)) (node (lf 11611234443) (lf 918813493921579024) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464460) (lf 9298240000213807661152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661928462) (lf 7822338305145354944536) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 679959) (lf 1004399483456716814) (lf 679959) (lf 679959)) (node (lf 13577312605488510992432) (lf 6494019602851450667020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 97316511015053) (lf 107213926793256) (lf 97316511015053) (lf 97316511015053)) (node (lf 1405189058732695576) (lf 1117015860944044072) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 794717) (lf 1098994318561935396) (lf 794717) (lf 794717)) (node (lf 13872496543862660726840) (lf 90170691551268) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576584) (lf 954875282128011340) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 98531217785703672605851654) (lf 1117009263874179136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1044957721713770556) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 8707628904894762926116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 107764756545596) (lf 11074084997)) (node (lf 59926672416805) (lf 8855391997673941401616) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998050958) (lf 1004392885984198664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091621) (lf 96766150443016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 9371900836136794882072) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023623) (lf 950350790772703252) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 846753701128798220) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 139646432772131) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311917) (lf 1135001672419377196) (lf 68723839311917) (lf 68723839311917)) (node (lf 2089183) (lf 14161330214) (lf 2089183) (lf 2089183)) (node (lf 17114833147) (lf 1098971778305130538) (lf 17114833147) (lf 17114833147))) (node (node (lf 15033704600) (lf 1008922871206674499) (lf 15033704600) (lf 15033704600)) (node (lf 99135164195684672269221896) (lf 8265096218100487585864) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 14161576004) (lf 16577847527) (lf 16577847527)) (node (lf 3424537) (lf 1062939679261327396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 134153572876356) (lf 11208351879)) (node (lf 130304007577765) (lf 918817891967893528) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 1071979315988381704) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 720654015100207116) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 1116982327450206224) (lf 5301739535) (lf 5301739535)) (node (lf 12685090981) (lf 1008900880973791272) (lf 12685090981) (lf 12685090981)) (node (lf 14564368585) (lf 116009483894820) (lf 14564368585) (lf 14564368585)) (node (lf 16712114419) (lf 828750301896310798) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295441557) (lf 109964249595968) (lf 14295441557) (lf 14295441557)) (node (lf 35738222010417) (lf 9371900847131911159852) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 1062965522348212272) (lf 876647) (lf 876647)) (node (lf 14020088513050138345532) (lf 846777895753318456) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10773348923200854310916) (lf 1117015865977405536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181279307) (lf 9371900864724097204300) (lf 7181279307) (lf 7181279307)) (node (lf 66527500509225) (lf 15839420524) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 792726998274670634) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 101166881374256) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 79169132494864) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 9372081009808703979598) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742795) (lf 1044923083607834632) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (node (lf 2886000655) (lf 1008889885857677336) (lf 2886000655) (lf 2886000655)) (node (lf 119311307415701) (lf 1062965519932293132) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 1071944681640542220) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 1080971123154092056) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577454247) (lf 1117004865827602472) (lf 16577454247) (lf 16577454247)) (node (lf 1826971) (lf 1004403882979688484) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 828750302298963988) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 138551552344128) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 1080976068271767616) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1062965522885083192) (lf 7315726437) (lf 7315726437)) (node (lf 1148555359906676926) (lf 15570567272) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3260743) (lf 127555160834096) (lf 872488965)) (node (lf 26941055131685) (lf 1080943082922835984) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 9372081019704308629600) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 6936741458422261956616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 9298077831044803428376) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557378146326) (lf 950362884998135822) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507192107241) (lf 8707628891700623392780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417976457) (lf 112155286855720) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622809) (lf 1135039055815114792) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 950356289538883622) (lf 8389369933) (lf 8389369933)) (node (lf 136904835801273) (lf 828753601639153702) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4093812749) (lf 1117004865827602499) (lf 4093812749) (lf 4093812749)) (node (lf 15503843527) (lf 1117015860944044096) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 1071979319478042684) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 8560081973902582349860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 12617121852) (lf 13221601413)) (node (lf 33538124849165) (lf 9150593946049359642640) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 122604673712136) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 7231970428395444469768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 91882494649641645356941328) (lf 9371954879332323426328) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777753) (lf 116008409251860) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 103363488743436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 94562295316515) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 7822338316140471222316) (lf 1548461) (lf 1548461)) (node (lf 193520556802136) (lf 1071979318270083114) (lf 193520556802136) (lf 193520556802136)) (node (lf 17114816755) (lf 846773497706807344) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 9150593976835685220424) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 130856849883216) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 129753378816036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1080947480969150488) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1004380791624548364) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735147) (lf 8559928838321111941132) (lf 8523735147) (lf 8523735147))) (node (node (lf 647183) (lf 1134986279256612880) (lf 647183) (lf 647183)) (node (lf 16443187349) (lf 109955995140136) (lf 16443187349) (lf 16443187349)) (node (lf 16711950553) (lf 122607358967856) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028069) (lf 10738581518) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 204823) (lf 112163272884288) (lf 204823) (lf 204823)) (node (lf 1441187619047669808) (lf 9150666019036560490540) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 1098994319367241776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 12349341752) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 1135039060579942512) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 9150666036628746534988) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 16376389748) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 101166478721066) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 8707709976285125509168) (lf 1335429)) (node (lf 31339370061833) (lf 1080943082922639376) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 9371954912317672259668) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 6272631650169745866760) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449436175) (lf 1143997876692058136) (lf 7449436175) (lf 7449436175)) (node (lf 9003002018649834406036) (lf 1098994316951322636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 6493992581253686394892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035244958226898321416) (lf 1134996726496591896) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135252279607446) (lf 1135020364117164072) (lf 135252279607446) (lf 135252279607446)) (node (lf 2056395) (lf 950367284521107492) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 96766955749396) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 927851487487967304) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747289221) (lf 954876376337989696) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 14161477688) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 6494001601647080685604) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 12348489778) (lf 1409392645)) (node (lf 33538124898341) (lf 7822320286348798918672) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322785372643846045710) (lf 9372081032898448162936) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 110016824868412175078228012) (lf 8707628889501600137224) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 8855364980474223640600) (lf 4362477585) (lf 4362477585)) (node (lf 2023641) (lf 1062965520066510862) (lf 2023641) (lf 2023641)) (node (lf 132507124990184) (lf 7231916387398939181068) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6493974569610265067656) (lf 123158389325864) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845889707) (lf 1144052852273938472) (lf 16845889707) (lf 16845889707)) (node (lf 15101305037) (lf 1004403883113906214) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 792727003643379754) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 156136825651212) (lf 954876383787122766) (lf 156136825651212) (lf 156136825651212)) (node (lf 1646665) (lf 1135039055815114816) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1071979319612260414) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 846766895268331556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 8781713131959281877052) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 9298239956233342550032) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 1004406080123928584) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 882780299124572168) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 107212047712272) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131953275011216) (lf 9298275989428408090648) (lf 131953275011216) (lf 131953275011216)) (node (lf 5973385241) (lf 116008409497620) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867093) (lf 1062926485121794060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704458261) (lf 927848737165393964) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 7822347323339725979692) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 116010288300080) (lf 123709958095064) (lf 123709958095064)) (node (lf 2056427) (lf 1062946279820984368) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1117009268907638868) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258756) (lf 9372026963314640552008) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500755017) (lf 1062977070374420584) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522845) (lf 8560081975002093977638) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 774702703086764056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 950349690724188172) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 81373255860236) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927820697673220230) (lf 1144021517400522768) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16443023509) (lf 123151745286184) (lf 16443023509) (lf 16443023509)) (node (lf 16711884953) (lf 127558315409512) (lf 16711884953) (lf 16711884953)) (node (lf 16712114389) (lf 103363622961166) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 116561319460928) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 116011093688370) (lf 1876163) (lf 1876163)) (node (lf 1139548160517701820) (lf 12617777212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 26940786663461) (lf 1144050657881211000) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 7231754255613330292744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244331) (lf 103365502009386) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 882802289357127728) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 774698305040252944) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 130306960629901) (lf 9298276022413756923988) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 8560027915313891016712) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803498022609028) (lf 3195253) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449600015) (lf 8855337958876459368472) (lf 7449600015) (lf 7449600015)) (node (lf 974937) (lf 122606285078542) (lf 974937) (lf 974937)) (node (lf 62129722695729) (lf 8707601870102859120652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605750792) (lf 1144003925751349272) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953443865) (lf 1117009263874179112) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 1062930883168305172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 1135017070347386952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412670170696942895236) (lf 1135020364117164096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1004410481660166204) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 6494019616045590200356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 104465953177656) (lf 4630683653)) (node (lf 59927477723179) (lf 9371864802941729341456) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 1004380791356112904) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 7231916385199915925512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167521805) (lf 3416479) (lf 5167521805) (lf 5167521805)) (node (lf 26941055115281) (lf 8265096191712208519192) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728663) (lf 14161133582) (lf 1728663) (lf 1728663)) (node (lf 132507124957360) (lf 96766418878476) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 792721505079378056) (lf 138546786926627) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1126004373065121946) (lf 954857684640202796) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980353229) (lf 1062965521677123622) (lf 16980353229) (lf 16980353229)) (node (lf 8523849851) (lf 882798996190953514) (lf 8523849851) (lf 8523849851))) (node (node (lf 157234323701774) (lf 1135020368882270286) (lf 157234323701774) (lf 157234323701774)) (node (lf 44535120437257) (lf 1144052852273938496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1062965523690389572) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 103365099356196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 13153992772) (lf 9597689991)) (node (lf 95119232770189) (lf 9372080975723843518480) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1044957718224109576) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368015970476) (lf 9127460872) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891648401540) (lf 107212047908880) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 168228701880338) (lf 900814488306286632) (lf 168228701880338) (lf 168228701880338)) (node (lf 8120901705) (lf 1071972719723921428) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 129751768203276) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108257235091) (lf 1135014320024813612) (lf 117108257235091) (lf 117108257235091)) (node (lf 1040447) (lf 8265096202707324796972) (lf 1040447) (lf 1040447)) (node (lf 123709958062240) (lf 950362887279837232) (lf 123709958062240) (lf 123709958062240)) (node (lf 68727329366077) (lf 101165807632434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773096719422698307588) (lf 1080987068958376032) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874296258696) (lf 8265096220299510841420) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500738601) (lf 1071986467847127148) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473695) (lf 107763280150566) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288686607) (lf 8855211858086892765208) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 950356287794053132) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 792721504743063564) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113259295359110) (lf 89620398735384) (lf 113259295359110) (lf 113259295359110)) (node (lf 134152767963284) (lf 139646432968744) (lf 134152767963284) (lf 134152767963284)) (node (lf 1007691) (lf 1826976) (lf 1007691) (lf 1007691)) (node (lf 16443547861) (lf 9530114062) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 131952334995520) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1008916274136809536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 130856849883186) (lf 1892547) (lf 1892547)) (node (lf 1720444884832141422) (lf 127554087092304) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 31339370061863) (lf 684626312492679184) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 9150539936938691559502) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 78074452492296) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211569) (lf 1044928579018293290) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 129753781469226) (lf 90119)) (node (lf 57727112241161) (lf 9297843639466133225488) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 9150666037728258162766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621449416) (lf 87970057437192) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600049) (lf 918817891968090136) (lf 7449600049) (lf 7449600049)) (node (lf 102762974726248130400632852) (lf 950367282910494732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 87970326118412) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26939175854089) (lf 954870333587488792) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416508055) (lf 1144024264971190312) (lf 12416508055) (lf 12416508055)) (node (lf 2056413) (lf 1004399484933111844) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 765699907515662356) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988180) (lf 136347495456832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115943859833552900) (lf 927853678659469376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 950367285863284792) (lf 1990819) (lf 1990819)) (node (lf 140204310388927) (lf 1062977066146562152) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1071953475720052784) (lf 1597587)) (node (lf 15772000427) (lf 927820693310537744) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 9372026976508780085344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 8265060162915189489688) (lf 1450033) (lf 1450033)) (node (lf 974919) (lf 116008006598670) (lf 974919) (lf 974919)) (node (lf 111225344864161882050265136) (lf 6936741460621285212172) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88520417992841) (lf 10939269160) (lf 88520417992841) (lf 88520417992841)) (node (lf 1405189058262794264) (lf 1135030259721961512) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6241820749) (lf 14161313828) (lf 6241820749) (lf 6241820749)) (node (lf 13872496542763149099064) (lf 1062939682751217700) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161560200) (lf 954875276826345539) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13893181639) (lf 1135023662652096576) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 1062965523153518652) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 93469494558756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 1044938474622943292) (lf 13221568645)) (node (lf 33538393350157) (lf 9150539902853831098384) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071978770998018190) (lf 1004393985495842824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057823949) (lf 6936804508817045258248) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446953) (lf 8855446045267516456984) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630359) (lf 1004396185324437524) (lf 1630359) (lf 1630359)) (node (lf 8255332403) (lf 8560136003903971360780) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422740499) (lf 139648916504616) (lf 3422740499) (lf 3422740499)) (node (lf 8389140541) (lf 1144008871808335916) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 14966636582) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 11409817642) (lf 16980599027) (lf 16980599027))) (node (node (lf 15033704592) (lf 1008922877850550356) (lf 15033704592) (lf 15033704592)) (node (lf 99135754527523827993837576) (lf 8855392028460266979400) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 129757338239056) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 11006509092) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 15570108496) (lf 13355835527)) (node (lf 130304007577741) (lf 927825091356852248) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 1098994316682887176) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 6051171644292049518604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 122891) (lf 1116999919636250640) (lf 122891) (lf 122891)) (node (lf 16443220153) (lf 1116987273641295912) (lf 16443220153) (lf 16443220153)) (node (lf 16711885013) (lf 122606687879206) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 87970460336142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 112155286831139) (lf 14295408773) (lf 14295408773)) (node (lf 11806208975238779568176) (lf 9150593961442522431532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 1062972119417978928) (lf 942183) (lf 942183)) (node (lf 14020088509751603462204) (lf 882806692772347960) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820872) (lf 15839518828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 8560081977201117233194) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 7231970450385677025328) (lf 1106053)) (node (lf 31338833158153) (lf 918813493921382416) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 8855446078252865290324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 1098966279136378888) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 3342701) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449436199) (lf 1080947480969347096) (lf 7449436199) (lf 7449436199)) (node (lf 134704470204565) (lf 1062972117002059788) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1098966279404814348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 1116982327987077144) (lf 44531361882121) (lf 44531361882121)) (node (lf 104465954029718) (lf 1135019264605519912) (lf 104465954029718) (lf 104465954029718)) (node (lf 1728715) (lf 950362886474530852) (lf 1728715) (lf 1728715)) (node (lf 2040055) (lf 1044923084413141012) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929289) (lf 139648916504640) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111478853765) (lf 1117004865827602496) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1071972722139840568) (lf 7852597349) (lf 7852597349)) (node (lf 1148553160883421374) (lf 1071986464424575084) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 129754184122416) (lf 1409359877)) (node (lf 33538393350187) (lf 1116971880478670864) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028197556295) (lf 9298276037806919712880) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 7231889363602151653384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 4362477609) (lf 9371864807339775852568) (lf 4362477609) (lf 4362477609)) (node (lf 1777875) (lf 1004406080526581774) (lf 1777875) (lf 1777875)) (node (lf 132507192107185) (lf 93467883945996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316510998665) (lf 116553870016547) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 1144046255204073512) (lf 16711622809) (lf 16711622809)) (node (lf 761933) (lf 1004399485067329574) (lf 761933) (lf 761933)) (node (lf 1121531563521933528) (lf 91270203179046) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 156134677839884) (lf 1117004870861127756) (lf 156134677839884) (lf 156134677839884)) (node (lf 13893165191) (lf 1135030259721961536) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 1098994320172548156) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 8707655926492527198244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 8707908141265799938108) (lf 11074183301)) (node (lf 59927477723173) (lf 9298167898639304491024) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434573) (lf 950360685572194312) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 8560136001704948105224) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 9150666008041444212760) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 950360686377500692) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 882782498147827724) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677893651) (lf 94568939257900) (lf 1677893651) (lf 1677893651)) (node (lf 2072765) (lf 8265060173910305767468) (lf 2072765) (lf 2072765)) (node (lf 193520556802128) (lf 1099000916034355242) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114816747) (lf 882802294725836848) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 1117009263874179107) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 9298167929425630068808) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 680016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 6494019617145101828134) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3490145) (lf 130857453863016) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1116976278524985368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843385361) (lf 950340894631034892) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735143) (lf 8781289767206029213708) (lf 8523735143) (lf 8523735143))) (node (node (lf 113809185431691) (lf 1135014318145765392) (lf 113809185431691) (lf 113809185431691)) (node (lf 12684927125) (lf 112155286831144) (lf 12684927125) (lf 12684927125)) (node (lf 15101272217) (lf 116011094507580) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028053) (lf 792711605111881742) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 188435) (lf 113260637044800) (lf 188435) (lf 188435)) (node (lf 1441187618913452080) (lf 9298239971626505338924) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 14161412144) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 882808891795603516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10847144904496058220550) (lf 1144046259834699888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 9298239989218691383372) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205353373736) (lf 720652915320127496) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227943) (lf 846770193803214890) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8781496952580097933360) (lf 1597573)) (node (lf 57728186064937) (lf 1116971880478474256) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 9150666041026793046100) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 6493992579054663139336) (lf 15906726091) (lf 15906726091))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228177935) (lf 7527172385566955733016) (lf 4228177935) (lf 4228177935)) (node (lf 9002984002601856041108) (lf 14161117196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 6936714439023520940044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389073414974177288) (lf 1134990677303123992) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107989974287171734) (lf 1144027563506122792) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1663131) (lf 116009483239460) (lf 1663131) (lf 1663131)) (node (lf 2089207) (lf 103364025614356) (lf 2089207) (lf 2089207))) (node (node (lf 119307280490633) (lf 954873085252239432) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172896167502018) (lf 1008919572671742016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 14966784056) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 747687703466000420) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 12616958002) (lf 2483134469)) (node (lf 24741897609229) (lf 9150485859658302554128) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758551566) (lf 122608163643452) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 110016824881924623227781164) (lf 93467615510536) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 9150512885654113337368) (lf 7583834161) (lf 7583834161)) (node (lf 1777815) (lf 1071972719321268238) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587504) (lf 8560081960708442816524) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 720655664502898824) (lf 131948911853603) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 104466222497946) (lf 900814488306450476) (lf 104466222497946) (lf 104466222497946)) (node (lf 16980386013) (lf 950362886608748582) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 93469226188842) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 19193315342) (lf 1008919579315667022) (lf 19193315342) (lf 19193315342)) (node (lf 44535120453701) (lf 1144046255204073536) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 14161526846) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8560136017098110894116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3539285) (lf 129754989428796) (lf 1105927)) (node (lf 97318390292621) (lf 9372026932528314974224) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523123217) (lf 950363984107126792) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167116) (lf 8707745983091911983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046280383705464964) (lf 79169132453904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131953275011216) (lf 9372062965723380514840) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510288969) (lf 1044951121959649300) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 9395896332) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5704425477) (lf 1116987276527599660) (lf 5704425477) (lf 5704425477)) (node (lf 532543) (lf 8265069181109560524844) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 122607358066736) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072701) (lf 1071953479075741744) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 972888033719779464) (lf 9298276015816687157320) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500754985) (lf 1071984268823871592) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359007) (lf 96768163708966) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 7379472332187444281368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1004392886252634124) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 738678309214519308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927820697673220230) (lf 83565568352280) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103366442385556) (lf 131948912050216) (lf 103366442385556) (lf 103366442385556)) (node (lf 761931) (lf 129756533358700) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 107761669537806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253527) (lf 123156241842240) (lf 1253527) (lf 1253527)) (node (lf 1630403) (lf 918844280247222336) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 127557509644338) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 12751994942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338833174565) (lf 1144052856904466556) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 9372081008709192351820) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803301) (lf 8707493781512778776584) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260715) (lf 882798990822244394) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8560172052492199690288) (lf 1597575)) (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 9372062998708729348180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 11142112670088564097038) (lf 9150485864056349065240) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 729111) (lf 950349690858405902) (lf 729111) (lf 729111)) (node (lf 62129722499121) (lf 90169349013516) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389090457605734408) (lf 1143997876692082712) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524816023593) (lf 1135023662652096552) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 1062972118612672548) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 765702107344224292) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969714099905612644488) (lf 1144024269602144328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670172895966150788) (lf 1144027563506122816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 116011093852220) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 6936741473815424745508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 882806687403638840) (lf 4630814725)) (node (lf 59926403964941) (lf 9150512881256066826256) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 950340894362599432) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 792708306576998408) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672361) (lf 8855392002071987912728) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827015) (lf 14966439950) (lf 1827015) (lf 1827015)) (node (lf 132506990739632) (lf 9395650572) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 792721505079361672) (lf 138549404860456) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 137451571331226) (lf 1008900880973955116) (lf 137451571331226) (lf 137451571331226)) (node (lf 1135030266232471756) (lf 1071972720931880998) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8389615723) (lf 93469226434602) (lf 8389615723) (lf 8389615723))) (node (node (lf 157234323701774) (lf 1144027568137027662) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729259970569) (lf 7822338331533634011208) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8560172045895129923620) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 8707908145663846449220) (lf 10134560903)) (node (lf 130303739125925) (lf 774702701744554008) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 1062965519663857672) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 127552476479496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 927848735286345744) (lf 1171471) (lf 1171471)) (node (lf 168232929878050) (lf 918828887084204072) (lf 168232929878050) (lf 168232929878050)) (node (lf 5973286937) (lf 1098994317488193556) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798484) (lf 134149814779916) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 109955995140131) (lf 14295408787) (lf 14295408787)) (node (lf 2089151) (lf 8855392013067104190508) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 1004406082808283184) (lf 843877) (lf 843877)) (node (lf 14020088513050675347548) (lf 10738073650) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348923201055662114) (lf 1117015860944044067) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1044953874296242312) (lf 8855392030659290234956) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642313) (lf 1071986468652433516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 1044926379995037734) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485355) (lf 9150359763266782461976) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 1004399483322499084) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 87970325872652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 107212584779800) (lf 1187857) (lf 1187857)) (node (lf 134153036398740) (lf 918844280247222312) (lf 134153036398740) (lf 134153036398740)) (node (lf 1558312547454173258) (lf 950350791846445092) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9298276040563618513108) (lf 130851414065166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759301641) (lf 131948912074816) (lf 31337759301641) (lf 31337759301641)) (node (lf 46734143692805) (lf 1080973869248479296) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 1728562) (lf 1990891) (lf 1990891)) (node (lf 1720444884832141374) (lf 129753110380624) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 26940786663433) (lf 7822104113566684741648) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 9298113889528636407886) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 720657313366704136) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244337) (lf 1062942977796210730) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 134151828045866) (lf 155655)) (node (lf 31339370061861) (lf 9371630615761105649680) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827885064449117683724) (lf 9298276019115222040654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 828750301493657608) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370119) (lf 3195245) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449485327) (lf 927825091357048856) (lf 7449485327) (lf 7449485327)) (node (lf 102762974726246480931749908) (lf 116007872626700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788341966) (lf 1044923083876270092) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898505) (lf 1080947480969109528) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577405095) (lf 954875276826345512) (lf 16577405095) (lf 16577405095)) (node (lf 1810587) (lf 116009482993700) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 792721505279934484) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573028832560988168) (lf 136352529055808) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 954875276826345536) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1044951124375568440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443678942) (lf 1071984265401319528) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 11811815472) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 954842291477413904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472097415308) (lf 9298276029010826690656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930637) (lf 91268592222216) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 8855355973274968883224) (lf 4362477613) (lf 4362477613)) (node (lf 581655) (lf 122605076365326) (lf 581655) (lf 581655)) (node (lf 13577312605488510795824) (lf 765688907835981836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 97316511015049) (lf 13086752808) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515673) (lf 1144037459110920232) (lf 1515673) (lf 1515673)) (node (lf 8389369941) (lf 14966620196) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 11007164452) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269907) (lf 954875284275494988) (lf 1269907) (lf 1269907)) (node (lf 15503794375) (lf 1144030862041055296) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 1062972120223285308) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 6936768495413189017636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 1062952873400860732) (lf 10000375941)) (node (lf 59927477755949) (lf 9298113855443775946768) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092016033906830) (lf 1004396184519131144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 8560117987306438590472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695639569) (lf 9150593950447406153752) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023575) (lf 950356288330924052) (lf 2023575) (lf 2023575)) (node (lf 1126035163149394130) (lf 8707709956493916209164) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10403094675) (lf 139646432993320) (lf 10403094675) (lf 10403094675)) (node (lf 8389107757) (lf 8265042159511796252716) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098192) (lf 1004399485335765034) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16980599019) (lf 96767761072176) (lf 16980599019) (lf 16980599019))) (node (node (lf 123156108083344) (lf 1080980466318344227) (lf 123156108083344) (lf 123156108083344)) (node (lf 99135754527527676485877768) (lf 9150539933640156676168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 130849266360400) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 8707908128071660404772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 15838576720) (lf 11208417415)) (node (lf 103915460010125) (lf 954846689523728408) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 14161084424) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 6936615359831718608908) (lf 8523751535) (lf 8523751535))) (node (node (lf 122887) (lf 1134986279256350736) (lf 122887) (lf 122887)) (node (lf 12416491669) (lf 1135001672419213352) (lf 12416491669) (lf 12416491669)) (node (lf 14564368537) (lf 122606956314666) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 1071944681774759950) (lf 16980549875) (lf 16980549875))) (node (node (lf 954846693886673028) (lf 112161125400640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441187619047702584) (lf 9298167914032467279916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 1071972721602969648) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 101165807829048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15369347237) (lf 1144037463741677664) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 9298167931624653324364) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820840) (lf 1099009165123027054) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309861) (lf 8707655929791062081578) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 846773492338098224) (lf 1138821)) (node (lf 57728185999397) (lf 954842291477217296) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 9150593983432754987092) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 10738532360) (lf 7181262891) (lf 7181262891))) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228210703) (lf 1116976278525181976) (lf 4228210703) (lf 4228210703)) (node (lf 9003002018649834406084) (lf 1071972719187050508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 10738565132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398541) (lf 1116999920173121560) (lf 44533509398541) (lf 44533509398541)) (node (lf 135252682408102) (lf 1144026463994478632) (lf 135252682408102) (lf 135252682408102)) (node (lf 2056403) (lf 1004406082002976804) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 1098966279941685268) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954912905) (lf 139651063988288) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907571875973) (lf 1135019264605519936) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 1071979319209607224) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 15839002732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 130853695766576) (lf 2483101701)) (node (lf 26941055131661) (lf 1134986279256588304) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556239) (lf 9372063014101892137072) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824881924623630630956) (lf 765686708812726280) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 7822347312344609701912) (lf 3288670225) (lf 3288670225)) (node (lf 1827033) (lf 1004407180038225934) (lf 1827033) (lf 1827033)) (node (lf 132507192074417) (lf 6789194529629104635916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97317584773261) (lf 116553870237736) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819341483) (lf 1135043453861691432) (lf 12819341483) (lf 12819341483)) (node (lf 1024093) (lf 116009617211430) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933496) (lf 1098969579281874982) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 156136825323532) (lf 1135019269370642508) (lf 156136825323532) (lf 156136825323532)) (node (lf 15503777927) (lf 1144037459110920256) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 14161510460) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 96768029491236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 8781695117560772362300) (lf 13221666949)) (node (lf 59926403915789) (lf 9371954874934276915216) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523155985) (lf 1004403881100640264) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 8707709954294892953608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 113262784528419) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879678096) (lf 9298239960631389061144) (lf 11879678096) (lf 11879678096)) (node (lf 5973385289) (lf 950362885400789012) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 8707745985290935238668) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704425491) (lf 94562496806956) (lf 5704425491) (lf 5704425491)) (node (lf 16980091053) (lf 9298077842039919706156) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 14161362986) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089211) (lf 96767761317936) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1117009266760155220) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 9371954905720602493000) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1826896) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 6789194543922755797030) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 134156257230956) (lf 22541666164743)) (node (lf 8707709976289488486564) (lf 1134990677302902808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192721) (lf 116009215295500) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735119) (lf 78074720927756) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431687) (lf 1143993478645309456) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220133) (lf 113254932676648) (lf 16443220133) (lf 16443220133)) (node (lf 16711885001) (lf 122608164274236) (lf 16711885001) (lf 16711885001)) (node (lf 16980582645) (lf 8781442890692871716878) (lf 16980582645) (lf 16980582645))) (node (node (lf 188423) (lf 113262784528448) (lf 188423) (lf 188423)) (node (lf 1597507) (lf 9298276000423524368428) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 14966718512) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 103364831084604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503515783) (lf 1135043456478969976) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 9372026965513663807564) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 6493884492663606050824) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 8560136020396645777450) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 103365904662576) (lf 1138823)) (node (lf 57727649128457) (lf 1134986279256391696) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 9298239993616737894484) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 6936714436824497684488) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3506545) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600039) (lf 7822320290746845429784) (lf 7449600039) (lf 7449600039)) (node (lf 9003002017000365523092) (lf 14966423564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 738667310071709708) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 82209907429028706310520840) (lf 1135014318682636312) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 135252682260630) (lf 1008922871206674472) (lf 135252682260630) (lf 135252682260630)) (node (lf 2056347) (lf 1044951123033391140) (lf 2056347) (lf 2056347)) (node (lf 2023655) (lf 882786896194338836) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 1080973874818842696) (lf 101715631349897) (lf 101715631349897)) (node (lf 7822338331541218279556) (lf 1080977167783411776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 950363987596787772) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 8560136028093227171896) (lf 4630618117)) (node (lf 59926403964965) (lf 8855355968876922372112) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920481182758518798) (lf 1004379691844468744) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104396091627) (lf 6789194527430081380360) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957189) (lf 3375485) (lf 1140957189) (lf 1140957189)) (node (lf 7583703057) (lf 9298086838244058185752) (lf 7583703057) (lf 7583703057)) (node (lf 1728711) (lf 1071979316391034894) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587504) (lf 8707655913298387664908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 792713258540826760) (lf 131948912074792) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 137451705696426) (lf 918828887084367916) (lf 137451705696426) (lf 137451705696426)) (node (lf 14832804045) (lf 1004406082137194534) (lf 14832804045) (lf 14832804045)) (node (lf 1121530463204868280) (lf 828755800662409258) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 19193643030) (lf 1080977173353726030) (lf 19193643030) (lf 19193643030)) (node (lf 57729259986953) (lf 1135043453861691456) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 14966833214) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 8707709969688055742500) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 130854501072956) (lf 1006706695)) (node (lf 130304007577771) (lf 9298275985030361579536) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 950367282642059272) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 107761266884616) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401546) (lf 89619861864464) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16107577488) (lf 9372080980121890029592) (lf 16107577488) (lf 16107577488)) (node (lf 8120967257) (lf 1062965520469164052) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 8707908114877520871436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10182981044251920580612) (lf 1116999921515298860) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8523358271) (lf 9150512896649229615148) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764448) (lf 950360688256548912) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 68727732084797) (lf 1098975076840013872) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 9372062992111659581512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 1099005866588143720) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 8560118003799113007142) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288686631) (lf 7822194189957278826520) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 1004393985764278284) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 747685508469276684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113259362508938) (lf 83567380332568) (lf 113259362508938) (lf 113259362508938)) (node (lf 134153036562596) (lf 136347495432232) (lf 134153036562596) (lf 134153036562596)) (node (lf 1007709) (lf 1310803) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 1044913185855504398) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237139) (lf 123158389325888) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 927851479636181056) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 127558314950706) (lf 1925351) (lf 1925351)) (node (lf 1139544861982818492) (lf 107762877595716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 22542605918217) (lf 684626310882066448) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8265096221399022469198) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 76974940848136) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309867) (lf 8560172049193664806954) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 8707746005082144538672) (lf 1204363)) (node (lf 3020251147) (lf 9297933711458680799248) (lf 3020251147) (lf 3020251147)) (node (lf 990904631520952460) (lf 9372081013107238862932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846250155) (lf 90169080578056) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567661961254) (lf 9298059816646293913624) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 680007) (lf 1004393985898496014) (lf 680007) (lf 680007)) (node (lf 62129454063665) (lf 6789149493632830849036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023577) (lf 1144030862041055272) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 1071972720797663268) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164280) (lf 792723705108496420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 927853686511222860) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 1008922871206674496) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 122608163618876) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 765702101975515172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 104466221613116) (lf 9463472261)) (node (lf 33538393350181) (lf 9298086833846011674640) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978770998051014) (lf 122606285029384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127639725) (lf 8560081958509419560968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 3539325) (lf 3020005381) (lf 3020005381)) (node (lf 35737416605713) (lf 9150539907251877609496) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023647) (lf 116009215361044) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 101164465455116) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 138546787147816) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 1080958476085624876) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1071979318001647654) (lf 1843423) (lf 1843423)) (node (lf 8523833459) (lf 1044928582776586282) (lf 8523833459) (lf 8523833459))) (node (node (lf 123705863905425) (lf 1008922871206674467) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 9150503904843137646664) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1071972722945146948) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 107763145932836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 127556503011396) (lf 11208302727)) (node (lf 130303739125901) (lf 83567179005976) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1062972116733624328) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 129751499767816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 139279) (lf 1080943082922598416) (lf 139279) (lf 139279)) (node (lf 1378164161560985618) (lf 927836086473162792) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120901657) (lf 14161182740) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250566740) (lf 720657313769357326) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 109962102112320) (lf 10268876933) (lf 10268876933)) (node (lf 35738356260921) (lf 9150539918246993887276) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 950367285326413872) (lf 876645) (lf 876645)) (node (lf 14020088513050675347516) (lf 127554087092274) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 1117015863829921888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1099008065611399276) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 11140726822) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014209030) (lf 3211625) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288653839) (lf 9297933715856727310360) (lf 3288653839) (lf 3288653839)) (node (lf 64327135043605) (lf 950360685840629772) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 828750301762093068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 900827138058944536) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520786580) (lf 927851479636181032) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1827037) (lf 1004393987374891044) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 134149948997646) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 131954482479168) (lf 31337759285257) (lf 31337759285257)) (node (lf 55531042021381) (lf 1117002666804314176) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925315) (lf 1826866) (lf 1925315) (lf 1925315)) (node (lf 1720444884832075838) (lf 130852622024784) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 57727649128487) (lf 8264825971336519286800) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 9150593980134220103758) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 81372987424776) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162419) (lf 11409162282) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p35047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4482905d19502d6482643881b70fbf20743ef52078a661552902cae3240713ac8ae52018e9247c28ffc32922e647f6279915ca3f7145c3b851f98a4613648ca818523ef21a48fac8ab0f8541be313906ea3e71c2c3838586a2a7454c0db51f1869a1dc28f7c33f068a2b9c8f6c5350e921dc28f5c7d5036d47a633c843ea37f46fc3ea51e78e9a1d2c2c351e588f21d2c36351e38fba46c41b451e188ea14dc24951df88ea124a8eec387091d476e40c91d9a2c206e2099c0dd036602d409951d788ea123a8eac86f10d944ae30886ab2255474e0d891d1a2b61f02841c16b229206da04dd0830309026604c800d0135473e29a8770a39b0acc1b451658bea4592887c5bb0b3e443a8e5c49d0a95472637186f10b0d471e15a836aa2e745cc8b78ae8a38b054c8b4c47322d1470e33886750b0d4706279819ea37f230c43251bd8a9621948ddc8c323731f544609096a36f13cc8b151b58a5e45c28b9c6f315c22b643778ae7068a45ca8bbc4d308e645da8d9c86d236321bc40c51af82960bd28d6c4ef0bf21cd28bcd179109946ae43291a9918623028d3c1750621469607f81aea3471d248d0c53b0c921dca8cfc345229546761948310a337219483c519986b606da8b8c35922e1465e2fc86baa32b13642a551938efa2304461881106cd4646333877ea31f14848a5917b1172126c45d918d90ce152a8b5c53f22d5462e15a8368a3130e941ed5187917622e28c2c3c9230721348c0c8bb105d213e455884ea2e70d648b9517f8a5211cc266848522fb429c83c517b8e76452c3be88b922f322ec4625177890a06148bac84d11761f028b9c5290d9245c43778ae6a2e31cec8a588b911761f5c4629097a12e06da8b7c74f0e12150c1ae8788a2db213445d87d6a2d713ac8ac5169890a459e42788ab0f9a06c284dc7610a96426c45c51658e12150c2f785870e9a19c43c3516382ea067a375c6c90ec11b8637086eb0b0d458643787dca2bf0d4c0db515d8e1a1cc28adc8bb0f95456629a8556a2af131c398515590da21bc457515386ce45463ea88c31021453e0ba8715062145362a187090f11452e39d8760a29306c48a3c7d511861f22865c53f2195451629c834515cd450e379914189ca1cc20efc03d03bd44fe29b8387092144f618f84df030d44ee1f7908ca273029c86645c98b96172426451378c3a1a0289ac74f0e2a1e22899c8af10de1f1a898c0a701a144be3ff87e0a25b167c2fe512b8b3e1962873c12301a1036e87387e281af035c00780daa25313bc26451278d62167c2e085fca24b170487450b9896212cc85c51238b761a02890c5310925447e0568226a23b0dc42008384a2370034078482790c6209a20dc4130836146288cc3a707b518be346862ea1e71a3487951178752009a88ac37108fe0e0a889c1cb0b360772317c6090c5d444627184c8a21f1aac2ff50ad809e42b2450c6d90f431e84450472f8e5e12cc39b510d8352442e0d380268f5f22d43d751098afa1a023c7c78f0015441e0d38338a20b16ac32b51038d2a179a880c8a31111226e44d88b510fd43fe1b98419073943f61b8859908fe0e123dcc7b911461ec287dc4e3092543e620a840f0a311ffe45987fea1ef144c21150f58f3a227a879c6090b6a18bc3bbc56b110a22cc439476f8ede14143bb50f186e60e72877c069099143b62dd85fca1d70dc41c286dd113b20943c8c88f11390b7e0a186c303a2207c3c887ff05bd43a603181f0a1cf22d43fd488d8f4222323f5c8b30fd51fb644286308f2b1e543f6487b8ad61e8443d46158c26185428c50e58b0e009c0f78587004e1c5c0bc8314884f074c87181e90ada15bc21350e3801a003c0f88577044d438630b8226a1bf050c16d476b8ed6195a3ccc799100543761b980510b620e6286dc37300a216c41cd47bd82ae1e763ce87bc8fe322cc3f8442783e2005c1134421884e140c21050d987d6108a86bc4f107b51ece43187b2a1ab228c41150d383a601442d881e8a1a322243f2c8a30fc9433e2cb803903c521d63ca88750ad5433630e8226a19714c432fc4e10aa9196e32d856f0cbd43263da90c791861f52862c5a30bf503e625587d91156216207bc0f7002e03e2861cb2b16521b4c58c50c18b0e19dc32c50bf8b8e184434450bd8e021c8c85dc36b115222ac40a50b98a7e1e1c289843ea16f225441946058a7e13a42aa46038c0a15b43014e1b83fe07cc70d50938a7e424a85ac541211d42ce053825501a142c630e86828c3f187c11350af867a0f763a987510b0d0f5e1ee84b107ad42b61b9848d0b5a0e7230dc61b0c321462855c4f1034142a627881a2a14f219c2f6c8bb109917ae2f6855d0bd542962948483214706bc850c84f11561f3284fc523035e152484ec7cb213722ec433484387c210123d1c7a310854266274853f211a140c2a9509789521df284ac541074a424e1f38440a12314fc847c3a5088942361d2853f0881422e29f85330aa542263a48774a10f0f9c20e46879c4238dc1018e3e8d0b1a1c2bb8684a10b061c841c7d511861efa840c32b09e6068a83fc77d108f1f7443788ca834b069425a819a866f208445a8846866b0cdc28b8334a0fb18f43278586a0f718fc32885868d271a4c347904ca0f3133428e854aa0ef13642a35075814a02a428c50738396077a838c04701a5) (ReplayFast.packedGroup 6 0x2ba2449c8951125455e25a9156a51f14ec324876ca51b1c2c2f7872ca51314ec3b652698716123a915d2290f8622ac434921aa45306140c3814b02a601dc59d8b3521f711d429c86f921f54876156835706d5483e279832b0e1a1bbc17c82f7241e1cca8d9c6ed243945ee408836aa2df134c91a514f88ea14e491446879fa6086434351358a761dca572c31d15c936d64618811114a1efc1b58723042e061a574d1b3245d2b9e18e881115cb0ab41b54ae191921fe644a87f895b3087419e4a5d82a606c2099cad9251204cc5734a0982d60d548a94921864e453a32fc475245104ce099892122f60cfc934853f22de2b9489a8ae90cbe46d41ac8a5d0d921b4c6da922b15c104ce490917b067e04cc1a9835d15d24a1c32f8a09037e2972945c721061f0c3c45c5289869a45ea943c2b301be4a168ed8368a4e3461c409517ba2f649c2941c73b24d70d6c83f519f89be49aa8bdcad91242467c57383450a5e45ec32f8a5ca503137c297847302a61b4c24291efa4a61c828bdd16f15ca1c041ac917b0d921b4c57091ab82c646aa8cfd16f15ca467c1ac91ef2502297418f903aa33f248429a916f15ca0d4c9408a5d09be0c7c8cf5281924249fe29a927d8a7e13b42a951ef924214d48b78ae506320c9c52e84df233f47bc0b58ae123d61384461919f0f7e061292dc47302a6496a93dc16502ba009a93cc4c509860c4293bc5390ee949d605d81aea4e70f9c28c527195d249be2a1912095c72b8c17d51ab88ea0c9c27382ff15c7434c24a49219242150c571913492432ba456c835712412b8e571835d15d12b8e1a9892095bf148439d91aa924345bc572870115c62b6409989210386148c91781752432219446187d5118206e43c080dd01d619841438adf06d6150418c926d888a130c1d683ab03e20c4a935c18522661c82934d16f15ca13842768ae103362972187c8bb114d0c3618684c7061d499e3e8886f11794996294815302d645da8b9d1730e3941fe83f81b6a4c705d4273819ea4c314142838338a4bf11cc92dc6d30909467e0a5815315c211d437c8492a2430d7489a465fa2de2b941a2819b15c213840b5831f0e020d6439d877d224222ac463419b8a5e137c36991c482672b648cf8a5d033614fc09991ef0cbe2b8292cc1b7246745441b551ef82d645bc572831f09be14a40a9818522ee1f0436488bb0f9647bc0d84adb8a7e2b6a8cfc19b0a7e04cc56dc4ed0aad066e56c916f15ca2b8c917886511861f540cd8a5d124705ac327c355036d066e5718133124205d456d89231412193c1939145033545c60808368a28b0d348a28add80860bd2327d16f15ca48bc43388bb109a1f2c29184d71242052c0d881af067e02ec3a48add064e057c0b18ae108e6193c2424adb95c605d48b78ae515b248bc43388bb11721f2c2918ae7068a06c40a5925b033e139c57086d3233e2ba41ae914e924705d456c892112462b6c0cd8089228b0d3417c914505e92b6e8b78ae5245e2b6c0ba8921067e0c9c0cd82f905ea02248a2c6f703d1248e8b78ae5245e219c45d884d0f96148c26b81331242052c0d8833f0e920c9c0af816315c211cc92c848515ba193e364877505ee193c0f441338a362b648b78ae5026614c429a8ae115ce1344369834522d247140a58a5d02ea13b4193819e82672b6428d916f15ca2b8c26b922f10ce21b443488bb10de22ac3e588190f8604cc504892314ba0c7c0b5913d030a054c570914506da042c0d94923826645bc5728ae315b248bc43388bb0f96146c0ba9171141214ec9194133a2de2b945718ad9245e21a445587c310da21bc40c886711761f2c43288c30faa135c28d892314ba0c7c0b5913d030a01b40a98ae1228a0db415281330369248e8b78ae515c62b64917886711761f2c28d8175124645c657383450362052c92d819f0966139c57086d322e22ba492ec35d0621496e56c8ae7068a45bc5728ae3245e2b6e436886f10320c641aa8366924745bc572922f02ea21a4455883110ce22ec42684d70a36248c29d853915ba2b84239925902960c9c0cf81a509e201b40448adb072e11741bd8f6507921c6c240525988e605d48b78ae5245e219c45d884d09ae120c1bd8adb064e495e04790a88ab314fc2ac52558e3a1dec346875ca4a717b445352518112020c013524f8e0245ea84dc4d70a42426a926c47306f61202925c8a70e4149268d488a4a48f1c3c3898586a36746cc1b552458ee21b24390524191564902921c53f09d2154a920c8690a95206e40e881aa47f2324420c895108148f60a986d322ed48ee0398186a4731be429c8770a46f052c36482f8a24345bc57284df11521f0c39081850d921b4c890847515c148d60a98184a4672b74918c0d701763a3a917c4d7245b148c2a5506b8c4e177483551ab8efa46ac2a5522b8a6248a60b18492a44f136c2ee8722a44b0d6c8c8454789aa11a42a3522388f21462902c5c10bfd47fe0398e08a2e712941e3516f865245cc8b79204a243052c0a9912115c146661ad91b8a2df47fc52e921b23fe29740b5916f15d2219446187d5233148860398182a43f13542358548a43b14e4249521b8a46465290cc8111032230c43787d510da472e8e581b6a42f0d6433382b5242b0da4909c8112423230c3ea88c1036e12a43c0520f8b4a057c0f4520d88ea)) (q (ReplayFast.packedGroup 6 0x230c460877ca2b314fc8ac52d58bc64b42400c8a310014b4e38092d1a2aa1c8a967c70d0dde0ca439851bda37a127424d907ea5971c34959c32b0e694aa637792a5865a1cba94fd2b314354a6e2f1807506f60f228a7c4e7229d490641e882ca3d7032c013512188e6120a53ad2411151253605d81b2873f0e7c29a8189026625348f592a5073e14d429f874916b6138453a834d0ee21b248908a8124ca2d8a53ac39f0a6a47ac5ad84e10996490c099894d254a1d241568a7525364a7a53ac359217a2d542f18a74a54b0c7418d8a7ca53f29f49328b5ea53b1434264527586d6204440a88c311561f5445481b7248b12a43915235a2b6204a918c661216947ae93f839ea28b14d45ad4eaf859e3aba4a6c39f0a6a1d24099894d228a06245a0514594e605ac26f92a50f7e1f043e388c3117621bc3ea87cb115e06dc1a98a730642137c29a853f16b612cc270878916762d142948153248a0cfc0d84b5b8a7e154a4a6c39f0a6a06244a64b4d907a1ed24a6c39f0a6a2d044a684db253925361cf853f129a44845a2494d82660e7c2768b41253e253429a87490e0205d41a68327169a1b2437c871d1676229c239852911762134242814b228a06825a6c77505ee0be40269230968f13b423a84930296477447c8b37143629e6296927491f306fc302439f8e9204cc1cf91eb259623e453c831b02d64b3c3ea88c30f7e1f2491a84cb09ba134c5a38b5b08ea1bb429c91dd169a14b495452cf836e0d649378b68a46b48d40c28b5b029646ce27291b291f34b2c1cf88f9099a136453b8539031123e6099839f23d64b2c93788f915020d343778329063605ac17c814b23f123e638685230e920d642a58b5710ca23e4461834d0dde0ca43ea82f705f206dc026816903d20c4c2b685ab03e21dd400c853902cd4b362949168a5970e7c964c4f30dde1c34963c32b0e614af63778730a55f074c17b52298e121cc28f5c39f0266254459e894d0a4647ac539816b09b246545ab886906a622ac3e1922906321c341a686ef2546069c0d4831105ee0be40bc927b241f01340b351eb929a0e7c1a6920e9b6b118c2348457166e2cd4573d0951671255617b92af05f10e7e9378133073e25545b28ae716d12d561ac8701063a05ac26f8db523d52b9e1ac8701063a2b9c90e88c3102a1f5446091eb115606e43c0849d1152037407586610e462d542f190b5168d49b6402879b8016218c3cd492186ba24824aad2bd12aa49bc5b84955a57a148c1cf835916ae29f4963886511861f5446081b9036e05a425483270f0219844aa4b578a46482a4aac0dd12aa03ac5ab854124d94b1e2a5907909962d7c8a7c6f9229d43360eb90cca58b167c2c352c382d60612960d0d307ad4afe0d483eb0a314af61cf92bba52204ca8afc6ff0952457c1885291863a0d5494852b98d561dba95bc071030d4aa629c877109260cfc67cc14b03610e7e59e8cf9038607145a084d70a4604cc1cf8b3f0bbe152c432886d118621bc3ea88af25524adc380926f16894aa64a68507069a4aa4391871d06321b243b782f905ee057c918c5ab03d10e7e5a084d70a4604cc1cf926f168a1c042a5886d10de22bc95b85cf0bc62cd404784f107b60f5c25b90d32462083c10c8e1ea46325344a89230a56f1d2494d871c873f148c27f85030a0e14ec29c8b3716760e7c59a92ab10ca230c3ea88c1255244845a292a306a606e43c080dd0cc203ac847d08f167148c61a687490e461c842e786c907b61dbc26183a70c8618dc363858699f333e491852b588e6052c24252b3966e035c05d84651d0948c650d813324622cfc16c82c71eb148c63a49231069a4682918ca1b24622cda67cccf916794abe02681e8a55312a40db922b86a64a8a67ccb4109ae148c3a48133255248ac59f85df0a963e2c434860311561f0c67c8a73254b05ac190922899f333ec67c510b82ea132267cc08f09e233e44a689511f06115c2318b39166e0e941f3909507aa146407680ef0712442a915cb4109ae04cc952922b14e54a9695292a91682135c3a492b3255e3e0a959c08f09e21d240ce84c5069a0f6c3b991a10d624a9a957c08f09e2148c4a6895102964abc8d08649067e1db4364916916760e1c0ad816108420f540639116a55f023c2788b37254e112c59c83a507b60f5435890ad0ed94a965a092a902664abc9528a72a55f135c915c16b064248aa952ccfb0e923e0c59a895108a2117459c8b370c920f9c211841d0eda032c2d692af024604b41cd844109ce123495252af8d7a1ae433b8600a5532d0409984ff0a0614ec29c8b3b25524abc53952b188c63e0a957cb370a460e7c9568b34a553135c19092a8a55b023c0ba832721514aae26b854aa3d30e948f452a98a722cec239853b166e148c0b5815324521f043e188bb11561f2c4268869035e120c1fe9076a54f13c4047813d0276028c06c804b008e0f54952c4c503390e7e26b85e308ba0dec2a4886510d2230c45587d510620f041cf84a7074206d459c80dd0881214e4378852907b230c41e52a38e920d3419c50e183ae4382950c53503131d2437791f08303062424e8180a53f14d42f1929da4862cd2922c7010a6a491294dc6c923e14a668d48890a52f13dc0d85295a3ea20528d9c4752365477623a91dca52702ec2278118a27f11d489f5291855a) (q (ReplayFast.packedGroup 6 0x11d424a43f186ee0fc21cbc373072d0e661b983988883150422043b186ea0ec2113c1d7044d110e2a08442887f150421f44458a821112223c541088d1e1e2a187868f17150c3c54b4382ea42023c4c5430f111e362a1878c968313a43ea4b3b8e864532387c70f23c92b9e0ea9124884f094c2134ae389d2422a4a8c5cf04220f5c8698f22929f118494d486d89de17e439946758e9a1d2c33a916523921cba426c3a7099120c61f384228e6f4924390448f88ea1bd4934442f8bc610ba241c5bd0c010e7603782d909060e7424745538a820e94264448f89ca11d437981630e621cbc24a84c7079e42aa241cb3d166a0e7426a806f05b2139423a839f168614bc2a58869115620c437981630e621cbc8f08495098e173c59b83790342117403683c8873b0cac03742d996760e74539839f00de120c16c853f09de2d0c2a985050a0e0ca424786c922b9123e269816b02a611cc297848522d2213419f88bb0fae06dc1a98338873b01bc24182d9073a13bc39b81bf2116123a419c37910571894210473780de120c16c839d09de1f54415848e873b13bc4a885f921160ca439b873509860f4c1ed85ad008a0e72247cb3f073e123c09947d58a7e481a16cc06f090613bc59d8473073e2d0c2978b3d099a0b645398153232a219c45d884d090a1b24249c32922b90b662418b3d073e2d0c0378b3b099a14bc277854b10ca230c3ea886d1066052c19682d9038a023c0ba90aa85b32cfc03784ef073e04cc0cf81a502d2023c50d82d9036a0b1c07080dd15ce124a419cb3d099a2d0c297854b10ce22ec426847310661212436c06f105e120a411d101104520be2fc84ef2595120e59d806f073e2d0c2978133166a133c24184f309d629cc59e815300ee1f0e8ca886911561f0c417448396762cd4037839f168614bc099886d129e29cc0a98482905f05ac0c14483a116120c1bd8b36890701dc26784730906213445d882f0f8206040c18319094e0f1438685cf0e69253e59d886d129e2cd253ac8531179253e2ad81bf1436422c59b80d708c202ec76a494b8742210c1e19181107121b659a8b3d10da04cc03b8153099e11cc037839f168614bc8ca886710d222ec455884d0f8612140c088c18d920c648ae48338e1a20ca436c39f00de29cc4908b430a5e2cf41968b450e7621b245cc4691f0521b68de83530e1a469a42bc709065a1cc439a86e322c920ce36492c68f8f460c1e047c5a32a21b4434886f115622bc3e18856891f286c16c82c7092510be23a807709be0c8421784a9094a061c3e287c7112a21bc41988af078a1c941bc86c9091d22b626f852f24b5215e26f832100ee178c922482b85a24a9a249ca1b167e2d0c59b865b01ae189c05d8eb680df49bc5a0839f168604cc5a28701092629cc19084df25022cec03784e109c62cf459a92d52435200e8e9818080df2d045a28701073e2d0c2498a7302660c849408b3b00de155e2988b5a885f11d426f83210bc60e8c39184a7115a22bc44a886f10661f1c1e2818106f2052c24843a389be0c8403b85e3030e44cc391406f8926070c0998b41092629cc26f8321073e2d0c5a28701167a486c436886f115e1c8c2ea85e30e421b2c39d8865118623043bd886911561f0c42e88570faa14bc4a5894f19ee3d8416e816b100613f40c381b50956223c037842f10560e8a249cb41168a1c041cf8b430a5e04cc24984cb09da139c2788b3d16762cd436985e314ea1c72249cb4523562cf424991ab167a14fc1cf8b4316822d142978133167e177c45c8b3b0a62155c0df8a1b05b2490c1638603205522e6380873b08e61344369871d114a229c46188bb1182213445c877b09021d7433283790c4a189c59c8b370f970f9c9744493873e2d0c5a0873b0a5e124c18c87cb08ea14c40b18ae30922434c17a833f0ec222dc46191988f972d04249817506320e7c5a1873b0a5e2cec36987cb037e2d6c50d8b41073e2d0c59d86d30a7e14042998b3701ae02ec76e8ed5089e118459c8b35074a132438886fd059e17dc2d386bc8f971344239853f033e052c242916910960cfc46191b906a649842aa4493873e2d0c29f87010e7614bc9758b3b08ea14c4249849d09b62cd447c8a1b211e22ec3e588b9168e1b243b0833f02c60c9c24890d305e9423e3eb88c5036a1dec06e80e10cc2423a249c53108ea1c041cf8b430e7614bc0b1849309221b248698721114e22ec45c8761067e0c9c17a52eb8e021cec297847309a21b4c39088a5114e230c45d885d109a22e4240875d06f2189427e83df07ea2cdc974c53308394b9e453871c8ab714fc2ad51ab96822d148d58b3f0266177c26b8701073e2d0c297854b10da21bc45787230e3a0c643698b3b08ea2b8a8d5d1ab1689498e193816324c546ae5a084d70e020e7c5a1873b0a5e2b7c2a5835310ca219c43688c3117621bc46088b9115e1dec33091ab063205d418884b915c61d7438e86250b9e1aca571c6c90da62cec0b18ae2a3570e7c5a1873b0e021dec330852f0e461c842e786c90da62cec8d5833f0ec6189435952e582d606da971c5df24e94b8626e807721094b7e0a591dea5bb052c0cf47478e8e1d142c352b9915620c28d8d2b90e5d207632192dc8fbb1f748d883648fa720743e95245a48a061a96ec6370b0d4b6e29a9242a5b31b9c37b91c2a5af) (ReplayFast.packedGroup 6 0x4e3e2b78226a71b169c9c5c6110b0d4e263a78338a70f46a445a52558e761c0492a538581c206d29c1c1e9001a07c29c0c20920154dfe0f18f1390521fa233ed02108fe3c4a33dc67d0cf6161a9bec5a907314dee1d884c8a6f313b42ad53778902494e929871c8f3f1e7c45753758f92431c41e9373a67206d29b8c0df03714dbe2949121111e212c07f936da18e06e243ac87510190b661a682f880df01bc86782d8a6d7058c2485369a13a152a9b3d1d50a954d960b98094a6c7028c068536189860f6a9afc3a5087d47968ad918723c94d7627d8408a6b70f8440753598e0e1b1a9abc04b072d131e263819ea6ab1454211535380964d462d6839aa69f0e8459f48978a3a133422e837b112d4d360778026a31b4634242534b873616a421153498d921db23f6c85d0fd94d1e305880ea68b0484220439d81ba2cd2037c39d00dd4d0e8df85488c671ddc3195341896213140d043e587ca002a99fc1690369469e1d091a6a67b16c4878533b898e068a99cc4a708654cde2e7871ca66b13a42ad53338a6a1812998d15b035d4cbe0368112a65b0de4202518586f614948c29120a657012c1cc53298146035286fd0df09094be626e86c9092e0de41e492f907854c9e0228092a64b102441d87ce8edb1d243b653238e9e1e22990c8410fb54ad636492b4a63f1cec3bd531d89521c8298dc51308464c6620e804b07354c5e02380d0a62b45d40c053138e221b1a988c4fb0ef54c3e2c3930d87da19cc21f530b8c12162c2f486312613218443f53078b9e1ada982c73b0e021dea981c04101254c0601f841ea5ff15e437e5183a306120297ec17702914bee05690cca5f3129c38d8186a5ef1c043be52f58cde1e0296fc6c925bd10ee30d843b07e14bce1d28440a5e34a343a38770a5df0dec93452ed87d6107a975c3a1086545ce2ee9172a5ab0adc08d48b382f222ca965d16103754b1e2758b5aa54f14bc0a990a311594a7e1ad8b56a53705ac0da52818e761d72934c51d0da641e4853d0a70901496e291854b10ca431c0da518d8bda4632925d23f086149261bd9121080620ec4284897a24217b443385488f8f14941bd87c722411e8e3d18896a48b1c04903c73b0ef9479694b8760a3bb173c39951c58df2125a8dcc5ad07313c5e1bd8f16a36f494c24051b587ce10fa8d5c5350ab1469e3348436a2ef134c3698527090a45dc2f684a924954666275855a81b741cc06d82caa3030f8421951698df2475a539c52d02a645bc1bd8a72a2cb1e6c42d515da25e0b8289cd0dd05f544ce9729125a2c2232c88ec6670f0143ae38a8788a1c7137c0a988ad21bf45d40c15077a0ee1c72867c53109c22d6a860c701250533c60c391f519e141de25283c099e321a42a74b3f87c210c259ec52320ed2b7e1a98ade9673475c8ef816507312cde0278398915722ac0614b3587ce1102539d1752241286e275908a918715140e148b58e764892455c7930f6101be03782d909ca22ac50d88b51186432c59e846b253e11bc22c8b35070e2cfc59c85f9129f0e941e948c3916a04cc53988ab143601c416c806f2196382459e8099129e4a7a2abc4e50aad22ae45a88ab166a0b6403790cb167a33c422e8b370a6e230c45a82d921962cf44558b3519e2114459c845d166e0f9c0998a7300ee0e4c707809700b601842204cf1916a0b640998a7311562cd403b847500de13946788e090e1a36d404b8041008a4292461c4e51185429637984949ef719842224e1b808201142484db582f2254603084c891871bcc8eb48ab916a0b6403784e50266432c59e88ab0bf2230c0428f8b1f06253c59b844b16720e941e990d31e4e082c0fc8f591e62049c0f886772169253e37991009187432c59e813307ae46241c38b39166e112c70489511ef522ae16c90cb167a0e7c0378b3f11863e0c59f84631b6a2cdc08f88aa9187432c59e84e51f06118c22b8b3716720e1c45dc3a507a922d616c806f09ca155c0e148b382ee009a455c537070e4404210841f0b4e0fa432b48a98c22430242bc4f310ad228e29491c4912b1664875488f88e64292443c4cf129d220e1a291b483bf16740ef462f8b1618ba43cc595223921de0fe8e1a90e7074486f486f83ae438a431c1cb219d0b760e882dc85c3074417042db83a20b6a110c1cf04410e061b8838087070dc41c1438586e20e120eec1cb03b9078e0e581e2890b11cc242448188e61202243c473090d07860e581e083b7072c0ed479f90de1e7a3e8c86f0fa11e4e45187928f53228c3d44821916a20823f1c8b50fc5218645a88869077225441d47b7912a1eda255c8ab09551fbe45587ee90b322ac4544835917620d241cc8bb1071203e461885887cb203c1f2485f901e220a414c80f1051212643188488f57218c3d547bb911e1eea42ec8b310b91e3e459878e8ad721dc2b5485d90e615aa42dc8790ad513f643084fc90b3217427e483590be13f2255c85909551e7e42d84aa87cb20d41f2400b8f3e002a3cbc79700151e4e3c9800aa23f16dc0f6c1cd03d94406271853723b9123e29c848ea1fb13cc96550e9865646da847c03b21f942060eb911e968f07548744b4583ae44e230fc1d70c3d0e561b9839487370dcc1cd46c788f21b1a0a4c47b029107a60e981e88aab14fc2aa41f183aa07c224bc475092d124623a8490892b)))) (q (q (ReplayFast.packedGroup 6 0xd8c1808d8e800f029c2a094a5000e311413f8c3b01ee048461f40078c3a15042a186890b6652946628d4504fe329c0f6800705b533162a08696995f15046d58c53294a34dc13f8cad0d2f016c07d448d9bc2529ca57848d198907760e581df03b6077488980390b22165c66c448d84be1234114854105020a1c1428caf197a03dc07e8697059532be6948cad193e32bc1b18301195134a62a080f70242522467246978d2e1a446e24cc59bc252bc2a0827d05020a1c6948ca100c6028c07d448d839608a43fe87e503be076c0ee802f007216242c8859b0b2e336412f827d1a9233146a68419091a4faa66cccd91ba552be6f082a5293209b4140828718ee52246354de19ade525c12a8c969b7b047c07b400985c2002443d41458d8a051483f4cd998be33646f08dbd091a51a2a56c327038552ae19381a2a95315042a186ab0d09529ea4c8d26862b018c18a54a58a82150ca49c61d2925528e2a085430c3a16ec3445499a932096c64b54a18a4606baa4fc2ed29395266a4c8c96a93b06840e1549b8e6a1cc42f791c8a8b70ca4379945aa73f13349cf549984ce525e28585090679525613d8d50a927171c344549187f62bf2a47c27f1a5152362e38b46a91700d40ed54898a82521e056806301f5520ea418d891ab2082c685548589e61cd2a41d4831ac2083c6825483840e085468c548185ee123417a547f805e41caa3ec06900c61102a3dc61704ae4202a3cc59728ee43468688630a8ef00d4839455d8aba158c318547589da06fc3ea54738cde1dfaa38c3a108a210caa37c03f023e50c20c5c6110ca9017602e818b289d51b627285390dda475aa35c677075610fa1c8c53707ce19141c8841ca8d30f3c2d180450735516e279816323c2516c24a50a1890a428453c546789aa11442a440ab828e02ac0135465850e0a647e8546389aa153a879c58b21e5518624c84a7241348242a4545f9192232c42091d5086212642a4545d9d623e9c1279012a8b71c340ba873303420e6602285a3079e0e62a2cc6170b56097432c4f8d9f1a3d5434d8f86a8af096c02480d8a8ab04ac20f4f938a7214ec8784e218b5216b43b74e119c42082c0ff82171c2138867c9821103f23882a29d45328aa405a7c9cf931c2951567d7824b1d75514ea298fbb04823b2aa29c23f048a3a7288dd11b01a55146a288fef1f6a08ac8085451a8a208b411f8fa0a8a33eac1198fe4a89f010404b5439a8723e94756824b1fe550e6a1c823904663a72a1cd4391f753a5e74b8fb3046a3b0a74bc23904663a5aa26cfed1d4e092c7cf5437a89a50dc75282371d2950de11e9436a89b3b1c7db82351fe1512ea25823904963e8aa25ceab04663a6aa24c23d208d511e0918440a88b003c00f8166a887003400c8166a8831aac896543f8dee0bdaa1ec043287716ac0f4411d81760472a1ccecb046a3fcaa1bc24f1f394d0e9a181b4a13b42740d95155a2aa1c8a7c9c2051f254b4626b85df25a2152a8f3c4350f1713d42a447138f161e3438991e6a86b147c2a45433809650c605180d2a85f029c069542d809a0144248542b86a62d5aa14c3470365509e0eb8334a6634cc43eb54258fae02ec2969330a847137c0c2542189f610c2a0fc5050a0e0ceaa0ec00d01a5506e28a83ad088150661f78026a27f138c89f541789c60f6a925c5770bf541b6023804b09211e0e33783a107c2492c3c143e38bba41b207ac0a301e90e0e204840d07c64ecc1c154158eb61022a09c85f0fd15046289841ca81f05ac9e2540d875a03bc220518d8a3a4632789cf130701502e29d86530ee550262f4807b280f1eac4405405814e500e01f80d2a8030f8421a53ff8c961dca9fec6650f014fee26884db152d3b9e3378ee68f3f1e7c39151ef8da647ba9fcc5330ab147be8f78480a7ef1f943d853f58c5a1d8a9f9c64b04e94fb69f693f527e63f841258ea2a7eb08ac120823f1d494fce11982351d614fb69f68fa71d2608e47cd53eda7da3a441228f9ca7e308ac121823f1fe14fbe119823720254fb6117822d1d29026e0b5809b25c94fae02790f0a7d313dc2a545bf8a4a12122dec5bf0b7a13229f3c51d09094f9622f9184a7c708cc11f8fe8a7934f242a453e19bca1d6c6f553df86f644829eeca7522951cde39d87370ef945568aa8548a7b7003c11353d984be43829c7c0a7271d4f5e1128586a7ab148c917909d03614f4e39784c30de20f6c9d4d3a907a54f4637b876ea6374b6c29a8649263646829e7c0bb279b0dec76853cb8c92421a72ec5e31cb94f2696b8864a78f14ec324841ca78b054c8fc53c38da61c829e0c4ef0bf20f4a33ac7090f1219d43c653bf82d643028d2c70122670d6c899485582d6134c0a9852921be12144258855218e1f4c8d281b4a493133c924400b9052002a9dec04901a14eee36484851096431c9c953b987ee203a9dbc0ad004d4ed614d86a2a767217440f51058c2e44129d8c17903e14ebe2818b5aa7574eac3b752b786424ada9d6c0a7044d4eae358872ea753011487853a78b5e1bf29d2c0eb03694e8e0b48310a7430de420f539f8a3a15229cec679087d487e8638865243d4e6e8df9078a7330adc06f811aa4531e243c692290e6a1d343a585bb0b42161a9cbd1e70f0d4e5631080b1044d4e4e1ad92e4a41f4a8c17c82f7028e483a9c8c7010e41) (ReplayFast.packedGroup 6 0x1c6278c3f194e04c466c8d1d03a60bcc4aa85a51b2a31a410c8dd8989f001c67f8c4f18b634766968d9498b714fc26084af05da316a67fc53f1896070c67f8007098212bc1768d0b0341312e6258d6e9a3324cc49892509a1716946444cd98a7e1304257949c998b1ebc0614c89808607a2631cc89049e092c6d34c5b838630ec0d04c4f82620b3a624cc5b189e342a2c4cc970b120d866db8d6f06c236523b5c05719b21f9a2c4cca701fa04c46248cc51b2a00d40038c69041a015c63180790f4e1f8ca4581e1049e08d42c485910b3637946a88dd91bd6185c358876a98c714fc6314cd98f5601e2624cc491b6d3316693853f098212bca4f4c4f989e08446c44c9f8f561f9a64dc5770cb1322668782511a39317e2cd86be98a7050c361915c989336541af8db09887314c6218d05041a3122621c213040e310a629cd591a1608246274c4b9b2a08546ec4c3f99b236c261bc30105f51b16361814305c1001e1a580068d7f1b0c0a18009a2ba078a003c009000e0ab46258c370d8a079c0f281d300120a9461f80070452314ca4b8223044a52941a4880d1002317c0f78ca10d7e352416e86e71a6e35ea62fc1f10af61704013813f05b635c410a8d76989718bc61bccaf186b0c9c64f8cfa8d8b00241528007193630d461b81f30d8930de00380091a8a30d61528cff0c5f0c04246400980123654a4b84c1097e002418994a503ae08941118c3f045230d40f281e704a609746aa8d691aca18bc0f88ca11a920bcc6628cea8c5f15ec2e081ef004e358409f862f05b620044444c359a4e130425f8009292e0c4c0eb82250446001c11481d9041e083467f82f505ee095c12a8c8918b6317c6258c370b8216842cb80351942078c35f8c349913017c02081f10af617040138dd3191235dc09f8597006a0b6c672d12f03c500266b780070a82150c00486850d5e1234a4b830104a63462004c009059a339269bc5410a8633865dd866f173500266f4800905ae36dc14d8d3e801308a4a4b830104a6095c12a8d451a4e37946708d7f192e07342dc80350c12165c17581e31bd61f843f486c30ffe0022629cd5d18a634dc6c14d498a1212fc3634d3f997a04a467d4d338c1218c261fcc3f0919327e29f81c2987f001ca4b8c3f0602327c6998d451ade07cc6934d33a92e30fc64f822904ae339c69382eb19c335fc6f28ce110c644bc4394d199a8a349c0fc8dd8987f3654a4b8c9f187d316e62d8219041a346262dcc5b041e310a61fd497000e34cc26084bf0626349c107820d187d34ce0038ca7193e33fc0988d2d98d208346934cf38b82328261fcc3f1a5233ca67fd48319fe34cc6ac81f5041a34b267fd4831a0a342c0fd821319fe34a46214d3383e6081c1048d331a52313a696d4831a5a34a46244d3980be07c269bc1fb1a6d327e003825d04a6327c6a28ce705d235bc6ca8213042a31a402f81f10b823762629cd5d1b06084c10a8c531b4634a602f8d218b8207c2673d3e11b61327e6d88d6f03f64f841748d949937327c13794a3294a326a64fc5410a8652a485f8c9b9936327c67f820b1a71327e0ff81f31a31326e6828d6103f234b2362ccff05023482246c5090a160ce2003cc9f0696001c05a86c51936339c13a853f15e61504577854315f60d6c337848d27e6193457c8aed0e7614841f0844b28be1dfa246c54115de150c2468afa99cf14fc579854115de150c57d82cd15ea1a1433284571b95326e362854115de282c65380e1193533966538cfa891b2bd4332848c8d8b35fc67d853f295a1b12664c6c3186b1f843ff82dc8d8b0d2ca4b8cfb193e001c11484bf09820bd417b831302965224a528ca701fa33246878c35195a00d4a45809d0fc21f9c3ff87b305ba030c36283f30a5a06c485687c92772366a664ccc919b336541b18d6e9993327c003822904ae373c6938de51bd20ffc347860928f1329e29f81c4993703dc64d4c9f8a7e327c1938ca6993f0d2ca4b8c9f195d331629f84c1095e070c0e28083034132be25f84c10625327e2848c9f0696088c11281e703ca074c25f853f05f21b1c650857b03de009c0ac8ca7838633ea650c1f1003a161a64fcc9f0696001c2858509097e130417482f3067a094c1899489294a32846538d5d050e32b2653cca703563322653c363050e32a2650cdab1ad20d8c6c74c9f869615042858509097e150c2608afb15de327c174833d01d619bc1899489294a32da64fc53f15e6148c2a18afb0696142c28484ff067a0ce412e83530eea2be4648c73b237931de0f7831298d704940d04c6382f6070a623c05f188b171c0f84c3b8a7e04c40e245b38d860b72003c34b000d12363428de8800f08a46f0848d000e529c01781db0fc21faca4c8c3b0a82150c622861d294a1a242d98d4503db01640f64c45891a37a261dc2a504de09b42a08c63014603ec07b80630242339413b8ce6800f12346f082a529321504003826f04da318c0518c3b01f6311c03182771889318e2a0854318c642fc6358ca104ee327a635c27b291d318e6a5827b196d30ee2a08dbc800f12346f0800704be324461b85410a8642fc63b827f18d607760568696800f12346f082a5294e52641148275014e07743f087e30fd61ffc3fd8caf000e318c6ee8cc5196e09fc1418d3f1b6630ec653869d1b95329e06f82ca9877)) (q (ReplayFast.packedGroup 6 0x4a2aa55c679088552a62b9857b0bf951362b6944ca94f15cc2bd85faa94b15ec0f84d458af60dd42bf83771a89528e051949f80b603c2a4ec08f027952662ef8f8aa67b014499e54979c420e52a4ac721114a523e86392e4a91731dc83d5489814603c2a41c7170e2241ea2c0c5750b021962a3cc23f1f9510360e981d704d9101e20384f50819517e25984b50625515e268925ea89b15dc32a43a38e0205ac1d15441896612d4188543b81c210caa1ac05b0121508e561837b154150862d7826118754f8612a80d48afb15f49f044af895e14622bec5710afa1952a0ccd6524a116fe36485bea7f701b409d53ef889650d206ac0a701a94d36076934ca5ab1c041ad92d4a7cb0fd446253e18b4e1bf29eccff31fd208fc7d253c18e861dca9dcc541074a360a9c4c70107454e0e31d8586a6d7412c7ff823b20cd4a06369862d25014d762258b96a60f06d406e8446a5eb0e9465343f5a30e17b429584d10da612041fa90bea14f11741bd90a70a910fd61fa875ca5df178c1e452e983a60bd296ac76b0ef94ade2d78774a3ef4b0c8fb9194a4e349c43af528b8cd25002943c00d001e03c2934c4e9231148ce06f8355246606ea85ec35923d2127485e525da64210ca91ed0c7236d48a627b935ca3d30d6492c51bf8c4e1d7a8dbc35925c90c3e38e830f0eb946167d68dcb1fcd460e6b18dd10d2a376a064c37508ee1322062c0c50192009a7cbc4d11f2d44b6896859f193545762b785770c0144be0b88148a22712b425d819e898f12cc2634d6583aa0c4a6b0c1751aca068a1ecc08f1ac20f62888c3db07aa442e2d190f0a1ff016c01f8094a17f11cc2928834a15b50043d186a89fa7460c1e040818daa1b3417087990ad501fe03f800101011c960ba94aa8e3f1c7c24d87249f5748fca004f97a36e1c9274bc173010e0672708c52527bd37ae2ef85dd14c132860ea8ca099e707546794de9849e51e24a6c52d1299379626f92b69bc3133c9f24ddd89aa4bba6ecc4cf23091f1e26787c69b9f0d549434cbd8c2e32f26e5c22b27dd371626692689b7b0d749c44db78a4606c26d9c5bb288136ae05394569b4f137c9fd41df8a8647a20e5c1cb03bd21e601b887899071384641448f89c6123a6d1c749069a48e26cdc52f2479365633294210efd363e39d8359237936262228443075a50626c1c475222135fe22883a1086110ee28c80af087535ee38a925c9aef1c04945914a9ae301cc96a4d4b86e60dd42bd857309c6352a6b4c6ef0edd359625983129ac315ec2b98cfb0c0135760f883129ab323148c3875c9aab138429891d69a8f0ddc2bf83750af6351a6a8c37306ee4ba26a6c37306ea15ec2b984e91a9717f41e94d4986e6139c9b54a7594ea1d7a6a3c681087d351634084469a7f145c3b94ce78cd219bc4f648779c22339c43b8f97041238921ecc37306ea13c41ec4d379d2e5132696c015004633fc06c4d1d83b250dc126944a9a1f0cc428c4d058a8611dc1ba8d018e2a442a4c8c991089611744c94991933e11444c84cff86e60ddc9e34cfb86e60dd404784f107a933be1bb8375273933ae32583510edd339e7088e3f1f5607dc7e94cd986e60dd49e04cc989e611dc1ba870d221532f612b8658996f25ac1bd8972995f26c44ce837b13b132b618f9422994f03b41f78440991b19849834c838a621242451c4d3114518662dd86190b0d1d96275870924511d7e3af84f70ec931d62a68c71a37e06e2625c7df119a4bd23b5c4f7241518be1cd841c89ff012c2d490fe800f18bc003836100de13fc6938db1047e35ba27fc007292e13fc62581e90ade001c1b0806f0c5e089c053876a9897001c27f836100de18bc024876b8ed6312a27fc00706c201bc31784ff03d20124026804319b2312e6758cef048a31c227fc50909fe16ac2d785a50ee2339c6258af898c72bdc57886d315f118be3179496989317042d29382987f2ee43378b988c5f14fc67d862f295a32ba317ccfb000e0d840379489084e52943178ca7025e04c426082d1187e1ac46244c3f8a82150c5778afb186b03ac3378cb68983318c6418c75049a32321b0ccfb06c230d42608c3e9953075c19e4c69814e4f62260c4c1025e329a1b0c4c10a7e0d846348cfa86c3130429f8361065e33ec6b78d51038a048413d8cbc86c330d41b04ca380be024263ec2a70265004e00980d898f316bc0f44c6b809250ea634c12f0389310e2d28c3b809207a22c4c05f026913062c48cbd18d233ec6218c3506c2142c2848c3b194614fc26084af05da070c63581c498d331e467d4c4399f615046218c5b0b1232f2621cc7d186a162465e85411886049407b4c438a7e130425781c303420bb41788c4318d2349c64b8d7f1bd600ac66481da98fb30d42c48c7918fa142c2848ca3867a52246574c7d995232b41b18ca298f3329c2c481291979316e09480f6989f1b0c1704c3b989e30ec62d8d05045e0cbc6804c5b848208d41978d46989f31f463a823f0456320c1978c78987730ec68282451a1d30ee120824b1ab9162661a85888ed714fca56458999f61dac61f85891ade0cbca4a476b99f630ec67d8ca719f633fc62d8c4f0a7e130425780fd038605ec0d082f1192e37ac6938c690b3600d43b581e099ff316c6278007192e349c6d8824b0265316e285850918b60cf42138cae989f) (q (ReplayFast.packedGroup 6 0x5ac0c381b52a7b01b406e8134aa770d4c1ae8b57248a2a4aa9cc3190a42135c541816b16ae486c1a9886510ce21a4863915b10b247d40da818701ba01b409a80b503660d1c037831915d654dc36482e905ca1c7c19a82170422095478f5537816a06cc19f834705fa0cd412d806eaa6b2a143e28aecaa6715dc32b5531918e216438e5457859a04f2a0cc32702ea06942639418a2f349148bc9456aa5f4754a3355158726107a842c16b210a06d2a64c387083d52563749312a417148490551f78a4247da913c45f244d4f0e26893c2a46b1b4c83b512f86d248d40d9509181763d761bd888e90f74fa497b437f834e44ba040c3431eba0c7418f8a6f26f20d0c7ae831d063e29bc9318b1d09a224fc49d94c906b21c0459290790a3a219443390c723524db42f692f70f021d0439f8f61036e051407280e70cda05b440288070f36020443d837f09013d76a4a94c906b21c041a1836b23d2188485e8811103212740b5816d0b1a46a49b691d525ee1e0427b87410e7e152ca9385b50cc203745648a6f122224542f1856b153e1e6484882db1eba10ac55b5495a9920d6438083432a2a525418e831f06c629bc276926322c62c740a5852903621f248d4936d050e1e02a4ad5272a2a53241a1952b02d6137ca4a8b55247a1b243df92c3029645bc9068b1caa2b545418e83631ee60a9c1a58132aa2b53241a18f6b064e0ab4592951514dd051616d814505b94d2e9a5841eaa5b0acc15a8a52aa570ab453754c9a9920c741a1926f16655326a9394c906860d549378ad709be026c0a990cb183d217642e8898aa0b14b406081b2a9930d0ca64926f185553261a194c9064e24847b5831d166553261a1926f27f62b5a40ad4c903710d0e1a18cf7102945c604180c502712056a6c88cd1036232c8b088c5230e456c39d8359068a220c29781b32a0a45c40db92e5037220d41b486d30ec600cc04e824902da0fe43dcc1570f72030a3cec81506cd0d0ea95879d06860c9ca968f6b063a2c9aa96c9210f391ef643981430f7954ae26b950310e2206c43290c70f3a0c9c0ba834527aa3dcc0a584c706220d4c19781b906d209ec7a255298c1618c2a93c3271ed54fee1aa8b5699cb1d6441a479da9761e72540c0dd27f51e761a1926f1ec22b2c26b950310ce461c8ad8521068a4f540d98f73028621cc05a803306962014540879d0182055c55686d31b8a20ce419875e8da316440f1403985ca0b8c7c88f611e4e1b44439803919c90d0e9bc8342a2c70c9c8b1552584460cf288bc2e10ac2078a016c873028600b43dec7bd10090d0e88b94b327f20d0a8b8c3450a5e06cc8b881b8aa470a9409c4343a22e548ca6c88c5230e456c39d90cb0685548e369888286872a8c295834314ee0d140d9834b0ec60ffc7b75521868a373a88bd3f9222d547e07b8eea8f4719a43d1551d83760dac06e82a50275531e05c81b2a22f49bc88b8aad063e05ac8658d9b17c5445e93790cb29762b0c88b91ef863a29c288bc6d3068a445c36984d10a560d2c1aa8f6f23de454a88bca8114e20ae488b457d8c4e1b4c7c7857d1f2150b603180f0a0db41b406944038806531c3ae4053871a386c836942d00a5546e6bd816906aa0ad48f1d1e3036d42e685c86790a06141421f84c30f0d28261a28a08a69f11249a7551986aa03ac15a9284aa2f0acc15a8a00a317204c8c5551586b2544e380816b0ed641faa88c4d72a0554161a29504a8af149ca2b550f896e1462a86c4ab010a0f5234bc5370c9a0b340668423027204f41f583e70d2d542e18f809aaa130a1c1b55507a21a1462a82c52f0361540e290854a8f471aa43d18436aa030d5415a9258a63b127498e4815902a454aa6ac35503714dd607083e126ea06ca40ac815093a535283bc45f20ed53fe15690bca9770d1418f8a08a3df52ec25483fb23dd4b4618e92d0a9fb0c74161836aa9f71c0496854f988964602a7bc67929d553d61bd94f28c430d6431050778a4a0dec2ee9076a9e713442928480a9e33aec72180ff1de1188638091e9093a1882426c717109953be8a78c1281ab096c06a54ed81be0d6c9b654eb8e2a53a61ae878ca9cf16a41ca507789b641daa72c4ab09915276166949ca9c70e9488843438a560d0c9fa54e18dee1b9c2c354df8d9218943b64ae18f022b8415043c189b614941bd84810e360f02a67c3a509d24ea41e985ad299e1dd29bbc4d126ed42ee364871ca16f1c048d4936d29961e0283bc48110a217b485b88a720ed188685d872087e318841f854dd889e210aa6dc2b3023153661ac9244a9af128c41a54d590b24c729efc37900da49c2906c4e1241949c627488baa46705ac9195117868618b4938836c89570dd488b43b7876e12aa913c5250bba4f7c3e385ed094a229c91354d381be0adc3da8118a9a3052c64153a9874a13a49d49268a99f16a42cf83d2a99b01b49345495863e137c38083592929532e06e8661212153268648118a17319e485c8b5aa98f0de43648d54a98b08ac7dd54c38d920c6417c54c18b3e17eaa5fc3e1217d52f615682b5164152ee9388366a9731b4c3b054b786b64912458c3590e02229445890c72352206c3c0836b296b0a1c0dc54b38e020d6439d877d2963232c8b092e4a4670acc91946518dea19443ba54af8dea190c3ba54ad8e864ffa945c44d01d6) (ReplayFast.packedGroup 6 0xc64391414d892e05d49318081033a51d45cf84d72a061484433915b23ee05345bc88652352431c193892115be2e9c8af84c31f061cec3bd84510cc246d45c94adf864e05d44908ba70622457c56f414d90ce456c278814d293a052c914533f8e32180c5be949915d54306326871f859a09d234bc54107ce0e44a3583dd0a3215f6a06910c892f00e40408a89219600e4040857d15062a2c24b88b91519125e0ce808100722a2c2be8a8309b6540c433915b10d2216424b869709b600e404092270072020438e87010d951a5e54586c923c2052c6db83470d2e01ba24bc08100722a2c2be8a8309b6540c434885910ca46a425984b5092e54ec1888319244e1c7a24bc19d010200e454585210afa2a0c26d950310ce456c8fb88692572216443290c70d92125c86092278bc6297a860c4b5096200e40408a8309b6489c09a90c101ba2a4c92ac35b0371125e29b84970842052c3269229a13e36da913c06d15060de41c983c5012e0e8402d8b35150d430609a80dd036a12a439183191af515f60ce85370072020447d88fd227e0e1c30284e31516135c290950310ce456c8fb94c907d605740b2950d24f5067601c8081033a15f49bc8a848afb06749bc857c87870e8422483c299ef329ca3584c31ab915f60ce857d0072020454486d3010200e467b94f306f64cd45414cf7909646a493794b7152515f6865819d833a02042be8b9f1712020401c8a8b19ee4ab45bd4cf789a21b4c297808100722a2c1bd8481109646a43c6c921296e2eba2bec19d0072020426b85210f1a15f467b8b8b170e1b4ca81886510ce21a48d4918710b249544908b9099ef00e40ce878d0afa020495684d72a06219c290926f19ee1b4c85383f50e762e0a67bcba1281e2de22bec71901022a14546857d15111e363c684d7033a02040ba8cf7170e1b4ca81886510d20c9c863885924ae457c5ba871d0bc62bb267bc17509ae020419392572a0621a4860885919ed43065788ddd15d533de26b8175064e495ca818865218e33dca93915f1f221c74107821504323c9c7ac8e0f0b5e010c16681e899ef0204369922916f11e360ce803901022a145448ddd19ee2a0a0cec0390f1a06722d3c5a90b4e475a3c6c08124c62a2c26b950310ca46a493788b5152506760ce80810072498c546419d807202049318a8b09ae540c43291a90f1a54ec549835b1ee90536433915b10ca431c297808f029a067406e933e8f1b02049318a850f1a2a2a3d1c453074203ac3d140398102430401c8bad27f20204860944d2182020401c8bad171e53ec5d2815329822ecc26f816b22de489c3df8b81218e20f430281b50a060374846928b173553ee04090c10072432c5d64845908a1f7c0da54c1a182020401c8bad171e05ac8658ba502a650048b7944d86422be2a00c52d0f7e1f04863915b036a06bc06e80b5018204e4166806e861f1cec380830e810b14bc042532d87d60f9c07d50c182d6020499690cb24de500419090c115f550060b58d9b21822e9a996c081007205ac93790c1175d49ae380926a810b0d1c316950524ce1d8a01cc039243621948d48081010900e604085232436219c8ad803923ee05ac43290c7036a037443491f52352137c09a806d030e0c8496a92b1a4de2bea8fbc0b5019a47da01cc17b0072486c43291a9010249bc96a8b90810b49bc96a8bba807300e40409401010a3dac19092b115e9021626b950310ca431c0b581b501ba2d5c1a9886722b621a48fa852101024cb40a6832100da022c0428183124a249c886814b25fa49e47c180270896329c577540f8c4e503ca268f8ea81f1c6431385dd1f1e53047c5540196ae02049378383245311747c1438386b62e0a01cc31909ae0204a81886700720e0c5428a8907ea1cec3654383aa0621a48fa886722b62194863852102d64f145c3932d25622e8201cc383010200e4542922925622a32914c08119ef33dc3c6c4d72a0621948d4883d2a761e3267bc4d72a0621948d48521152633dc7c187010e761dec225880f0cc22a1c1ef935e8f1b1c543c686610cf22a1c0a8c44b01d6500201cc4d72a0621a48fa886722b62194863838306321484040816b030e06d403680dd007205345c5831924de2bb4a7d8b90829b04ec91481348073135c18c950310d247d40b5818710ca431c0da805716ae0d4c8fc8151029a138c1d980fd0102135ca81886910b2219c8ad852106323d8416d88050f5601ec01c86c905d21c7c1088f268073052c8ef953724c23a3c0608038a65b05ac0da80dd030e01b4a9f813b245302d416691f78366427e1a3806e8ebb0f8499643838632148404083830eba427c0b587c5278a2bc284fca851bba2a223aeca83281e2de2365d26f15250e0e18c84d701020e0c0a591f7150a2a0c22e909f016a135ca81886923ea4ae442c8865218e117418c953c870711f418c80812a6a0e0c2ebc7190c063e2c2e8c5dd0bc62bd21c1c52101021c645418b7512c225745be816b23f2486c0a8862708c6219c7c78839230e196ca26834b29823dcc7c581ab0ba2175c91483830d961d72a9ac0812a720c6429084d72a6a11742a4886510ce21a486391a922b6216495c91f52a7654f4a9b86c90df61ba4172871f0e420cd42f186ff0e02075c4938afb23861e32a9ed53f14be178c39184a9094a06d4a9e83c6aa7f))))) (q (q (q (ReplayFast.packedGroup 6 0x16fa49ac16b278a0d6c5d3492f807201fc93784df126a24bc5d48b8916f624dc0a590fa926f05aca0092c2926b14e43a4831906420d3437c892515ea52bc3ba864b12a924be5ab803902d601fc8fc814b21f60e0a1fbc3f7217d24b6495835321d524ae0b592e516ae1f645798b9f23ea0c848b7492988d2118c5ba48f588a22e5a458c5a921e10e8e5c88b7515da0e8c54248af846e3ce23d2d19315620d9a327d1470371176615a82a714f502be23480ae8ba748641b443c1896211020c3cf5906c63dca0a2c8a50f4a22ba057c86528c501fe01c807f028a061c0578b0512420ecc38c86031f1617642ee85d30e3624dc49a8b2d229e2c641e08b210ad714d456d43c18a520d648de917f0e821cfc0a7856a815f061c0a2807f09b600e48d58749078224cc3278361229e0d341bf8b17116214ec32487750d9223d41a0839f059a033409c813d084602bc68c48f586fe33b4966814b257e5062458d1ab162e0c641d98b0906f622c47b6834106c60e7c1668f4c91634374a1f83948c9f0f0401c91ab030e01fc26d926f164e193c29d86490e021db436488b10e41193e0c383c1007246ac0a2807f07662c24193914f069a2c5c7b1837b06823d941cf90dd26ae0b349f943c1807201fc0a28187245e219443385ed24de21c440d915b0a46136c1e0864919fe193c1ac936d01ba23d2327c53b229e0dfc3b68b1f0d9212042428379029610741f59418878348bc43290c7007201fc26d8145030e148c582831910ce17b443492b924de2f0c1ac81b702da129c8de873f0e821c048a7834d0c9e17642e983c1125624a42b543c188ba0f04496892f0ad715ac3cc82e11ec133ae1b18f4697872c3c8a7834d163e225c91b90a6960b549c0a248f7892246e48ef48f591ea0d041cf82cd019a04e247ac1b306d202d4a914187863a01fc2f184db030d0ede9b3881883c314ec06686531061061e1aa82ad24e9051601c91ab00fe0ecc38c8187028a180c7c585dd0bc629aa0a2c18724de01fc01c83b714d223dc53888f50a4648bc3808359237a21943a0873f23524db43c0834d03c2193c2ec85d30ad61e640a28f608c9f0c64917886910b201fc26d80390e3a1b2417c814b27aa0d04675839e876f061c937807f0bc60c7494894ff1595061e03f819d24de4fec0c38b26833b0c7c0b584db0e0248f41ac907f114a1efc97284f90e4644f41db87d8830f01fc18f816b09b601dc0c387bf218e193a03fc07f007214d456d819c95ff0ab48054ae981f61a240758ee686ff05641bf487b893a4b8a03fc07f255a06723f1c4f102c2014a03fc19d00fe0c9c580831d1ed501fe0ce807f010649bc91788652352431c0ba832722be3dac18e8b0506b24db43c080dd0cc203ac57f844509860eac6ae47a5a352475443d41e1850e2ba203fc19d02f603f419381a51c1e3dac7b0831d00fe1e943d387ff0fc60b7416d85610d86000c0f08f9105e63c9a558c81322b64a5a54bc2c50bbe42f20cec03923560672453c6f9241906760ce88a7152e2ac456fc31d14d12ac61aa926f15961c0456f836b102246a49b6878101ba03ac33090b515612b7e1568a68952f229c18f816b033a49bc1aa9259063e137c01c82a5056a0a9c1568adf063e137c593839f1162192c9728847152d2b7e04d814b02a643ec6064a9982aa459245cc6e50d8d229e453819d245e219443891a9103649bc1aa936d15320c7406e8a7111721c04918878095330d541b58f6b1eea0c0413f8f30952f1c043c08c8d0e452996a6f86a2917303ac53248a789ae0c7c0b5922f10d247d40c3806d10e2206c43290c706aa5472415c6f924ed1e3694782e523410e761aa91c6833b0e743c6819d15320c7c0a98355013506760ce882b20f221c440d8865235249bc550870106b24db4a848780905741e443491f502d60c7c8b7478d80721e346d18bc28f1b05349fd8a96892f1d0c94743c5868254121cec4d709be2a620cec31d063e29820a6cda300730534040803915224de401c8081029a2a440ba832724ae2e042eb8081029a00e4548819d174a2eb483c88692572219c2f6832702ea495c5c08497171e21648ad8865218e13441ce8af90bc6457c38e439d82ea0c9c92b8b8109a21b241e2839d0bc62be21e2c3270a3a262489094a11b6e0de405a833f084219343228954873b0c9c0a5847f22c60694258806d07920f1422884a717360e740da449789a2225c22e837b0296069457c806d25dd06760a680810072498c548414d833a22e4a3a8081092e1e345d4814d0da64ab45bd85dd09a22b7c453871d0e0224845d7478d833a053426886d30a4e020483c8dc510ce0de48ad85ed230e47dc92f8e8f035620ac3af4497810206740a68497117251d456f88c50f192b7ea3a897709a21b4c29385ed230e497c0a5892106fe2ebca0c914b018e06ac74744978da6149c24b9078917306749fc8081007222e4546814d09a21b4c293819d1516540c433915b0bda461c8fb925f1d1e06ac7b9875f069618a403748b9829a067401c808127f2134436985271516540c24bcdc510ce0de48ad918723ee1084312864d213e1d7a0a6c19d0102125ca3a9263173e135c290950310ca219c43490c722b621648fb814d17422b7c45c8b7895bf51d45cf84d7011e13c47c1813508ae03745c981b5231205a425485cf24ae) (ReplayFast.packedGroup 6 0x4e9c17a4c7998f228842378b7c99e317743504c7988d611a45154bc3810e42aa596c6530ee92c160b58cac8f771eec4124ab18a3a120253dc2bf058604ca4b0c06d0341257606e893787ce110a496c54124e5191641e90c709f64dca248c393092115d62a083e728d6421c32286390ae923d6235807319e12036070880c90eb01cc8b9480da70a129c21b47a381be35c23c6c3e726bd1e2e3ed90c7108221943c584328baf1504a358574854306e415085d58ff21f6a2b0d0c7107a15822bac58707ba488a2b0c3e1092f03849b943158fb6431c420886523cd06561f3939c829b0f9c0ef413d87561112077c46911e901fe72c8fc103ee3f7201cc03904be03bc0a683b328ea01fc09e831512ee25d48a7853b032a031c2eb431584be04f401c814d09b60ecc077807f062a15820cac08926960ddc28a83eb03290c56044914f0a76192467f83152696108428a83eb073615d40cac5d524a2065497e43158a46152c433915b064e02d4066892f0366052c19f82f518f20be209ec25f00720534077947500fe125c18a8ba90bba51d45d48327034a057c8a783b30a761e3409e934b054a0f9c3d18b948f1b51d44bb8327034a057c0ac817510ea359406680c7004e1e34168813a862b097c19381a502be05640a5887502ea00e4077914f029a136c1d9853b0a4624bc2a580b510ca431c6b28135269603741bb83eb0372009c1a98314892f097c19381a5029600e48a7814d09b60ecc077853b28ea01fc3248497125a02d44978b9f175e2bcc29487010bc62032497c52326d25282496c327034a057c09a934b0f1a4cb2406d3490fdf494c242478d864e176e0318d60829b0534956825e8ad7115c5bb414d80fe053499f44978e86125c496878d05e206920a6c25f255a053403f895f04be03bc01c8cff0a7615ac25985d58e4a458c044808302b2009c1f580c7269515ae03f8aeb00fe00e4077814d04be51d45bd856b17061c045bc851d09ae25844ae81750c9214ec193907910ca219c43490c7235217b442c876d06221b241a9871d090a1e048de81b9036e17542ed814f02aa19ac39f816f0b7f03948b2456b92be33fc40640ef84be00e42b580ee87df0eac264437d8b7a17f21a4c04f07a9086e231935c81df01fc1a485bf04362e241be80ef00fe097c57985e3010601b401c914f173e25d44bb8175064e1fbc0a581591bb249442248b9507de33da3f7c25f064e01fc01c914f173e14941bd8baf0e022bcc2f193770d920b622ebc37f24a10df61be834881df01fc2df821b175e1c041a48b8904be00e48a78b9f06f6136c1d983270e4a0694258814b02b2057c7088397109646a482d897512ee11245ca8ca7004e0d6c0778f7b0f01086e2df834904360df61d9807f0bad086e26d825f0072453c03f837d00da0224041892f12d6259c5c38b9115da1c0483c85e310ca21a41a6910d064e46a442c87ef25461c741a986c926da1e0417b8299050e076410d492f84be00e48a783b306fa02241cb808300da01fc22e851f1eee0dec26d854910d24ae44b9897115e2178c1e3910d245651821bec25f0072453c03f892f17221c045c3851d12ca25a426d8175064e069443a814b20f2219443390c7235217b4242912106221b54366837d06a606dc9b691bd0f0205bc0b680e50e8224d63369164925f136c28f845d0a92219c8ad825f00fe0c9c0d2814b294202d4060945700dd21d6259933a8693097c95685bf04be00e48a7807f0eaa2dd45bd8b791706258c4af90790e0221943a4837f069a46a41a480890106494488692a3067a0d4c056936d0f0219840758d8916ed0d2683c88670bda456c43291a909ae0c9c0ba87010a5a25844ae8725034a12cc0a583111b6e5284242912106a6030436686d507fa4f243c083490e8219b443a45bf9242097e12f93f900fe16fc9378a930e020534544852909a200e412f853b1516152c43488590e920d344978a83126a2a342ee90bb0ee124d6549870109a214ec324876d0d92489c38e492f869a1d2426885291516152c434885910ce17b454987010a7624bc54687711ee63e0c3648457090a120438e8a8703560de42e790951d1e047c1eb492f869a134429d86490eda1b2437b848509021c840a5837906320bd42108049019a07a2496c743234120363a1849725b21e1a2dfc25f27f2203403f892d175e1c042df807f125a05ac4068baf0e0205345cf81530072097c29d86490eda1b248cf832115e524b601c834d0e922d5c1a9825f0a764a8c19a81a90ee6194c31e82269257054c242480d829a00e403f874312591c8e0668e8684bf00e48d5807f04be2a14937807f15162a4c26b87010a5a152c434885910ce17b401c8a5f1b462a241a6880d150638442f190a70296530c391480d80fe135c296854b15261c0443291a906b64db43c080dd01d6198485a8a868f8b0d3490745bfa2662ea21d1d07501b1097e0b5807f24de097c1d983a30a5a16fc5799389175d16fe03f8b570f8a0d6c57d45618766175a12fc07f00721d543a485bf0d16368c1a6892b1ee63d841a99261066a1dc43b986f728b2185c79386590452097c1a48e8f101a00d43f2880103c6158416e45bf80fe49bc26f892f125616fc5d48af317122e7c1908153126d16fe1a984df00fe00e490d88670bda24d418c8321069a2bb4578920f02a6)) (q (ReplayFast.packedGroup 6 0x52660db84a9240d51c61d9837b08c23a149ab8f76a8c7052c05a892ea8c3037c92a545d8de6197aa2bc14b14f1513628084c89e634dc48648f30a6eb02ec2279374a89715843e45429817250a29b8c35526e150fe2778552a56713bc1ed4e9581be3a521bec5a506f94a460ea830c9f2b163c948407fa5663e54102807ea5670764108807e9feb130c25892b29c5f3fd41de8e2e9fbf3f7c14c8efaa427199c909839c851b415c7f9828d1fb147b629386d3249d05c61ad9225108e06da0acc17102b2500287ac31b02a601dc87a5193869a47b28a9ca2d056e2ec2894c2b314a1414e65b89629a03150c680504f8ada54ca532ca650e393ede1ac873b068a464c25491529f4f02ec7374f9d8bfe17f438691288d273e7434990450d1a411a7ced049209e1a648294dcb9f3a4fc46e58fe09f3b3e9c7db82311f3950ee81c8fbb03ea3f629e8d0590e364142321c64327a1508e339935ea6b314ec329876ca397161c2fe83dd23231b8c9ac4a498b2e093ca3b4a47907a46a459f877b894a1dea513c62d0c4e2d724fec9fd144d29161118026948714ec0c44a3388c6153250ec3472a09283e39d919093fb508c5198a4313fa21c440d8865148e0d5c8fb9211050e0da41a08a1d148229145728a0e9483192c9654a33a8460d5c4fe93f310c927f69378a4906ae50ec3c18a410a96135c522870d09b227f419584d5146646b4521849b23961f7c466926f0eca2922a1dc7830a4629028e5c783239629021dbc3b706d150de2528438893f1f5c3ed88351082127c21c47838f06291e523926f1492471c1568a0ea85b0d148f15423a4de292254bc31d152d1e0e29a92db146649bc524939722d62b6c522819d13f903e61d080eb01f21e0a8cec70d2339506603481f0a81f1c24a745401865a47029f9c66724214c6e82a8fbb046e3fca7e0c6490a6a1dcc3b7931b0a263f029f3c5352793192c9d3c749069e1dca9cbc53524fa07029c4c79b0fed4e160758eeea42b0d6490a40098abe159c00446df8b321b7a9bdc5a307354dce1fd83bb0701227611486588dbf11fc88a889d0dbd445e23f9115113a1b6a400c42b08e11fce3f987e51002445a9b4c5770bfd4d9e0ba84f110994d963068220a6bb1934210525d879e49729a4ce7102ae39f29a1c017001e025299fc25d1a153a46a1b944b04a208ec7484d338d2234ca99dc03b0f754c56a19946f07a94bb633c9247272d49762d18600a47706fc56d517b89ba48ea87ad3151c211f8e07583550372518492e44ab811e13c429b8387227e1f8c1ea815b0956031c976419f833e4d940d246dd86b253b4159917a84cf099c6214157828611fc361815721ea1b723ddc1570f760e1244ac47f0d8622527eac1f704123f52996ce51077a410a8aac4d722a94c4626b852326853a561ad82a08dd71bac9064c7d855a31f2055c1a3033e016c02080aa9d27162c2db83bf0d3217a2253ce951d250f1e03a84611cb505f626e84a702fa0f1a32fc4e70cbd014e2718052a38f1cec1ac834523c60da425491c6a60f20f48d481bca5fb149c1a2923ca5b3171c96c4f758e161c1c2c386e11ee94bbe21f8443075a03c296cd0cd002e07c274dc4f30e613a5674a8e9b047e09047634e9b9d2a3adc125945c9d2b093412782431d613a4e74d8e951d260944a2e4e95848e3a5274dcfad1d3609147db52d78b924dea965c3511ad14ab628f84650a9910d61f0844f01c610d45a69292a47f508c556476586ae447227cc35d0ec910b624f842d106906f621b8435094a4c4207cc4f901f206f22a7c781247e10e227ac4590a9e219427a52a38056162c2009291877a0e02947c0fd18f22dec2368ba8a4ef185c840527382a6026a92fc14b19ef33dc17c525382f20c4291ec153210547de1ac936c9acb05a42629306901b05d4386880c908b51a4212480d865635922a7c83d218e203218ac7db062a210424c843689eb15342a784f510893db67b6886523ed006e00d802101e148de26693e6956313345584e11899e384287fc11f21fd3a5e2788e96a14314a48504d8f8a42363a3c1c4490f0529ce2698a72a1bf134c86f494b8892252a918c3e90c4548aea768864a4530d6433292108aeb0f9c3a48ca90ae93d862e391368aeb19247b085750eea16b42eb51f781c211648fb854f09ea12640dc93212875489e056942c908b127407088450869488e1aa82b301be0a8a907d469008a0e6c2d68732a3770d648dd520588d6518a4aec66112b947de22c854d1eda21928f3c3a707a5471e96b8810a37348444324e9584923a528cfc8650a9945ce39d8762a27b03aca3850eb9cd2042c776508786b6421a85dcac116762afa42ec85d0db13f761948fdc9dcf03ac773509f8d9245fa843c73b28e641d4465849d23aa540a83ad473119603ac965456b8e761dfa077c56b01de2df22b5c4690ad51dae1ad86670ed652c43bf500b89ca47827eec70d05ee1cbc39885a5096a13bc90283128d9f1b3c36b885a9f8316b420e4f9186b651ca7b0c7530ce63d827bdc01d00460dd407884409eeb17d43974f6da18e3d9607081b8837705ac0dd4f618a820f9ca8791b4828b135c0a24f4786b62a4a798c0df29b5383e2fb8e0e81ab012406a4ee786aa06ea72cc35515c9383e2f885869b8b05aca804d7184723fa26b0c2a706d13466326842299ef) (q (ReplayFast.packedGroup 6 0x55a001c19f006217942ca8003047a0bb41338e7f1ce205fc1778e8d1cfa11fc9a48143043d099e1148c4282af050c0ab821f8c5a1eea0cfc00b0bca000c11e823104521b7c0cf8ded1886382a0cfc2291a163d4474382ef025a3e241768f0d05123d7a005c5e5000608f41188e890452002c1d983bd0772087c0cf82e31e3e39d413382ce843f0bb478f8e751c02099c02393c8833f002c1de83b3000608f41188e89033e3c046fe8e711e0e010c0968099012a131c02f81730625067e7448f2700160ef41d985e5000608f4118822905de067c7ab8e0d043e3a320cfc00b077a0ecc001823d046208a40cf8e071e9239fc10fc0432a15067e00583b9077a0ecc001823d043e3a1438d847f0092099c1448e05012a02640cf805f02e64704273889b1e510a2623f803b0b2a08a416f93c30709099e0968e08843f002c1dc800304623d3a005c5e5000608c4744800b1e3e0bbc17682e31eae3c1c2c48f488017179400186df06f21894114828908420124a1081e905da0b8c2b682cf043e173c2ca837906e2073c096812307ae06942f4828b10fa07c402a82671c0e3d9c7858f5b00624dcc0a1800a84cf099c7878e0d02fe086453042678e3615946fe8f090d86099a43ecf2b1e06162479745e99dd23b7c77185898e361592144c23d0452220416782891cee16dc1458e63024e37b401882050bd10a261448e8310fa398c1498e8b0b8e16240f8487d8b9e0de409383011bda0f5c742887d1cfd0a261448291051e39dc745948d1cc5220611480d7045201240f4856d05c60bb42e78379025a048c0d283d701b2005c0f8888107f62bf454a8b750636381c1028f2a91033cb41458ee490fb0864a4846df9d123c9a2f4c5e91d0221f22f4c5950bd218ac7ca8e81103d179644c80028acb00ec2ca8e790dbe445c41386290aca22042f2489b84062c6a44cc23b1ee5099e38d85950062086413383810c5a18ac36c889b0bd5099e41288270f22220436c86290bd5000e744862504523c7413383b31c063cec0018f3721f62fa479c82471e6623d41738f048007380c79d859504ce0ecc7448f1d147618947448f1d04ce0ecc7018f3b0b2a44547a1822917d23ce4621875b1e7e1c6c79a86c30db2226444f87ff104e3cf41c08003189d3cf67018f3b07f63cf247ac03b11e9445611485af147607a40248be8a1f7380c79d859504ce0ecc7448a3b1e3939e601d9114947728ec176803b1e09380e7448f1d160708a48694a3b85da0bbc7828f4314764452133ce891e3a189411490d31e76099c79f85a5188607a45f48e79009a0bbc2008f051e8628ec8474267a1f6380c7448f1d0452434c79d8625077a099c1798f4305da0b9c79c8f370eb608643b78b0284cf43ec7018e891e3a08a48698f3b077a00c413386251e0a23d45f48e79254628ee177953f1e8523d68698f3b0b2a50847a1953f2229099e87d8e031d123c74312822914763ccc47a82471e72099c8698f3f1e760bb417183bd042e3c1479b81a502fe2982a9fc2df1e6943ee7448f1d0452342c79f858b21f63ccc1238f3904520bbc7a18d0b1e7e434c79d82ed05c63cd47828f370d8600ec38d911707723cf287dce891e3a08a40218625191216bc2d88f431e76542c5f48e7905da43eaa85c12d279152ee00b80d0a7934d0c06853c387e6035a873c0a321cd3a2611b8f449d031fac0f64be997d23a0473c823b1d11454678e8f2504763c82457d151049a22ba8a8cf4104663dc287dcf051e6a11fc16f8878a06701340f44be997d23d0411c8f7097d3094411e8f3896a33a3c7ac822f1e892c3e11480d6947728ec124823d1e6528ee7a0822f1ea523d673d8e89046239e23dec7bd17d248bc438881b06aa2b9458747bda06623d45568bc114761ef45fa853521f62fbc8a8832720720d445a880d701723afa8a8c34127922d4287dc8f5155a2f0451d839da6e245441ce4bc1837e00e247ac4df27aa43ec5e0816b09be0c7c0bd87bd17ea4f0c5f481c311ea00e451d50fb8f7a2fd4a5d814b02a643eaa5dc4df27ab0d54a8553c382a654fa8bbc15322ed174e1a285230ba543ee87d8be28f7b1d54a5d83450a5e40cc9e18be9245e4f54432886710d2431c8ad8859036600cc3de53c38eaa52ec556834527860202aa0c16324194f0e0df8dcf147540ce18e8b0e8f7b2ab40ba832722be40cc9e187bca97752ec5fa553f97c654f60a588a6aa770d6490855398fbe23343ed884101c219940de5537a8c2211c912553589d24ebc9af5509aa123842203d4ed0f6a4e6205ec0bd0c5a101aa99c3a108aa10daa1bc4fb286d1cde26886d30e021cda94bc6910d3637526b5cd5b0eb635aa3bed1e306d212a440888132352456c94b877caa471d1498953f58a5e0d1c9fa551d82a6448212fc1c304bd543e1ac8b56aa1b1b4c8c65509909620f49a753238e124c8a98ec16b06b241fa495c529125532b618f931d1959014e0b28052a0171bcc80554ff807e024ca7dc01701a553ce3ad8406a9bf14cc20f52f98a52054c0d7417da5f2052c0c081830e3605f293dd27b23bd536e29c8518a993126c2a545bf8e3a2ac42da858f0b7d530e279832d034124d6266852322fe24bc8908037013a166449a53a78a76194c9d354c1865a13cc044815f034152c60df9378a95f0d641a281b329431f24a4ed0c72352) (ReplayFast.packedGroup 6 0x4be44e994d1035924e68638865232915260c084f506de51d467d89e31332135422889870a461524432892113e648a46c789e919fe27c20c0c181135a13d41b7893913c633ec4cc844909ea06fc1b780eb0046007407d8ee492730dbc27a89ad0302147c4c883e10fc6261a0c0c90f135a0dbc0c089e308962cf44328803a18e1f060b593a48303261c4d6852d121e0dcc1ba90cf13a6134c0a988030892266427492db07aa24e44f8806d06360d140c087c122b617b40d683fd2a39200e48790cf13a6054c296837306ea3be44cc84e925b60f5449c89f100da0c6c1a288029df3243c1b98015004a274c0b381531e2d13d61b78ef913c6239427a866129d619bc4f94ef991ca0dbc070801d004603cc2bf857b130e0acc9b887db0f6e4a4c4d680d113d21a0c22d86691df129762918a5c9e3b1b4c4e24f0f819a195a786c4e31e1714e41b991689e13241436989169e0f276436989f49397272c36989ea9e0b3fb47f1823f1f3d3c0e6a689da936b1b4c4da4ef781c23bda771c3730df23552748c0e11dfd35261f084490a5a541406093249a3b3fcc80b823120a92c16066935c937b14dc6a449bb88ee0dd42738d009373320c1798d54936b1d848c392e693670dcc8678cb71d9903461b9801506ee008c299908b15c613849a5841d0c9a03424cfc4cd214d233e1b9814b02a6233c4ec478b874211443c549939a3a3a424b7c5230a5e14a44814953a8ce153447f845719b2242a481c37313ca51b44e248dd86e6264a3dfd1d325850dbe78188dd06de240c4b7899f0f7e254c4dc8ee31609254e46e8953254226ea064c70d0191267e863836f120646dc4b7495392a63edc4b7495391ba0dbc481896f06e60c7c4dc89531366264e3798d5492a70dbc481896f126b0d6497e48dd91ba26f41b7890312de543c4da48dd91ba26e44da836f12de24d4040c1c3010124d61b7890302d60dbc481896f063e0dcc9e291f91366052c29c91c491bb26d41b7890311ba26eca158b3a91bb0dbc48184d912de540c433915b06e60d146db814b02a626cc467c4e521490dbe4a989b3119e26ec1b789b5126a06fc46e84ed06e6005401192db2116264c4cf80d3279d26de3b2884726e1254e467914f1375233e1b789b5126a06fc46e88cf137a25bc1b983770a5e471ca5782c9057e02ec4db8953133e14cc326841c926b233c4de896f06b20dbc4da84ed0a7e33244dc926322c626cc0a5917922b226ea467c37508ee0dbc4da84ed1a0116fe3798b6c86df0dbc4dc896f06c233221b7d22f10ca46a41b789bb12de536449089bc86df25bc91788670bda219486388cf06de05d41a6914f12420c9c4d9915f137a0d648fb91bb2a7606dc39f874102de05b449a922f10d2216443385ed09ae233c1b7814b02aa0be436485be9e0749bc4de4f0189ae5432774c5311a912db62738b6c819314fc27580c8915f22bc8a84c9186b632424c8ccfb13213b8e1b9814b02a6320c4d94edfa84a06da757c50f0a12132269fc5071a7d3a363348b9c9d17191c9c14e898b1a0ef473c4e8784a63222741c7c9129910ce174872c8147028ca0e80f487870e841bd83e1078649042194e8182a6223a2f4c5e906e651b273ed5030936481a2f4c4e50bd1255695789548ce3119c3384e7586d64a548bd4b73869a468a5b7c31f1bf92d9e373952296c30e7c26e4a7f908e518253dc74906792566342902e90bb24aca8e859910b913760378a7b16ce13745b7926f16e6256453f8b55026529ee4ac8a7f16ae0d540374a1f8e220c424acc95914f62d9c50f907892b329ec4ac81c516c12db60b18494943f256450f886524de39f25b0d26316c12d3ea9d919a94f7256426e8b6f16b2035c5a78a1f0176287c037813314f60c741938eae96b314cc93e495992b201ba5a4c0df24b525664ac8b6f1cea2f045b3495b850e48424acc4dd16ce0cb4291895910ca41e42a5854d16c213540b18b49227e023c5a7934108c64acc2fc8b6c92b3256c4ac835506fe431c0dc81b701ba03ac0b4892116b253045b992110cc2362273fc163201539d695d8b6e89bb46640378e75143e06fc53f84dd063604ca73ed4ed16e539c622d8e709ceb39d45a4806f09d6422c5a7846101763cc273ac0fd00de2b8c5a780d7017629ec1678eba89bb39f473a85eb01362d8426e853124862d2273ec14b02a62d8473bc6f3241939d61a9932306b62dca738c3591ce1102641b84089ce354e47b24e63863e45da705c3590bd5381e0a98e109c0b512c53c4e0389d6490c2fc91ad0a624f4a700c4dd244137f61aa85ea9bdb0c7c2f54dd98a5229725f4c4c30e0e4c3a54ad0ef25ad28ee267837b08920e847e9467181be19c24a5cdb7228e06da47ac53b2795227e38585ef0e69226e8e8818291331bbc9d54881814641c243ec0311f2919c615b80bb102911563388622823701cc1d080e308aa046c5a684368f7712742a446df86f6252a32cc1bf233117ae26992728bd351b437685391c424bc22f2c07702a637622c4c5a10dfa15962bc8600870b476c1b242ed8a5248f216fc52d26e90a263378434843f015c1de807b280e17aa0cfc6110d5a19620abd2ef01ed002e2d1932a80073a24793800316063de2001ce890bca000c1718f2680073a24793819f0016179400182ed05de3e247b480311e1a05fc7af847f0b2a)))) (q (q (ReplayFast.packedGroup 6 0x24aa507c3ed284527d62cc8e78933b0ddc4ce48b98ea222e24f9cd45002927b66a3801493d7098462143f184d631aa058c0b107e1279e677801493cb2d1c2bb908090eb136c43a49dba52243924ecc535299d15d667f85748fdf13443f749cb8a564a024d9c44d215926c62929248935f0334860499d9ef6005245cc7111171266e29a93fe932f1c2c2e09484932b148c90446eb82961baa479c341298d23b601f936291bb1d4498941cb8b3a3c4c0e548ab809613fc20c941726f91f362cb90728f071e0c9fb8a488f0700d41ff81030185124629b84908cfb19f481846878b32445a317c62f0f061a1c10a82131c491e0e3178e231f9e085c7eb462f8c5e1e0c0fe81ff1c8d1e0e3178e37040a4022317c1fb0406080471f44f59efa10047bb436f8b2e51fa0c0cf8d03021a4434a8f8483033d4c3468f5081e7409c76a824920cd03a676a9067049e3f12070d0cb0a662d0431740d186ae283a064c34106d102de04e80e91155009629480b702aa06ba00ac36f0192009400a922f10ca431c0688081131503461b780c9002a48bc43290c724de0204843898e810303aca6a40158192009400a808101a2262c48b831f01c237f44eb40e1922e137c1b98c8302964f52068c01501a223f41b780c90f821f7c46694b7030103460648025002a034493784f51f6e220c18f8f0881a303241a2852f004a00540408373190635540a586c90362220c3e6885923ea32b4937891e810302044bb4015819200941b9801512ee279449089e711061b245b688dc802b0dbc06480250e32160c0118573003a3ba437e8bc101e600544c5897311b61b4c748401597823ba400a878311da1b4c441892111e500565e08ee909da00541a2852f26ea03444d386d31a0a220c3de40d19782005477484ed01a203844e58d05110627b2070c0e10b061c642b98ee90dfa13b47388d051e0e3bfa00ac4ed08ee0dd400a80d113d639c468089f4802b038400a802301a63e9c4d749418e760212485c73b120b0d6c83a48dd9e3a279233fc16b02e103ee2bf857301f5009646e867f004a03241b78cff12ee25ac26b83e108964fbc432883d01d64ce498848dd8cfe00943aa836f19fe4b6c9f38b611a5a25ac4b180c1089226ca33fc67f11ba240629a93970ab123fe27681c091bb0dbc06480250cfe14d496d8cff2476433c93788dd06b2240447f831f121524060ce89051201242e4ca85eb11fd24161b98449033a416c1bd890491bb1ef44ce891f13b205ac18f8a728cff03241b7802524de237433f890b19fe1ef2485c5230fc70f8422587e291bb279c33fc70107c7266442384fc804b49bc01288dd13b6250406489ed07c6265c0ce927f12150f8e06487191e0500961b780c911ba25042bf857b0cfe0f8c33289e70e3200540128d4d294e267422985dd13362f04771891f02ce27640a98f1893370dbc011801d01e63bdc47943e39336279c38c8d4d0e32529c1f1899c93371c041ac93fd1196458407581b892832374064836f0afe15ec4bf897724de263c33f866512fe1c646a68963294e0f8a46ec94111ba49bc4f648dd928249bc1b7845711ba263a4a0c0c906de25043bc897f245e2194673953a9283115c18a48dd8a4603ac1aa8c74919f0c6496e484f88fe39ca384c153231913f633783570f0113d64c789d913ea398c48f445b8cde4c1207dcd511e1e13d2064c0c901f60606937898e81f703ec22d8533019206041b7896b09fa1134224897f0a9333644b144fd819203ec22d853112e611cc28d836f0a6a262c39d853312d60f8427e884f217e231441f81810e1225fc66c854912c6196465b84cf2a3a23f2384c665167e129498f454986de032446d80e1003a008c07980fb03020dcc2a48a1b19b2258c65b8ef48a931de41b7857f0af625fc33f86651df9116e0c092c701f50326064818101f614fc664836f004600742a4868b0e12233c07988f301c2116c0e08ee4919f1a2c2bf8573119e26c46a884f525423c3a467c44d07e6247c34580150afe00942b992a113ea195446e81670c4e233c78d45498a7e33241b98015003a49bc48f89ed143633644d8899d1292025c2248077219e32bc72940c9830203ec27589f30192152496789ea8a9314fc6648cd90a924a8486789171336250487a89d6819303ec0c0836f0e760d64064816920e927ce1ac80fb030203240b4853f19920dbc73889f314ba23b439d907494bb07048b549f386de0d6407d8181019205a4773866509d60dcc1bb83750fb61f7c42088cd27fa1dfc252873b1b2a113422992a1135e266c3ea853328aa0f52384c1810afe15ec384868329d1152650d84eb228a26ba07dc54901f6279c1ae8549030203ec99189e681f703ec3bc836f0afe008c2bd801d15d103ee3bc818106de15fc011857b003a070c66480fb0d1230d24d6c0031ea52646983919e92df023c85549619daa0404813431581d619bc1ad8315037115262a4818092a7052c4b045498e1a152419581750af600746ae454986de1514937896f0a922194863899112a526660759254932319bc4abc35b2421254e3e0891e927305d48ce490f90ce456c9e2835f14b9200e1a291728a93486c4a944f586e60ddca6f41818a92243c0c084f506de200c4f1852312721f02401c37306ee14cc20f8987016a03344ab83411322200c3e4499186e6) (ReplayFast.packedGroup 6 0x78c2e085b30426085c6c382e3035636822d9c5c103c616cc62c821503560b82303c287196516ce0048d4f0ada010c0f4847708f6075c02f8a4483c709a40048d4f03ae11dc23d8cdb03c6181c2e08cd5042e30f4021805f004e02b42d9460784d2336c69c8c3d042e335457385b3850e32620f1c1d708f211dc23a856319820904105820919aa30f457385c128d23264668809d020216740f187e70f66030c30384af8c2e4b12134ccdf0012353c13481ab25f60d2c6d741d983e60762134c1ab1b2e12bc36880091a9e0a9405a834b03ae34d413a85c704d20bf2257c6d10ac600246a784af0b664b6469a45b38fe60b9496c8d411a5e33f41208c5e895f1b442b185b30012353c6c981d7016a143423a85010f0e07cc0fe81ff1a1a345c62082e5095e51a46918d5d1a3610947128d128f0f1e1c172827f193a329465c824118a6076a368c5b30012353c30e81d70fea313417482e3195a0c043688d731b5a333c6d08d3503fe1e1c01981d70c3a1fd46d0847708ea11ec05692fb03ca009c362805500b6201417088270f56042c744807b1cc63662368ccad06a602d42808c4d05c60ba40048d4f03ae18743fa85b30a1e143423a8d310356335466e81ff0da24bec12e8cd70eea1d6c58e842319a617ac19383ff14c5365e13f8cba9a7b108c99e4d31989a32b418081ab198532b662682e30a22143c19c4c4d8012353c2d98c4d0fe63602626c5b3035633323fac47908ee16ec2d285868b670c640048d4f0b661fce25c84bb0b3516ce2d983190012353c30e81d708f211dc3f985c70b0e16bc17c47f386321fc625d8cac8f0f09fc65546d184fe3262303ccd7080233422d9c3190012353c25c84bb05ea166e19783108b1b09041228d0c8ad30d2c03745678da2078c2cd8dd68ac700d40198cc085bb11d425b84ad05b9157e2c8858d1a450b7645894e7008a0f6a13cc3fd0f0d00266be821d0a22143c004833f067909a623c8477271907660ff8d16801309a413c800903b234c417182771a69076613b8cfc801309a4117809f03b200d4004814305ba333213cc269045e027c13c855f199a342401981430011157e13c822f013e0b740198143001209ec64e948d04fa347a004c0090fe6088216ec22f013e333c66082e5006a33742cd81e305ba1f8213cc26904f233341718cce84f309a4117809f0066050c43982790abe0b8c1808d968abf09f42af8d8c85c331341718c5084d308bc04f826905c200cc0a188730abf073c40287990fea08842b482770f3601546228d4285c308bc04f826905ba1f84774847908ee333c66081d305de0b843cc87f526ca088466b860704ee16ac66185c70b0d0b862d98cdc85bb1fc43ff82210ace0b72134c27d045e027c66d8da9028609a468f8ee90fc21fc43ff82210ace0b82134c22f013e11e423b81d305de379c36288070f32217c3fa93650442376c303855f0ac609dc2d582690b0e34f42e08dd500de085438d82b50bcd3ba601a820703b52d2e05a850106f21434212847508fe29dc5a5817f0802362a773c0b50a020de4286842508ea31747128c3c9a6309dc6984ec78eb6314275bc0fd0202025402d8c989d4714446574e9187e64cf273cc1252869398e1d990da9ca71a2c16b4e47808a22c2257c5bb095d38de28084ad02621552712c47f08022d2a257c47908ee167c9c54471895a12ba19bc381066e11c2711c22d1d8d36566ca8e231d4608ec7584e2384a208f47f04d959d6e3f9c11c90129abb09041248d1a9a5b079c17b4d018e7654da65bcd2d1721316e2b6856f0d011e1e1ff8dba8047007401180f08f0b133c926407d8252070403e8cb70252316c152835301ba1e1487e81750f0e071448090cf064e13b48458d0117222e9c5188bbb0176134436990a10372052c3ed81a10f6e4cba680cd01145e2e3c05d9461102a1f6c23087b717023536a6681129a03491463ad1d911951e1e5dc8a2d038a13b48459461171a1f6c05d87b7102a044c230806d24d22dfa3c2c12918b6071463a84ed16b6140c28287850f0e10f4680478589861e1421f407d80fa04a462d81c521720b5a6a3c345250934162308f3085f7140c21f407d825207046828cb718b604a40ba81c5219e13b4845807d0342351c1d293a907a616b42d882fa9a8f016c94380949a8b3514768905b07fe418203ec129038a13b45ad85070a0a140c2808c5b2116433c0ba8cb721fa05ec682818f24d201f426183ab00ca357203ed2870a820d4c264843f0dfe0c2c570833d27c201f2570c34b059d01f63309287072e0a9406e833d043a02b4a3d92fb01e208a4129805500fa35145708d2c80fb3f6c82d8e5720be3efc10283bf00f935166a2906707fa3b6a6a2c3fb08023b52696c7bd17e5343e05680f09a0b04a419381c099f711847294cb798b604a45738cb70d5e07040e284ed16b6140c21f8327098605d41894cef97020dec5d24ce79202071266ccb7d08c228aa65bc12905ad32be287833c995b12e4189407d805e076c64f807c98eb140409481c124fa0712635c3331a1d30d6015810d00f52db636994f4967f063ca7d93028aeb0d6490c41cb8a7615d201ec03d03951c262668708900714bc4014a3b815a527a3a6c525147511563a68454967b134ca8e4ae98b2a4dca4cfc51f133d29ce12e910494bb047ca51492b89a6)) (q (ReplayFast.packedGroup 6 0x1f5c8c388351006182c2c9824907f21fb236dc5ed12551b4627891888d7f1cf49a387628d431ed43db90c710d61eec0da461ba5321a82304c369102220648d491d51cf916e61139395035214622dac24f0f0516ce25c861b23e5167629791e48b1b13cc19692bc8acf165401b83808ac73d3c704810b1d09157e35783da89eb16441089072895f15b464d44778a76108a07ac12301e90bbe272839a85cb14dc49642e3873614dc41842bd8b4a17f215dc4ef07a909e627a8e8484d3405c779827f1fb109663019050843f189c5d441f58b4616848eb4011802202520edc52f0e7214148ad918703624b7c3b041cd87ce4c64418417f9a56355c0fa8d0280f30d64a4c4009864e0682002c1cd000a158c004807903b61f843ff8cdf10e635f203cc0051a49002612080050012353c6ae822904d2347c93b855e800b05fc03c8005039a09a40048d4f043e04cc12e825904f206ac66a427984d20734002807902fe00246a7821f0266097412c82bb0356336c66b82bd0b6a162c13c930922050af623a8cdb19ae33442da933d21b60fcc1d9930a85770a9434d918284b311d46d28da91b424a5c30485b50b16179c43f886104f218c47488d98843f12dc25c8229048a09648698ccf1b5236842d586d11b3200cc34a81e90b9a010c4f28c511956042c10f417f80f2001413480091a9e12dc25c817f04520aec12c417f80f207340048d4f026609740bf81d19b4a06ac66b417f8012353c0e6813304ba140403c800504d20a94287929702fe0ba43ba81d1057a0b860d58dac857b1c6423a86b52185074666d8cd5199e332c66e81d10d861d6c49f90f282ff073409981e70e3201e4002847908ea0af437e817f19aa337438d8ccc82ff1c6423a84790dfa06ac0bf42bd8a02143c03c80091a9e0734099825d0ee5096612282491b4905fe6d08d810e3636b203cc00504d200246a782ef05c601e415e825902fe374212cc259096e12e415d42bd80f212b400282ef09720b8c39980091a9e09640e6826908ea12dc8698b1b03b20aee2d586d103d221bc2e641d999ae377c23f8dba82ff377c38d8d8a80f309240048d4f04b207340994005839a00246a781d9000a096417782e31a1601e4124813280f312b425d81a1016a1e1c23a8cd718ba36ec6ef8d8b08fe05fc53340059b5e001405a81d90f0e078c6858229008602d428081d90a1a1e1c21281cd04d206ac66d8cd719a232fc2ca8279006e222444590d50f660e041d98eb7141a030c092809d1931001605a81d90f0e0734134800500f206ac61e4079816a07643c3807903c7370c2008de280f3091405a81d90f0e09a40d58cdb19ae01e4668859504f101e6015810b11161ecc14080c3198602742e08b47193100166d28c51199e36a46cc8249021600ac2ca840104f2222444590d50f521ecc43c80c3000a054c03c41d98b4a07340048d4f03ae02d4286847908ee140430b825d267e0764707813321a6091420f865d069a31446cc8d9d07760ff457e41d983b200246a78a73069a36ba0ecc0091a9e09740e682450265073613480091a9e12dc25c81e3057607f40e681d90da209742e68d0b18cd076615d81f31a49073615e82bb03fa07cc0fd826908ea073466081d91a12347c6208d1b28d2344c2ca840104f2222486a908f1a460b940d58d0c839b0aec0fd8269039a0a046c641cd85c20af415d826905d202d43c38de3039a06ac66d8cd1199633742dc860906e2165413c86c30eed0b8615d81ff03fa07ec0e682690012353c05a82e1095e333c6c08da51b520ba430485b90f0e35cc6d68d990d86164c23f837110b6209c43c44af84b20b8c6858d86857b0aec0fd824504920af46ae8da505c6362a15ec24504520aec0fe81f303f600246a78475095e158c66081d91a1231042c682e51a0e348ca34859f0c2e02d428685011a260af444a8755083e1972257d43d05c10aee0f18d4284f31a4430484010c61078e13480091a9e11d40f180330b66291415d8ae70b8212bc6ae8567040e082436d94690b3a218c13c87e7196a36fc3d9809d02021004061459d9b1636ec172859d1af21afc6ef427988ea51a42cb88630d2218243f4888d0c62100413c8db88db71fd4630456795ce347c2afc287193912be0eb847908ee12ba15ec3fd1a290aee52285b303c609a40048d4f1696159c11482411aba0aec15e89e51a3e345c64e82151a120b946838d230abe050c3618c4f100a201c41388490f421b6c68985a910011b6e4fa847f0bc61b6a400c475008a0e6c45883b307e6200468a45678b6629140f1803304d230dc103820b1b0e0b946ba856718a6375a61bcd1f1a2e085468482e5186e0a146884a458b66078c52285c1035634341058da096972d2c105820918b12d2e62082171a2d29162d982691a722d2c522830105e92d2e5a582851a3d2d2e104828518c12916688820918a916ce2d98d39148a00246a785b30da230e45a58c5118ba319412c824921a63b9c62b4b4b948a30e40048d4f0b661b440f184bb095a084c10b8c4d04b20b8c8698d910342362c6c282491695313601980b51b4a36b46d08ae70f0e35cc6558d9903a2050c04e805706e211fc3c7881f10f130e617782e918a2084c6c04a458356078a3fac28718711fce3ad8dd68f0f143423a85011a791b460eb847908ee185c2d585868b67) (q (ReplayFast.packedGroup 6 0x2a8e9378aa3173d32ce6838cb3174a2f044fe8d0916c62e9a684c9211a0d32ce5cf926f1965341e6848d07157a30549378c1916aa2c62683cd091a0e2afc9378ac3152e299a683cd071a1205aca80831b1635341e6838d08886b0adc21a4d0997422e8c544926f234a2e9a683c31f1b8921ee43d950099fb4a2c99087c099e70fb43114bf98d9247725e2c19d0896118c5e28bf919bf13c404794e2978b118c22e8bc499b750bc1374cd7a4564ab266ad387116d334e5b189fc82133aec73781091da9334600694fa999b0d6c3384409817614b41f085610811332e513862b182d32e60978ed4994b144c28a83389923456c50e4bdd8a06144c3b84b63a8c2211ca5b4b5d94fe44725a9c73b02e12cd619591fc857f02e415f912e8c67023c2ff40d1816a09ca064c2b506ae199c88e80d101921dfc35486a70e061c143a0858b0c6526be07591a690f3487ca304819856a0d5c1b48811103246a48ea94c9223918261ab83450c1102ae59a80ab033919062d285af0e6502ae291864110f202ac49089af06aa48645728c90935f329460e40ab8c8221e4291892101564e9c65c834116ba2d8c5af866706b246e495540ab90f20d3419389210a7605d4324876d015648bc43288711036431c1aa9371010206e44fe80dd135e072c5b18bdd16a502ae29d86490eda0d343208523183a0d542ba80ab135e2d7c0e5c3411ac102ae1aa89cf19fe15144fe81c529da3db44328bfb245a48140e584cb178e02ac84a49af935e2c14179896f21b52f76a9d8661126d21e63208ba324de48bc43290c7174e0d6c908936d1332198406e89371725190629184f3065a05d4406870d124246741898353259232cc1b09219199221e45ee8731132e0ad45f180c90de247241b484dd07ba0fa41128641067e0cf491885070d0a51f441880cf221921e649092c9196605d48ce835319960cfc43c4ccb8a4648641b482ad192121e649092c9196605d48ce8353065a1c341898341068a137438681750a8a332c4fe81c51eda2d0c5fe88791a71332e27989af160a436c2fc896f05e61cca661c2ad0ba5330690b8c1e9973148c1aa921906d20ad41538b5c9923324458f4bdd97ba3062551cba115462e9a65ac61d0b8a1a22659cba7160e2e92656c1c51ee532aea298c69188132965838c1a97bb2c1c60b4b35966a2f742a281c324362194863892309b22e8c0b5925b0072037c4fe4b3597ba0674194929f27f62cd264ed0c712452cd690d8865218e13645d3835d02d6496c93c80dd0f822cd45c94c9b90ce48b2648cb0716392f760ce8bdd15822a246c78b8698e32af45f1c355056a174a5eecbdd170d2f86863937097bb2a8c5b98abc97b72194a7689fc970f49bc5614b078a463242551c66706b64844432922d093a126c4d3d125036d269606391ea81930b0406449a386b64fca0cec19d170d1b4604786d0833b06745ed926f17c6363c5f0950f1546268c9648bde934706745ed926f17c6148c2ba835915ca2c1a4d0c3ed08850676638819d13422a8a461c84700f106764618bdf0cb227f40ce89a517c506760ce8bdd11862f7c4d389a310ad230e4618c70833b0674638d26f17c506760ce8c9917c1230e4618aa3178227f44d2c19d18e22f82461c31f02f626945ed88c3177b00e491989fc934b49bc5f189a1934226940ce835717c24b948e387df056a233403c419d993a326c4fe853525b648ec5de819d154532769508bde99371d541ac92a117be1c0406f8dcf03720d043ef8b61119a4f9c88e8bdc99330ad48e34c7185660d5c1a2836929da2042530d52f11951e8e23680df0f46432494d47618ec22982633cc6718e23ed41288e9898e309341278ec498cf3b5c7e3824b2099318618383051529100e332873b0a56189c1f08a47106e22dc20141c7838e3d6262fc533125904f633b813c98b339447dd821120a1315e7659055047a3fca627d40d07ce315a626cf05189e08cc6264c4f989e3eca2b2c5710ac9315e006801701b1315602c85b72811314e71c82331c51081e1038fc91c3e085c7d74021867a1454010910c845f08bc80b8d711d7531461bb80208167140c28380b2845f08bc7f982451d59081e6288e49040e390a628c20d2701313e782822d1f5131367f6822b201d31069ec8c41298a405a620d3e3045a3eba61ec37506ee10fc00a4c399b9630e461e822d048e3e8a61ecfad04763e6a61ccdcb27e209348c24a0d814e283261bc43f17874bec9ca844096974f6c0f44b2d8a4a1e1257ec6b90b761af2010c37508820052009c0210025298e5568ab901d631c49f74a45925645b4972499588ba2652117c22f045a3b2a118cd95046229141178e22948b08c47f882451d5508c6123824904623a92506c03f01b127d623a94da93cb0c2c3638cf28dc313cc44f86e11eea3a6a44ac0031e8121e61f3946a862305d40d084b3062121be30886ab224516f62de860090c712ec25c831090b70a94088810521d521262b692fe8feb170469c87f4900b0c842f5480182d613644ca47f582ea2d0c85486028fdb0eb40f84777861a171c3bb47e18d0a316c9d444358cd210d23ddcfdf20d11ece2bc91088f4348ac91747878e9214ec596478380da4e623bbc1f10e2a494a3b0ca6306f6299a38dc173178501e61ac92070e061c14250873b0a5e220c8e38079295e) (ReplayFast.packedGroup 6 0x2b5c27581c106b21f545574487814249bc1108633016d088611089352a2e471a110c345038e373c50341c7868a29da0c3c0a1030e1c3419590fd02ea0c4c0e287f4830f02841108187038e308c40e8ace830f07241948f6b05ae061a151cad7103a30aa110c1c9068a3dcc0e38d2f1b9e28020e3c34b056a0b540e341718cce2d3a050d26f08fa121c27589ed0e1a02840b8817506562034a3a81bf034643a492b893900da0224041920f02960d4c11082a317da2cac5e882ad06f63d34168834b053d0a8e15a877d067e1c3c14fd10d02ea0dfc18980271a72088c2e58eaf067908866188bf51666348c5ec41718142121c386926f13da13ac2948473016e0d64305833f06821c3c3198911122a244c56782b50cce0ca490887c91096224435f86a3029605540a782f503ca05c40b484a902de0c4c3b281eb118a23243fc82a3053e03943cd87f704421d04307883482e3199c0db81710fb61ce43a087f902f20c4c0f582a3053e039c0729389044105e60bc88b3221a5492351c5290d4606ba35fc359093a126c0db88470ec91a8e05a9121090a0de436487330b9e1a8c312840108422aaa319c3590a52054c269816b01364b9418d87d7165624ec49f85ed22661c140b8460b86b20bb490b8ace816f2b5c6fe831b16650286243926f0a520d140508175065651d40df90e924ae052c49c8353016e52840d840b7868a14a405b8bef17a60f968b38e10816f0d1429481b122b6462a050c34501fa14a423986330e7632641ac91c7295e4bf4484890700f22314465915b230e20d48b081b11006028430581b9036e05540a7824907f202dc0b783e48cc74f742424633868a49bc3198a7715a118ce1a2870d24de121c27580fd0a5211cc53b8355123a246453882c52a3250b49428369225e2ae40b7816d01ba03944088813102e456c8c3889303621afc19481550f261e6c3d88633155a189c8df875f0cc61b3a319c3f3126e030c3308b18890f49bc5e3833f068a1c3442e848716aa13cc87e8175166a0cac2d086c922fe0c4c0a589970c6606825aacbc7067e0d1442e8487169e20746ab44878a52308c1ab8667056a48443e4884b11222d5487e8b351a86173c364814b0d46121c0d7862508020de405a842117cd2d56564892b0d923f7242ecbc7068a30ac618881d184a2cd45aa8d428e0b1c14381874110b9355e3338ace978f14a45e3835905da355c6aec4cd169e41e41db8865050e47da6abd21718462b145c38882978f2f1c40e907910ce456c6db814b1a8630945684d4386521c340ba8d3d8626530c698c9971a7130965f18ad6978f0ca43868c2506aa29dc15a8acb23c643f40ba8b35093a168418986c9132e4b343198bc69a5f0ca4386847d02a63c44a2182f10e5e455c69083129a570e84224883d2301348e2f08de09177384489088bb1795347e15a82ad165122ee1bc84f1011e22ea68bc67921692fe61a8940a8e87133c848470f86820d145b044558e1e0d443a189e7295a192c321850317f2470c22a94e89a2b09d405a91af035d1c3e373870e9a270ad489447c7874211243e34d1185660ab450a49af88a626ba684c5ed1c21341e299883099cb309c40e8ad2993b14a48b79175167910262278408982b00fc9a180d297f334fc654478b81d61e2c0404bdb97b62532422c52908fa06c40d9814b016a2114a614bdb97c21f225e3c14b298519ee33d80f6977b052c03694c2970f1b2459a4b558296427a58dc7f506252c66314875f8ebe2fe43514abfa4ce1d7a557ca050ce22aaa150c35501be0a8253bc35505d927463299288939b0ff4353490f8bc21aa240ec16b16ae243c90d439d8a5e33921b6c34d16ce538440e908881f349bc1b68abf01f2248c3ef88cd0fae456c4e689d1019e1a2c60e839d00f22c6460d436d81f2033c1b68b8716362b0453b81c3157600e45ed922e94ef0d5429a93e716b629dc2588341054e485494286610cde03742228aae96373edc18e8a6688ab491c112845486db03e41b681c3063e2ef21b6c0f9019e49bc1b64a098eaa4f9c5b0436d863e28243aa93e716c20d04153836d193a2042504c31f1636282460f4b1ba9662d5458e40f9819e2e8c9378a8902d6137c4b98971174e1c041ad951325ca2e7c3ef853f119a49145d2874927ce14d496d8b5b16f212b45b9834d232606743b980f90c6e2e4c2dc833d0a2a1b9ca35881c90f719bc227887a96334f9c5b98b5f078a067243dcfab26090e7655f8c0f2a1e3072067cd07019e0e7460a8ba106aa248460c8bc113fa53b440894fd16310e760678c1517423034917887110360d545728b18819f341c1ce80cf10f52a8e0719532819f2e8c15a84ed0a7e273c4e689d106aa49bc60e8667242e471ca9d833f0682306c408889116be14d43a4837f154627f4a308e710ce23a543ef8bfb033a08744668653067a1e0406488310a2206a437f846d019e05d4a728bc6954713b40df8b1b058a471c8ac8c1a90f70e746078523174602ac231854d10ca46a48638d0702ea0d541938921183a457c88e439d9a0e21ec5518bc113fa49bc6e7839d06be0c7458f93710e024492659d21512ba4a1243dcaa31a0e21ec291922f10ca431c8d4817512420c9c8af92d10eca2c7a43dc2b506aa2c5c18e887a9547341c659926f174e1c045518535247627f45aec35b16b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30845fc867117c9163605083b7068a309c1a08b65067e05dc93785290fda2b1c0ba83270b1a308435f874917f22f946108667056a1fd4a9d884b0ff2182c131880784a6200e69f833c8c17182c17b47f996463084817868521da22ec815814b0bc21fe22e4c335061a510443182250b9232822c6c3b7067e02841a08b65068a309c3f68ac7064e1fd41bf817516ce05dc1ab874913be278c294864b059a16343eb915b0bda34540f287f7067a09c428380cd0eda2f9436482f30f0a1fe64b78bca8fef08941118587004e1c5c63b47f58dee34b23f6c0a11bfa18de18d8b22876f05dc1db83570a5235722c6c9df13c606e404080dd17fe04f42c3867313410ede05083b71b9e292a1dbc0a102ee0d641768ac7064e05d429483b7238e0a7490a8369250a309c0a586610cde204c06e834d12de0be45ff85ed17961b2449b878517c90ede1568b2282ef02849378c2902ee0cfc1a0834516e230cc1db8a5927364dc21dbc0a124de14a483c881d10ca219c56a90c70bda05d419380811812078465b83b7029625bc17c8bd70d921e120c4cdcf14b105de93780a1185241e4438881b02ee29641aa91cc82ef49bc0508c29031205dc5b882cd0696405c151c2ad166105de266852906aa05da0c4d26f014230a483c8865218e06249b88a58831302849378c29103a2b5483c8865218e0c9c0ba82a3067e0d041a28b7118664e9c65b808118120edc0a5896f03120be21dbd07910ce17b423e917f1c221b245eb81a319bd0a8e050926f1852207456a9079064e05d4433915b185e36dc0a5896f17ae11a45f18c33069a412a0c4cbd70d92267a09fc08f25650286151832d06c213cc050870d02ea1fb418940a181420a8c0c4837f065a0d8409f84f30e1a20340ba8cc90626172c2878511166a0edc19f8147067a089411191c903de009c223c15f03ca0bd21dbc32d06c205d4279870d0626172c59a86c90a52111c83c83b722fe219c0a5915b000a06ca223c36102ea13cc196870d0626172c59a86c91106143425b8189164a0ab41ac9215250a198433780dd088e300209fc2a3014249bc09f81898e921bbc196858d25520d340c485f523621dbc2838637195230f48f9413f865a05d438684f306c20c4c09f87ed8b961404963413f82ea46741a9870d06260d8427985cb096e143409f8c2b20f2219486381b9010203742208c0a876f13340ba919d06a614a41db413f8a1a12dc0ba919d06a60d143f68b27055a1fd409f834b059a356a3fac1c519d22b8467647ed868a14a426695030ba6219c8ad8db70366052c002413f82ea46741a9813f1a8e0374075844118051e668f9949a8e0f1c2c3838e8a85470ca405082a32542070c520834d073e0d047b942b98dde29041a6864312a90a8e050926f05460ae483c8865218e363ca878359169e47dc0db866102d20374386831301022adc09e87ed08890ae693780a1054614a438682b909d6286c7018b5b113e1cd439885030b9e1b241ac8883148a245c54f891315561e143a6884b156e431c8e481b90ce6037422142b986b20ae45648a690bd70ab48e342b9a5fa17ac18d8b2485471e6415c82a3103a29c41aa8cc28f331c3429f84eb1436380c5ad80b70e6a1cc428083450b9e1b24451891b123e2ab4550874d29362ae43afd30d098a1df215cc529164e30ac565831b068a054c26987be82ef0a9c1db411d8586118403a811c828f0d041a284dc827f2da415c8b26814304fc95080a0827f1e6423e80a10dde0ca43af81c30e1a41e443385ed22b613343aa85290e920d3417c82f7029601348bf912102ce166409f814702ee0cf418984271b6e1fd46758f5a8feb0b6c36188a1100d0cde33783368ebf0284964875e8fab0a1ca9d475f8ebe2b146fe831b16411ec65c3917e8f3705b48b24799a59202823afc0a1259202843af926f0f360d343a486ef038611f43cc479b8dde070c294847d15960d543a4834d056a133483c921906d6219418c8a430f26431c17c8aad14c619840dc814b112e037485a8aa08ebf028437781c324de11f43a4834d0ebe1e6615a87978cce1e4e386832905f20bdc0268167034e05dc19e8313084e3d847aa477d8b960c4a3afc81d1bfa0c6c59346a3909a41ea243c3590d9d068e0af8486810705cc04181a2890f0d440f282fe853b0d643be422186521bbc3e241878306043497c40a1830e02849378221090e1a8c5298c310a520d64a96946101be1f5c3ed915b0ff223cc26e834b065a13ac29f870d02ea0c4c0f585cb053a1c16287851115b11a8e93780a1030e088424386a305920b5c19684eb0a7e1c340ba83131ada172a0e6c53303991b3e38782bf16c11a8e52d84eb0a7e0cb43868175062654b43339217067e0b5c2e585111ace171c89b8cae8c1f0f9ca3e81f10756171c8da460ba56a0bd2243d26f0142061c11084872a42295439d88df11c20d14275852908e60cb444194af00f21b24462870d02ea456c8c388350e66200c1ef83f90c4a28dc2998844890f3264a9084868b9713242e49418890f0d140c38221014249bc47888ef065605d438684eb0a7e14a48ce831306a60ad41b4928523c6204c07380e502da456c0d8814b02aa530c3cb805f0f3221cc16b81f11aa61722110c0a124de08842438c31159e134c0a9835901360c6c5954487a4de02840c38221090e) (ReplayFast.packedGroup 6 0xd7c01284870cf305dc4fe84c70155121e012832902ee121a263c0bb08ca3cc21ccc32d09e61bcc0b18e7f0b7e069426383988c671f548fb460f88924baa1afc17706bd04fe04785f9268204fa2edc679281d175e6db915b10ce48b41aa849d129516760b084908b1b36dc4a5915b093a326a27ec3a505750d7e012835f0d160ca4386836124de13f429180ab07e614f42c684f302ea3324406919d06260d4c2e584b70a1a144459a86c90de216743f18bfd261a175a2cec345231e330c58f458d8b1a2b04a878c1e8b1b363c9fd8ac289fb0ca438683611822270c4df8c13068a14bca5791c700f20d6446288cb22b645840d892e5036e052c55d8169000a13cc3be435f804a0ca438684870a4602ac1f984fd06be05d46a18e9b0296057c3648bc50a9a219443390c72352163460b8c1f22be1d922c6c3450b390d7e05581c31ed616341a58f73068a0d7c5ab8ac08b1b0fcc32d8f8f1996289c26e44fd804a0ca4243892106ba13f49fd90ba89fb4fec6384487982230341a2951b242e304a203c4e50de649ea1ccc3990e650f963798b3903ea0f0a1d8c5ef07610f0e38683290e650c961458ff285930a2c7ec42bf8ca64b2a0bbc70d0652450a069c52907c903462678449078503260ba877c81430d64a5791c702020b2446181b8804b14a406880d302ee0afc243802509da0284159832702ea0c949f380c901be53b43da87c9274e13f45f540c981a605dc666926f014205dc069802501a213b429482bf090e0acc192874927ce0d2c20393a702ea26a44d5937129da199c74a87df1022224410e88cd01920cf43b2846d0a221bfc2a98bbe880f03f406f80f70d0a199c16b8eee864b00940ba832701420344069852902ee0afc24382b309da11f49b880df29da1f6c3ef87b50f9221044668325185a101c60384c917e213f605d8a7912a6044a264c175064e0d2c299864d0c1e20c418980b50e22497c0d744078cde3e44a1b84fc864b0d6406880a10ce2422c5f842bf82ee0d64012817b01a614a423983450e7652bc7db8883238e0afc05d81010dae0b2416181b9064a1f5c4059187106a2184a949172831314cc68c4025804a034c07e81c102ee0d6406880a10a5206242438ad327ce2b341649333153a133c2368dcf29da3cc43338407112206ac35483bd26dd062668891c6804b05dc1ac80d30a52054c42a816b25ca4bf476f87d70fb2456c2f691f5004a2cf47008599070220943c886d90d821c0c98e40d382ee034429f80a124de14a40c4833f068a1c3c2c688e311ca295c3a493e714a2176c50184ed06fe344c1ab86670d7e484ca9d8319109605d45b3860b0fea285416b81e50b921fdc19e8511035244341be8633075a132418594830c5e09c4a4f909301a518ce51e80f70d0a4e122edc0a103121634068870f068a295c9f38a511a26176a2c6c0d1296205dc068870f068a02842c693e715a6382c18d8b2e8b1b02842c68acd16520c6c6fe458d81a205dc1a2858d0a6a028468f926f13da0d64387833f0a5211f42ed890d14da199c35f92132a760c64425860b0c661b24242848103561c943028a9d0c060dec2f0872315511c963c28ab50d0a1c94075812f025239b23c2c6c90a6a0784554878524862a72392cab50d0a03ac75c81211ddd18ce0f2874921120be412e9443221a0cf22edc0d10a6a05dc1ac870f067e02842948e0b25ca291418d87d70fb61b248ad85ed112642243c3866725f22cf431289cd16151636050863315a506260bb80d101420624276858d064e05d4688829d238e052c52b85db03420d3456e45db814206242c6817711ca238c1ac837f0bb6485494286610cde03746c48a3c8bb70284688458d82ee0d6406884ed0a5206fc8b1814b053a06c43e483b7a18e52d4a9d418982ee0d6417680a1242e2b34068847d0312471c1568a6c83132b4c1a692db1f822a74554949706f6410a0bbc0a124de03440bb83450e1e30cc29a93e7185e062456a923b14b20d5433893a717e50626050926f1bfa0c6c5984177814249bc0c480d1014249bc53b8ad509da14a4a3a81bf196e1c948b1808f02960f945eb41718a0e47ea068c0d102ee41e443385ed10ca13341db8341067e0284294847d02e216345b387490bb605d4193837f0c16074c5a786610cde0e7c32587f503ca47dca7680dd050e0a4c14c8021038a28f447290b5126e1fdc51a90db14720dec79d4021859a31443fb833d00423f3428a81ef0c4632822edc0a102ee0edc068817120f221941a081c3169e198433785db2a1e47dca768ab501ba0a1c50190b5126e0b3454e8aa908ba3d3a2edd50f14f916360508177076e0d14068907910ce17b443290c7099a0cfc294814713de27c46728b4f23ee0204193837f0cc20374603860b03ca36220b8c0d102ee41e443385ed10ca13341db833f014214a40b8858d064e0dfc30581d303ca2d3c33086670cde27a460291f701ba36222c6c177014203445a786672a1e2b320b8c341014205c45b540d18142034418c83271bfa2b1a068c0a1076e0d045b28345184e1d240bb83570b1a292c3f693710fae456c159833f0a52034456387f91bf903463fa864b1496037c0e28b670e92277c4f185db100e0dfc0ba82f50296057c0d787f701a1176e1bf81751a2a3b840f287f7067a09c48868a5d0bb51fe631b8ac68fdb)) (q (ReplayFast.packedGroup 6 0x19ac06e80e522ca00a43c247e3a19e27f486780b7028200943ee831d16391f7636e80b6827745c409d47b99bd629aa0e3cded004902de01287dd038e02dc4908bc114b502de0e387b924de02da0e3c7b90fba49bc01286d3038e00945e0834506aa1e7418e8a18838f0d540e380250da60d148f7879c8fbb49bca90802506aa4dc4863881129fa2cca1f5c3eb26951f560a5806d09211ee686780a101f21ee4a5889fc8f73433c05080f909da033c3dc90b92116067405d8dcf068a2ff42278f308f73433ca908c1e8f2f0d6465945d58baa1f6a3aec75d19051e4e9378ad08f23113c702478b807e2cfa3c3cd1322a51a1e01d86868f0b30f46c44763818e43622dac3510fe9027604e85b48e4b08147494561889e158227ac02f09e9159e20085668e471d44363470b823e23b2381c12514751bfe50d8e028d7f14a459e459d80622ba2251c4e70b390fe6917802481431c640504141868a1cec297802506b2491446291870ec61afc380907f094620d41fc91c7119645840dc810122b606c40198249013a4c740a091ed0f7105f626d817c8ddb11f4a3846d988da21d236bc6ad12c11b063858be88d7f14bca57407f80da01fa354c52f28511a8e053906c8cf31c5c2f5463fa27e0bc48804637a43a42f440885e32a764db4a658a9e8c1f456ca1446098ea252522f5c4c30e224c3a2eac8410239131e0808dfa892305d4004435f8382432a03cc1650921009603c80a1004a175426380f918360d142f58bdf28ea0d7a2f5c5d5004a02842638c1b068a17ac5ed89fc8bd7009405084c701f252c403c41a78a6211d41f38c5f281a069c4d295152219175603c80a1004a14d4263927d01f1174e270908a89f31d240bc86a2898f433c03c44938cde2a8a1f7c42901c6547a1b4c673044a33ca15ac5410e2e0fba153c52d01820a9c897422188b219bc4c8411d87c2183a03cc079023a08840e29262844301e408e8163229e139c23a822101420dfc1b0817524c60c9c0d0896f0efa04942618c51056a363c4f78bd524a213543c58ca7180d0ad60508c270bd62c8a08ec0a1004a303c055811d098e27f208ec0790142009408e8221181e02ac291832702ea363c60d834d06b246f439c8575139e274c1bf87e317f6072c5af844705470d343fa8b670fee4d3419e8d89027a141c339836c8443088403c8369229e028415a8c3306aa0a8c2e943c589aa540a1b4c0a100f200944908c1c863709ec7f942b5924201e2110c0a124de30a203cc0a124de01e45638ad51b1e0d6411080250142368c07c4079856a543c15a8025014203e408e868b13c227740b58359036e1f5c3ef915b119a01e461385390df21db4324864b17ca0f145b242b5a4de02849fd8c2884432d5c569411d8142047411082b5184230bc2918357063615d468f83688637009405080cf068a453c61642b5823a02841108025019e0ad418d8493068a498c0e2817509ce11d41b0914f02c6498c193837f13de27c40d0877d1a3e199c92881310986329c4ac44938a46206218dc0a117c6453c61942b5814230a490b8345229e309a110c921023b009405080cf24de08846d193fb023908860508c21158e05ac31b9500823b028456a8ad3159a0ad430440a1804a0884050831b28b60c6c32c8a1b09d614fc0ce89fd017620341958cc9166a43f4701889f0d9217d42498883023a0cfc38784f91a0a2f2227cc7471335047650d819d129a1f3c3db92a1163a04745e4449394360c6c59a865913fa06745ed86ef068a275460f89d710ad0c6e50d84eb219e4a8418d870d0652380c39886c906b213e218dc4eb16b6141c28292a1219e124c2ea926f15862c7c1aa8923055a0c6c3ee45d5867e0d146548c1f13ae1bc437191c3281d124e275849289f3220c5608b1d179205ac972831b25c1121e39c92248733131465342c38a6251720f5c1bf2195028611090cf04424a8401282210586028460b853f19920cac40681750e1a13e460f82b50cce0c4c0f5839913fa4dc42ea9222873305d438684eb0a7e06fc5a185cb1c6e33a2050c02504420284161435f9b9e27f2050c52f06aa14fc664832b101a05d438684eb09f20d7c4e489c71832220c05086c913fa0f0c0df8b1a86bf14bc1a282b51b9e0da44fe8813037e456c67c90e885870b0c1a28c1713aa275c560832909f2307c1ab921306362c72161d26f06aa0b0c6608c1685870b0c4e489c7157a306446192e485870ad48e3942d02d62b0a110c2c304420ae619482b884430b0c012822083eb139429c86ed0e1a0cac39981f5101a51b41b991b311720d3c9ac9089166e17cc83d42218dde08842728539236651b41e18f0b03ea059419486ef069a121c4aa4221a5920d7c93785230dde070c11083592a1e46f45338abd0e720d34162879684432b0c5ab835304410d7e3778755120649bc1af84e50a7246cca36945b078607d40b281c307320cfc1a0839f090f0ca4377876d26b20bdc31f937d03a617cc8e54399a366052ca2d8329073252f414e439995962c9c18d834d1ec50d7e93786ef181a304c58b82c5242e0cfc3a492c90cce070c3c942c3804a0d7c2438679038a0ca4386926f0d5230445268c2b0de60e641ac886d15922c945e6816b06360b0c73a46a9a4de1aa40bb852f138626fc0508c128d5327f452783991f6e27fc18d8a10890f) (q (ReplayFast.packedGroup 6 0x5ac18f821d24b1020636486d30cbe033a019d0d308410086010814707f221948638355037203740db816910e2206c01281cb1cb2219c2f6852309ae071c05081330066453c067835116ce0c9c1bf8d7b0e9227cc2da84470c16074c3fb833d1a7e4434a41948a8067051c04081c7064e051c1fc887110360d5401281cb1cb204cc43290c7036e05a46bd834b006502061fc8865218e0d540db84a9004a21c440d8e592352050488e8b2a8043051c1fc887110360d5401281cb1cb204cc0b6864b06a22d9c0e3832710ca431c0dc80dd036e05a49b8808110ce456c291802906fe1d2422385b5032654ec319866105260a6414e82cd0042074c68a429d838a234446987f71e89064e3a48d7b162a25244a282a3143105b60e38327028e0fe4438881b06aa00940e58e590266219486381b901ba06dc0b4808106fe35ec1a5844700660504a9d893d162619843c24033828e0fe443290c706aa06e407281b702de05b4012887110363964433915b0a462ccc4a18947068a175c0d99035006649b416d4147804a0ab438081c700520a7419f8341028e453c1cf819306320c744998931162e05d45b3852906fe1d242da83e316220a9c0f08b09088e0a8c3fb934d16420cf428a817125e61b2483b8b00854f1c042da8749162e13445b3893112662844a7689b710962c84305864b03ca1fdc4014193853a0d040a3839f038e0cfc1b08025055a00a4050837f0e920a9c01c8175064e2d9c2da85c905b20cbc15294bd06861b2417b81a302e20be415981d3067a064c0c785010fee1df449983d90616120c317434389a20d649c883b711490cbe19385b516ce05d43a4837f06b20dac31088110d9254ec17b81a302e219840e9833d187a1fda16cc29d0682051c1cf81c7064e05d4153874906fe453c01282ad0e0200a405089c51382033c1c2862107c61b245fb81a305450a9e0e38029038a549a0a3c29d055a050401281c700522c940a3831d152e308c15382cd064e2bfa153c025028200a4592831d0dba0d0a14ec2ad038e0cbc01282d9063a00a41ab8175126224cc18c870106fe1d2490b83e316422c44153814b02be0a741518c7c854f00a401282d9063a0ab43808931038e0cbc8a7835712660f8c588921716421d241a6837f02ea0c641ac896f05ea436c47a8b09054e0e7c0f282a286af00a46e78a1085b3071c156832f004a0d6438087a50f3a052c364832705b10cbe0128359028200a4592831d064e0d9c81d903910220cbca9d936d05263faa156d26f004a00a41b283451856071ca7784d106ae293c59382ad063a0d54572927510221764863808118050d969378364870b0ab458b4365838e0d5c0148b27004a0c740148a4f06aa0ab41c2836501d6204460190c7036e127493a85d98b9e178c3688bce868707141a18a4c88ab11fc0674357838e00a4012892106aa4dc4863881115ca2c9a160c53b0c9223d43c6883126a61dd2159c34f0c964222150c5370cbd087615982ad1421071e0e380250052097a0e3c2a1043a0fe4438881b038e0b044fc835903950876012802904390a86150926f140d0a8615082c187f22f8443242a1805249bc56541c78052070c012803905420fe4438881b10ca00940e3835715ca53b44fb42a18052070c01281c7007208764ff8adf0db9071e1608455038e0d3c012868b0052070c01c835d29d6198419a9517043a0a841fc886510e2431c40d802506aa4dc457289f685430a844ff44558052009456583f910ca431c22a42c1a4de0b041fc8865218e00940148455838600e49b88a068583071c0148acb08aa2b120e3c0250052070c1a18ac907f2219401c90c726e22812014c0250142433c31b8bc101f22dbc86780a1004a00a431b8bc101f20b040e3866b0e1e1762335c53524861d2454b87010d1613445e0834f0ee21b243b288c710b21ee438e45d9838e485c160d26f004a00a431b8bc1038e17643aa8b610582433c05080f909a20d543358a708bb300940e390cf014200a429a8637178203e49d3924323261b2493787bd20ee2a820e3d0cf014200940148637178203e43aa86d506b2071c3c98b610e1e1d842ec82a7154d17665e087010bb20f8c3cb8ab28ec30d345e092db16e6464ca4b86c920861e7418e87608f27433c0508025005218dc5e080f90daa0d640e3870127ce0f8c559919327ce07841a7874909a21b243c9870113b2173c38e90b711491e4e3648aa70e0214a454d837b26ee178c3dc46d58daa1c3c3ee8029004a18dc5e090cf069a1e4c96d8fc1292e410c937923e8fbb433c05080250c6e2f0453b80f88dab00a49f390cf0142009431b8bc101f249bc5b78ad08d9f29fc97b46cd8a5214b40ce466b863a4b8a31bc901005113262f683790d7d034e82d93571da902de0a980d2805302dc0a0802500522f041ac90cf014203e40e3952b004a02dc0148bc106b2433c05080f9038e050438083e3156e29bc1ac831d0c6d00a60128029063a02dc0a08a17056602dc1ac80250fc614a40a086cf00520c7405b8025028214a41ac81c714de13b438090cf01420f8c4db80df29da1ed43e48b131656132458680bb14f2044e3ea8112805302dc1ac87e3038e00940a087010fba281447388eb11d20dfc1f18a3f00520ab450b402986b247a4310836b02da05bc36686d5102248449b686610cda) (ReplayFast.packedGroup 6 0x4142061c02b01fa008457a8af315ee096419287a70f5e20842b3904321a608a41298ff3013e030c231904a83ef00f405f802100023b2c7ec90551f7629243f387ab03ee03f457b82590b8a0c9602c879684b300841d985d104b107de16b803d817e00840008ecb20aa07dc7dd803d059a01bc86980c108422bb201ed05500023b2c05f81f71f760c9410185d7007a3f6481c93d10b5e3a1c7f9828b1ee63bcc03e830c84073b2c1018e50864b008457b42038042412c0868a0a83ef1a2c010824f1492165c09987e9059a22345798af7141602ec5768de90c6a3dcc39e87552136072436482a118c502fe7ec80bf03ee3944100c48305ad07de0fb82051f7641442d28f7305ae04a4779829920ae1dec19240bf817e3f6410182050402414481c86af20ae0a647798f7302520cb40e440bf9fb202fc19b8fd908ee0f8c101ce51090611dc1018fd887c7074c10290510d5e16944f390570e260a641f18ef2817f3f6405f833785ae0cdc2e2c4831ca10cde0fb82051f7641443de90571ee604a436a428d8b4a1ef414640bf804200047658fd920aa11dc2e280fd059a01bc86980c1017e410c2108595171232dc5c683371ca204c401c43378e02148c3458205040241448aa86af07760cdc82b45c588ee3f642e28e510407175c8288203007a40e22ebc6af0b4a0a36743828c8b8b00841028201209604345168a311452135c969922e88ef3f647dd943b03ee07e472890510d5e415c14c8ef3024e00f2201d3950d0a44dc97d85c485a7141487b42558a0e4d5202ad1a10a2611da000c00108061d847ec905700aa095416944038bae3f647f981230805200e0108af48fff00845d445d780020b5a01ec5d71ee5000600087611fb2415c01e805582461b5201ec255059d000600082610092439c02a8fd880030a3435790551fb23fcc7dd9051209608dc0fc8001007a04cc1459043059a50cc77947f980ce3e722e2c5c508811fd6194872e8423171c623861d0d5e08440f8830124de3294a3e86888fc71f8c82647ed9c2e393c11b8e2a8fbb1f74823421184223ed470b82191f610846108820d041e3932108d037042239123f5c5b70b22179ca0994768fc73ed411b8fee8fbb3fb411b8fb28f9b16ec89b47ad83a647cc8e486c6802f005c00780968dbb1eb436e443388661cd23dec5a521d91ee638683292359170e2e186888f5b04440858ec28f5316ec2d286008f4b010c651479d91660c4a3cbc02b00f51e4e0028c808dbb37c40878e5a8d8b1b146f881011bf11b16082810b1ccd197e6d68d9908fe333a01ec3b900790dc62cb90d106dd036e08880da839f041406d4055864a3bca018c28f207d00062c583f30ec23fcc0e7860d00023eec13080312842434c82c904306e201547288c471fb216dc36e4055a1a6410c10c887d2072207c17387ff1e2a1b1481a403180023eec13087611fe600c47288c471fb20a2c32f403180023eec130804907e600c47ec87611fe60a2c8738ef2806301b42e3948d03e2434c779805520864cb443e803110521eb41db807a80031d847f9860d07e608dc3c98e51188e3f640fc8c471fb21d847f982370c1a162c82586990c62221444487eb0fca1f34000911e8f27162c1f984f50fd222341fc86308ef7094c30e8b4a8ecb0ecc3d48c3520951d8630e870a8e1f0efc82546dd840640e417386dd1e2916c674382530b5e16c409990592086080c847903905ce3c52385c25527591b7681a908f0d864eca1b0cae706c10a6e14d903e8dab0a64779466b824a3dca32fc70b1de518de12d8b448c67171c30e926f0d0118ae2d58b4a8c4340fc18090388bd749bc34445d984ee3fca2ebc197039115f691c933c879b368c99e430782523dca182c27f1de5002e005904a81eb184435d403d87f600f2005cfbb1ca236c42be9043009603d462c81f7041a002c1e683cb1fb240e48888305060e360a07ac04b0b2e3944017836f0fce1fa43d5888d10be175c07a856d0b4641441df872500f63f6402a81f081eb012c728932b21e20ecc271807b00aa015c02c8ef31fb22b9c8c480f48baf03f4232846f27c212a625486308afb3eec2cb8e51005e4dfc2ce454f8b56098c64444f984a64bea254c60d1fe5125e2d4932a890704c47b9443195ce3f6213ec27d1fe5100e1458ef287f31a6482543e380fa3dca1eccb89173e0dec5bd43b7820e412a1cfd32d20a10e1629a93c086d727ec541807514bd0d9e06f80eb14490d9603e8ef286c30a4c779431f87c20c7a1abd0391f7650ec1068c471ca109f613e9056843f087c5c443518e021cec4da4345804214b42978b8e868700845d2894103390d0601c8bb6865f0f84332844d106a20fc462877b08610c7e41a87d7107e125a001c0031ee10b5611482d4863b07f47cc42ed87ce15f449642db86b6312c4cc414786b603ac0a3414182821aa216cc2d90c5218ac5c742d9976618b45c542b396fa0dec5c542ada2924a6a153c35b05d90a8e1ad80a08283499c0a0427b84f63bca14ec071141601dc510407180e601c4575421d8cce19bc5cb41cb8cde291a0e3c3a521324c5476a4193889a100a0b6c5eb2771051e337854e828314bc8a540a18a5e493a012c0bb15d9008601283f910ca431c4918020804b0d54012402996ce0d44415805309c613e2012c025005200840bd81c30072)))) (q (q (ReplayFast.packedGroup 6 0x383210bc52b0339084626886d30a4e198a106cb8f041753b474141fd95262a448f68a8882831b4c0a041cf85b62e6a06dc0db0889041e5168b7f08c22e3206dc4430962140c2aa407ba0ba3ef411b8ff680af149c36984d11aed00060838001060e0b5a000c10705a2394482580db20a20efc0838ef3076e015c000822904c63eec62c84f5193e01ea06dc10705a200042cf8ef31b6236bc12b8ff301b60b22083d0171ca2008410581071fb2523482b81cf20a2085c34a8af4839f082c2188107a02e394401081fd15ea041c828869f2095041e0108e51202e07f44928af315ea249c10580010b3e412c140846308ae415c5768aef0c2216ec6d983e70b0e073c8f9827710de10540838ff28417405c72880211de609a41059051042e2bd434a90570c660c6a105c0010b3e09a46d78db101b508260b584d924b501ee0008c3500f63b2c01783f11f75080e2b685770cb9080630b825d0c5503fe07f8df0820f11e43a581070f1107fe0108bb083ef00845d541cf8c2216ec8878683087a0aea083c54318d5011604c943509de01141e940ff9c5608d470b40bf80c20f4a034c61700d1027e6868d5b04823202034c7490b7100c63c98d5a80171b7471c8eb1021a403a000c001001600c42139017004201a42e3948d1a723bcc31b8e510d8a050c505821305061882034c427202e008482a8db11b5e415c348806915ea07b48288285042a1882034c427202e415c35a8ae7050e3bca018c031001600047dd90550b2e405c12180690042171ca4686331de634e43458e51041200bc0e74069a0aa405c01090570d2201a435c8af480d302fc80b40318002002c0108031188e523496c87610c66394477982cd1d96084407f8a0a80cf093c7654031a0ae0004010803100ce199c958406780422bd4359905700422b9c6908ef300d2412c222842b15dd00c60008fbb020e40e482b803118b21acc100403195ce0c0414d8ef28017002c033868b20aa36c46d7800103da0962005c06720aa002c04f901680173fcc82a8fbb046e019c3458021000201bc139803115e607dc82b8c4705ae033400540319fe600040ff9057291a0d5c0188ef283ff3fcc82a8067000207de346836120a1018e09080628187030c69c41ed8b4a036a05fc209041602fa083c20d041e02fa033cff30002019c80b8107291a09ea083c06704fa405a05fd0511a523942033c1ed1fe600040fb85c7188e52340f88ef300d2019c05f903900630c0401840bf9ca200846d88daf020e2bd405f81fe820f394401086af20a2412c10c8107077e282c57582cd258107de0fb8ff283ff086482841f7a0ae3dcc148829306ca40fa0f6d0551fe6183401080011f7608dc037827304de07b493781f683db00847f990551f7608dc037826f04e607b400041f79f7600846d88daf0b8e311c0f88e5103ee31643578c5b01b507de0378af506e20b341f98cd083db415c1498ef302462b9c35982d680c7018ca444143a91a04da099c5a503d2013424840db8b82348403487f88187010c02f87a526ce025205fc5a51f39003600694ba817308a4113409d814e096c9de405989aa265201ecfed28923b0a01ac36f28261c92015c021145500060008fd9006a00f4828802b0172016480b81ff1d96415434d904b021e09fc509866b1de5016680b905103fe04cc015809d00b102e60008fd9007a4144015901720aa016402182291a3a09240f4938f1d95016680b81ff20aa3eec121813304ea09fc52e8ef28057405c0ff90550d36162c72880b9017e0164765810b00561c3c62a405983fe016205fd01720aa08a468e82491d964e3c61d40b99ca241542c590170d3600847dd8243005e036c825403d80023f6401a803c813f1a748254059813a04ca01ed055202e00f4010904b0d3a2bd201ec1f303fa07ec7dd8e5120720ba417390591e2a40d4361803d0e3201641d983cf0d0e410a01ecf1520b2180c1e783d12086125422a4035806a1af480b9055004217e401e80590266027c72880b9081a09d4138804304fe3bcc02d80ad012e02541bf892724a102e680b90ff0609027e2fc8059007a1a2c825811105961ff43fd87e50f2a4354430836f0b3a3eec82190dd07e615740f640599b6236bc0f981fd03f63eec7289039065a010c39587271b6a025a01ac6bd202e4154010803500b2394413f8ef30cd632b202cc03d02661a2c02c828120ae412c08882cb0ffa1f941b78fbb0f521d94765809d84b6176201ec2290492090c7658c431f7500d680b905503e607f40fd8fbb1ca240e417385a505d23c5481a90590286164c57e904b24ba180482183d107f611fc24a933b02f603e2019ca2f00ea2e02000c0011fb23b2c05f803d006602e482a80351f7603f40108af515e6027411482531fe6027c1458ef3024e3944825802b01860ffc66287a6813b01bc6b4862915f100d6010803514921f9c3d58af515e6030c72881271de6027482540c381fa016403d8469209502e616b8033817e00840008ecb20aa02e4166806f049e03047dd803315d902e6345803d0e3202fc01080011d963f6482a80c31f76080c2eb90510b6e162c2f3887f10c22084505858b017202ec2d884a881871a2c38c8021049e1fac82885f915e6282c825846b15d500f605f802100023b2c7ec9055007a07dc16b8af501863944146825987f2) (ReplayFast.packedGroup 6 0x336c13a44dda65e069210ccdf71d7e086476c42e588ea0b92263c3a525e613bc94e40558c96033402a44bf8d921be438480ce89531b240a582fe843b1a2c10e449782be2552099cd0b02650da63a98368888f057c223400d989e003224ac12b0f15124e0af8898891b057ca40433582be0cd2241c15f0c8511de02b8fc088ab015c4cd443d82be1232218c15f1b790bf60af82fc85f3057c17c42ff82be0bfa17bc15f05ed10ae20c849687f3057c974400782be001a1f5c1d70fed0d2e1a585c887cb057c19e435982be182a1a8c20518a90d3625f85b2867f0fcc3764089811233da17ac15f05e90b2e02b89d8854313941f2427f81c621ea108c2191f0d057e1a68088823313c408c408980ae057c044821082bf057c044926f0685057e044833f02be0d2c26e83591ac20d641a8415f81120d6c291834b09ba0cfc0af83650e024aac84e82db10ca03041b0921126da25745c7415f85960084044929f152102260108088828324dc356883081130504044926f00ae2eba0a0c0570112057c0108bab02822d8c514414180ae00845d5873b067e097c0a0827f05461b2436982a1173d057e165815e84ff02145c441db8a1a51aa0bec02112ed057e02b802101122a2c1db833f054d0226010926f160e09fc290833f069626344c7806f01122ee4a88815f10ca219c518883d22b617b48c38c911b6e06cc5c8814b016a05f45d3847509ce14dc8f081db094618fc36482ed1706426c5ce84fb22790bc674d872f0bea1b02165c17505e102269378b07069609fc279832d06fe01bc4c7898d067e05d4386945b1272166c5d3835320f20b2c2c68867029632448b1849112de2e44044812b024a494405983ea84ff00849378b070696015c037827f1772097c0af8a3084ff49bc583833f15260d2c13f806e87c71b241a983d1a2ae467213fc521232a219c648827f17210f3e09486b8876f05dc5cf42f1865a2cd438682f11a790d464088575218e46a427b9096868700845dd428180422a3213fd19510ce456c6ec8db70296402c055427b92de071211bc6f309ca0f0a108c021175907f62398527106905f626886d3106612020afc52f2a22183c433407388da01cc42c92b923ea05f436c4141804215a208cc32702ea057c04681a080af49bc02b40bd9a5620da02bc057254200840a08bbb03fa2e4402b833f219e2e9c108832d02322e0c11b837b00420cfc4a684610f9e20ec05e85688233008437f8bb50c4e046411bd4b11461046601080bb08ce10244a68b9d0f9e42643db8afb01ba0b1c08c4211804213ac54982811182228a0a0c05709d61c34194873105e205040ba820d892234c4189414180ae1c3427583290e621b240fe834500420cfc0a0820d15222a3466a914a841b015c38684eb06521cc4364833f114608320a0c1fd0e1a13ac19487310d921cd42e78177004214fc5ad87b90a02140c0a088fb11fa2a245428a8329362cb43a6884b150e431c3398d650ef905060bb84eb0e1a07f43dc8b5b0a020cfc19487310d92008429f88a3033a25cc5d2897116f2526c0a0875f17250506010833f028215a2106c05702ee00840fe83430ad1082e267823681af466427586ff0bf2065c8c440b7898e37da02bc0570042035c0fe833f145a082c29a820d0042490c5bf923b151e02dc5c6420da19e2e8a105c02100ae2edc02b8021177207f413d41418c5a352202bc34d00ae050401081fd196e2eec8678ba7041652c4549420b80420cfc13f862d0ad1015e0a0833f03fa082c02b94b107a1015e39d834509a2084402b86d329720d440a98319014222f42e7885309020de45e0835300422a145b68a8309d249e41e9420b8042082c8678ba48417050419f802129620a9c5484141867e008406b81fd068a28c451181410337433c4fe4141804228bc39d847329721b4c45b88bd2352214c9828b2d0cc22884a9a935b1449035e0fe833f01ae00845dc820b1719035e06b84ed004205048a2819b219e2e9a0cdcbbb0da60cfc5dd81fd17220d2c0378a1d0c5a2afa0a0c34d219e00840fe834b00de0cfc1a18141129a1f4c45f89cb041905060a08b8e81af008406b81fd067e0d341a58bb9176e1cec5c68a8f00de02ec9fa88bd0fa2433c0d6815301f1035e01080fd03fa066c54280bb0696035c1db419b83360f3a1e8d0cf01f10f3e01080fd03fa0d341a58b8f01ae02ec1dbc1c11d1d0dc6386817506560c4a1b7c4932642266219bc70105b507f6299927d211613ac19b81fd00422a3a0fec337219e0d349378021067e07f219bc34d211613ac867833701f249bc84584eb067e00841538bb8866f0cdc84584eb0337433c19f819b01f10d960108bb6866f422c275833f219e03e4937833686c300845cd435780422eca19bc021054e2eea180c16b06010c960e093f886374c9c980430780c2424a10bc527042d09fe369827e860b134c0a981828603134c6ec815311350b2e0378a310d52037c32742c9804225aa15dc02112cd0a6e0108a20836b06e40da835327450a4e01c8af6851b4e8435f40818e320202145c56f2495087610e8e8c850309f4549427f94ea22b213ec16b0a52054c8e9916e82db0e2c0b6427b971a1cec042856884ef24145cc41b18dd606c2134c1530421096616d8a8683fb07f454942378a4a1b7a0fec35b03f904467c08f570222)) (q (ReplayFast.packedGroup 6 0x54f406740cd819a01ba3c4c03903fd1d7e3ff8357005607fc3af876580422ed23afc75f0eca06fc14047658ebe4de4140475f8bca433c06745e582a617923a9cb670c691d2e6a7874b045a08ac686474b9ab608cc6814747848e3b5a15ec5c105790df628585110c0613a41be473d8e8e1cf48144747845a091c800473d84763f92395c4b1098a130c3be46278c4e3dc479082431e951c9e2fa85868c1f18742c34015802a183a31fc0150c7d18d600a86348b8b00542e242f1802a0bc20b6c01502d91c9600a87ac85db0054176471f802a1e72389c0150f3100a600a80288cf3005433c413b802a04ea0d3c015034d0fae00a83ea853f005414f4707802a1c1a0bcc01502f1101e00a840686db00541b6470f802a2692370c0150dc11bf600a91f2869b00541a646fb802a3a2a376c01526991bae00a94e08dbf005497646dd802a383a062c01501891b5600a88b28c33005430c46c5802a443233ac0150ce91b0e00a87468d2f00548e44655802a491a325c01511510f7600a83dc8c57005485745fb802a41f22c3c0150b0d009e00a80268b07005429b84750d2d15fe1ad88048af7190481945738ae63f1c11990008ae7093411d8fa0881b31a4718420f841e07e474f4383845a384a1bbd0292022094475a422784e61c7c1134375a19a09ca077c0ef16f62e542298ba886e731e49478a2886ab13cc39942419a4e325c1208d6e86933b744278ed0846b3b647e48235200509be1aa838280cf019c7dd8e9d04a23f2a033c26f00ce4152137c24d04dd0b2679382331e8909be1258eda83bf015c8e7419580820d220bec64b00dd03ee0eb81d3081a4fb4037407384de30e403740598a0a504200dc01503ae4eda00ac0590dba006c07d8015032a3b8c12f40158042006c31589bb002a25fc00d80590a721b747868ee30d86258c039817c832b26ec00d40fb93da005600a801b219e05f436e84d701f6147c2a58865218e314406e837506ee4e7492a81b906aa263a07dc05919fe0b2202cc02100b2314406e8c3d0cc20dd400a8377273a1b744c5898f260a0d6c63a405981f61b7402c857f0af615cc32a81950bf600844b1898b12d641ac4bf4195803601646a540fb8036174c0be801b137a1b0c62880dd0411006e01086d51316065400d8059133a52c407c86d3130d006e0ca80570b0601642b986d50dfa0dcc1bb81df003630f44b585331aa2166c82c90070c9a1ab4037822d2061006e0ef801b12d600542bf83750af61a048da401b8036077c4b5401b832a1b5407d801a83bf15cc1f981df032a016400a86c529524ea2362c059130e25cc4b1923512fd077e0ef83f30b0601642b986d50dfa0dcc829906283bf00540ca8c3d18a20fcc1b9857324e24ea4a3786ab1a89065636a8059002a0ddc0be81950042262c4c3897312d61b4c4cf89630dbe077c36246df8daa00844c58059130e25cc369819512d6160c2b986fd0afe1954837897e8d83057c82a4195802a1b041ba819502fa1b5401086c48dbb016401089868dab0164010898700421b54937817d131e48bc43290c724aa037462846d9866a489c18646d5a4de27b467f92db228a13b401086d4803700542c183750ae646d400d90928dab314406e86c312d625cc4b1929b02a61782362c98f160e262a02cc0590d8349bc4f64059933a279c62880dd00b2196450d92a1219e00844b588fd131e262c4b9929b0e7615261fb87d680b300842a486c10d8a25dc1ad816b160e0162362c02113ce263a360c0210d8223f202cc98b00b233fc4b5454980421522361c02111f918ae01088da84e309347d7423182be08c2001c62b000508c6118827100dd19ee33d8d1d1fd208ec81646c1802a1504664427384e6264c037469f8de2190417f407380e6481234ad33d05fd16ce0a585b280df0084037468d8232164a343cc751f211a0e193816305f119ee68e822d048e4012335d31b0cd63f2c11d8fa48cd708cc126900484f705d413d90e88cc700845c446518a721942327c02112f5190e01089248c7f075c9eb4635869e0fac53d407f80fe396a315c9ad045a2252313c627047e09347a946279e3e091c792462184a240b2307c4750a6e032ca83460b894e44c461c45e781ee3bf22f2c35b22f1178668487d68bb306a41118a7a8baf0ac448743f78bda456c97c83f70d7d174699892e48b93117c2f085e4815f268c05745c78a4646f22cec59d25c913760a581ab09b911de86784768b8b05d450f833506fe16d422383ea80473344a44401b8036008c33d44a9965a12a444b40b7a9e2216c05b45bf8d3240422dbc335061a49e49138f61088916ce36482f88b63431c1ad895b24a916760b587d923ea0c121d5d13b28050c7638086d32a6249120f9c44108860eac89b41e783e6079c7ea831c887b13a4888434b9cc2395c23f8dfe83e7079c70f81f31c4d079e7218fd51f5d057626c87c2803b0c340ae801d2949057619a8225044618240f382f505ee05940ae86fb13b5079e19a8223087a057ca1381e503ce22cc1a5459b883a31a420f407380e621a200cc4d902d62d22008c0190021061e0a987d70fb2456c8fa81868b2f057c8834593a12a337a2c6c12d0349162e0af8f7281130c9c50f80888443038c1104575aa1232343e34569829e2a622aec163065a1bcc2df8e7f227114ae0e982f689eb) (q (ReplayFast.packedGroup 6 0x13b42aa85032332008485c8110811b0dfc934808d25e6016c00d41118da6134405d90a1067e052c06a8e971a1e4bca05bc04709da155428190cb23322404004802121720d945dc8ba3171a1cec05d8085067e2dfc1119269293e4bca023c901004242e40e09199219603e40238365177228b45c68a8f042e0d6c05d806582a61742023c047004207048cc8901001242e403287e50ab602b628183c080cb070486580f900ca02b494392272236527c934839700661b4c05b825702222154542411181e209e205bc56302221f3c43b82e90c5d01965188a2f0bca27ea023c1c10dda1e4c008c4b10ab5002600486af0f7a1f94056850302ad002648090b900ae00440328009015a4a1c27a886f0fd1002600487e70881002600880571202019405b84b10ab6070426284f5001e09d4a0180470011035606a8b7e81e3041c23080d596c62e0a019cb81171e33bc5178af9006633ea05bd0b910de1ef2032c7c30f95004648080212172015c06a80110dda195c3c983ad074a43744dc8d0f088602dc4378a23145e195431683472081004603285a503ae066c02180f1002242643d44011a16a00443c2419b8b4a03544808021217202dc5118a31145e1cec0788a2d296e23141fa819a81e3075c8cc84eb03821ef430e871280cb02b40788065261a4a1ca4f825d0b4a075c37485650c1e1ae22b2c5a50af21d4439285648dd313a436e91110dd2432a3f4c1570fcf140c3f2cb5b11fe15623e9c737119e45e23e8c7010e76491483f94d711891f3e575846115d91f2e02b84a70c162c3c02587ca8f8f4a8450d86b90d761f0e30b859f06f91c4e19687128dd3070437495408f7b111422184b1275d1d96362833c8e4349bc01546f79ba6374428c46f19d1e3e3c1248f588c1f16ec307431b864e0bd2183c789026d024e183831b01250c1e02d83068cab27f4510837b1445190632a94e880bb513c02e89508c6b06744fe8465089e2fda2ecc45f16f5169e01080ab173d0c5e38a831684371a2c010821a8aeb0084077421b8436115c5c244bf8d6243f20adc15b004d0e46293914a86eb0f844d886250ae90d5664a82451ad90ce629d8b0303d2057c02c92b68623057c11741718b4e0df20b7c16b21bd04ce8be8ab0802b14dc1c883e7281a51ac2a083dd0b060054a8a40cf8c821bc417b402b804225f44bc876500562ec438080cf09ae48b4432886710d2431c2f68859160e2ecc6d1813317421b2425f86f7156245fc390871d151a163c0a5831902e20d4c2e381b724224db43a0873f02de19b4072856882e30bd418887530b8904ce0af87490ede05c43b88339067a14ec1a9945925ca0bdc1938a8c805700843b2802b0266033e3ff90cf019d04ce0038133253e2a32015c76500422ecc1aa8b0700550d563b28021176603f41aa8b070ffd0d562a280cf28b60d7a099c70d0dde0ca417c82f7009a2d9c279817506fe0d5432083130266172c2888634845308a41ba457b845215ea037c5d900dd1946328806e8c7f18fc03746358c6a01ba2e2c5c500dd182e114860a89eb13d4037401d803a01ba101c22904051ebe114932880ab015403747ad8452413a201c229080504ce11481328f5708a45064069845201a23d3c22922551e96114931686d30da40374029805201ba223c44700dd04ee09d806e83eb07d403743eb87d601ba383c70700dd05e60bc806e8b6b16d403741a3834601ba15fc2bf00dd1e7611490e08f3308a45a54189831201ba3cbc9d100dd0e8e11483a2802708a4009400d845200323cac22917851e4e1148c36895f08a425745b9845216e20f0c1e100dd1bee37d806e8f1308a493b475f960a01ba0cfc229033d1d4e1148c888ddb08a49ca445588aa01ba367d4ad00dd16061148580818b0314037465d845244b232dc2291891195e1148d0a8ca708a497d464f8452433224bc229092d193611490808c9708a45a246478452192a30fc2290c3d09ae135806e84c7098c03741e583ca01ba1a7c34f00dd096e12d806e84c30984037426584ca01ba12ec25d00dd094e129806e84af095c0374225844a01ba0f4c22903d10b3e11482ce85a308a4168463b8c7601ba166c2cd00dd13de326806e873308a432d437d8452197206cc22901b109d613a806e864b191c037426d84da01ba159c2290cad088e111806e819f1ffc067802b05032d6407e832482cb194c0374119a74e01ba067c7ff00561d940b2835700424a840ff80cf06b61b3a067c0cf17160a0495081ff09a21c0427d8175064e0dfc3a48b8b017614a407e94ed05b620dc4258b9705660d6416581190b4a0df43a981e885672e2c66c82b308090a0695080bb09ee0a0211bd41512550596067802102c90836a268b5a82cb1ffc015876517161e2454684ed02ea0c9ca768b630f922ec453c870d02960832067c021174100ae067802b004205920f6c6ed0f0905963af82810ffe2ed40b292a1176505963c98ba11cee0594379823708ea0ca4386873b0c9e14fc0b582f703da2414189871f07322e5a3c9c789171614cc0b581530a5e1cec1ad890525ca17445cb87d7016a0f9c3c5c5ed05191e2639d83f70fae4e4a3afd4b10ffd0a7e14f806e819f00ac3af87ff0f1200840df828103fe2ed4401835b0642137c40280cf013513de0ff870102d60d6ca47907f0f9213dc97c81af019f) (ReplayFast.packedGroup 6 0x159c3068827111610bc31881311ca500160af85110a1e0cf420e8005054a07442d784b7095a11fc0188c6d0076322c99f83d28077321401d83b308f212dc25682470b2a0f4c643820f07f6323c1c088231a65107625b84ad07a907460e8841d08ff09ac6d541d1896e12b41ea81d10a22057c2d580430a1e07a4170c25d067900c60af803083a3057c135850f08ea14043ba802105c207442478ba5171e078c23f448f88ea11dc3ad865f033907460e88c8a88ef11dc2008dc10eb6366223bcc810eb6324a0ecc50f0a021dd423a82e103b211dc0ce41d98cbe0764128847f98da11fc642447788ea00840608ba5068e3202170ccdd05c2324a217cc6f19da06ac65f441d82be3a8a135c50d096e1404256841d083e0f541e9865704d5102e0108a88847f08fc04f44099a4a349c28c423f98f608fc639440582be514a1c1c00f0f39055e0ab823f070638521faccf519c6093467643e99e463df41268f6e80d712c425a806a87831f741c5c38b047609347cf438b9ffa08cc7e1436b9c2608ec70e43699da608e47fe434f8b5601340f4431f863e3aa41289000863f08ec11c8ed685bf1bb463542c98ae61f8a153c6170b560df2151c59f0d750a7e29a847122890a7611d8eda851b405c3108eba81af0b247b9404589d6426406b85f9074a01148c442818a5a102416f875901a109f62a492e480cb030403242799ee63e3c1268f2684ef0284587416d941e11d427193b9056a1c440b686dd129d09d61c39101278e123c37283e90b0d09b628f8a3284d312f43954259864e1712117c2e70af5089e2a084c6844b023c86b420f83ae183a105c63b06d101be1a7806e839f0c9c14f402988ea00a2082c5710e490346227831e817b113c1bd80d10216041405e8842837708bc13641b38a620a820d8c5070a0a0f920cdc0eb0d0d0626a73933d26ae0e542b782268203144c1e08b5a81e317540dd40d181a2040410540cd894e09d2050c0210502286c0668a2d036214bc0cd873b019a02840bd80f108e609a445692a7068e212c05a880f07be06220d8c0cd00420a0423b8a2e819b066c01080a102f614cc50d8477019a06c40d980f902a614a41ad85d1016a1c0416d948f1736212c1f3828c836711dc01081b1033603344c48701002a073a0d8c19b019a4efc05040cd9436008423b8365019a0d1c0cd873b130602840bd816b054e03e427080790b0609da066c0a10042286c0b584f7019a341c5cc819b08ee242c1b2419b804249bc50d81b103362ee20d8d26f08ee0d0a0cdc021014205ec140926f0a66286c0d88a310ebe05ac57d83211b3603e42708387033506c601080a124de286c57d852f068e0c8426f817b0a661efc13e814b01f244fc270819b885e2e0a050c021033649bc50d847703662a4c5488a8f0e7614bc1a3820f248a028446286d322b6461c0d880f8841f066c0d9926f1e8d06ce140926f143611dca3a8a31145a28bc1a382a30d921b4c34189fc83372d6427b828124de14cc50d89fb15262a3c0668701106209620b9c02116ed055e6298e1482230084044410780422dfa049c3e70a66024a078ca1b06be03e206ac02117010236098809881130a741b54087810e340c68d82471a19021e043823f049a358a043cda50486356a042cd3b1a821d6c69a40478a1e143437b87f31b4100767288e610eb6397a004c0090a661f92004c02121722404043808900122e9c6698ba4801324041a2853108ea42e40108089011a011c29f8009146228bc1ad873b0fa202141ef832718d60072004c901068a011c27685310d4642e40108089011a1c6400480bb01be03545dd810701e239a4943816311ed041e004804702ea11d427681d7129e0e2c33c855281ab037c05d870129da51845b1835b0f6a1f2441b87df14f223340a592f70f02320c27d866106f2102c202862508c21ad45c082a51a9902365c78b9116c6288a044c087004202245c68557033902260048047011a021c0448021217243f45dc8a2d020e02ec06f835b102a0abc57b408989da00840eb926901ae253c0c68ba3071619e49dc4087811a011c2768009004211f404480d524d24ea406b894f032e5014043856d15ee07c45168b8d267a343c05d80df1cca083c73540d58112011c004802101aa43f45c640d58112011c00480212172075c06a8bb9258e140ca358ff5254a4c3434b40d58112011c004802101aa43f451640d588fa022406a8217008e00241ad80df0e7600840eb80bb03721f5c8ad88390bda07f435481b307be51ac0888b7f044a1a5c952411188c20deca798b2c81ab011c4808009004243f45db408988fa023402384ed1202002401090b909a202245dd8b8f145e0d14a3087d70fb2456c2f692b914f2052c06a84810d9204445c0888715f104462769269129e065c34a40d586f2253c677408989a21c6423e804709da240400480212172085c3698111172228c406f90a1029605d406a884b218e06e41a9808881ab1b4c268871909022db41bc894f01a904465b180b78e76288c9f294b6811b011c2768901004242e48cc90cb0aaa140c05b808d146228bc4fe8a2d06b61f4a05bc4c502e6343c220408da196240401090b9016e02345d38b631749023602384ed0aaa140c4808009004204445c780bb067e02345c04111816e008485c811116c62e42088c0b7008e))))) (q (q (q (ReplayFast.packedGroup 6 0x310416a811900d612e40af9439025e00e2035c15f05aa131c31e84df000e046429d87490ee21baca1c82330826106417680cb025a04bc20d842527f21b141d784f7224e01ac1ea857489ef10941eb857485ab057c26f811905aa310227ac12f05bd137e0af81190c9219aa176c0cb288e12dc17644c782be19ac08c42338466353a000c15f000113060af9438897703e452f85291256054c85144b98042260a25ac15f28721e74a2282fc8967057c65544a7891e129c1dd8e35045a390a253d021045a3fe2247d027045a3ffa01bd26f004200da0d2c15f034a18dc33d447f82be394223ec15f202d11ee0af8fd888ef057c7dd42538f32094a151c39905460df2153c2a7014229ca21cc15f08f21d2c0eb86170b0d10be00389f48467057c69282331b5d01ae091812d00d510960af8fc5209608cc7ff400382be000a211c15f0cf510760af841d0cd510860af81c50c4d107603380a70f4a0bf21e8c15f0edd09e60af8278809b0134397434b82be19aa17fc15f0c4d0b7e0af88ae809b013413382f6809b057c2fc85f507a21c34901804d019a09cc26082ff2756450439884ad05be0d2c210853c8697013c9bd404d83d2013417c406782be019a14ec29d200a0944756429d84720a721a4c15f034907260759084832306440e4422b9e8a3c9c1158f58821719f41a5810b0691098e1688262880312cc9b043698e520bd2146c617056506960d2828c807b00f41b4825104763a9a1fdc5a10c310e1637286f50b0d0e061228df486d7091c1288dee86b30d6434e85be86b3411434d900e866f31bc674824519d90c6e99e8b4121b508f6716823d1be50bae23185d885b31a148344275859a1af20b0c4e304ea0e1c2f891e682b705840ad42c7859e04bc2c642c580422e8a0d0c1a1026247020d2c1a50493092412286c0834b3b6c123819b82be3b2a012c0251415059e0108b8c81ab113c17540cf88e60cba061c3bd20c902de0108af281130b141638036810b074c0eb807280bf008416c403b86c2114c06a4037806e27f402f81c50076498c18d403b806e059c4fe403780be28a401b808501121b24384403780be28a483c88670bda1474266832706b2001c51888d50076071405b814b125e45fc89080370b3241e443290c70a3a0d6c92a91bd242206dc07380e50e821cfc336879a816f0c9c8b19113034a030ca2f405f94622404517836b13fa0e0402f84ed145a422c05b405f86d627f45188901145e0e0419b8a21099e1cec0af88d709d60ca438680cf1272017c1b88e9b21fa0d4c0a589970d921b8c966819b0b0e0d1c512820b0bfd0e061b589fd120228c4517852f010a022426981532775059ea2d838481130c6c518832905f20bdc026835b08fa0e04517873b0e1a021446b944502ce16740cd86d508f60224a1f8a24870b05dc18d438186360214518815f11ae4a84514838513fa17a41c0438586364a845148329010a11f45ab83530f890e063b58a2a866f4b6c19b8a2d06d627f45188a2f15c602da19bc337144a05d4386943f0a02490a19bc32714620cdc95086ff058628bc51589fd0e7614bc5718473065e288a19bca31066e28b21b5c5310fc90cf61ad819a86370c6c51643398c361e0218dca31010a0c6c94f8a28863728c4380816b12024a0c51742eb8a5a02ec3c88561029620dc3ae42e78d7a1ea435c42e180921eba15ec7ed06d609341198e3284d73bac0818e8e83f33b6474e81f91d41096e7e2824b1da902fe38684eb0e6902460218099012213a405f423f8e6a0bac39642158f9e282a109c24b192907ee024833883c7156c0978b0e83b3029c06c405780ae0e1204fc23f013e09141258d0283a3210421c41cf80422622078c02106cd021601089fa80bf13cc195870d0d3e05d4a61880d06360dc4021875300be073a023c35b01e100ee01088d8806314442878031084e0f92018c7f10062057c130804903d215bc288850f0e160cf2018c5110a1e057c17382e90062080419e40318a02144423a800521b6143c286842503b20742002c15f0a22143c01882e108ea001499e850d0a02108c28780310a22096a018cb03000b1444287826b02be0014179803107020af401d80471abe35ac1b1840104b631ea023c26b02be001417382f300620af401d841d0c4a144428081e307f6085410981fb008e02142e08d391d8e31921fdc1e3057a00ec018800505e6057c13585110a1e0084576847704b7096c19e41e384d6057c01882bd0076078c12d8ea283c700843128b8f07f6078c64243fb87f61004643441d9b0236146c8875b0e0a353c12d8c7f08020d8e0108b8e857b143c288800502be00c4179850105c21dd201dc3810062001417982e702be11d425c84bb062600ec6a7825d1b4a377c6b18d8b06c60af44368c63042a084c6e88d2918b90af61c080310076353c12e8d63000a0b9c6c5815f1b4a0d8c1798ddf097212ec18984750c66376c20e8c63042a0af46e8441d870200c401d8d4f04ba358c00282e7097212ec18982f3095a1ccc5738606870300c40af85110a1e0746129833c806312dc25683d3096e12b432b83d4800b10740af85110a1e001417084b7095a195c1e9400583a216bc3a9800503a216bc0af83b3006200ec6a7825308fe331c0d58c7a8077057c38240319b32356c6d282611d0e16546408d4f0802) (ReplayFast.packedGroup 6 0x2ec86582c5067e4cd403840bd81fa02f40b380a10a662d040ff878715b601c4334811b151d02f686582c50a524cd4038926f017a0a245dc417380422e62077cf831972409a068c7490ac9033e05d856106f620dca6e40b7859a1ae203cc075004901c60108071053602dc03c8a83178219645bf407980f22dd40778b81019e2de4068810782a614bc9729083035a09f203cc0ef170214bc05b80a10a662df403c8b7902a6041c1bc8173083e166c05a85d106a60cd20b9c1530a5e0f7c1f3817301d61f04334849f055a06b63eb87570db501e60b580b701422df40778b8109c22d4c5c18079016e01c414d84e108ea14cc29f895f0e9e4afc0d387150daa0d7454a8316820f05ac35f8c9d10960c6486387c125364b940b980dd06a609bc3bb893681df02dc07790cf16f103be05b874903be1b24495884b218e034497240cfa19e02da038c0b7019e01c45bc82c301de041a068d26f04dd033e0388b79016e03f41af407181be033c541816b25361f648fa80710609033e2948473016e257c0778b7f24de2e0ca3087d70fbe456c46680cf170222d439d86a916fa07f405083df16ea03440b9820b28d60cb434b82f081df03bc4908b8281df2d8c5c080cf81fa240405bc0ef020e02dc291926f17064aac43291a9019e4b5454140cf816e49bc5c180cf160e2e02067c0b70a4603bc083926f17064aac43281ad0396431c4cc925506b61bb40b980dd019e48420e5c0b70a4603bc083926f17064aac43290c7066a17d41a98515242206e44cc866101ba110c0b941ad96ce0dfc1938175016e148c077810724de2e0c9558865218e257c03784470b6a009c1f5899924aa17d40b980dd283503be077926f170602dc58382b9170103be9378b83016e09bc07787390b8d03be05b8b7d0a46257c94f89a3150621942a6907901de0dcc31b8b7907ce0b942518147a81a1b1205bc02116f501164d194d2804b0084937804514be009405b864315f606b41ad85c709f62c1c57c852302ea0cac38681cb10ca41e42a58af10932126c26a814715d64ee457741cb86b6431c4d192111332495457a866115de03744d086e0835b011452f8025016e2bec57b922f10ca0c9c863899906b64954577921101ba19840c9c445096e09a2067c6610885011601280b716ae0d6c9584025819e0a4c0bd80210326282c0d68aef004a01140388099042a396a012c2930042072c06785e903260284012817b18c612ea0e5c1930526071e0bd835e835b008406780a115da064c50585a10bd22be40d68af10a624b1c13f8af6835b033c01080a115da064c505844f07c216842f48af9004a1cec14981cb02a614bc3e48837109608dc0d640cf86e213a42f485a11006008457c819314162b8c576802508ce033c0e38aee8bd300840c992db15d6282c14983710142433c5768af102a61d0a1b8c02103260854149817b0132282c038880305ae0adc71e421595d6282c236821501422bd2149c02114be13b4149914515f10a4e010819314be13b4505853f052605d41938af706e21c3406f89970efa2d1c65d42938b42064c0108b631415064e01081930a6a0a4c91d8a5e852700841498aed032614d42f48af525b62d6c57590cf09962bc40a9837b111e030450445e98042064c2f492a115ed17a68d285a085271684010819325422bdc38080a1100651d48998a5e832716840108af90e76064c0509475100619fc52f419380422bb40c9919900420a4a0c9c02103262bc457c85a10e7606fc2f48a5f04fa0d4c2c641938a6217a486540cf8e7614bc0108193019e2bc22f4c5a100422be439d81bf14be05ac963926b15ed168601092b082af17a42d083bf02ae0e7a2b9c57308fe0eec1d74279825e09e231bc021125116be20280070b5e0c441a4828d0c2e14ec3b385b906ab0d5420d43fda5361f5c8ad85ed25f20ff40d591208c6709e409780668c6312cc121462f8ade4da2138c24b1f91090e3178271048611da138c27128f118be23e8271205918b658780668c57099c1a446278a2a0f9219bc3f10005013639786b10099057e0af833686b3057c1ac408582be02120abc15f02ad027e0af809e810f057c043403d82be00f21f4c15f07d10fd60af83f4857b057c15e401d82be00720c4c15f031103fe0af80fe8593057c16443c182be0f02310c15f0ec9186e0af9134873f057c1cf461982be1b3a114c15f04510dde0af837681f7057c07d460f82be1942305c15f0c1501560af80548c1b057c5ee400b82be002a2bec15f0af90b060af82c082f3057c0bc460782be32922fdc15f18cd17d60af8a7a8bd3057c62645e582be1a4a066c15f019917660af94268bab057c65445c582be525a2e0c15f26d516fe0af8e208b43057ca28459982be34da2cac15f283d06ee0af81ba8b1b057c930458382be18aa2bdc15f1d8915e60af8ec08ae7057c821456d82be392a2b3c15f201915960af87728ac7057c824455782be40522a4c15f1d9114f60af90568a3f057c7dc427382be09ca039c15f00e513de0af8d9e89bf057c6d8441b82be36ba19dc15f0675104e0af900e875f057c82542ed82be414216ac15f1de5090e12186c0853b0dac7204271848e09c211cc15f053a315a119cfff04723b5208cc15f0a761b0c08c86e70ee104660af86c30bf644d206bc15f01ad01ae521815f0232)) (q (ReplayFast.packedGroup 6 0x26446e82e928bd026635d8b5b09621d441f28515291a1102031c03f01421aec5ad84b1095a156404c853f0122018c6348331066610ec09b800880c706ec03184410a26189a059c1d503a60242056c6770c2202ca04cc6bb0cee1844050803f24d2433ca738099015a2d6c25885d901671bec2c387950b56053a056c5350a0e141404c86bb0cee17542ca86fb054e077a04cc58d16b612c42ac84790b0a15c4050803f0d7619dc29f87e507ba026428a844102420cd423c85710c2207440a18090813310ec19d8c69026d024643b8024807f024401f83f1015900fe01f80a1064a09dc095855b01b212c46534091814203ec08d8325219e4ea4048809926f2065c0c782f48123046c19280a1219e4ea472380fb0086097404884ed26f22d6c0c6818f0166016c04a40b38a0e140c02181d3016611041d68149004d046e05081f90236074c2a786bb0c2219dc32381f706f9046e0fc80a103fa1ab430881bb013e046a0fcc5ab03f207f63de86bb28f613020fcc5ab03bd007e30b80b90f12003c00f878481f703ec2d5832503be1ef409386ba83bf1ab425940fb8c4a03ec0e9854f0d76184433b858703ee008435d86770cc252c40ef41f783a61d1429a86eb23e1077e0e98587219e01b485c81af258e141408241d18142097408dc1cb06f903ee86780a1275252c4723806d0c4a42e408d812502621ef409e80fb037619843088587004211e40e5837d035e1c1c27586970e59072e29f817d0a6a01a20d7c0f900a6059c0b98a91034b0d6c2ce41738e021b4c293873b1ab24c7a0b3c3431526047e0b590e28237046c03840ad82ce047c095855b015a15620b3d0cf01424ea40b39379032e125417a4167a19e02849d494fe82c30b34a5880170c9d05060a080870692021c0b080730c961ae20b0c087034a1ae2043cb03010e012c0a0827902c1021e0a08255010d050604384190c722c0c28585110a2e141c2dc84c0810f0504581808702ce1bb40038067082a43e420482130835059e04384c082832c0c04384c1010e0b4c0b382cf0d6216a428785090a0a185458181d728f61e7400783dd02e605040d7848b09120bf20d7c4b10c9216a4581839b1092089425a414185a616a41ee850502820b3c3588649160606bc1cd88492232023c25a41af870e01c4284850f16061234012805318c207e42f1827105d905ce37e8173047e402c0b9928d0f724d420b9c4ef05dd059e5818630810f105c20c808702ce1d8c5818173025e187c16f41ad898a172a0b9c61f00e5059e58184190096182c20c804b02c342cc1a54087883205840b98087059e05840b3817388ea001486d41678832021c09783f482c3104420b80070a31055e530947282ab1a5c1e1414f82ae0f5c038414d8a06144c2b241338d2e1fd48c8872682373e2c7c183b91ef1014e0108052817b02f484c4113912e16cc4cf40938f021dfc24d93e880a7014c9378c3f177205cc045c0eb067a266416d84fb0fb612940e84053812628b40298133011652c41d78a8f022a044c0b387d70bda0fdc49587390eae1b240ef8bb682274b941ad8112822b14cc1f393f9211612c422080dd02424a6c20f84c90fad014e04581f702664e7c43385ed10ca431c2668981130a0534029811b00e2059c44b837b02a605540a78a8f064e045425480e501ce43743c7903d10120c8a0a6c08b026607dc0ff939f10ca268c0894133858a49bc0498a2d02662a3c0f581f717722c1c8a78bb68267022c9378bb906b6200486781f6811749bc099808b00e2024c51684b917720d6c0a68167014251d40ff8a8f134619fc4258739034e0b142ce83bb0d7d05365dc835b0266022c0388093145a52c48678a8f058a054c2f092e48267022c03881f708ba1354234816703fe046e9168865218e046c06e925529ee2ee208dc3e7126e52ac3308957177104560fb820924aa2a3c4908bb88117024c51683a500a607fc04581f708c6059c84a878d01ba082454784f1011e1b441ea85bb0b4617f205ec0bd024a538a045c4e9012628b486782c50a52022c92185030a664bcc0b394e319be03740368a8f0602134c1fe408ba19e0b14274805303fe0e940498a2d011646241ea85cf06f20e240b380bd11f22a3c0b5815309a61afc447884b10a20ffc8638893253606dc14193b4817b13a41d2808b07aa0e3c8c4850321da4d7a029c0bd03ee014c05e81f721722ee41ad92db06ca1cec0508167012628b4162827d29622a3a029c093145a4bd425c853100a61b540b640bd941e024c51684b9017a345c06e8209151e1b442fb85f10dbd02f65dc8b07176e283c1d28093145a12e494f8a8f09e2023c36883d50be21b741bc88dd09721b241c281330589024e25c809303ee02f408a846f08ca11ac0ff816700e205345dc8b0728c22edc863816110ca41e41624115812603f40e28f82817b05cc04981f708b20c540894093817a07fc0498167199a044e9378bb8812703f40498b59038102f604980fd0142059c29680bb0382037c27680bd089e05cc85c802517720abca3087d70fb6456c3db8113035d02f607e809319ce0d940e084ed01be02840b380bb0a5a02f485c8bb928c21f5c3ed915b0f6e06bc3ea8114817b03f40b980f719620a02049c093017a05ca049c0fd0236059c0508533168207fc56d807101262a3c23691fe8237) (q (ReplayFast.packedGroup 6 0x13c404780418a8a12440a581631e02169a01fc17b16ae097c1a98b3b00a500ce0108b96806300845c5401f80422a1200bc109002e040c0878ef0802f1b5c77d4011802212c4030855b0262005c004926f196a1aec8cb83b0802f00442588b5b0a0e156c0958009003e10c465a40118022005c634812d0d71005e0088031002d006e0108b9c802f466499a937900361ae435982cd002e457405c401ba6f24cd400d80170f39006e0048257003500c600881d70a7e04c40df8031258e13ac8cb87c70a02141435c86bb04ba1c1c2f7805d0df60da436340318022007e0df813100da075c86786b90d76189430b85cf0b3e4cfc018817d0c82014c004802101f206bc00f86d319c1007e050800900a6007c07c81af09a2059c292830f19c100c635c861701420a8c04f81ca802349bc008401f833a0084542811f171d0076029802106422a12008c0090c3a1a242e18011037e04c4330806d014202c40eb8afd0c4a007405c8a0904ba00c400f8331006600fc2a88470807f14fc1064033860605e402082f4803f06fc036858d219e007a018d0cf0a0a007e9638021035d007611181a904061d2414f40118022002499a81610037077409c40118c3a0024634870b15fa17aa004c01f00360074004803700220b34066812b00f100460048037003e006c00e803101421eac37680cd0f2604c4008403180e604b41394009806201c407e801d0036007c050800909d20e9498a83aa80630ecc07e801d0036007c0508c1500130024139401d80fa01c402190cf0062008400d801f2172028401984b1099613ac2768795003a014c07c8a09019a02d403f85cf00f600fc5c78a9119de3a0203fc03309620074046403f842e00fa03dca93196e054c7ae403f8da61c0403d403380fa010c86780310036007c05080330ec21abc01f82cd001100fe03882290bf603a400783bf07720e5c2b68e19049637ca019c03100662d6c28285070a36002400f80310086006c066864b0ce6282405a83ad098a19dc867802103ae42e405080c52962165c1a981490266052c07c80630ba22a42019c01b003e0074066803316b6156c281934480670024018401d80fe010c01887950cee282403e8673219e00840eb801f01420b3401e8033003a1a5c01f407f808600c43ca822300fa433c0508189001101f602190cf0036007c05083a509d249c4888855f00960332021c0310086002203dd3770fde0dec0a98a848087007c021850308860f3c03cd19900eb00e40294043803e00c400d80430dda02da031c05322f22a4c0838cb680b711cc38087370f3e05ac5484043887e110c2588555025204840664031a19e006c00f8273014200c49ab804b074a10f201ec03700f201c2018c01b003e01cc139803d006245148d584ed025e070201ec03d24e201c400d801f04e601cc050875500860f0415e81e3077e13ac2c482c8808700f493880710036007c039827301420b3401b8cd1004a01d401f92c70a0651ac0f880430d5e1ca43de888105e9010e359807f0ce6118415d8696807f00943aa807100a6162472e403da4e201c400d801f00e60f44018801d007a0b3403c8036807b006c00f827300e610741e08123025e0efc1dd80db0d5e01ea018d2710036007c13980730142008401984f50599006e01881b1001200c4281801b007e51ac282801f007a08c435e86b905ce16941078673020900f601880252962140c021801b00e20284298933d0a6a42e4166803d0aa204a422184410d5e130c1cf80210866014c07c8347068615fc548403d859a010c00d8071007e02840188531267a007c03181350d5e13e401e40438062140c02d8441075a010a02dc05b0087010c00d80972962025200dc03f014200c4298933d0a06007c1d284e925e649c49af83d300b6010c357855b046239e41bf801a807f02846d581b100631f94018803f003e09d2018c03101420264076807d013200c401f801f0122049c0948b0324d2155403884b1007a4c343264099803e00fc01880a105c20264359403d873e00f418f83b9077e08f472a4099812213e411c40918d6e194c1184031807e007c35e8031059a1f92018c2cf01220404050924321ba01c4018803f258e007c29f8099001e010c1cf8053004a178c18f864f0dda110a04cc1d303d215bc2dc83e50a2a051a048c1010062028429f804907460982046c01f0d7900fe01f92430b4a4b1c09e8600807f490c96387a9011a00fc004408d812200fc92185a5258e007c11890cf0ab22d6c30084ed28d602340a68589006e01c400f80a1004a04441e3801d06c5024601f80a1009250c201fc01f007e1ae203ec04901b100fe0948558803f00fc35587bd003e05f43a491450f1212c4313843e803f007c03e803f0d56018c3de9535219e167c3588091261a10fc28685130a2a0f9438181d10b1227940f38024812300fc355801f2a6a167c29f84b1098a12dc2de401fa58e140c28285070baa0f9401f86ab087e130ca35859f0c2e1a5c00f407d8b1a01f200fc01f0e4618fa03ec03f0d562d6c2588607087d00fe01f86ad0f7a51ec031812900fa16543f240638ab6156425882fa807f00fc35d80630a060264048947d1889026603185070a0200fc05986bb0cee18442d581d10b05018e01f80b30d76184493480a1219e539c5ad84ad096202b42b8806303a2) (ReplayFast.packedGroup 6 0x6cc026407da4de0d6c1a14075808a07ac028835724de0d0c0108b8f19de06fc038845f0cce3dfc0df8c5b072a3dda022c04524de0d0c02889a306ad01160288357006e0adc93783430cce01c4236806706c22244353862500a20d5c9378343004233340228b8f016a341a033c05106ae49bc032c34300bf199404540598296350a028c021001202841b08345171e0144038805900be00da02cc02101422e3c0388449001e433c02c83af174a06ac1ba405f804203540678ba480a31ee4026c02124de0d0c0298701009a2eb4028802b00120b6c1b04059971e433c67780d280a3014401b926f0686014c3808b5c80a349bc010804d175a014c1a1870100422f048998a90809b49bc1a180530e02148c9558865009a431c1ad89a328c216c40158037001e4062026d1a9218e0084937834306a61e040dc866119c20a1c06e80df134600dc015800f216a24dc0388b8f08ba409a01dd3b906c100d697287d70bda16749ef86be805f0d84010896d16ae0d4c01a83190cea00ba01ac4d92a062d5c1a9886923ea05ac0c2916f02962e4c27286f323be14148a6802fa53e2e72016c2070049007619482f680230efc1dc8e55047638b2007c025059a003c05094b1219e00249378011005a46ac950914525b604c409784cb00e2171401080f9005e00745428b8500ee0722017c0c106f637cc766807708922a1a016d0cf0142008401683470d9a2eec5c78ba506b60192016c3471521004600782cd000204c400881b10ab1003e93782cd001e05d4016870d097e0cac27981a1045e18ca016c2cd005a0004098858a805b003c1668327068e014c010802d175a0d0c1a0922f06b604a443292110cc2064c670402d859a014c007817b0042453c01a802f173e067426b8039018204c4097892f1d7a00b46fb40358c92050402c861a805f14a402984d1001e0b34241914f064e05d4010802f0cc625944b48cb720f20d6c38091bd10ca219c0a2936d24221d0439f84970bda039c072866d0d9248dc55885690b1e1c72017c2cd018200bc0a582c712de01c42e293cc805f009401c8131025e086473986b127d63512007c025059a070c2c5834700ea00843dc832902ee124c038804d174a2eb454886c90a3a01dc048400da0360ef4811400b826e1e241884001801a002c007800113d60252000c00d012a002c167800f0016000401782788003002c007812f00fe0002007c00f05a2002a007c00f00ce00be00680350015003e006800b001e00bc01ac6b1012900be00782630015003e00680950472003c00585a5059e1dec23d853d053202b416a400f801a196c04a400d80160b3c006800b001e021c581802f009607641a5402f96060034033400f801a002c390800f009604bc00090cb00fa00bc2d1910b08220382017c6c10bca1d841e086990591003e006803507a20034360872100be00ec13986c101d21a6434785fb005e168c2dd82292162003c97a82e2806b0034033800d0d8200d402f803b80022b8c2e990da806b16b401d80510df23e4c01a93508077003401d8057000100ee00682730e42100c36080e90d1e00be2a4824f0a3d003605e85a9005e02cc44e80a9014a00ec0068721016e013c1c691b300e20a2c02985dd046902de01780b3015202dc01a937c817b02a42d4802f0166160425786c30af902ce05480a5007616a41c981e900d502c6010821c815300ec0178399072616a4052800d015207a407f40a9807600bc1cc83870b520acc052800d00e22c0c3178599077e08d2052c03b0b52002c0178cbd070e103c14680b728f611d4034853f0a8601a40f9857509ed00ee017800d0b5200ec86d839b072a003c3ce80710b3201ac07f83bf0f5a17fc11a403b805e00ec20a8034807700ec017c00d0016021c35882dd005e02c499e84c0805f1ac401782ed09be0ebc23f83bf00e2100427181ad07b5003600584190856003401d86b1115500ee1cc80b70069003627f84750856106402585a9001612f41d483a7079600341cc8581016e1b0c1d1400d83e200ba005c00b001a00ec0258419085616a427f84e30026036405280a9018a02f425e83a70796025c4fa80b2818b0e6425786c3085d02f6005800d007622ac13384b28173086c331844d013300845ca408598d201aa01dc0bd001500360068037055211f2006c6c100160314066872101320d642dd80b90196031c07a85a326f6105c86286c106b202642dd8629010a101c379800d01b600ec155841281eb03342b98070819b031406686c081b71b0c94440cd80022b8c274914500bd031600580b9028202f63188267012902e600586311b56108a005c00b069102de29a8000816703d41be40978a0a184c361817080170c44183800a806b490c000400b801600da017c035005e01c4176847f077e0eba01ac2ed08fe081423d402f87660254345803501fa0b3458182ed08ee11fc017847a806b0b3c01b82ed08fe11ec1d7810d0336098404b8477006a1b02058c383116100be2c8802f06a102b6094858a813f0cdc115409981321a7434785568133104c3488562812f0b3c132409587ae0e7c038409182a605ba046d24315c613a400480bc80ff466499a860280fb432c18d407b8376090404f806880e71ce43cb406da48601c2030c86510ce017641e844b01d60544a7c86450859010e1f9854504be)))) (q (q (ReplayFast.packedGroup 6 0x19400080830c61000e2d7920080030114002842b00e2000c095806518d2129c0004005808a002c00285f30be20fc4042865c800b0114005859f000a005c08c400580ca0114005859f000a004c003800c800b001421c400d80ca01240064013808a002c2cf80650d86074c318400d80220e8a005c0450006002c095800d0856106427f804b0b5222ac16e84bd074e004c2718011012e0e8a006c003001604ac0008065001a08b41eb8071008a01a403a807b077631a47fd407b98d23fda03ac12b000208b420640698256000411683d700e201a41dc83bf18d238b2034c12b18d238ba006c3d700e201a403a800d1c7901d61dc83bf1c7501a61eb806900e1002e032800b00d7004403d8044801701142d58753008a01940054069a04638fc1dd901c809b0194211400380ca0134001804d00d201ac0328dab05fd01ae0268065048607ec0344049809218c2026c069009a01a41f880d680d3019437880650022001c5a8815f00d10146032801106aa01a4188404d814e1e72022c01101a1005e0e981d700d5004603e8051002e14e429d8075267a011403f8089002201c404883b9009a021c124856681230ddc12487470af5004629d804500ea14e499e801700fe004403e85030a6a0224378812525e602e435e87208113005c29d804500ea14e499e807f002201f46d5812b0005004600083d700e202246d580110e790226000808707760a741b58380810f01341248251203d01fe03a80170c5501f600b853b161e0b3c1a440178a7214ec03a80450a6a140c3b4807d006e2c3c03f8071059e00dc99e831128b2005c35d935f0cae0d3c0858634802f0c44329801680ff11ac230866280fb14d429d807500fa140c02285ab00fe020e100831080ff003c0cf872101724d7c033407d87e201d602285350a76140c03e80750ed201fc041812f0965020e260840528f6003c39080b925e6019a03fc2fd03220bda03ac0450a6a14ec2818075048501f631880450a6a14ec281807d00fe003c39080b900ce4d7c979819f0f4e049c2df83d680ff00dc58784c128f609aa03ec0450a6a14ec28180758c5a003c39080b900ce4d7c97992f5024608a2033c0710c6e117c3314045808a02d429d8067075e091412d8233204e16ac213947b033e1eea033c045016a03cc032c2cf00a3003c16840458a763b5429c804500e24d5c82d83af00a20194212848f13d6153c0618e5a80cb31a4028c3af20ce17041268dab1f89011676a80510a7601943d5804480cb000476a80510a7618c46d5848e80a314ec5878539001e04b402884ff07ae27ac2cf8cbd08490146587812d025e01441eb89eb07d10146587812d00024cf402581d9071501367598ecf048e15e2022c48f075d010603b8024805f1c8401d85210a8e219441e89af08d2006c01782a501de0ebc0d58041004a2a4c03b815c80830c9c4c685210a8e21ac4498469068e00941bf85d7088e19840f6402f8e4211a481382b10049005602280710076003c1e28865218e20f400a802f003603ac22883a1086e06e41428291052e3bb47f194871fa100be490800f0a8a070c12f80531eb200bc0758451074210dc14281b8805f00bc54340158076011402080530bb601c41e2886923ea003c00a84f309ca01345d3401580e20f1443290c70e1a263443491f5001e135400a8ba70652013402880dd03690146007805100be1244a31813680bf063c6a1405186522d0c0418159027204ec38787ab013d01362a281c3152608240b58a81060900564c6855d1526482c1a980150b1a0a82020c03b00e201141e288670a8a1c6412f94f7131a05d4020850d07be0f9c65b8c9108ba37746e683af174e0e742739067056a182437d40418a8a097ca068041088212dc19382688083151412f8039078a219c2f68865218e037409280ed03720d4c0208199288101064c68041174e056c248404196da0102022cb07007700849378343009a01145d68051006e4a7c1ad8a9109e61c340ba803b00e21354057922d0056219400790c7242249543308ce101ba15042228937096e2e3c22e85cb28c900ee0108045175a49bc1a1929f152205d4026870d06b600ec9168865218e484492a8ce101ba089a01dc021008a2eb49378343253e2a440ba804d0e1a126c26682db00762e92028c021008a2eb4291926f068621e41108cd706b653b4a30807106c22e3c43287df0f1a23343308092808b0144937804506ae01941b04045808a54d4022805f00a20134275926f039e316c033913b211a140c286851507da0d34340943f0be644643f08e1b0da9019e93780510f66316c010804500be2e3c1ab834300ce1f8493490cb024a333401b406780a2017c0c58045074a14fc026926f068600842f9820f00ce18148658501174a3e740ba8a9106b600d2033c02100be2e3c028835724de0d0c666803702520484118405fa4de01441ab834300ce017c1b04067808a49bc9fc8067038201441ab804d09d61e3484a8025291a0224386832b02ea154c16b800502fd019e022926f27f20134275806706c21e3484a8121024a46244378d06808b01441ab926f068600840e7806706c2011403a853307ce51d4548835b25ca01f43ef8ba5119a121c0d3407d82a614a497285d10fae02d43c5407580e200845c78075152201f497287d70bda01fc7038ba480ff) (ReplayFast.packedGroup 6 0x51b438f94431a4231140f886210aee094c12e818080230ca49378009004200ec58381771526010c5ab83e30e110016194926f0006008415c803b160e2a4c5ab820906a603748ce830d027a4ec2001c0130042002404c800300762c1c01940038026002404c852300420044543926f00360d6c00181b7093a152c43289a300560ae400280528007431c3ef8865119a4aac04980530572000a008c013001202640108209253e0d9c01f8b9c801349bc00480170002008401592a100a6007c011898d0e92009c0f08bc1172200445498ba7005201c401a82cb06a60cd430387cd26bd00a62e48024804f14d40108037004e070454986050f4601c2013c00100de1d24010898d16ce05d4193837f04b2453c22385b507d60d4c0138671172205943cb81cd098e0bcc38d40238012005c015835b2542014c380911d119645844648893118e21643338535036e127401282b10bbe299200fc0090026005c01592a100a6008400d80030d0a1c0400f913317822a1a00fc0f10bcd00463a48535000214fc45386f91aaa183c0148b36801349bc011803129620024390803b0a5e008400883190652014c0128039219e02342ef80f900e2369c30186d320ca015c7cb83b506b6016a008c0090022181c1869279066a3d8421f401180f20024a58872100760d4c0248047003e1c34189816916a60084549803b2116433c008401f80121c8401d802100a6422c867808d01f201c491a806302a6007a024c0090e42008426584e909d61384038805301f2177491a831d152604545c8404786120c2c5ad853f0a021df2018c023002600840188a8702ea06fc49090cb00362e4c1ad80468063004c010803b006200ce9378b9c8063004c010835b25ca1f7c4669245116a014c01983290142480c5c286f3020e2e4a011c049001200dc01d8021004613b41938921005634042db83530ce2422c5c840238092070401b80df001200ec9fc8031017600dc01282d7055e3b840118e7a80630024010801f006234043d18b9100e20d742c68604809300dc01d801300420d9c07b80491726012c54381c1253605ac26981871dc9012e00980211242006ca308d0116c61f5c019805322b602846a194571709012601b8013004200ec0e38a871242516c00d8b6300a5011e276919922b2014c3e9803a807b01c41758cf0805b283c38684ef0bf205540ed8552802700f400981c500260fbc01b4013a4de004c016872108ae19a421482d88027008401e8013008b49bc5d7402da4de00840168049008e011400a40478092148c016807128ce21948d4883d08a2003c214866f037a35fc27d804702ad012601e802100262eba016c02d0076004c022404785060a3c14a90251fc6524c7e84045807a0ae4029800100422ebc29184d7245a2194433805d00aa2e42016c03d004214bc016804300262ebc4c680eb04122a4c2558b91089601842a6404380422e7c5838ba6805b003c01e8021008601142fc804709a6133454581750656023c85592a505e600b2023c5f909de1cec01e832907861b247c8873b0a5e231446585ed230e4754495848509020e440a58379068e04fc2a5875f297e2a92022c66f001e014c26886d30e02116c0b988c70c4a216499b86bc808714bc01e8021175e41e426680eb10ca219c92d90c700ba05a40dc8b9106a6010c8ce8052807b01341f98429007a012401b403d809a00f4023926f00a2433c01d8053296203e401286d300ae012c022405780422a4c190926480a310a401580030d0a11348344047807a014c0268535004a014402b80470c4a19a422682b10bbe1a94448883d269e01b2028c0011412009401e8053009a10a401580030562177c07589b2808f14d400086190e4100f693792a1007600f433484290d161a14026844d1b8e01446e4870d09d614fc19480c9008d0146296873b065d011e0108cfd152500f601e870d24de13ac0268021005652c486787b900e20ca490187350d92173c3a68ba7081603ac023403da4de013401b80e3017601440158025055e1ee401b844f007a01c408b8b4d0239014621a804d80a20134937802b0852008410e868515c641a4229807080a349bc01080131721013605082bb009a00dc028803b001e0084867819d00ca1af435d86250cc249bc5c8817300a60ca405f40658142013401b90cf033a52c400f82bb00a200ec03280eb25361f5c2fc85ed115a014a032c0a1219e0674a58801f004201c49378b91004a01dc0d24051801e00040be84550d7a0f4435c874507f5013601080a124de2e4407e836f28c201c43ef92db266a233401d81c108b620bc029404b8e721cec01d800108a90126071844f01763b540518efa808b4f9422d401780022822009c66f011500465c88107174d003615c872080171b241e840078b9e177412f86d100e10016380832716ce05d4917886910b22194000817d09ae1d2412c837f06a601bc2da844724220fac33081b107ca1db428885150d920014311871d07f2161c2e7802704d21c5c0f785cc800b00040be814b125e02d41798272800702c401540018006000400887e4800700140018001000e02145874007800600040328420800b000c032806a80070004003809d000e0014008800328b20342001c00500ca0044001400780ca0c441f8804c800b01143248001161e001c0284001808a)) (q (ReplayFast.packedGroup 5 0x4377800b006e19c4a9b80731711002e00380050dde4a942e780010656068c0108009001a516c5cf81750006078466f8b8900e2019c1ec89a3105a212c1e48bbd1c21001e1ad8779001a001400180090042014c380800b0056199c4d1911d16ba229444888cb006e45840039255036e037424e871d0d92003c01d800103c20f443068b890c4a4bcc1758338801f1de40158007004214bc3e8831d01020f7c5cf853725e62e2410f803c8017014c1ad800502ea000c2a0800b007614bc92287d111960f7c193916124aa037422084b1098612dc3be400b804200240018005001a014c380835b001e1ed43e4800b006e071406f94610fbe23343a4914f0f0219841608b89064e253453c8025055e1372005c00f114a00040be80210012000c0028175001a014c00887010026002c38e4013800a000c2e786d100e2178c012401192ea136c268807102da2e7a007c00100120d6c010800d12ea000c908936d0cc20374105813d0886140c1b6400d801a1de4583835b007600040088053245e1e84432803713464844015866102fa003c35c4011801a2c1c01d8779000a05d4001870d057200ac05789a300e221949dc907904da02aa006d26f002200ec0028009001a0caca2d8043002609ec0a587b080270024008803b000a0034a2d804320f22194863832b0e1a004c01b80df036900360028327001a0d4c0048015006e071406f86d91dd50056004801100a600ec0028175002625bc0a58f0102c6010a006c053245e2194863800502ea000c0dc80dd01be00dc193801312de058c0064013802200840388015005d0046002832724de00040028003004200440298017006e078465b801301ba453c3468ba7022601c2009d22f10ca431c00080130009005e0088053245e21948638001000a037c009c1b906a60962008d26f0a46001400482b90056004401b81c501be11bc5a186a10f0500469378001000a000c0f081f500422e44002817500062e9c008807112de023c66f804f09f9004602c8896801b0e942c9896f09e20652002c00900420014029825f006e003400c87a10d950036002805300420024545816b04be00dc06f929b0fb247d46f28024800b0024001802124de00145458baf02d60d6c0db87d70fbe2334006803b0a5e15ac39d92070cc2128441a83df26be01c41db80410b390036004802124de00145d7835b151605ac0db87df119a1f648fa89750e1a070c000800d0cce447424d8329057e1bbc037801d05f20f340f28025029651b438f809b0306510c6908c4504210016937800500560ca438680090386004400082bf0dde1d2403785b5003a14ac17c83cd03ca) (q (ReplayFast.packedGroup 2 0xc3bc835b000e000424e849b28b62e7c2678071005a269c0154001800a001c1ad8001057200eca4e884b170e001c0048021001a00140ba945b173e14a4242814b2802017ca614001804200240068005000e516c5cf85290ef200ac000803b116a2cd446286c90bda01642424001800e0d6c00680090042) (ReplayFast.packedGroup 0 0x21001200340228009004200344ba800502ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35047 : (runProg 6 (evenMask 217) (s35047,get4 s35047 0) p35047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h96 h104 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have good : Claims4 f s35047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,Z7623,(R u1 Z3 1)⟩,⟨Z997,Z4747,Z997,Z997⟩,⟨Z1962,Z5845,Z1962,Z1962⟩,⟨(R Z2678 u84 84),(R Z6764 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z167,Z3799,Z167,Z167⟩,⟨(R u23 Z1155 23),Z4965,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2176,Z6066,Z2176,Z2176⟩,⟨(R Z2835 u87 87),(R Z6923 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z356,Z4092,Z356,Z356⟩,⟨(R u91 Z1391 91),(R Z5385 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2314 109),Z6300,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3005 43),(R Z7173 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4577 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1754,(R Z5759 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3236 u47 47) u64 64),(R (R Z7386 u16 16) u104 104),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7672 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1067 u29 29),(R Z4859 u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1992 u104 104),Z5863,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2726 113),Z6794,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1172 23),Z5028,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2217 43),Z6120,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2861 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z381,(R Z4254 u84 84),Z381,Z381⟩,⟨Z1433,(R Z5408 u84 84),Z1433,Z1433⟩,⟨(R u45 Z2332 45),Z6340,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3075 u64 64),(R Z7298 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z615,Z4625,Z615,Z615⟩,⟨(R u43 Z1789 43),(R Z5775 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6582,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,Z7418,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7778,(R u65 Z63 65)⟩,⟨Z1107,Z4889,Z1107,Z1107⟩,⟨(R Z2044 u104 104),Z5970,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2770,Z6825,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z267 14),Z3880,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1216,Z5045,Z1216,Z1216⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2898 49),Z7002,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4308 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u14 Z1533 14),(R Z5470 u96 96),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6394,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3119 45),(R Z7328 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R (R Z824 u78 78) u79 79) u96 96),Z4674,(R (R (R Z824 u78 78) u79 79) u96 96),(R (R (R Z824 u78 78) u79 79) u96 96)⟩,⟨Z1858,Z5795,Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z6646,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3433,(R Z7474 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R (R Z7829 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1133,(R Z4943 u84 84),Z1133,Z1133⟩,⟨Z2062,Z6018,Z2062,Z2062⟩,⟨Z2787,(R (R Z6883 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z309 15),Z4035,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5321 u84 84),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2269 107),(R (R Z6232 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R Z7056 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z500,(R Z4555 u96 96),Z500,Z500⟩,⟨Z1630,Z5497,Z1630,Z1630⟩,⟨(R u49 Z2492 49),Z6476,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3181 u64 64),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4699,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u45 Z1892 45),Z5826,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z6696,Z2647,Z2647⟩,⟨Z3488,Z7569,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,Z7647,(R u1 Z16 1)⟩,⟨Z1001,(R Z4784 u84 84),Z1001,Z1001⟩,⟨Z1967,Z5851,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,Z3813,Z178,Z178⟩,⟨(R u23 Z1159 23),(R Z5015 u96 96),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2195,Z6084,Z2195,Z2195⟩,⟨(R Z2839 u87 87),(R Z6928 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,Z4107,Z363,Z363⟩,⟨(R u91 Z1403 91),(R Z5392 u84 84),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2320 109),Z6310,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R (R Z7177 u16 16) u89 89),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4582 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1770,(R Z5763 u96 96),Z1770,Z1770⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨(R Z3260 u128 128),(R Z7390 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7678,Z35⟩,⟨Z1095,(R Z4863 u96 96),Z1095,Z1095⟩,⟨Z1996,Z5867,Z1996,Z1996⟩,⟨Z2749,Z6806,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1204 23),Z5033,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2224 43),Z6132,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2865 u64 64),Z6966,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z387,(R Z4281 u84 84),Z387,Z387⟩,⟨(R u91 (R u90 Z1443 90) 91),(R Z5412 u84 84),(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6352,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3093,(R (R Z7309 u16 16) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4637,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1819 107),(R Z5779 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6590,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,(R Z7428 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z7784 u104 104),(R u65 Z67 65)⟩,⟨Z1111,Z4893,Z1111,Z1111⟩,⟨Z2050,Z5984,Z2050,Z2050⟩,⟨Z2774,(R (R Z6847 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1221,Z5049,Z1221,Z1221⟩,⟨(R u107 Z2241 107),Z6188,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z7006,Z2946,Z2946⟩⟩,⟨⟨(R Z455 u89 89),(R Z4312 u84 84),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1541 u26 26) u29 29),Z5479,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6424,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7333 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4679,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1863,Z5805,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6662 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3451,(R (R Z7482 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R (R Z7841 u64 64) u104 104) u128 128),(R u65 Z130 65)⟩,⟨Z1139,(R Z4947 u84 84),Z1139,Z1139⟩,⟨Z2066,(R (R Z6028 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u23 Z2797 23),(R Z6895 u104 104),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u15 Z318 15),Z4042,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1348 90),(R Z5326 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2273 107),(R Z6246 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2982 90),(R Z7066 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z512,(R Z4559 u96 96),Z512,Z512⟩,⟨(R (R Z1649 u16 16) u64 64),Z5502,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2500 49),Z6484,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3201,(R Z7357 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R Z932 u84 84),Z4712,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1924 109),Z5831,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,(R (R Z6708 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3496,(R (R Z7577 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7655,(R u65 Z21 65)⟩,⟨Z1005,(R Z4794 u84 84),Z1005,Z1005⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6779,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3826,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1163 23),(R Z5019 u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨Z2844,Z6933,Z2844,Z2844⟩⟩,⟨⟨Z372,Z4113,Z372,Z372⟩,⟨(R u91 (R Z1409 u89 89) 91),(R Z5398 u84 84),(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u109 Z2324 109),Z6318,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z603,Z4592,Z603,Z603⟩,⟨Z1774,(R Z5767 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6562,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R (R Z7687 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1099,(R Z4867 u96 96),Z1099,Z1099⟩,⟨(R Z2017 u47 47),Z5871,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2757,Z6813,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1208 23),Z5037,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2228 107),(R Z6145 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,Z6973,Z2879,Z2879⟩⟩,⟨⟨Z396,(R Z4294 u84 84),Z396,Z396⟩,⟨(R u93 Z1506 93),(R Z5416 u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4648,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1833,(R Z5783 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z7444,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R (R Z7790 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1115,Z4898,Z1115,Z1115⟩,⟨Z2054,Z5994,Z2054,Z2054⟩,⟨Z2778,(R (R Z6855 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z294 u78 78),(R Z3986 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),Z5053,(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2245 43),Z6206,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2957,(R (R Z7021 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u14 Z470 14),(R Z4332 u96 96),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u90 Z1563 90),Z5487,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨Z2474,(R (R Z6448 u64 64) u128 128),Z2474,Z2474⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7338 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4683,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1883,Z5812,Z1883,Z1883⟩,⟨Z2633,Z6674,Z2633,Z2633⟩,⟨Z3456,(R Z7506 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z1145,(R Z4951 u84 84),Z1145,Z1145⟩,⟨Z2072,(R Z6040 u16 16),Z2072,Z2072⟩,⟨Z2815,(R Z6901 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4047,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u90 Z1352 90),(R (R Z5376 u84 84) u96 96),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2277 107),(R (R Z6272 u16 16) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2987 90),(R (R Z7117 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4566 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5507,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6496 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u128 128),(R Z7366 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4724,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1939,Z5835,Z1939,Z1939⟩,⟨Z2660,Z6722,Z2660,Z2660⟩,⟨Z3517,Z7601,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7666 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1009,(R Z4798 u84 84),Z1009,Z1009⟩,⟨Z1988,Z5859,Z1988,Z1988⟩,⟨(R u113 Z2718 113),Z6786,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3842,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u23 Z1167 23),Z5024,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2212 43),Z6102,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,Z6941,Z2852,Z2852⟩⟩,⟨⟨(R Z377 u16 16),Z4117,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1413,(R Z5404 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z6332,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,(R Z7278 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z610,Z4612,Z610,Z610⟩,⟨Z1780,(R Z5771 u96 96),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z6574,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3324,(R (R Z7410 u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R (R Z7740 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1103,Z4880,Z1103,Z1103⟩,⟨(R Z2022 u47 47),Z5958,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2763,Z6820,Z2763,Z2763⟩⟩,⟨⟨(R u14 Z261 14),Z3874,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1212,Z5041,Z1212,Z1212⟩,⟨(R u107 Z2233 107),Z6162,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6979,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4304 u84 84),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u93 (R Z1515 u89 89) 93),(R Z5466 u96 96),(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u109 Z2361 109),Z6384,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,(R Z7323 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4664,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1849,(R Z5787 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z6630 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3415,Z7458,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R (R Z7796 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1126,Z4902,Z1126,Z1126⟩,⟨Z2058,Z6010,Z2058,Z2058⟩,⟨Z2783,(R Z6869 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z298 u78 78),(R Z4011 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R Z5317 u84 84) u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u43 Z2249 43),Z6220,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u26 26),(R (R Z7030 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4362,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u15 Z1582 15),Z5492,(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6456,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3167,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3167,Z3167⟩⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨Z1887,Z5816,Z1887,Z1887⟩,⟨Z2642,(R (R Z6688 u64 64) u128 128),Z2642,Z2642⟩,⟨Z3463,(R (R Z7538 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z162,Z3773,Z162,Z162⟩,⟨(R u23 Z1150 23),Z4961,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6052,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,(R Z6919 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4062,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u90 (R Z1356 u89 89) 90),(R (R Z5380 u84 84) u96 96),(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u45 Z2307 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2991 90),(R Z7160 u104 104),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4573 u96 96),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1731,(R Z5755 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z6518 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z993,Z4736,Z993,Z993⟩,⟨Z1953,Z5839,Z1953,Z1953⟩,⟨Z2671,Z6739,Z2671,Z2671⟩,⟨Z3540,(R (R Z7617 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R (R Z7626 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z998,Z4748,Z998,Z998⟩,⟨Z1964,Z5846,Z1964,Z1964⟩,⟨(R Z2679 u84 84),(R Z6766 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z172,Z3800,Z172,Z172⟩,⟨(R u23 Z1156 23),(R Z5012 u96 96),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2177,Z6068,Z2177,Z2177⟩,⟨(R Z2836 u87 87),(R Z6924 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z357,Z4096,Z357,Z357⟩,⟨(R u91 Z1392 91),(R Z5388 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2315 109),Z6302,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),(R Z7174 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4578 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1755,(R Z5760 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3237 u47 47),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7673 u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z4860 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1993 u104 104),Z5864,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2731,Z6796,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1173 23),Z5030,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2218 43),Z6124,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2862 u64 64),Z6959,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z382,(R Z4256 u84 84),Z382,Z382⟩,⟨(R (R Z1436 u26 26) u27 27),(R Z5409 u84 84),(R (R Z1436 u26 26) u27 27),(R (R Z1436 u26 26) u27 27)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6342,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7301 u16 16) u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z616,Z4626,Z616,Z616⟩,⟨Z1807,(R Z5776 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,Z7419,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R (R Z7781 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1108,Z4890,Z1108,Z1108⟩,⟨(R Z2046 u104 104),Z5972,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2771,(R (R Z6828 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1218,Z5046,Z1218,Z1218⟩,⟨(R u107 Z2238 107),Z6178,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z7003 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4309 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1534,(R Z5471 u96 96),Z1534,Z1534⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3134 109),(R Z7330 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R (R Z826 u78 78) u79 79) u96 96),Z4675,(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R Z826 u78 78) u79 79) u96 96)⟩,⟨Z1859,Z5802,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3434,(R Z7475 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R Z7832 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1134,(R Z4944 u84 84),Z1134,Z1134⟩,⟨Z2063,Z6020,Z2063,Z2063⟩,⟨(R u23 Z2794 23),(R Z6885 u16 16),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u23 Z310 23),Z4038,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1344 90),(R Z5322 u84 84),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2270 107),(R Z6234 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2976 90),(R Z7058 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4556 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1636,Z5498,Z1636,Z1636⟩,⟨(R u49 Z2495 49),Z6478,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3182 u64 64),(R Z7353 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4700,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u45 Z1898 45),Z5827,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2648,(R (R Z6698 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3489,(R Z7572 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R (R Z7651 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1002,(R (R Z4789 u84 84) u96 96),Z1002,Z1002⟩,⟨Z1968,Z5852,Z1968,Z1968⟩,⟨(R u49 Z2687 49),(R Z6774 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z180,Z3816,Z180,Z180⟩,⟨(R u23 Z1160 23),(R Z5016 u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,⟨Z2840,(R Z6929 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z365,Z4108,Z365,Z365⟩,⟨(R u91 Z1404 91),(R Z5394 u84 84),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2321 109),Z6312,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),(R Z7178 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z593,(R Z4584 u96 96),Z593,Z593⟩,⟨Z1771,(R Z5764 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2523 49),Z6554,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R (R Z7681 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1096,(R Z4864 u96 96),Z1096,Z1096⟩,⟨Z2006,Z5868,Z2006,Z2006⟩,⟨Z2750,Z6809,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1205 23),Z5034,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6134,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2867,Z6967,Z2867,Z2867⟩⟩,⟨⟨Z390,(R Z4283 u84 84),Z390,Z390⟩,⟨(R u91 Z1449 91),(R Z5413 u84 84),(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u45 Z2337 45),Z6354,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3098,(R Z7310 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z688 14),Z4639,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u107 Z1827 107),(R Z5780 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6592,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,Z7429,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u65 Z68 65)⟩,⟨Z1112,Z4895,Z1112,Z1112⟩,⟨Z2051,(R Z5988 u89 89),Z2051,Z2051⟩,⟨Z2775,Z6849,Z2775,Z2775⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨Z1227,Z5050,Z1227,Z1227⟩,⟨Z2242,(R Z6190 u89 89),Z2242,Z2242⟩,⟨Z2947,(R (R Z7008 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z459,(R Z4329 u96 96),Z459,Z459⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5482,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6440,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7334 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4680,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,Z5808,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6664 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3452,(R (R Z7485 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R (R Z7845 u64 64) u128 128),Z139⟩,⟨Z1140,(R Z4948 u84 84),Z1140,Z1140⟩,⟨Z2067,Z6032,Z2067,Z2067⟩,⟨(R u23 Z2802 23),Z6896,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z4043,(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨(R u90 Z1349 90),(R (R Z5373 u84 84) u96 96),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2274 107),(R Z6248 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2983,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4560 u96 96),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5503,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6486,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z936,Z4716,Z936,Z936⟩,⟨(R u109 Z1925 109),Z5832,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2653,(R (R Z6712 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3498,(R (R Z7596 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7656,(R u65 Z22 65)⟩,⟨Z1006,(R Z4795 u84 84),Z1006,Z1006⟩,⟨Z1979,Z5856,Z1979,Z1979⟩,⟨(R u113 Z2712 113),Z6780,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨(R u23 Z1164 23),(R Z5020 u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨Z2846,Z6934,Z2846,Z2846⟩⟩,⟨⟨(R Z374 u16 16),Z4114,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 (R Z1410 u89 89) 91),(R Z5401 u84 84),(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u109 Z2325 109),Z6322,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),(R (R Z7237 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z604,Z4596,Z604,Z604⟩,⟨Z1775,(R Z5768 u96 96),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3321,Z7399,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R (R (R Z7696 u64 64) u89 89) u128 128),(R u1 Z40 1)⟩,⟨Z1100,Z4870,Z1100,Z1100⟩,⟨(R Z2018 u47 47),Z5872,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2759,Z6814,Z2759,Z2759⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R u23 Z1209 23),Z5038,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2229 107),Z6154,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6975,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z400,(R Z4296 u84 84),Z400,Z400⟩,⟨(R u93 Z1507 93),(R Z5417 u84 84),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2357 109),Z6364,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3102,(R Z7320 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4652,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1837,(R Z5784 u96 96),Z1837,Z1837⟩,⟨Z2575,Z6620,Z2575,Z2575⟩,⟨Z3378,(R Z7455 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3713,Z7791,Z87⟩,⟨Z1122,Z4899,Z1122,Z1122⟩,⟨Z2055,Z5996,Z2055,Z2055⟩,⟨Z2780,(R Z6863 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),(R Z3988 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5054,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2246 43),(R Z6210 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2958,(R Z7023 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z472 14),Z4344,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1572,Z5488,Z1572,Z1572⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6450 u89 89),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7339 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4684,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1884 u104 104),Z5813,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2636,Z6676,Z2636,Z2636⟩,⟨Z3458,Z7507,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨Z1146,(R Z4956 u96 96),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6042,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,(R (R Z6916 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z348 u79 79),Z4048,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u90 Z1353 90),(R (R Z5377 u84 84) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2278 107),(R Z6276 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2988 90),(R (R Z7144 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4568 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5508,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6498 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z990,Z4728,Z990,Z990⟩,⟨Z1943,Z5836,Z1943,Z1943⟩,⟨Z2662,Z6724,Z2662,Z2662⟩,⟨Z3521,(R (R Z7604 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7667 u104 104),(R u65 Z26 65)⟩,⟨Z1012,(R Z4803 u96 96),Z1012,Z1012⟩,⟨Z1989,Z5860,Z1989,Z1989⟩,⟨(R u113 Z2719 113),Z6788,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3843,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1168 23),Z5025,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2213 43),(R Z6108 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2853,Z6942,Z2853,Z2853⟩⟩,⟨⟨(R Z378 u16 16),Z4118,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1430,(R Z5405 u84 84),Z1430,Z1430⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨Z3067,(R Z7279 u104 104),Z3067,Z3067⟩⟩,⟨⟨Z612,Z4616,Z612,Z612⟩,⟨Z1781,(R Z5772 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6576,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z7411,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R (R Z7747 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1104,Z4882,Z1104,Z1104⟩,⟨Z2038,Z5960,Z2038,Z2038⟩,⟨Z2764,Z6822,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z262 14),Z3875,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1213,Z5042,Z1213,Z1213⟩,⟨(R u107 Z2234 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4305 u84 84),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u93 Z1516 93),(R Z5467 u96 96),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2363 109),Z6386,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3108 45),(R Z7325 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z4668,(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1850,(R Z5788 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6638,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3417,(R (R Z7460 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z115 65)⟩,⟨Z1127,Z4903,Z1127,Z1127⟩,⟨Z2059,Z6012,Z2059,Z2059⟩,⟨Z2784,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z299 u78 78),(R Z4012 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5318 u84 84),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2250 43),Z6222,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),(R (R Z7033 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z489,Z4364,Z489,Z489⟩,⟨(R u23 (R u15 Z1592 15) 23),Z5494,(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6458,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3176,(R (R Z7343 u16 16) u89 89),Z3176,Z3176⟩⟩,⟨⟨(R Z904 u26 26),Z4696,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1888 u104 104),Z5823,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2643,Z6690,Z2643,Z2643⟩,⟨Z3464,(R (R Z7551 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z164,Z164⟩,⟨(R u23 Z1151 23),Z4962,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6054,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R Z6920 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4082 u96 96),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 (R Z1357 u89 89) 90),(R (R Z5381 u84 84) u96 96),(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u45 Z2309 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2992 90),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z565,(R Z4574 u96 96),Z565,Z565⟩,⟨Z1742,(R Z5756 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z6524 u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7383 u16 16) u104 104),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z994,(R Z4741 u96 96),Z994,Z994⟩,⟨Z1955,Z5840,Z1955,Z1955⟩,⟨Z2675,(R (R Z6747 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3546,(R Z7618 u104 104),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R (R Z7629 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z999,Z4749,Z999,Z999⟩,⟨Z1965,Z5847,Z1965,Z1965⟩,⟨(R Z2680 u84 84),(R (R Z6768 u16 16) u89 89),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z174,Z3810,Z174,Z174⟩,⟨(R u23 Z1157 23),(R Z5013 u96 96),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2178,Z6074,Z2178,Z2178⟩,⟨(R Z2837 u87 87),(R (R Z6926 u16 16) u104 104),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z359,Z4100,Z359,Z359⟩,⟨(R u91 Z1394 91),(R Z5389 u84 84),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2316 109),Z6304,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R Z7175 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4579 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1756,(R Z5761 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3255,(R Z7388 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7675 u104 104),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R Z4861 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1994,Z5865,Z1994,Z1994⟩,⟨Z2734,Z6801,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,Z5031,Z1201,Z1201⟩,⟨(R u43 Z2222 43),(R Z6126 u89 89),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2863,Z6962,Z2863,Z2863⟩⟩,⟨⟨Z384,(R (R Z4274 u84 84) u96 96),Z384,Z384⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5410 u84 84),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u45 Z2334 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3078 u64 64),(R Z7303 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z617,Z4627,Z617,Z617⟩,⟨(R u107 Z1815 107),(R Z5777 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6586,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R (R Z7422 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7782 u104 104),(R u65 Z65 65)⟩,⟨Z1109,Z4891,Z1109,Z1109⟩,⟨(R Z2047 u104 104),Z5976,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2772,Z6839,Z2772,Z2772⟩⟩,⟨⟨Z276,Z3882,Z276,Z276⟩,⟨Z1219,Z5047,Z1219,Z1219⟩,⟨(R u107 Z2239 107),Z6184,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2911 49),Z7004,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4310 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u14 Z1535 14),(R Z5472 u96 96),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2435,(R (R Z6400 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 Z3137 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R Z827 u78 78) u79 79) u96 96),Z4676,(R (R (R Z827 u78 78) u79 79) u96 96),(R (R (R Z827 u78 78) u79 79) u96 96)⟩,⟨Z1861,Z5803,Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R Z6660 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3436,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z127 65)⟩,⟨Z1137,(R Z4945 u84 84),Z1137,Z1137⟩,⟨Z2064,Z6022,Z2064,Z2064⟩,⟨Z2795,Z6886,Z2795,Z2795⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z4040,(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,⟨(R u90 Z1346 90),(R Z5324 u84 84),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2271 107),(R Z6240 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2978,(R (R Z7062 u16 16) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u90 Z505 90),(R Z4557 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1646 u16 16),Z5500,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2496 49),Z6480,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3184 u64 64),(R Z7355 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4704,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1913,Z5829,Z1913,Z1913⟩,⟨Z2649,(R (R Z6700 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3491,Z7573,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,Z7653,(R u65 Z19 65)⟩,⟨Z1003,(R Z4791 u84 84),Z1003,Z1003⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R Z6777 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z182,Z3817,Z182,Z182⟩,⟨(R u23 Z1161 23),(R Z5017 u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2201,Z6088,Z2201,Z2201⟩,⟨Z2841,(R Z6930 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z366,Z4110,Z366,Z366⟩,⟨(R u91 (R Z1407 u89 89) 91),(R Z5395 u84 84),(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u109 Z2322 109),Z6314,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7183 u16 16),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨Z596,(R Z4586 u96 96),Z596,Z596⟩,⟨Z1772,(R Z5765 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3262 u128 128),(R Z7392 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R (R Z7684 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1097,(R Z4865 u96 96),Z1097,Z1097⟩,⟨Z2008,Z5869,Z2008,Z2008⟩,⟨Z2754,Z6811,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1206 23),Z5035,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2226 107),Z6136,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2870,(R (R Z6970 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z391,(R Z4289 u84 84),Z391,Z391⟩,⟨(R u90 Z1455 90),(R Z5414 u84 84),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6356,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7314 u16 16) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4640,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u107 Z1828 107),(R Z5781 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6594,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,Z7430,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7787,(R u65 Z69 65)⟩,⟨Z1113,Z4896,Z1113,Z1113⟩,⟨Z2052,Z5990,Z2052,Z2052⟩,⟨Z2776,Z6851,Z2776,Z2776⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨Z1243,Z5051,Z1243,Z1243⟩,⟨(R u43 Z2243 43),Z6194,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,(R Z7016 u104 104),Z2949,Z2949⟩⟩,⟨⟨(R u14 Z460 14),(R Z4330 u96 96),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5483,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6444,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R u109 Z3145 109),(R Z7336 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4681,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,Z5809,Z1877,Z1877⟩,⟨Z2626,(R (R (R Z6669 u64 64) u104 104) u128 128),Z2626,Z2626⟩,⟨Z3454,Z7489,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R (R Z7847 u64 64) u128 128),Z141⟩,⟨Z1142,(R Z4949 u84 84),Z1142,Z1142⟩,⟨Z2068,Z6034,Z2068,Z2068⟩,⟨(R u23 Z2805 23),Z6898,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z330,Z4044,Z330,Z330⟩,⟨(R u90 Z1350 90),(R (R Z5374 u84 84) u96 96),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2275 107),(R Z6258 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2984,(R Z7112 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R Z4562 u96 96),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5504,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3205 u128 128),(R Z7363 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z960 u27 27),Z4720,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1930 109),Z5833,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2654,(R Z6715 u16 16),Z2654,Z2654⟩,⟨Z3501,(R Z7599 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7657,(R u65 Z23 65)⟩,⟨Z1007,(R Z4796 u84 84),Z1007,Z1007⟩,⟨Z1986,Z5857,Z1986,Z1986⟩,⟨(R u113 Z2713 113),Z6781,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1165 23),Z5021,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2205,(R (R Z6098 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2847,Z6937,Z2847,Z2847⟩⟩,⟨⟨(R Z375 u16 16),Z4115,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1411 91),(R Z5402 u84 84),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2326 109),(R Z6326 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7264 u64 64) u128 128),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z606,Z4600,Z606,Z606⟩,⟨Z1778,(R Z5769 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3322,(R Z7405 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R (R (R Z7704 u64 64) u89 89) u128 128),(R u1 Z41 1)⟩,⟨Z1101,Z4873,Z1101,Z1101⟩,⟨(R Z2020 u47 47),Z5918,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2760,(R (R Z6817 u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u23 Z1210 23),Z5039,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2230 107),Z6158,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2888 u128 128),Z6977,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4297 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u93 (R Z1513 u89 89) 93),(R Z5464 u96 96),(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3103 u128 128),(R (R Z7321 u16 16) u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4656,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1838,(R Z5785 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,Z7456,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3715,(R (R Z7793 u64 64) u128 128),Z88⟩,⟨Z1124,Z4900,Z1124,Z1124⟩,⟨Z2056,Z5998,Z2056,Z2056⟩,⟨Z2781,Z6865,Z2781,Z2781⟩⟩,⟨⟨Z296,(R Z4009 u96 96),Z296,Z296⟩,⟨(R (R Z1251 u87 87) u96 96),Z5055,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u43 Z2247 43),Z6214,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u14 Z477 14),Z4358,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u23 (R u15 Z1580 15) 23),Z5489,(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨(R Z2483 u104 104),(R Z6452 u89 89),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3158,(R Z7340 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1885 u104 104),Z5814,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2637,Z6678,Z2637,Z2637⟩,⟨Z3460,(R (R Z7511 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨Z1147,Z4957,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6044,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,(R Z6917 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z349 u87 87),(R Z4057 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 (R Z1354 u89 89) 90),(R (R Z5378 u84 84) u96 96),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u45 Z2299 45),(R Z6278 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R (R Z7157 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4570 u96 96),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5753 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6514 u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3209,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z991,Z4732,Z991,Z991⟩,⟨Z1949,Z5837,Z1949,Z1949⟩,⟨Z2665,Z6727,Z2665,Z2665⟩,⟨Z3522,(R Z7612 u104 104),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,Z7668,(R u65 Z27 65)⟩,⟨Z1042,Z4807,Z1042,Z1042⟩,⟨(R Z1990 u104 104),Z5861,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2720 113),Z6789,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1169 23),Z5026,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u43 Z2214 43),Z6110,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2856,(R (R Z6945 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z379 u16 16),Z4119,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1431,(R Z5406 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2330 45),Z6336,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),(R Z7294 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z613,Z4620,Z613,Z613⟩,⟨Z1782,(R Z5773 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6578 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z7414,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7748 u104 104),(R u1 Z45 1)⟩,⟨Z1105,Z4886,Z1105,Z1105⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨Z2768,(R Z6823 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1214,Z5043,Z1214,Z1214⟩,⟨(R u107 Z2235 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z6991 u64 64) u89 89) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4306 u84 84),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u93 (R Z1517 u89 89) 93),(R Z5468 u96 96),(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R Z2381 u78 78),Z6390,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 Z3113 45),(R (R Z7326 u16 16) u104 104),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4672,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1853,Z5790,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6640,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3418,Z7469,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7823,(R u65 Z116 65)⟩,⟨Z1128,(R Z4937 u84 84),Z1128,Z1128⟩,⟨Z2060,Z6014,Z2060,Z2060⟩,⟨Z2785,(R (R Z6877 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5319 u84 84),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2251 43),Z6226,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2971 u26 26),(R (R Z7036 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4553 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z5495,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u49 Z2490 49),Z6460,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3179 u64 64),(R (R (R Z7347 u16 16) u89 89) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4697,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1889 u104 104),Z5824,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2645,Z6692,Z2645,Z2645⟩,⟨Z3465,(R Z7552 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R u23 Z1152 23),Z4963,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,Z6056,Z2155,Z2155⟩,⟨Z2830,(R (R Z6921 u16 16) u89 89),Z2830,Z2830⟩⟩,⟨⟨Z353,(R Z4084 u96 96),Z353,Z353⟩,⟨(R u90 (R Z1358 u89 89) 90),(R Z5382 u84 84),(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6294,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z2993,(R (R Z7171 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z573,(R Z4575 u96 96),Z573,Z573⟩,⟨Z1746,(R Z5757 u96 96),Z1746,Z1746⟩,⟨(R u113 Z2515 113),(R (R (R Z6530 u64 64) u89 89) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7384 u16 16) u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z995,Z4745,Z995,Z995⟩,⟨Z1956,Z5841,Z1956,Z1956⟩,⟨(R Z2676 u84 84),(R Z6748 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3547,(R Z7619 u104 104),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R (R Z7632 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1000,Z4750,Z1000,Z1000⟩,⟨Z1966,Z5850,Z1966,Z1966⟩,⟨Z2681,(R Z6769 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z176,Z3811,Z176,Z176⟩,⟨(R u23 Z1158 23),(R Z5014 u96 96),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2180,(R Z6078 u104 104),Z2180,Z2180⟩,⟨(R Z2838 u87 87),(R Z6927 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z360,Z4105,Z360,Z360⟩,⟨(R u91 Z1395 91),(R Z5391 u84 84),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2317 109),(R Z6306 u89 89),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),(R Z7176 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4580 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1768,(R Z5762 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6550,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3258 u128 128),(R Z7389 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R Z4862 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1995 u104 104),Z5866,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2748,(R (R Z6805 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1203 23),Z5032,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2223 43),(R Z6128 u89 89),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2864 u64 64),(R Z6965 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z385,(R (R Z4276 u84 84) u96 96),Z385,Z385⟩,⟨(R u91 (R u90 Z1442 90) 91),(R Z5411 u84 84),(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u45 Z2335 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3087,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4628,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1818 107),(R Z5778 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6588,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,Z7425,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R Z7783 u104 104),(R u65 Z66 65)⟩,⟨Z1110,Z4892,Z1110,Z1110⟩,⟨Z2048,Z5980,Z2048,Z2048⟩,⟨Z2773,Z6843,Z2773,Z2773⟩⟩,⟨⟨Z277,Z3883,Z277,Z277⟩,⟨Z1220,Z5048,Z1220,Z1220⟩,⟨(R u107 Z2240 107),Z6186,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2942 u89 89),Z7005,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4311 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u14 Z1539 14),Z5476,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6404,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7332 u16 16) u89 89),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z828 u79 79) u96 96),Z4677,(R (R Z828 u79 79) u96 96),(R (R Z828 u79 79) u96 96)⟩,⟨Z1862,Z5804,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z6661 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3437,Z7479,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u65 Z128 65)⟩,⟨Z1138,(R Z4946 u84 84),Z1138,Z1138⟩,⟨Z2065,(R (R Z6026 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u23 Z2796 23),Z6892,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z4041,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,⟨(R u90 Z1347 90),(R Z5325 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2272 107),(R Z6244 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2979 90),(R Z7065 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4558 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5501,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),Z6482,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3189,(R (R Z7356 u16 16) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z927 90),Z4708,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u109 Z1918 109),Z5830,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2650,Z6702,Z2650,Z2650⟩,⟨Z3495,Z7574,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7654 u104 104),(R u65 Z20 65)⟩,⟨Z1004,(R Z4793 u84 84),Z1004,Z1004⟩,⟨Z1975,Z5854,Z1975,Z1975⟩,⟨(R u49 Z2700 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R u23 Z1162 23),(R Z5018 u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2202,Z6090,Z2202,Z2202⟩,⟨Z2843,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z369,Z4112,Z369,Z369⟩,⟨(R u91 (R Z1408 u89 89) 91),(R Z5396 u84 84),(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u109 Z2323 109),Z6316,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3037 107),(R Z7186 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z602,(R Z4588 u96 96),Z602,Z602⟩,⟨Z1773,(R Z5766 u96 96),Z1773,Z1773⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R (R Z7686 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1098,(R Z4866 u96 96),Z1098,Z1098⟩,⟨Z2012,Z5870,Z2012,Z2012⟩,⟨Z2756,(R Z6812 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1207 23),Z5036,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2227 107),Z6140,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2873,Z6972,Z2873,Z2873⟩⟩,⟨⟨Z393,(R Z4291 u84 84),Z393,Z393⟩,⟨(R u93 Z1494 93),(R Z5415 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6358 u89 89),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3100 u128 128),(R Z7318 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4644,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u107 Z1830 107),(R Z5782 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R Z7433 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7788,(R u65 Z70 65)⟩,⟨Z1114,Z4897,Z1114,Z1114⟩,⟨Z2053,Z5992,Z2053,Z2053⟩,⟨Z2777,Z6852,Z2777,Z2777⟩⟩,⟨⟨Z292,Z3946,Z292,Z292⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),Z5052,(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2244 43),Z6198,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,Z7018,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z466 14),(R Z4331 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1554 93),Z5486,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7337 u16 16) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4682,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,Z5810,Z1879,Z1879⟩,⟨Z2628,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2628,Z2628⟩,⟨Z3455,Z7502,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z149,Z3763,(R (R Z7851 u64 64) u128 128),Z149⟩,⟨Z1143,(R Z4950 u84 84),Z1143,Z1143⟩,⟨Z2069,(R Z6038 u16 16),Z2069,Z2069⟩,⟨(R u23 Z2807 23),(R (R Z6900 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,⟨(R u90 Z1351 90),(R (R Z5375 u84 84) u96 96),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2276 107),(R Z6260 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2985 90),Z7115,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4564 u96 96),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1678,Z5506,Z1678,Z1678⟩,⟨(R u113 Z2507 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u128 128),(R (R Z7364 u16 16) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u91 Z982 91),Z4722,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u109 Z1931 109),Z5834,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2659,Z6719,Z2659,Z2659⟩,⟨Z3510,Z7600,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z7659 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1008,(R Z4797 u84 84),Z1008,Z1008⟩,⟨Z1987,Z5858,Z1987,Z1987⟩,⟨(R u113 Z2714 113),Z6784,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3831,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1166 23),Z5023,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2206,(R (R Z6100 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2850,(R Z6940 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z376,Z4116,Z376,Z376⟩,⟨(R u91 (R Z1412 u89 89) 91),(R Z5403 u84 84),(R u91 (R Z1412 u89 89) 91),(R u91 (R Z1412 u89 89) 91)⟩,⟨(R u109 Z2327 109),Z6330,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7272 u104 104),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z608,Z4608,Z608,Z608⟩,⟨Z1779,(R Z5770 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6570,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,Z7406,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7736,(R u1 Z42 1)⟩,⟨Z1102,Z4879,Z1102,Z1102⟩,⟨(R Z2021 u47 47),Z5956,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2762,Z6819,Z2762,Z2762⟩⟩,⟨⟨(R u14 Z258 14),Z3873,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1211 23),Z5040,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2232 107),Z6160,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2889 u104 104),Z6978,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4299 u84 84),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 (R Z1514 u89 89) 93),(R Z5465 u96 96),(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3104 u128 128),(R Z7322 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4660,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1847,(R Z5786 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,Z7457,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R (R Z7795 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1125,Z4901,Z1125,Z1125⟩,⟨Z2057,Z6002,Z2057,Z2057⟩,⟨Z2782,(R (R Z6868 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z297 u78 78),(R Z4010 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),Z5056,(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2248 43),Z6218,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,Z7027,Z2963,Z2963⟩⟩,⟨⟨(R Z483 u26 26),Z4360,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u23 Z1581 23),Z5491,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2484 u128 128),Z6454,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3165,(R Z7341 u16 16),Z3165,Z3165⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4688,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1886 u104 104),Z5815,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2639,Z6682,Z2639,Z2639⟩,⟨Z3462,Z7526,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3771,Z161,Z161⟩,⟨(R u23 Z1149 23),Z4960,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6048,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,(R Z6918 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4059 u84 84),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u90 (R Z1355 u89 89) 90),(R (R Z5379 u84 84) u96 96),(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u45 Z2300 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2990 90),(R Z7158 u104 104),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4572 u96 96),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5754 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6516 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3210 u128 128),(R (R Z7377 u16 16) u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z992,(R Z4735 u84 84),Z992,Z992⟩,⟨Z1950,Z5838,Z1950,Z1950⟩,⟨Z2666,(R (R Z6730 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3524,Z7613,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,Z7669,(R u65 Z28 65)⟩,⟨(R u23 Z1045 23),Z4811,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R Z1991 u104 104),Z5862,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2725 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1170 23),Z5027,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u43 Z2216 43),Z6116,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2859,Z6949,Z2859,Z2859⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨Z1432,(R Z5407 u84 84),Z1432,Z1432⟩,⟨(R u45 Z2331 45),Z6338,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3074 u64 64),(R Z7295 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z614,Z4624,Z614,Z614⟩,⟨Z1784,(R Z5774 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6580 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,(R Z7417 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R (R Z7775 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1106,Z4887,Z1106,Z1106⟩,⟨(R Z2043 u104 104),(R Z5968 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2769,Z6824,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z264 14),Z3879,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1215,Z5044,Z1215,Z1215⟩,⟨(R u107 Z2236 107),(R Z6170 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,(R (R Z7000 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z406,(R Z4307 u84 84),Z406,Z406⟩,⟨Z1519,(R Z5469 u96 96),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6392,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3117 45),(R Z7327 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z821,Z4673,Z821,Z821⟩,⟨Z1856,Z5793,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6642,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3432,(R (R Z7473 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R Z7826 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z4942 u84 84) u96 96),Z1131,Z1131⟩,⟨Z2061,Z6016,Z2061,Z2061⟩,⟨Z2786,(R (R Z6880 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4033,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5320 u84 84),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2252 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2972 u26 26),(R Z7037 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4554 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1626,Z5496,Z1626,Z1626⟩,⟨(R u49 Z2491 49),Z6466,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3180 u64 64),(R (R Z7348 u16 16) u89 89),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z906,Z4698,Z906,Z906⟩,⟨Z1890,Z5825,Z1890,Z1890⟩,⟨Z2646,Z6694,Z2646,Z2646⟩,⟨Z3467,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z166,Z3794,Z166,Z166⟩,⟨(R u23 Z1154 23),Z4964,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2175,Z6062,Z2175,Z2175⟩,⟨Z2834,(R Z6922 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z354,Z4088,Z354,Z354⟩,⟨(R u90 Z1359 90),(R Z5383 u84 84),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2313 109),Z6296,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R (R Z7172 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z579,(R Z4576 u96 96),Z579,Z579⟩,⟨Z1751,(R Z5758 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R (R (R Z6532 u64 64) u89 89) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7385 u16 16) u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z996,Z4746,Z996,Z996⟩,⟨Z1959,Z5844,Z1959,Z1959⟩,⟨(R Z2677 u84 84),(R (R Z6763 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3553,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35047 ok35047)
