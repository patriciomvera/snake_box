import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s34934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 104465953177656) (lf 57349)) (node (lf 88253503491431971867082756) (lf 6641539514444890226704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 810740298346299432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1071979318270083114) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 711652308303462424) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 837768491032854580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590572) (lf 11140382728) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 26939175854089) (lf 13087260700) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 954849988058529820) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 113258154016832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023657) (lf 7674728318260832927758) (lf 2023657) (lf 2023657))) (node (node (lf 10330573011789929414664) (lf 112163272884288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 116556688949276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 87970460360718) (lf 2056347) (lf 2056347)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3539285) (lf 127556503011396) (lf 1597579)) (node (lf 8412526040113556504708) (lf 756683910691487760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 7527172394363048755240) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 1044957721445335096) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 810737552788455440) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125901) (lf 774702703086764056) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 900818889976905780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 15838576648) (lf 16040943823) (lf 16040943823))) (node (node (lf 114358941237388) (lf 92369916002344) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025317) (lf 837764092583575580) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 927853681880711244) (lf 1777863) (lf 1777863)) (node (lf 8523833459) (lf 127553281785876) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080612379) (lf 8456265792) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 7822194193255813709854) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 14966489108) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 7674674288259443916838) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 57728185999399) (lf 954842291477413904) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162635) (lf 92367433236520) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257865) (lf 15973736558) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787525) (lf 83567178965016) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583311) (lf 837753102030815256) (lf 16040583311) (lf 16040583311)) (node (lf 114912858316945) (lf 927843783054721082) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 107213927448620) (lf 46731190509573) (lf 46731190509573)) (node (lf 7986470951) (lf 98964368424988) (lf 7986470951) (lf 7986470951)) (node (lf 5973385241) (lf 116009483362340) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 11946688562) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873654468628) (lf 116561319559252) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 46734412161093) (lf 918821190502973470) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1004393987374891044) (lf 942183) (lf 942183)) (node (lf 3244337) (lf 107763548586026) (lf 3244337) (lf 3244337)))) (node (node (node (lf 891803995751956615) (lf 3162479) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 101166412513444) (lf 79173293703184) (lf 101166412513444) (lf 101166412513444)) (node (lf 130305886871749) (lf 954857684640202796) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9932275720) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 98966985670684) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 927825094444171288) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 102263037886522) (lf 1728659) (lf 1728659)) (node (lf 64328208916533) (lf 1044923084010487822) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 954862087250813060) (lf 98966986276916) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622761) (lf 918844280247222300) (lf 12416622761) (lf 12416622761)) (node (lf 614427) (lf 1826824) (lf 614427) (lf 614427)) (node (lf 3293453) (lf 1044939577892864062) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843072142) (lf 7822104113566684741648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 86869740879902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 122606686961702) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 16375513136) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 129754720993336) (lf 548875)) (node (lf 88255274414894044026257412) (lf 711647914283483152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 7527109343968265453608) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1728560) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131685) (lf 711652310450946072) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806791) (lf 837768495059386420) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 393224) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361882121) (lf 107212987432990) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 774711497837576220) (lf 31339638464533) (lf 31339638464533)) (node (lf 729111) (lf 8322285632) (lf 729111) (lf 729111)) (node (lf 2007257) (lf 828750302298963988) (lf 2007257) (lf 2007257))) (node (node (lf 88520954929301) (lf 116553870237760) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227823600260169882) (lf 6346436652957855711262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 950350790370050062) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 127554355527716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3359067) (lf 129756331606096) (lf 872488965)) (node (lf 15503532199) (lf 6862999522521609830416) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 7600977385056530694184) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 14161526846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 107212047908880) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 810731500105793560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 7822347327737772490804) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958095) (lf 1071961172301299720) (lf 1958095) (lf 1958095))) (node (node (lf 10134659219) (lf 107213658783784) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 927836086473162780) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023635) (lf 112158508318796) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 828752502127525924) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080595987) (lf 954873085252239432) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047669808) (lf 810734798640676894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 14966587440) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 114360350015526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882795696851353733) (lf 3309923) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 57727649128485) (lf 7527172381168909221904) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 1071972722542493758) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 900827138058944536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130854635782286) (lf 954846689523925016) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027432137) (lf 102263037624378) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 104463000387596) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 98966985769012) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 918836583665713180) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 122605478772744) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 882806692772347960) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 10939760736) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 86869740617758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 950360687451242532) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 130853293113386) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852209157) (lf 3178869) (lf 40133852209157) (lf 40133852209157)) (node (lf 127555698237606) (lf 774702701744455704) (lf 127555698237606) (lf 127555698237606)) (node (lf 130306155323589) (lf 900814491796176940) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 1310728) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 13086752796) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816485367955) (lf 954846692342661144) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 954873077803057216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 93468018163726) (lf 16443662517) (lf 16443662517))) (node (node (lf 188435) (lf 102259078201402) (lf 188435) (lf 188435)) (node (lf 1531963) (lf 109959619084316) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 127558314950664) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 1098992669026058320) (lf 3244303) (lf 3244303))) (node (node (lf 10805821584) (lf 756683904920027152) (lf 10805821584) (lf 10805821584)) (node (lf 5302198343) (lf 6862963506918730334248) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 14161330214) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 1044942872669356080) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 8781587028970692018232) (lf 1204357)) (node (lf 99517145063557) (lf 6862945479326081286160) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 837761898123837480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 130856849883184) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 6641584554839210524696) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 927840484519837748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 129749620228104) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716797751741530132) (lf 900812289282998300) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778311) (lf 918844283602698312) (lf 778311) (lf 778311)) (node (lf 1908921) (lf 90169885884436) (lf 1908921) (lf 1908921))) (node (node (lf 119309428072601) (lf 6442999872) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956091) (lf 7379454321087469649950) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 14966439950) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 130857453863016) (lf 1409392645)) (node (lf 26940786663461) (lf 810727106220032016) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 918826691416653864) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059760168) (lf 13959323728) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 81000833945388945089052676) (lf 89619862355984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11476983951) (lf 810731504132325400) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 954862083492184116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958121) (lf 8707502790911056789516) (lf 1958121) (lf 1958121))) (node (node (lf 7748434236364146507923) (lf 92367432998952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228325427) (lf 94566456066076) (lf 4228325427) (lf 4228325427)) (node (lf 1826967) (lf 954876379156611150) (lf 1826967) (lf 1826967)) (node (lf 1711436586065756268) (lf 1071947981517602854) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579275) (lf 112163273277516) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 810734800788160542) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 1826976) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 7674701309857208188966) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 918813497142902800) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 810742499382820908) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 9395339272) (lf 15638012073) (lf 15638012073))) (node (node (lf 918828891648401540) (lf 107212585041944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416605713) (lf 7822320290746845429784) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 918836586887086138) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 98962489376803) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543145) (lf 102263037575196) (lf 4362543145) (lf 4362543145)) (node (lf 14564270233) (lf 122606686879752) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 12751994942) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777367054) (lf 10939777148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 900806795349000222) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 14966620196) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 855785088431358000) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 900803493189877784) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960629957) (lf 918828890439909420) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 129753110380552) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 116559171977244) (lf 10671480967) (lf 10671480967)) (node (lf 837768498751226002) (lf 756691601501437980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206597) (lf 927853678659469376) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 7674674275065304383502) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671562903) (lf 954870335869190202) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 112158508154908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827019) (lf 1004380791624548364) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 8560036937906308562980) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 79169132396560) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 774711501327269928) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 1062977062656868400) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 129755123646526) (lf 1204359)) (node (lf 6641602578041397330052) (lf 7600815242275805528080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 954855485616947240) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 12348710968) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 756688306724732952) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 98964502741044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740300103782) (lf 12751192072) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 114909770817679) (lf 89620801896478) (lf 114909770817679) (lf 114909770817679)) (node (lf 99517816152213) (lf 92365419511836) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 954873080621727816) (lf 974871) (lf 974871)) (node (lf 8523849851) (lf 97866467393556) (lf 8523849851) (lf 8523849851))) (node (node (lf 972878684850667668) (lf 8322048064) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228341791) (lf 756691605259616286) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 950350790772703252) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 882796790993518630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8560172060188781084734) (lf 4630683653)) (node (lf 31339370061863) (lf 837748703984304144) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 954855486422417448) (lf 13893197963) (lf 13893197963)) (node (lf 1621353596925313064) (lf 15571083368) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 95117487743115) (lf 107212584484888) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040419471) (lf 7527109335172172431384) (lf 16040419471) (lf 16040419471)) (node (lf 12396644407632502292496) (lf 98964503003188) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906709713) (lf 10738565132) (lf 15906709713) (lf 15906709713))) (node (node (lf 29139004497941) (lf 94562496806956) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325399) (lf 918833285130780700) (lf 4228325399) (lf 4228325399)) (node (lf 9076798002143725928598) (lf 116556689047636) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902529118) (lf 101165807632432) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 837756402512576650) (lf 954876383787122766) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1614019) (lf 7822257243650597011486) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 122609506451536) (lf 876645) (lf 876645)) (node (lf 3309867) (lf 9003056034351061729318) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 954842292282884112) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 837764097147093036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742795) (lf 9529573384) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593089371192508422) (lf 107212585287704) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369121227708629008) (lf 7822338305145354944536) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 942163) (lf 954865382027067450) (lf 942163) (lf 942163)) (node (lf 64329148440629) (lf 87970460073998) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 954846693886673028) (lf 98964368424995) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638497305) (lf 116553870213148) (lf 31339638497305) (lf 31339638497305)) (node (lf 761883) (lf 116010825220104) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 15839002732) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 6198790635077291409424) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 927828393113272350) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1044957720103157796) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 13959299120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11611234443) (lf 83571205439512) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 954857687458938924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 11006148616) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 13087014940) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 86865713807388) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 112158642372672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974951) (lf 114358739402766) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 107214866989114) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 113258019799068) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 122604942131212) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 1044925280483147812) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 79171279880208) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 810740296198815784) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 14966669354) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 114361155321906) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 107764488110136) (lf 90117)) (node (lf 88255274414894044227608610) (lf 6862900443329807499280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1646665) (lf 810740300225347624) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1099000916034355242) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 15772115115) (lf 7379409281792660979736) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898083468) (lf 7379535397975390371892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 1044926379994693640) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 86867861291036) (lf 29140480991253) (lf 29140480991253)) (node (lf 729171) (lf 116554675683392) (lf 729171) (lf 729171)) (node (lf 2023609) (lf 8560226076996030562318) (lf 2023609) (lf 2023609))) (node (node (lf 10330573028832560988180) (lf 113262784528448) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078618) (lf 8322285596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 122606285078542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522841) (lf 104464611000356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3359063) (lf 129755526299716) (lf 1597587)) (node (lf 1368103) (lf 774698305040252944) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 7600959370658021179432) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911015) (lf 1062965522885083192) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 878300893047848976) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 7822194189957278826520) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 7600977391653600460852) (lf 1712209) (lf 1712209)) (node (lf 1958123) (lf 15972810760) (lf 1958123) (lf 1958123))) (node (node (lf 114359947894926) (lf 107213658521640) (lf 114359947894926) (lf 114359947894926)) (node (lf 134702322458773) (lf 94562295316508) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 954875277631717452) (lf 2023641) (lf 2023641)) (node (lf 8523833451) (lf 129752305074196) (lf 8523833451) (lf 8523833451))) (node (node (lf 1946378259) (lf 13087260736) (lf 1946378259) (lf 1946378259)) (node (lf 12819316894) (lf 774706003769131038) (lf 12819316894) (lf 12819316894)) (node (lf 778319) (lf 950363984912433172) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 79171280175120) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 92367433465896) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257833) (lf 16376291444) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 89620398735384) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465014505614) (lf 900803493190172696) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448521) (lf 954865381221597242) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395719213236274) (lf 9395634188) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801187861) (lf 94566456254508) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544570687510) (lf 98964502642716) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510288969) (lf 122604941836296) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 1098976176351641650) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873654468620) (lf 116561319788628) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 55531042054213) (lf 927828389891932190) (lf 55531042054213) (lf 55531042054213)) (node (lf 942187) (lf 1004396186398179364) (lf 942187) (lf 942187)) (node (lf 3309873) (lf 114360618450986) (lf 3309873) (lf 3309873)))) (node (node (node (lf 22541666164743) (lf 3342703) (lf 22541666164743) (lf 22541666164743)) (node (lf 1044936279962468516) (lf 79173293932560) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 112713566560397) (lf 94564442964012) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 90170691190792) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365063) (lf 107214463729692) (lf 87420906365063) (lf 87420906365063)) (node (lf 3959857203) (lf 927825094578389016) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 102263038115898) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 90169483231246) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 107214464335924) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 954873077803057180) (lf 12416622745) (lf 12416622745)) (node (lf 1007643) (lf 122608297689096) (lf 1007643) (lf 1007643)) (node (lf 3326221) (lf 936856485370658884) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140077751713934) (lf 684626316519211024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 86869875097630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 950357389050527782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 882809985133166640) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 130854232637496) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 711647914417700880) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 7600896320263237877800) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1826864) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 711652312329994264) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 837768495193604148) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 104457765781512) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398541) (lf 900827138461597726) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 810740295393411100) (lf 64325255864357) (lf 64325255864357)) (node (lf 680007) (lf 8456503360) (lf 680007) (lf 680007)) (node (lf 2007225) (lf 10738630676) (lf 2007225) (lf 2007225))) (node (node (lf 101715094462613) (lf 116561319460928) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 6641584558137745408030) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 122605076348942) (lf 8389402717) (lf 8389402717)) (node (lf 3473693) (lf 129753378816036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 130855843250256) (lf 1409359877)) (node (lf 15503515783) (lf 810727102059282448) (lf 15503515783) (lf 15503515783)) (node (lf 5302231115) (lf 7822338313941447966760) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 14966833214) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932933) (lf 918841536031588368) (lf 42333143932933) (lf 42333143932933)) (node (lf 129753983303820) (lf 7379508360984463310872) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750412361) (lf 927840485727911988) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960233) (lf 720654015100207116) (lf 16040960233) (lf 16040960233))) (node (node (lf 10403094675) (lf 107213659013160) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 954857684640038940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728663) (lf 112158642536524) (lf 1728663) (lf 1728663)) (node (lf 138004951548090) (lf 11007164452) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 2080595979) (lf 109964250021960) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028280) (lf 7379508364282998194206) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 122607895838776) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 127554489745446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 7822320286348798918672) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 7822230229749414133804) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 1071984268823871592) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046280383705464964) (lf 918841536568459288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130854635749518) (lf 83569326686232) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912724066449) (lf 7822320309438543102010) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846348531) (lf 107761535320076) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235091) (lf 98960543318068) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543157) (lf 954865381221548060) (lf 4362543157) (lf 4362543157)) (node (lf 1777877) (lf 14966587400) (lf 1777877) (lf 1777877)) (node (lf 3293443) (lf 936849888300892216) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 13087244384) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 86869874835486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1004403882979688484) (lf 1925349) (lf 1925349)) (node (lf 3227955) (lf 7674701312056231444522) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541666230281) (lf 3228021) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698237604) (lf 810731499300290584) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912724033677) (lf 900814491930394668) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 107762877497352) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 109964249595932) (lf 13892722831) (lf 13892722831)) (node (lf 133603213615283) (lf 83571205996568) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 109957605818432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 9529851918) (lf 16443547861) (lf 16443547861))) (node (node (lf 253975) (lf 107214866481210) (lf 253975) (lf 253975)) (node (lf 34638576115755) (lf 927853678659469340) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 129756532932616) (lf 1810635) (lf 1810635)) (node (lf 3293455) (lf 747687701318516772) (lf 3293455) (lf 3293455))) (node (node (lf 88521290481808) (lf 774698303697944592) (lf 88521290481808) (lf 88521290481808)) (node (lf 6912811079) (lf 774711499179786280) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 14966636582) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 1062957271447273520) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 107764890763326) (lf 1335429)) (node (lf 125906229469349) (lf 756683906530738192) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135164195684672269221896) (lf 900812289283194920) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927751) (lf 14161428530) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403045515) (lf 13086752803) (lf 10403045515) (lf 10403045515)) (node (lf 59926403964941) (lf 6862945483724127797272) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 954862082686713908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 130849266073608) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750792) (lf 107212987695134) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740197) (lf 918826688060915740) (lf 101716973740197) (lf 101716973740197)) (node (lf 778263) (lf 927851480844189768) (lf 778263) (lf 778263)) (node (lf 1777849) (lf 91269397528596) (lf 1777849) (lf 1777849))) (node (node (lf 828750302635278484) (lf 13087014976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592287) (lf 7527028273677414498334) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 1004417075643023374) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 93469628776486) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 134155988795496) (lf 2483134469)) (node (lf 31338833174565) (lf 837748699823554576) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 927833888658145320) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 14161674320) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 107212048400400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040419495) (lf 810731504266543128) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 954862085371232308) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927441) (lf 81373255860236) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220629) (lf 107213659029544) (lf 1220629) (lf 1220629)) (node (lf 3825623079) (lf 837768490630152220) (lf 3825623079) (lf 3825623079)) (node (lf 2023623) (lf 113258154164302) (lf 2023623) (lf 2023623)) (node (lf 1711436586065756252) (lf 828755800662409258) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12550660251) (lf 112161125810252) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 810734802667208734) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 116011228725310) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 8560172046994641551398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 57728186064937) (lf 918813497277120528) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 837764092986343468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 855760899175186440) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 89620399226904) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 900803494800850968) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 918836587021303866) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 98966986031156) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 109955995140124) (lf 4362543129) (lf 4362543129)) (node (lf 1777817) (lf 122606955347976) (lf 1777817) (lf 1777817)) (node (lf 3211529) (lf 13154648132) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615255) (lf 13087260796) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377215173) (lf 7822338308443889827870) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 950363985986175012) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1044936275599491120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736873683535806474) (lf 918817891967795224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121509793800333) (lf 927836089560449068) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 747687700647411720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 116553870237724) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376486105250) (lf 774706000279355420) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 121510330671253) (lf 954875276826345536) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 9002839848374808018958) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 107214866743354) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 112158642372636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056415) (lf 122606285062156) (lf 2056415) (lf 2056415)) (node (lf 3490065) (lf 93469494558756) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 900799095143366672) (lf 352291) (lf 352291)) (node (lf 6912794631) (lf 774711503206318120) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 1071972720931880998) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 1071984262045827120) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 130854635290686) (lf 1597575)) (node (lf 8412526040113757855906) (lf 7822176171160722800656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 92365419708456) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 14161477688) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 79169333723152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 756688308603781144) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 7600959377255090946100) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648378493627318350) (lf 13153894408) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114909770817677) (lf 86869874860062) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 92367298560028) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 109959619280968) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615731) (lf 101165002326036) (lf 8389615731) (lf 8389615731))) (node (node (lf 972878685320454294) (lf 13087244352) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341883) (lf 756691607138664478) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1004396185324437524) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 936839987327270950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 8560226103384309628990) (lf 4630814725)) (node (lf 26940786663433) (lf 900799095143661584) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772246155) (lf 954855488301465640) (lf 15772246155) (lf 15772246155)) (node (lf 1908967) (lf 15839420524) (lf 1908967) (lf 1908967))) (node (node (lf 112709673787531) (lf 878288798956634136) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819161231) (lf 7822257240352062128152) (lf 12819161231) (lf 12819161231)) (node (lf 12396644407632502259728) (lf 98964503232564) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941713) (lf 936836692819181580) (lf 1941713) (lf 1941713))) (node (node (lf 46731190542357) (lf 107213926957100) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986470969) (lf 927840484519739420) (lf 7986470969) (lf 7986470969)) (node (lf 1777753) (lf 116556689277012) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1310768) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51129237020685) (lf 113262784675918) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 837756400431480862) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 127558315409512) (lf 942181) (lf 942181)) (node (lf 3326251) (lf 11408900138) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 954842294161932304) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 900814488306450476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 855761998686830600) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067841052682) (lf 107212987154460) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1369129474381414416) (lf 918817895189413912) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1745107) (lf 954865383906115642) (lf 1745107) (lf 1745107)) (node (lf 68727329300565) (lf 10738581518) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954862087250813074) (lf 98966986260532) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953443865) (lf 6442975260) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 122607894986760) (lf 1007699) (lf 1007699)) (node (lf 3178765) (lf 15973220462) (lf 3178765) (lf 3178765))) (node (node (lf 8191075032088930599054) (lf 6641512492847125954576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377182341) (lf 954849988864278558) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 1071972720797663268) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 15570108464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772000427) (lf 83571339657240) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 94566322274348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429645) (lf 1044925280483049480) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 10939760668) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 900806791724777500) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 954876376337989696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023667) (lf 127552879132686) (lf 2023667) (lf 2023667))) (node (node (lf 31337759301641) (lf 109964249595968) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 113258154016796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 14161117196) (lf 1728667) (lf 1728667)) (node (lf 3326229) (lf 97867541135396) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 79173158928400) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 7379508369780556333096) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1004410480452206634) (lf 15906709733) (lf 15906709733)) (node (lf 3260741) (lf 129754318340146) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 114361557975096) (lf 90119)) (node (lf 88255274378863047984037892) (lf 711647910256951312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 810740300359565352) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 122607894986800) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 7526983234382605828120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 7527109350565335220276) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 11408850952) (lf 15906726093) (lf 15906726093))) (node (node (lf 44533509398543) (lf 878304192522305566) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412517) (lf 86869740339228) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 116556554731584) (lf 729159) (lf 729159)) (node (lf 16577798329) (lf 738678309751390228) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330573028832560988168) (lf 116553870213155) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 8456503324) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 950349690858405902) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 107763145932836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 130855037943876) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 774698309066784784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874766045382) (lf 900812290893873192) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781927) (lf 1071972722139840568) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 878304191582781456) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 774702707113295896) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523156041) (lf 7822338320538517733428) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 16375513096) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947894924) (lf 92365419511843) (lf 114359947894924) (lf 114359947894924)) (node (lf 828761849185206420) (lf 900814488306286620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777815) (lf 954875279510765644) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 134150351650836) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378251) (lf 918844288233209928) (lf 1946378251) (lf 1946378251)) (node (lf 35738356228145) (lf 774706005648179230) (lf 35738356228145) (lf 35738356228145)) (node (lf 1040479) (lf 122606553661476) (lf 1040479) (lf 1040479)) (node (lf 3326245) (lf 104464745218086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 79173159223312) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336231399437) (lf 810742495222071340) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908965) (lf 16376389748) (lf 1908965) (lf 1908965))) (node (node (lf 112711552835717) (lf 83567380529176) (lf 112711552835717) (lf 112711552835717)) (node (lf 130854635782310) (lf 918817891968090136) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858284177) (lf 102261024358458) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 855760899175481356) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 107213927465004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544570589206) (lf 102258876825628) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6510288921) (lf 122605076070408) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 12349341752) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 116559172321364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734143692805) (lf 954849988058808350) (lf 46734143692805) (lf 46734143692805)) (node (lf 942147) (lf 122606552743972) (lf 942147) (lf 942147)) (node (lf 3326257) (lf 127554758180906) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40133852209159) (lf 3482023) (lf 40133852209159) (lf 40133852209159)) (node (lf 127554691580068) (lf 711652306021744664) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871693) (lf 94566322012204) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 10737811464) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 107214866432028) (lf 9731956871) (lf 9731956871)) (node (lf 7718002739) (lf 954846690329395224) (lf 7718002739) (lf 7718002739)) (node (lf 64327403610133) (lf 918844280247222336) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 91268994875406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080579607) (lf 102258876825635) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 109957605818396) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608356753915930) (lf 122608700391432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162383) (lf 1044949473497514064) (lf 3162383) (lf 3162383))) (node (node (lf 88521357598865) (lf 684626316653428752) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670172895966150788) (lf 86869875327006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 950360687585460262) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 936853181466918960) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 134152767569976) (lf 1106053)) (node (lf 95119098552453) (lf 6346436645261274316816) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 837761896110571560) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 122608297689136) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416811) (lf 711652312464211992) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556295) (lf 900818886352961588) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 107756703318024) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398537) (lf 918841536971112478) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 837761893560287260) (lf 64325255864341) (lf 64325255864341)) (node (lf 974931) (lf 8456732736) (lf 974931) (lf 974931)) (node (lf 16443580601) (lf 936836693356052500) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715631349911) (lf 6442975267) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362592315) (lf 6862945487022662680606) (lf 4362592315) (lf 4362592315)) (node (lf 6510321693) (lf 9530138638) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 130852890460196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 134154378182736) (lf 2483101701)) (node (lf 1035920284480454790) (lf 810727104206766096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181295691) (lf 918826689403387944) (lf 7181295691) (lf 7181295691)) (node (lf 57731273269289) (lf 14161576004) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 42334217805837) (lf 89619862126608) (lf 42334217805837) (lf 42334217805837)) (node (lf 129753983254668) (lf 7822230218754297856024) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535523123217) (lf 927840487606960180) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958125) (lf 78074720927756) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 92367432777763) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 94564442800156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 112158642765900) (lf 1827015) (lf 1827015)) (node (lf 68727732084845) (lf 1098968479770247204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959676955) (lf 109964250038344) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 7527082316872943042590) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1310803) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 129753513033766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 900799098633388048) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625501773) (lf 810742497369554988) (lf 59929625501773) (lf 59929625501773)) (node (lf 1908937) (lf 1071986467847127148) (lf 1908937) (lf 1908937))) (node (node (lf 918828891648401546) (lf 927848735823216664) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416605737) (lf 83571205734424) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432081) (lf 900822188377571386) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 107214463828020) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639465) (lf 102261024309276) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 122606552645640) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1044936279357980728) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 10939777120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 7822320294045380313118) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 11006533668) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 11945787440) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 837753097467166744) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 7822338316140471222316) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 114359947362312) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 113262784528412) (lf 10671480971) (lf 10671480971)) (node (lf 133602810945683) (lf 83571340214296) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 109959484866624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 855761998687109134) (lf 16443547829) (lf 16443547829))) (node (node (lf 188423) (lf 900827140340645946) (lf 188423) (lf 188423)) (node (lf 32439015923739) (lf 954875276826345500) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056413) (lf 129757338238984) (lf 2056413) (lf 2056413)) (node (lf 3326223) (lf 6789149506826970382372) (lf 3326223) (lf 3326223))) (node (node (lf 10805772432) (lf 810727101253779472) (lf 10805772432) (lf 10805772432)) (node (lf 4899528711) (lf 7527046293573482151976) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 950363986120392742) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 1071964470836232240) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 114361960628286) (lf 1597573)) (node (lf 99517413499013) (lf 7379454313390888255504) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877768) (lf 918826688061112360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 936846584598626354) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 13087244323) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 756688304577249304) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 98962489475124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 12348489736) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520417992845) (lf 89620801880094) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973740181) (lf 927833887449874460) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 927851482857455688) (lf 974919) (lf 974919)) (node (lf 1108019664322756792) (lf 8560036929110215540756) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 972865490711134356) (lf 8322023459) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8523358271) (lf 7600815249972386922526) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 1062972117136277518) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 828753594659766310) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 130857722298476) (lf 4630618117)) (node (lf 22542605918217) (lf 837748701971038224) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 927833890537193512) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 14966980688) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136398098442) (lf 89619862372368) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819193999) (lf 837753097870065688) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 954862085505450036) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958097) (lf 738678309214519308) (lf 1958097) (lf 1958097))) (node (node (lf 15944596496403) (lf 94562295316515) (lf 15944596496403) (lf 15944596496403)) (node (lf 7986421811) (lf 98960341893148) (lf 7986421811) (lf 7986421811)) (node (lf 1630359) (lf 113258154393678) (lf 1630359) (lf 1630359)) (node (lf 1711436586065690716) (lf 11409817642) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550627475) (lf 112163273293900) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 810734802801426462) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 122608298491966) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 8560226090190170095654) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128457) (lf 927820696397660176) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 837764095133827116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 87970459795464) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 107212585271320) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215908654132547092496) (lf 900803496679899160) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 7822347331036307374138) (lf 696403) (lf 696403)) (node (lf 68727329415253) (lf 8560145011103226118156) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283269) (lf 98962489499700) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825541145) (lf 112155286831132) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 14965669896) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 13959954512) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615247) (lf 684626310076760080) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 918821193724297246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1004407181514620964) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 12751192112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 954846689523630104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 927836089694666796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 90163174998024) (lf 1941613) (lf 1941613))) (node (node (lf 13892837519) (lf 116561319460892) (lf 13892837519) (lf 13892837519)) (node (lf 1089970077883973778) (lf 810734797835190300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134705007206549) (lf 112156629106752) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800691) (lf 104463134605326) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546515) (lf 107214866972730) (lf 10671546515) (lf 10671546515)) (node (lf 11585104749883086422042) (lf 954876376337989660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826971) (lf 1004392886252634124) (lf 1826971) (lf 1826971)) (node (lf 3522833) (lf 828752495148138532) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 918813493921284112) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 774711503340535848) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 122606955397162) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 101167015591986) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 134153170223166) (lf 1204363)) (node (lf 8412490009117514285188) (lf 756683908678221840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 92367298756648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 14966784056) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 107212047613968) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 756688308737998872) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 7822320306140008218676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740300103758) (lf 13959299080) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 87970662170764) (lf 107212987940894) (lf 87970662170764) (lf 87970662170764)) (node (lf 134702322573461) (lf 92367432777756) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 109959619510344) (lf 1777875) (lf 1777875)) (node (lf 8389615723) (lf 104463537258516) (lf 8389615723) (lf 8389615723))) (node (node (lf 972878685320454292) (lf 8456241187) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 69823216705567) (lf 756691607272882206) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832795852) (lf 950360686377500692) (lf 14832795852) (lf 14832795852)) (node (lf 3178789) (lf 1044926379994775590) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 8707800055974254477374) (lf 10000375941)) (node (lf 57727649128487) (lf 918813493921579024) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 954855488435683368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 15839518828) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 878294296514854936) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583335) (lf 837753100017549336) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 900822184887844922) (lf 114912858317001) (lf 114912858317001)) (node (lf 1908945) (lf 90169349013516) (lf 1908945) (lf 1908945))) (node (node (lf 46732801155093) (lf 107213927219244) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228276263) (lf 954862082686615580) (lf 4228276263) (lf 4228276263)) (node (lf 6510288981) (lf 8456732768) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544365527102) (lf 114359947362352) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279038238836817932) (lf 113262784905294) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 837756400565698590) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 129757338665068) (lf 827459) (lf 827459)) (node (lf 3178801) (lf 1044928579018031146) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 954842294296150032) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082885) (lf 918828887084367916) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 936826793187459080) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067841052678) (lf 92369915805724) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1369129474381381648) (lf 918817895323631640) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728707) (lf 954865384040333370) (lf 1728707) (lf 1728707)) (node (lf 68727329300533) (lf 882793497424855054) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7822230218758660702340) (lf 98964368547892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511056563710483300376) (lf 8322023452) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 679963) (lf 679944) (lf 679963) (lf 679963)) (node (lf 3195149) (lf 16375873652) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 6862873421732043227152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 954849990743326750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1071979317867429924) (lf 1990851) (lf 1990851)) (node (lf 3326265) (lf 15838576688) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 6198817661073102192664) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707800064226900869260) (lf 94566456492076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792429613) (lf 91262686642184) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 26939175854093) (lf 13087244316) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579237) (lf 918821190502694940) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 113256140750912) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023655) (lf 129751902421006) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 112155286831139) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 116554675683356) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 14966423564) (lf 2056395) (lf 2056395)) (node (lf 3375385) (lf 101166076067876) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 79173293146128) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 7527082322370501181480) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1004417077522071594) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 130853829984306) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 127555697705016) (lf 155659)) (node (lf 88255274414891845003001860) (lf 711647912404434960) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 837761893963087912) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 679984) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 1417261) (lf 7822131139562495524888) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 837768493180338228) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726061) (lf 101158828245000) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175837705) (lf 89620801388574) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 86869874556956) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 116556688949312) (lf 974937) (lf 974937)) (node (lf 2007273) (lf 801728704534691860) (lf 2007273) (lf 2007273))) (node (node (lf 10330573028832560971784) (lf 116559171977280) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126002723126591642) (lf 8456732700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1004392886386851854) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 114360215797796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473751) (lf 127557308317776) (lf 1089541)) (node (lf 11342766215) (lf 774698309201002512) (lf 11342766215) (lf 11342766215)) (node (lf 1044953874766045380) (lf 900812292907139112) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15503777959) (lf 12751364158) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 79169334018064) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983303844) (lf 774702707247513624) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412365) (lf 918833288486420532) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 882809985133166600) (lf 1958119) (lf 1958119))) (node (node (lf 3422724115) (lf 92365419733032) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 918828887084204060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728711) (lf 954875279644983372) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 801730904363253796) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 927851487487967304) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669808) (lf 774706005782396958) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 122606956314666) (lf 778271) (lf 778271)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 79173293441040) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 7379508371979579588652) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 1062965523287736382) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 107212584779800) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130853293572238) (lf 927825091357048856) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027448465) (lf 102262903406650) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 101164465455116) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 98960341893155) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512784544167936022) (lf 900822184887795740) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 5973286937) (lf 116008409006088) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 855785095008075832) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873654419468) (lf 116561319805012) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681079912863791333380) (lf 86867861569566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 950357388916310052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 129753781469226) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666164741) (lf 3424627) (lf 22541666164741) (lf 22541666164741)) (node (lf 1044936279962468516) (lf 756688302966538264) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510062301381) (lf 94566456229932) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 101165807632392) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 10939269148) (lf 10671497359) (lf 10671497359)) (node (lf 92487031319405306755432466) (lf 954846692208443416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 927851479636181056) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 8560036925811680657422) (lf 16443662549) (lf 16443662549))) (node (node (lf 204823) (lf 102265520652346) (lf 204823) (lf 204823)) (node (lf 101716906541208) (lf 109959484866588) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827037) (lf 122609505796104) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 1062963872007028816) (lf 3211535) (lf 3211535))) (node (node (lf 10805821592) (lf 711647907975233552) (lf 10805821592) (lf 10805821592)) (node (lf 1630279) (lf 6641602578033813061672) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1004403883113906214) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1044939574134423600) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 8560226100085774745656) (lf 1138821)) (node (lf 125905692598437) (lf 6641584550441164013584) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 837761897989619752) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 127558314950704) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 6346436649659320827928) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556239) (lf 918833285130879028) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906480301) (lf 127550328537096) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389073414974177288) (lf 927848736225869854) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 92363272028188) (lf 64324987297813) (lf 64324987297813)) (node (lf 679959) (lf 7822338331533634011208) (lf 679959) (lf 679959)) (node (lf 1908953) (lf 1098966279941685268) (lf 1908953) (lf 1908953))) (node (node (lf 101715631349909) (lf 10939531328) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244511) (lf 756691603112132638) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 14161133582) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 134151425392676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 129757942218856) (lf 4630585349)) (node (lf 1384489) (lf 810727106085814288) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 918826691282436136) (lf 5302214667) (lf 5302214667)) (node (lf 1621353597059760200) (lf 14966882372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 80999653353768227677749252) (lf 107212048171024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819194023) (lf 810731502253277208) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 927840487741177908) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960209) (lf 7010402336126691033100) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013723795) (lf 92369916510248) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 94566321848348) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023647) (lf 954876379022393422) (lf 2023647) (lf 2023647)) (node (lf 14020088513050675347548) (lf 11141382182) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579283) (lf 927853686511222860) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 7822230222052832739358) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1728672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 130853024677926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 900799098767605776) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 810742499248603180) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908905) (lf 87970325561352) (lf 1908905) (lf 1908905))) (node (node (lf 918828891447050372) (lf 954870333587488792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055115281) (lf 83571339952152) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 900822188511789114) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190661) (lf 927848737702264884) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 102262903357468) (lf 3825639449) (lf 3825639449)) (node (lf 1777865) (lf 116009617113096) (lf 1777865) (lf 1777865)) (node (lf 3547567) (lf 1071957877122252856) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399822) (lf 13087260768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 900806795214782494) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 14161313828) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 12348489776) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 83567178907672) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323533) (lf 918828890305691692) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 127554087092232) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 116553869975580) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 83571340443672) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726246480931749908) (lf 109959619084352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 101164599672846) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 918841538850160698) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949035) (lf 112156629106716) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810587) (lf 134155384815624) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 91270471270436) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 837748699420655632) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 7822194198753371848744) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 1004417077253636134) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 1044949469739221040) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 127556100358206) (lf 1138823)) (node (lf 125906229502117) (lf 7527028265980833103888) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485861384) (lf 927833887450071080) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 1071972721737187378) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 13087260707) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416805) (lf 7822176175558769311768) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 98964368523316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 1044936275599491080) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697059469) (lf 107212987924510) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025331) (lf 954855485616750620) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 954873080487510088) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 9932505108) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576596) (lf 10939760704) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956063) (lf 7822176178857304195102) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 950349691261059092) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 11140464678) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 134156257230956) (lf 2483200005)) (node (lf 57727112241189) (lf 837748703850086416) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 927833890671411240) (lf 15772278987) (lf 15772278987)) (node (lf 1621353597059530792) (lf 15570985064) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 81000834017453136398098436) (lf 107212048416784) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040583339) (lf 7379535382582227583000) (lf 16040583339) (lf 16040583339)) (node (lf 53331750363153) (lf 98964368785460) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941737) (lf 87970325856268) (lf 1941737) (lf 1941737))) (node (node (lf 46731190509587) (lf 94568939257900) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325415) (lf 900818886352863260) (lf 4228325415) (lf 4228325415)) (node (lf 2023575) (lf 116556554829908) (lf 2023575) (lf 2023575)) (node (lf 1711436585663037532) (lf 936842191719497770) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12550627467) (lf 954876381639639118) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 837756396404949022) (lf 614467) (lf 614467)) (node (lf 843877) (lf 114359947386960) (lf 843877) (lf 843877)) (node (lf 3260715) (lf 8707908129171172032550) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 927820696531877904) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 837764097012875308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 747675606019325960) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 89620399243288) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369129474381414440) (lf 900803496814116888) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 680003) (lf 927843786276061242) (lf 680003) (lf 680003)) (node (lf 68727329415221) (lf 81373390077966) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 810731505810817156) (lf 107214464090164) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 113254932676636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 116010422517768) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 15570567272) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282395) (lf 5829855753602429288464) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 918821193858514974) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1044951123033391140) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 13153894448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550774955) (lf 83569326391320) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 954857687324721196) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478797) (lf 828752495148040200) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7600770206283894702214) (lf 10939531292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061900174174208146) (lf 837756396002066460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704470204565) (lf 112158508154944) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040503) (lf 107761669537806) (lf 1040503) (lf 1040503))) (node (node (lf 10671546503) (lf 102265521160250) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 113256140750876) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 1004396184787566604) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 11006246948) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 927820693310242832) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 6862999535715749363752) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 14161362986) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 104465550524466) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 114362363281476) (lf 1335435)) (node (lf 8412526037914533249156) (lf 756683910557270032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 972891882211819716) (lf 92367432974376) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638257831) (lf 1004407182856798264) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 878288798419763216) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 6641602569237720039448) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 900818887963639860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648386740300070990) (lf 15570108424) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 936836693155233932) (lf 810740302842593320) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973625493) (lf 810742494416699420) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 927853679867445324) (lf 1827033) (lf 1827033)) (node (lf 8389615675) (lf 114359142055956) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 10939777088) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 774706001621647390) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 14161182740) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 101166210285606) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8781695118660283990078) (lf 11074117765)) (node (lf 31338833174537) (lf 927820693310537744) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 92367299018792) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 15973638254) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743109) (lf 878304192119652376) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040386703) (lf 837753101896597528) (lf 16040386703) (lf 16040386703)) (node (lf 14027448525) (lf 918836583665762362) (lf 14027448525) (lf 14027448525)) (node (lf 130857723298000) (lf 91268860657676) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 29139004465157) (lf 94568939749420) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228276247) (lf 98962489376796) (lf 4228276247) (lf 4228276247)) (node (lf 5973385289) (lf 122605076635662) (lf 5973385289) (lf 5973385289)) (node (lf 14093884494345342271550) (lf 828760198708920370) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10478164980977407000588) (lf 113262784921678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 900806791725056030) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 950350791846445092) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 101166478721066) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 79173159485456) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 927836086473326636) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 1044913185854963720) (lf 7181262891) (lf 7181262891))) (node (node (lf 87420906365067) (lf 94568939094044) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 7822347312344609701912) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1990867) (lf 102262903668794) (lf 1990867) (lf 1990867)) (node (lf 68727329169461) (lf 936836692953399310) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 107214464319540) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973658265) (lf 8456241180) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007691) (lf 1728520) (lf 1007691) (lf 1007691)) (node (lf 3244301) (lf 936853186835775550) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104910) (lf 684626312492679184) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 954849990877544478) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1004396186532397094) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 15972810800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 6641539518842936737816) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 94566456721452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 828753594659684360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 10939777052) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 927828389891653660) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 113258019799104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023669) (lf 134149948997646) (lf 2023669) (lf 2023669))) (node (node (lf 10330428896601853558792) (lf 112155286855744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 116556554731548) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 1071979316256817164) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 7674674287159932289060) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 6198817656675055681552) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 7822230227550390878248) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1044957720505810986) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 134152364916786) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16948b58553031e0eac3f7883f107a283482691bb17d946fe3f487ef110e20fc3c8883d039a15642d8513597d646fc89a51c7a25607328dfd1bf17e1458e1ca916322e144a68948884a37f2fac58491bf238e2a3a8e2c5ab2389471e1a48bf523870e548d251bf8b56470c8df8be8a38b0e8482b51a58b4a16348d251c397ea0e4439285a506c62f9c17186f7033a1f8443d88890e7547062d591bf874244728c3d1870f2142de26d90b6a37b221c3c89058a37746dc5f751b981d2126a8dbc4db0b3613f28dac4db09f913e61e684f8a36705ac8ab51b1813a070a8d7c09d023946b626d84f8a26b44d45c451ab907e20f28d4c3492259469e09682f0a34b15148be85b0a347059c0c151a1834e07028cfd12f0efd46760d0816522460732830d0610305466e1c583aca3331e4444387e90759465e28485b0a32b1ba437685e2a32704ec89cc4d5227146467a283a51e75463e38f8732a2d745ac5fa518d8b42413441a88870f22412a8c5c553032d46261a78342a277169489d5187910e20d289dc5b1106a221c3c888852275457e2d2915ea30b16648ad513d8b3244f28c1c1b101be076a8c0c2e3033945062a084d522811f6e3f987daa2ff41348bec3ab22f720f441f87eea2f320d48bbc887110945d638c904d106a221c442916ea2e71c648b8c5a50dee0e5439d4a0d83ca28342d9516f8b4a1bdc1cf873aa2db0a0c2f1516b97e61b4c584859922b62faa89ec397227945a62ac8732a2cf15142d851658e76458e44288870fd20eaa8b0c3970b4e457e2c59127228a21e4283887b106e16c28aec1ad0e3e169c0b582e307320dc43f0887b0f2607328adc6f7072a45128acc87b10f1455e2d3838f035a07328aac87d103613b28a9c8372099454640f883f11021cca8a7c0a700da393a8a6c81910f620028a5c73320f241328a4c2e306e1206e438881aa28f135429e84ed210241328a2c5a50e32449c39d914390f221ec444514189da060c89fc81910f61dfa89ec5a50e32449c43c887b0f26222489dc1cd0a321cea89cc4ed103621c43c481c0a26f1ccc2d89079a0f221e2506c4b5141944d61a4912d161144ce3698732a26320fc3cc512f90f61e1a896c39320b244ae1d587912253221c3f451278e321cca892c1a120b2448e0e091218f22447e4438784a23b05c482b42058076081288dc59b079a13ea3d3c0750f4e21cc3a851198c4e189429c50eb83f2189c8755117807a033a88ac699072a0b5a889c27b0bc51e0e3c1879ca2231e7c43a87bf05b1443e333808f05420a1242fc85f0f3d034604b8582819b033400780d0a21307f4884510d8cba441a3d9c05503de1ecc11285b70b7e080c87f91068f6707bc3d387a910e621d43ce87b3040616e4883510b80ae14e2884c12d063a42a2883c08504e544162a786530e29440e1da8451079544062c1809108c6033a87fd0b50f391ff641987fca1fb434c3ce50fb87ee109287cc12d21ef00f40ab46358c2218d287ac4730b0543ce1fc8024a1e30ed427383c8a08f07f482350ef80fe03f405750ed8a9214e2875c05f0459421e0229086a1d31f04428c86f10a1439e0db81b500491d7643a875c8e831d0400550e581fa0b52871c7a710e61ef416a47438e86002a870c03f08ea033a435c86b21bf21bc42d50dda18e0b721f2c3b908ea0f9286dc3b50bea139c1e547c788e211842c1478390e61f1a3a7c1850e9e1e0a86cc57d08fd435e02d853890db0ee41f247fb80be14e23a4c7fb0e9221b437250d58eba217e43a87be8e9b1d3442f50d390e61e9a868c1f7008e182c10f50cf857e1afa3d5c8570d051d1e3a387aaa19b432c32d87bb1097171c3a6884aa197196c13846658cc619942c150c985ae431e3d388730f7943163de82d8a1870204145826ea18307dc36486090442004417a50bf8f5242f643a87b28f9b1d243e6475ba16a1d6a85dc3b9008e182c1f050b98772011c30583e2a16f152c27f50b590e61ec23e4c8750f91120e025822c88fb120c2b5847ca16710d423f50b18aa21092857c85d0ec320cc3b050ad8ebe42ae43787f8a1531b2417b50a783ee011c305821ca14b216c3d0c86f0f41428e33880990509211e3a388470b8d42863d8887310ad427e3078630a13b07cc02a8224a137221c3c85097a12e3e2284cc30f1cc1425e1878f20a12b013c3088224a12702642c1480590ca2012848c23d046239ea847c5a920d142361c3908b8e521c9c2f15089a0b6078c213c1b10049108621385210841421e1dc84f70c0e0f92335c66b0cd2160a842c5510331420e2a8819aa10320dc31cc87b103118de31c85b70c6d41fe40d88710f1141f62c681bf0b5e41ee3c3907990f620da83bc42b08a941d621c84a084cf07dc0fc8266a0e70d7c838c1530331144e28c85130e7541be2d483f5086212f424d506d84ee0b22835c277070941a61fa849ea0cf10c423c506587422ad2831ce7d1d0e090474750618f22221c3be505f8aa6066a82ec73b07031e6441f888e833b069c1b84193833a14940c9437f870216041bf505b82ea06bc0f150598b4e068482750578366077282ac34b071a0b8c1a150538a66148c211505185c60c42827c393209541362d0853d0b0e16c2825c16b039941262c484b508a916b62a285ac812302340488582a08f04b417a504583de0812821c03d0191) (ReplayFast.packedGroup 6 0x159c62e83bf214e21c429c84b110060f9c87584110826093c1218f6ea4ef3194041854b09b649c4939cb9f03422a3c63352719b621e640b887110e063d5c29c90eb1e5e090c73451838b56460a907d1330e291ec636f87b0a3ef1e4444391f6810731843cc8c6301062a8486fc13b103316841aa920e89d74924629408398c6319463080830a7a16642d0854f0b6220dc43d88790c9a13ac0998143188a0d8c633871924e61b4c38a853703311fe686f87f889d7193429e85990b42153c2d8883710f6206426a84ed09d61b4c36f83bf188a0d8c936c7150a66108a3c0d17518cd020e6308c650b321e6462d80830aa62a84631813b00e216843c051cd8b3246828b3c6df24d9020e0418c60a2ab0684547511d9102203641f880c8f6313542cc91548107316c63180830f3201c409d85a118ca16643c0d167107221c43c0835502fd1e1e0d081c081072a8463185a118b614fc26a8c650b3224d42d88835106e221c43d87df10521e1c43c911d18a6069c38f856503821ccc39a81c30266050c36986db0cb2020c2238c450d060d8c42b832910e60b843d8827306e944766338c630f32316c550853f18ca16642d085b110821fcc3ba883910e2200c41b887b10f220d444388850e3249c493a86d3223a49dc1a485a10b5605c40d981e5144612dc03791cd0c56094c38a81130de6034c39d838b03c5447638c85a122ea1bdc5cf873b0b56447293ac71924e71664399527198ca1c646318c5b0a7e16642d085b110821fcc3ba883910e2200c41a8887110a49c436986df188a0d8c939927524ef45d45cf52758b42316c49b87990b5605c40f281b3144612dc03791cd0c561c5437986fd0e760e2c0f1920501e208b473f51cd8a7e105420b83e70a2a0fa41e0873918be317434984bf239949ce1b187190b4236ac8ba86f7173e1cec88ec38b223949c6632871918c614fc2cc91378b4244da8aac733028645528a6d14d08213d1e2d08f46a4df037c0718024a4db166489c526b8b4216c2934d07718bd499e43d8787038d49962d381650399498e2c9813b234148de255923697d707dc5f55261826646d2894d1290751497e4388802a4bb48ec1d3525b908246843c7c7f30f1d49660b881e50329495e0d09224a0d31aa48345255910e1694442873a8f9721bc3e5435986b23112929c5a11e8e494641a924f910e2214924c7250b4a0e6c924524d8b1a1c940d3839d227744ec925c5090a0e4172924c6f70e75491e392839b23013aee75d8a22a48b07940738122a48707940b885ab01d2131c0ed857f0d5212728dcc5ab07ea13148dc5241813a115a834c5ab20d148fe0608024a0d303d4834523d89aa13aa8a0c13b228148ee89787eaa47301c491bc3e9082948d61c9922ca46707dc19352318286070290fc327243e0ca289cc14322711d2e00588330e9548be1a883aea45b16340d091db8b4e476a915c165030548a61cb83aaa44f133c09151bda37a20d2912c5a7073e412a911c4d5026613b275dcc5d019a029c25a8ebaa44320dc43d87870385487e021821ca43b04cc04e81be903f20fc40f480f8fe61dd20c3c887101d05fe0c3850902fd486e2b185570381486618381c08ee3060c8e887ec8edf12bc2c685a1085648543b78771110e2194407883b092614142d752178a12141c1a244f989b613e290ac0a709520442909c4db2235484662e80a7038d483e0b391d4a41b04cc0cf81c0a3bb15048ee520b82e207940cd50639f3a095c831520985a60ec2903c4c3211d48160698243047a044c25780f518bd480e09d81c0a38f169c8e3519789b6465a900d1590fd52fc62cc813917e247fe8cf8182a3fb0e7482ec5a520b945962d29164829b05540a68024a3f7069c5f851f98afe12028e5c5a10b161c648e551f78f0a070a8fac78d107e220282ed05d039947ce2b6856f070547c689483aca3df04cc0e051ed8a9a46da8d7c0d3235d1f563ea87e190f61f823e9c8870fa547ae1f491e9910e208c28d512b872644ac8d951e785c20d0a8f2c56322dd1fc63f987f09027219440951e3a09247862b081c2a3bf01b40c251dd8276060a547c5a7073e2a3a8e6c4310931472e39d91790b6146ee1c683aaa32f054c27e516b89be160a89ac4b700da3a7288fc09100492fd6263849e97e71c648b74bf1827207025f7c16703012fb6036818097d717fc10d4b8983822c2688f8884951f1c648e6904a941b150c25b85ae8f332c245fa8beb17121e645068a8f06a6472a3cccbf517d61e645844a0d941a2fca5f3c887110a45c2506cbf10b1a154c5fa85a522d61c648b89163110a0d2c4438be7106a28348268bed17de054c8db4f478b1a459a5f4c0e703d920f63f487ef110e20fc3c8883d232e07325c4cbeb161244d45fa839523ba2a3c1a991bb1e8e2fa41d0912d171147765f58b0917ea47743cccb8920b21e6441f888f22de1c645f951dd8aa62fac584913517ea05c40cb813317e61c642cc9171110a221c3c291a123822fa28edd16702ca21040e6879b8fe61e6a8eccf451eba0c2c79551d786861f5e43887d6a3ab16342a291670306474e41c91d190e21e028e7c6fd0df6178a8e6c38122dd44d689a8b89161246a45f55135a26a2fc28e5cbf323931c648b151bb8e4a458a89acb0917d62fd41a48395226a469454751358b1a2fac5fa91350692)) (q (ReplayFast.packedGroup 6 0x164c2a084d506b216849028835106e18e491e83bf2296316c2028167237f47a437b8c66a327039c090514b8ca610828a3cc6106b22a841df923d027a31141b0914704d6194c2fe83dca28f084c108886ca12b152c8444e63a17609aa1accb230106152c1ac8a231cc642542518c63096e3aec2578c5b079a317c32690c387ea107284ac79915420d645918c650b32288c03591469cc707b41accb2318ca16643cc8aa12186316c038914b0f322a848618c5b00e22c8c63285990106152c6319193095612c462f8c5d0b3610c4731847b06b213ec04e877f0266499a731d0951646020c63190c318b6464c2588c5d0f322a8403890a71cc6474c7a34e639cc646fc1228e64a37f152c733817f0e16467609991b6a3272c8c63187991542430c62d807118ca166488350959542430c62d879900e22c8c6328599212a452e251914798c6441e1aa8802a12b441c55090c318b62c8c6328c6718c6079c38c8f47095612c441a8c5f18ba45dc0748431093a1a4c84a51079542430c62d91070f310d662a591ad06b213ea89cc6ef1889441e0388e9ca2070f5c8d650e18ada46b21acc1330dde0d640bf50c3899e430a866c13309fd432e1fb85e2a1872c8c6328599154219346318c671e8e1c6441a883722ee456484a86930d7e19d439a50958dee1ce2848c6d30cea1cba844c425084221e41f383bf079a317c62e842b094e114c24886750d261afa83ec54d033541ce0f990cca0a3164c89c4bf58b16452a506c5a123a9221e2d091be8b4f169c8ce487b8b26464a41ec5a1107921d615190e0890707e424148738b564222438c5a120f921be2c3914690cf0d2c82848658b522fd2431c5a1141908162fc820490c307c488348598be2440a42ac23b212121261219094908b07cc861483f83e6432a3f9c54d20e5073e2d381ce8b6b16842da42e783ea0b9a112c1f1044909ce0f9827284df07cc137427583e609d2138c1f304e10f1e1da83c687930ed41e443cb876a0f2a101c1ef040508260f782088927168c24944ed89aa13b2274c4d509d113be26a84ee8b6716842d9473b8b4a1cea0e5c5a7039507462d381d08e7b169439e47398b4a1ce224bc5a3092d12462d18490892b168c24a420783de081a100c1ef04011f463f987d0905320fc4144773907e1dca3c6c83f0f19002e437800a8eab21bc3aa482d90ea20b23a1c8750e851fde43a87f68ef321d43bc479f90ea1e7a421c87510b1202e432880a8d8721c4361474590e21d12412c87b1049202643d8808904f221c41347df910e1f7a3f3c7e710c520ce3f38854902f1f9c40b47ff8fce1ffa3b5c8330ed51d5e41987568b8f21cc2e3474190e61d02418c87310c11d9643987648d87219c36145c79086171a417c8490b8d20b642285c68acb20c42b2482b905a1592414c82f0ac9209e4148564904b20ac2b2451b904e146a3a2c8250a35002e3a2800aa3fb1c940d691fca4d305ac0e6c5a7039948162a285af8b4216ba27cc5490b3613e239fc5a50e7d413e2d3904ea34f154492c5069898641a288dc1fd234d436e01c90daa21b07cc88650a983fa42a2860c31b218141d62d49074844307dc110421f83ee087a1eec3b907b90f8e1dc83e28da3137c368413189c204c210dc1f7043508760fb821c843307dc10c422d83f208b2280c4db0a0113ee26d84fa89ff136c27f443d877a10f21efc3b907bd0f861dc83e0893716a424d440187761002142c1fb050912762d4849c893316a424c449f8b52127a250c5a909410bde0fe82f685f307f417c42f583fa0bd2178c1fd05e10bce0fe82f283c316ac0f041db8b56076a82bc5ab20ad07762d581dc83bf16ac0ef510f83f6443a851c1fb2145416e2d5905aa09705bc0ca4e198a9e193438a41e38b56078a442c3f70a7121e61fa84c50849208e21584529007059c2d6c5450b4206148e985ac8e9f10c423f45b18e9e21021a0c4a30992130c9348c5c8317020c2a584db031616c43cc80830316152c26d893705f6200c1a086ff0e020d34806900710463c6c27f90a7241d208e0a88e950432093c7be480398ca05c4939434185f6062c1a080830a96136c49b8799069a387429c90eb1f3e19342a58715200e1bac11b821b1ef91e462d483f50a711dd638c87330c9a1b4c38a418b8106152c26d8363188a1c2c3ba818d03163c2c7ae84ff061e429c79547758e06319493983410106152c26d87990b5649c429c818f03ca43ac88d8a23019a3174053864d09fb394475f82431d9d0d0663180830a96136c62d84fd068216c662286ef02a613fc853832e8683318c62d854318ca16642d085b110821fcc3ba883710f621e441a8887110a1f7c27e893512721e641a68f451c3a0d0429b86f30dfe1c04633900d200e1c649238bf323961b7436b862d0e6a314c5cf838b219a06cc0f28fbf03c6288c15892051f3d0d0662d8c650f320d342a185990b4216c441a8887110a0d040b88b9f17e6319a1a0cc5b09fa386470e8f450a8631942cc85a10b6220d444388230f22020c2a584db0f32200c29c8b9f07ce43ac0d0816b20963e7c1a0851aa41f0c341878f7c9007150c2d085b1107221c4401883710f621e42d581e50a72288c1f384b700de1054633862b0e32483a27ec5430b42020c2a584db18ca16643cc9277031e0634381870b0b6213f48db84ff1072) (ReplayFast.packedGroup 6 0x12bc62d8c5d18be0fd4969c43125a31aa424c52cf8eea319a938c4c924e14b3604580ca89d7164495383590da6193c1b08c630b5e20d48bb84eb18c64a7c38a838b0a6e0772965c78118c5104e92f841289d7149427581dca50b153c29a853708464a1438a52c98b2204f436f84eca58f034c0f152c588ae202c3c552c38032055a960c8130f2d4afe38c916ea4471b4c91152bd8e321ce295dd05b004944fe01e80c682ff44fc0bf52b98abe1ce295bc5630e754ad61408384a5670f5420f5225a13645dc8f2d1e524494ac621b86a109314abe8ac9146a55b1a0c421884ea55706cc0f152a9803a055a8b7c39f22f245ba953c06503d94a961df847ca5471b4c93052a181a613ac0f1529f8e2a4a7637991cb18cd4a163699284a53310d423d480395420d24401529787d2124a944c631105a213a275c3a109d6319a942c3bf09d149ee2198582a4db19440928123084201048dfc08b019d45e6447913103a1452e075849c80cb01942518c63229631742538c5f22f246e60758122a2f30194631914b18ba12c462d84a306b2194421084a718be079c8dc80e90872048402080cea297318c03284a3154245e462d84ab18be46fc591858d0a8a048c06980e9173e05948a551bf80ca318c8bc8c5b0956317c21884a303ce03a48d7c6a9093945e61ac8c6300ca128c550865108420efc1e68c610b0e151482688370c724a5c91e5081a10213a28a6c58d229749ac0d088352136072a844d17924d541062a7865310f13c3609d8c610b3644e270ac36104d536de91e89398c7220dc935481d9016207243ed23d0c72104641b85ae880b163c1e0914d2479047e0ba802481431c6439d40659542059c631841110fa3184591858d1542151408f8db710724744820883722b244bc41a8187080a0d640c081831c2a2e7c7868065099e316c05084f70c9e24d67a9840d1ead02862a58c6518b631748e68c530366193c263871518be14dc1f4842b250a076a032cc5d0a96047c2028359045e2a8449c8935069e311437784ff099e316c85d806900ca3c14100879d038e070405081a30e813c362c68f0d0da631947b1d21b0e653c362cd854b235a11ac073811c9c2b2c8c5508db7106a426c2a284050342072c8d7887090fb2a840b383591542151408f8db71072474482088370c722c8c2c684ed0da648f41df887d18b60f0462e84c118be0fa426a88350b4246fa6dbc5450b6921f62a7865324d910460998aa1023e0d64591813b02723184622854b1c2a44e2203c40d1e9105ee43e8732823f4a645508c630a8a2c8c93f883923a22fbc2028c631542151494c9289229631847868b2302f649fc41a909b023e2e7c41c925f0a9616841a48359069e3114377908918b6101c279929d1ec5101e2a586ef2112316c6db91ad077e101c8f484110de649de3158714880f316c377854b080e49ec7b2864b24ed4a662028aa1251205f473651d58f4a20cc318514b98c6452c94c8587154215148ea514ba532318c2c38aa10a8a10141ac85af106e18e491e83bf2296316c94ec40d0c9e3d9208fc1a110e2072c04e80d3023d4a6e2188498a5332a8494bc13b16454a56822885f05bd4a4e2158492a5231584249528f8bda4112946c5af210213b2944cc63080a4a24591528b82ea04c2944caa10a8a0d6493f8f4b10720d848e88c4502724102943c70b23694a160698492a5070e2c0f152678b2e04ec8ee83c124cd4a063a5882ea4fb17f41f051478b32463a3bbc7410eed4256023860b0441398e84d88350b69105e2158490880b318c731927d080a451c5918aa10a8a49fc41c925f23a242542a58359154204cc09c9139188a166c37784ff077e133c62d90bb082e18ac135527f8b1a481284ad095030149f62028e9ca113194c21285330e29398e591927d080a2a841a481670b5a318a202cc631646451c2028e630232152c1ac8aa10b1a151490281e7107247448209089212a060c32784cf04d60d3c62286ef042649dc38a856f0a6e1bcc63281e318ce0e2c8e55277a35a46d40aa83e0a12b059c5505089899a1012820caa10692468a731c54b06b22a8409981392272311470ac59b0dde0d8427f864f099e398a202caa118c61514550816706b2193c591914724ee2a8493e9205106a061c41b8809211220e48e88183069209ac84a8c5b217638542028407208138561a4927d240a20d42d0854b069e3114377871509fe1bcc18c8e14a11349f42a58359154204cc09c8c450dde0d8427f864f04d6422485d52779646451c93e8359154249c462d854724ed49f62cc8c64a4ef318c550816706b2451c59181e71542481441c91d124be20d42cd91390a96060c1a4834f188a1bbc8d683bf24ed38566338c6523d2472c1988e14a4ef49c462d927b082218ac2cd854b24ee464c8d680c10dde1bac110826aa4f70f9c1f48c5f01d249e6218849aa4ef0f5c1ec85a124e2316c2a584110c56464c04e887104d6157411091e90dde49ce3798714a4e30f348a551398a9604cc09c91392369499e89f923ca28f318c8a38b231542318409d85930a824756902883923a22fba8a3cb23154231842c9854123aa499c62e8aa118c204ec2c9854106b220dc41c863923a248f4276914707821b4c62d854f0ca6108c299871502ce0d248ee52678b5e318a8eac4cd18c62c8c5508c610276))) (q (q (ReplayFast.packedGroup 6 0x3840728024a68b00fc9a2435986b247729cbd09504c94e562a2926aa727173417953918c664e3e41987a4a5d305ac0d0839f25d20732208c80908214e363929346a71715f423c53898366077a9c3c5250a6a108a9c2c6f723954e0e0d7817503b94e0636f886e9273161c49c537f8dee0d0a9bec4cf02494a2e0d7928aa6f709dc155537985c62afa9bbc63300ea4dd63ab8852a4db133c936537382ce4cba8ffc1390b1a47fa9b8c1af0b0547fe8ff91faa6df129c9b6c42b09294dae13b837ea6d306d417a53678d9e0bd208fc177023d418609d8541034241829b2d2470fc22224924536381ce07828f5c5a323d545062c9816722814d86069809d23ee072a9afc1a124c94d7605385970385116e2c783c108b54d6e4148880a2a3454427653598cfe1cd29abc651099e10829a8d35126b24d5c7dd535985120a547605357851e3b0a9a8cf7726a23dca9aac289052e3f1a9a9c2911fb94d461458ebca69f010c9a6c609044141860b2906124c94d2e022886c8c3b155c935461b8c3a186c29c4ad38a7a150429f8ad2a67f4cfc7ae53498dee4d1e3e885aea68b18141518220a6870f0491e53418d9a411a99fcf41060a3caa99ec27705494cee13b8386a67309fc2f147db8fb622428ebd1d711151f56171839b0dee491c3ea8342a66f42f43df5335834e16640e14eab9d5639540838ed8a6670fd426184248f0f16343c35331872605ac44383aa97e30d3c5f8532f82722832996c74d0d05428634190a104e5454e0d381c2830704e40c14821a3a247723e8d25510690586897915282b70584008815a862313b441087d1062121c625a80a710e14cae09d8a0ca0df03d483753298a9e193420e532782ce2832992d12f23994c8e2668120a6432a3c63c531fa28e45643c9531d807e031a98dc09500494c6607a84a0a62f1c643d8531584460b2a989d07b1e8d4c4625a9106a61f0bfc1b84183869e060a986d04d2617489441a5309897e1272983c3bd0b054c168d5904ca60701bc08952ff8b0e16ba974d18720990e061c0873ea5931b7c8c751e591164792953c1ad073a1c9489d52a18c0a00fc11042138426098a94fc22704c14a7630092718cc2178a8fec82f0ffa0f1a401c0d5100612528f0c283070944e630f800d0459441e035910698cb1ffc3d24c638c060f8262fc1a1039910062008538903b05ac8fe445b89d2207422d4c5b836203b40ed4b9f8f0a2c8e84d8187126f44e40e5418b82d6072a041c43509010196631893718ca062c032808323c22c8c62f8c5b0a86162c2a68193033604cc0b88b9f0f0e41ec93551e1831624dc03280830a9a194462f8193210614d429b842318cf13dc38a4c5f86ca019262ed1ab24d5314e2fe826a9447022c0634937926e319249dc3bf014e478422a493798c6162c9388c5b0a8649ac41b9159106a45dc0c3818b00ca020c2a684db126e24ec1b2864f18ce1c6495391330e2a4a7c29786fd253a0e2c5cf924903ca314c51181b3096e078c06980f518be0fa424992a1085631742cd91ad0b060f5c84552a780ca05c49745271831601943288c630b16020c2a6836524e22c8c9648c5d259e04cc97f912f0f1a20dc44085b3254e4c06251853308494bfe0328787038e2e7c05381e514454bf61fa8498a5f705cc0ca4f63a25e45647b152f98abe115a97bd1ab0b654bd60b992cea5e710ac41352f18df61b42977c537032d4bb62bf847e98c3010430383e28f030fa420b408398c61e040418c64988b161c29e84b1078221f2041c13318c2161c29e8083127324e4276408380ca154c63086d30dbe31141b18b230106193c8268715106e14dc897863918c2161c099853d09da1b4c032893712761b7c5918c45010647340a4814f0c9e314c38a929f253a0e2c5cf81b325d7078c973c0ed01e200923c0d2e70f02318a8d7c4bf086246ba3c0cc6118ca01942a98781173e05c40cb8b2306ca020a974cbf3173d4a860328171085215fc9508492a0cf12fc83347ab8b8e1eaa32cc659104d4b9e63192e700ca062c0f48171259d062e0c58064a5cf318403281e5173e1e0463252e58d522192971c22700c1062e0c58b22a5c30d940c952df833e078a96ec5210a6a066296dc6f701414b5632585e2a59f154c1b28198a597182c43652c98aa214d40b88425099e07a294ed29d073e319a953c0650aa24b3a942c537033549fe409883aa42305c40cd51398a2e124a786c4a7082d3aee1df842297df132c20f812107a202ec0124aa1873206b493448038ac2072a275d28521090d668e9927e80cb01946324341909a20c434c406595422c8c0328a2318c6151496a927f107247441a08c5b00da2fbc550806514462c8c631858d18b601b440184eb18c2152c1ac864f24fe210440792a71e1a04e489c8c5d1d7631142b580a709a21bbc08787150d6a034c29984a086832a8459180651446318c96a927f106e2024897858d06824b24908434189d631842a58b2318c61634953806514462a840998f0d0272317475d8c45014e1bbc1a083bf09fd4b265508b2318c649fc41b84eb18c213e43699159225e2c8c631858d15423c347b144eb96462a8409d8c630b1a151463292d524fe20dc8978639239a4b242768c53188a13ac0d992cb173d13ae96584eb173d4b661df8454a5af01041f052d58946019451184b7096a) (ReplayFast.packedGroup 6 0x2e7268fc39f07362eda357c04f257d17961cc8cc8889b16ac07c81e91a9502260428272810f11348388e0b010e358417d8287005a08043cf87bf01120b640808d9105723902044c2a71c820a1c16c810d0d5e38d2043d0711c1635f404380891ac1167e6f582af1c55080e1d28e1c81130bec143808f0bca37fc17d802d04021e7486985a90b560b640808d9101ee0ac402592fe810f0bec8388e0b1afa17942268287054e080c3ce87a321a642d441887fd1a92021c04485a90b56167c16c80f9020204346c9808b01ee012c02c92bf1bdd344e32e82728b3f37fc2cf40898a5a147c20f86b90845021e1438e2f007617e433a85e5010e0a1c04483c7050e02242d482d901f2167c6b384ad096e1a3c68f459f8b5211bc26840898b5210fc16c80f909a2359c2d484b5095212cc68940879c5e100c1e483c709aa163c21f8df90cba443413882730112021c2cf852d0a3e0b646cd84a31a7e10726cdc457100e061c41387250d3a1a6430984929a7f12d43288d3e9a93080c17d804108ea180c1f084031bfa366a101c2fb040235241014d9b8c06010423a83e11b3619743ce90b504e601f40648dff81f20b626cdcdff1b36354a6fec5ed0c1e4e441014dfb8c1e18ca6cdc41b1bfa043416c4d6f81f203226b6c1e71b6135262fb85f9005a00dc71784751a92421c6b745e583de0a1c3e087bd0f4242d410282010406000c01680370bca16e42fb85f31ada0a841398dfb1b36380c23a84f72695350e100802d1a851ecea0f8e11057a0b046f087b31b15507e32e910d04e6362c00282bb257e3782a0dc055257d503e6038b8d072e304297fcdeb257f18541125187810a4ffa838cdd1089b113414e8d7c9b431854863444d889a35f26cac1a10b1a06fa69fc5a9186612a46164b9586c6079a4ffc19903cd1f462d985b50aaa3652226cdb1041636843e8844d172a27fc2d4852d0a3e05ac1cf81d10f2e426c409883520e234fc50c8c29023604546c984b1186a308a838c5ab018607a269fcd3f142e503c2c4842b0b5e365628284929a7f14b428f811b022a364c25584a7184230d63268424972b16a461b8a210236030c08a8c35186127fe2d485ab172a27fc08d80c3022a2e4c61ac4a71b2511363e88da1054636c4105859f0b5631045cc8a1d0236030c08a8c2d1632365469f8d93088211340d0839f24d21e4c4128719187d1f466d0820b28361f440d68c35073a073c3cd8891249130d662085a9186e12bc0d685310a3e0e64550909b106a302c61e8c350a8a2a74731c36320e130d662085a91cc630da605c53d25fd1f4610585a90aea15cc2b3851f0fa2310461b8c11095e0e1c1c2831906360e2c8da816b230e30f23e8c20b0fa205ac95f8c3e8fa3082c1cf86f70b5230d460584af181e162c38c87d10b6530d62d485750ae6159c28f838706320c6c8da941f186a30ec257816b230f14f497f918703a1507e38c91cb0a1245baa0dc20b0aea15cc2d585670a3e2e745cc941f171a0e1c1c2831906360e2c8da941aa83f16ac1058b990b522e542578af10b562e640d3858d283b48842d9541b972e2e6ca0cc6f70a7a472a9fcc5ab03d136866d885ab03d20a8c1058217042a16ac2b3851f01f2046c06181e728320c8418f91b510da38f46b08e351c8a38bc6d0804d08924fe2a0cc52d0a62147c0cc81532696107c71e8d611c6a38bc20584491841505e60d8c17094e3052a0ac7550f81504e319941190661ebaa07c5a9143a28642538a16a81b02149fed3fd05a9502601982009c4350247108e050492372aa05c3091f1d5026a048e0f049a3712a04c24504a63762a03c249049e3a1a856c035078e42b40585405805a4112852c5f328024294341540381024ffaa00c03320894ffe32e82d927fb4cdc13953fb80aa4fea86ac2d921aa02ca9fdc611218f0b648638224a7f300ac20590db00ea4fde3ff8758a7eb02041394e6381aa12bc73181cea7e70fa42558492a7e31b2417a46a58d4a0fec24c53ef8b3610c425f868b07ae11e222dc53f08b54fb62a184ab0b5d024e095809300494ebe2a193aea7d7150c2da53e9898e1afa9f3cac309f22b129f2c88d111e204c8d584910a0a16ba9f1c54d02a206529f0c58d22fa49aa9efcec31eee0a6c7ee53dd8c961c529e3c29d007e033a73ec2f9065939ce73e8249047a09547394e7da78e093c11b8e7ca78f4f1c73a53db802203229eccf891d9e0a547ed53d7865e4f5609682f8a7974f549e58ec105223af29e5c29327954f567688f8b051e3f1a0acc00f003a05629e9cfd51f060a5c80c53d18c0a0872946c53d25194f3e4078840a79b3e1c76682951fb14f2e14d8f72a79300fc10c5051834e41429e3c2431ed547fe0b3854523fd4f1600e815ea78702449cd80c6a78346b40af421b8c0a086a0e3c03d02bd06f60de8559038d4efe2c485aea77b010404580c8a3c720dc404912f0b1a478a9ddc2b104c94ee604780c8a76f09dc11053b583f207dc13253b38086011c27d53b1a61649aa9d7c58b0b5d4eb68d691b5008a055a9d5c56d0ade0e129d4c277054d0e061cf838124ad4e9e26793a58ca210929d1c2290c514e8626790baa73f14d40bb849b087310e4012539d893e127429a857f03c5484e2a49212a73700f402084faa4df039408e4427a70649bc0efd38303c2077c0bb8426a733)) (q (ReplayFast.packedGroup 6 0x352e2c58c35a61616ca611c5570ac6476a60bc601065d27fe7058d751bf1021e4ff8e0b1bb216ac04381e91b61021e1018c23183616a460b852d0a3e021c71a84ab186a304a043c087040601944ff8d7d023636c21f2c0410c060f92611c9ff1846347e327826a98474bfc6d849ff8b5627fc6d89071184530ce35386a30bc5308e6d88d9313fe0c8c6114c2988d242ea611c64f284927fe6b68087184627fc10e4c238c1217fca1249ff808637fa147c3190705080e6d885ab03d20a3c68f8e4113fe080c043852d0a3e046c08a8e351b22122c6a98c23084a1adc043820313fe046c296851f051e38d408a8d911a3e39042458d53184610943d98d550f31308e2d48c330f32308c6a584b1214e30a423a8d549aa7356c3d98d529a9716a42b885671866308c2588d61185211e435b8e389a3f27fc1478e1f1a3e080c04394230d621ab46a994251ae21e624ffc28f1c3e193c4ff82af04d127fe3278d1f0aea15cc1c3828f0a5e147c38a831b04d5212633985e2851f0d84147481d80aa431a3c1c1f11091167e3c182e6851f35a41b187110b3e359404387990a5a147c40e8da9051e27fc6dd8d4b05a21aec1588db9084a048c2078a149ad3167c6b287111ad2383a6b2cd1f0aea15cc1898383055e0e1a6b0c40f081235922cfc2030b3e00fc6ea8d608b3f358468f8203010e15d42b9852d0a621c442cf81f706260c7c10e8383070e04c42e7808f056a01840124d618e221c2c6f58e391c8a07c430885e90c62213486988491ac1347e2d583a31a3d35d61448dd09ae7004c0674d718636355671e8e0b052e37426a9ce21007e087430494249aa300fc9e84d4d84ba1afa4ffcda51b520a246d347b38bfe00fc10e428f9b4a36f414b8da8840727fc6c88d5104061ecc4ff8e1f0aea15cc1478d4d1b25354610187b313fe360c6b98dab1b520e941458db5056a369a101c2031b612e5687f94088407080c3d989ff1b22364c71585750ae62e546a6c3191a992e560438d5b0f320aec130420384061ece4ff85ab0f662e546c147b39aa61ecc2ba85731aaa0e141588db1010e4bfc7058d51281d35563d98d1e9aa71ecc2ba857306260e0c68f47b393fe36443d983130aea15cc6a6c5ab0746350e15a83868f6727fc17d85ab051e1ecc6b88d791aea361c1d18d43056a0b041b4879d1aee35fc85a8d458cba09c23d9c28f1a9a00cc6a28d8b1aaa1ecc11a82bb1bc11ece17d82010f3a434c85a82b50f6637d26a2c0870b56354c6c18d4520e21e626e0c6c105cd35161238d449aa7354c6c3c2bb1aa1354e01982fb0b5608043ce83a321a642d415a82c105760da44228ddf1c021abc6a94d4d8b56361c6e283a3056a0b0415d83691b8637746e088450f6a1d1c6a68d510d5d0a3ea13828f1b0e371414582b51b850a3e14a828f1b160ad46fa54279ae235e46ba8289056a35daa07c7991afb35f4a078dd093ff27fc6b6cd6d1b61347e68f8e2aa81f0a5470554038e0e0caa4ffcdb1281e27fc06986b72805503e6d880d31afa4fe40438dd11c160a54a0754039afa500c9fc89ff0d7a04824ffc5310b56147ca12832313fd5096297851f0e29500e9fc80872806503aa11c5730aea0adc1c3540f8242356c35e826b0f31500e6e8829b1c79387e1018e2a9c0b01d43ab87a29be30a2ca014dd99ba2091c6b04d699be235a41238dd89be309246f84dcb8c4608b26adcd5b1b9637141258d549b9709441228d4c9ab738146e582471ab538362b985710d4619ca043cdb1010e35b61b1881c9ac7063c0f340879ada503c04385ab0746383470f82511ac5507e2ea822b0049383e6e28d55049e383a6f3c61f045935b62d58d6d283e15cc2ba8277070e14c428f8de7063206626f3c5730aea09dc1c382eb03fa021c1178e21054e379c2fd861f045a006ca10c6870bc5507e2ba857304ee0e1c043831306c616ac0f38da91b4a09243888dbaa81f15d42b9838b20d6347a701ca0b071e28e268fc5ab1c06179668f85e517954f5687f82089bcf379c7028dc5046637826f3d3d51b8209146f353d5847208c46e553918cb609ca6f8c2551a9937566a88de11aaa08d46e24d519aa208c411d8d4c9aa335441238dc09a7f195c341481d8b56079a2cfc59f103a37041248df0903b08f41188dd88b3f371470782371bc1113637b881c810f021c04e8d3f089a0a942cf82771c05167e69f8087013a0a1c17d82a51c560adc15a8e411ba236442cf94091a9343f4a0d42038406382a226cd491baa34fc043809d050e0bec2d582a504ee09e422692ff2722079a99dc1fd044e4cec9ea539183fa14c428f819904c204b40a7822705f24cee2ee8024a5ff16ac838c35f03cd11366d28da928121e7c3df82d5020e11326a4cd3f010e027415282771a9137566ea90710aea15cc99d8d48a22308a41315071810e027469f82ad06c21adc1354e118a8633a26eacd3f010e0a1c17d85750ae636c49fc80f91b360e0c7018dd51c1a4444a044e03872a16ac1c683931779366e2ba85730b564cec1d14d3f8aea15cc69f8d9b06264cea6cdcd3f0aea15cc6cd8387063237fe6c98db09bdf16342a193b09b3709dc69f4d938a6216ac28f89fe9acf1c6489d4d49980e306c60f85ab171e49345874d3f841634fc2d583a31c5534fe2d5940f0b5634fc5c7839d183d34fe2d5838f0722) (q (ReplayFast.packedGroup 6 0x5156a2a8834aa272b8c2558ad699cf28ec2578ce6aa2312dc2558a3eaa1f162c89353d183fa4f42260c0eb09825436218849caa171c7c2c594872a1341e439a55078b0e13a2a82c4e109be0be2946c2272519540e1668a26aa030b441698798a7df132435f52d3897e4b4a984c43126111a9626d85a9086212fc35293eea9ff0f6427d54fd886243b2833c5a9086212fc35290670d161a148b5540f81de503aa7dc633078e53e63fb884e900703544018517092d10560378414a9ef10c425e92fc822701b4089547b8b521a948b553efa7de51ea8b5c5e3211645aa49bc42b01aa24daa7ac3f51075104e255841327d9447e2958173223d4a162919284a56b439c95a8024a9e705bc0a4819489db04ec27654f182761e1aa77c2bf04d153b604880cea9d704ec62254e98e8a20e2a73c55b0e8914068da85010a9242eaa72c3f12501538e301886ca9c300b42f982069e971ad47a554c9a2ca53241d554df8086057a6b4c0451ad1537641e83aca9b70ae435f54d98fce1ebaa6bc1332341535662e87eea9a71fac1d852ff82924bfaa68c2770585533e0b5839303a153368bd904c809315440a88048a99747bc8da54c98fd644bc90d54c78b1a20f41d554c5a37a4132a61c23b0d5d53061668a9ca5cb07f40fd837e907703ac9724805900a20eaa5fc68f055952f60708122a9770b24a5cc059045952de30186012359205640a879b039552d610593a8a9671664a5953a58a66148c9d254b38cfe5284a58d1f50e6949e62609278a95f4c2c15254ad8da613fa96cc42b25b152ae1cc91daa9534c4c99a54738cea51cc9f654698b2251a2885c05b2215476e2c591daa94f0eb491dd23b03854bfe0da92fea94b053c0c954a38b8e21a2a50c597015a070aa4fc2e106e15276266847ca9370a2c86a549990521f92a39d473106d525e17385bb0411525616883aca92702940e1404987aa4e6c9d98048a33346640e64781894a1e02a48c5270b054afe3a392bea91f0f34210548d88ba160a900c71f24021cca209c4131071522e2f18685291310cc1418672a90f162c9355485888e1cd2a41c67f01524be49204b9f81aa10ac5cf81c29d770f9c75d52c5814e4b149ae548184ee4eaa949c4a7252551d62159474a8ff0a74a1552418b2a4d62338c2a7054a19d4920443d8ce210f2a3ec4a920ed51ee8458582a8f3426c827547784da0dca88ed0bb0559116688e8458a8eb12a424950f3877643caa39d1590e6151c633a8730a8df180c2fd841c8cef19dc940507587ea41d2a36c6a90d7d51ae32886bea8d304f46dd54678e321c7c66454658da60d24194546382d6471a03dc42b00f551863c1804f0f4d1f263d487c905cd517e1ff8628a11f1314847406187fa0182415c813105551762158187104e142c20b545b9efa3fd41818f1aa8b34464116545789421ad424d5455a2ee1cfaa29c41b04d64b2e02392ca98a70f7485d8c52a8a30c7ca27c043043d5136099820b065d4f5e9eb8326a897446c99f5449825a0bda079c0f300c1511e3338284a88b07dc0fd82a4a887082c152544184160ab293ec41b24f950fe363872aa87b089c132543b81aa124a1e0cae907822b5aa1cc71f0e323042a1bc22704d150d638f871919c150ce9f2873ea8630fe4212542f894e4efaa16c605044150ae04780caa85309f41c254278cea0aaaa12d0d108414796304821e8f2b1e548f2514b898e1aa48a554238b520fd46ef541f84ee0b1283ad075093e503e0798024a81741e48c7540787ee18a29fdc21505594fd633f80a908ad43b626190eca697180c9a5508189620f0484085aea7a307dc19253c7872a0e345de5201a4020eb29c4d2c109254d4e16883b0a69f0e5c8e3856322c94be62ab92f8a68740647e3836b1ff54ca61dd84dd0a714c2e05c80bf0049412e2a6814b20954bfe17492ef82de04c296ac52325dd4a360b98060a44303948dcc3f925c545be35b934504d5459e26391b8a2a33f5c7f0913d89ce3c5a89dc3f900c1163e44487e106e101ee26a858f104901e647888f50049000603c800100f543b635492fca1870cbc19286c905f141d60779074a14b0e849c44ffd8b1e4d0a6fec2491bf93e3614d90a49ce708f49fd4e458b1a4ec20c1c167030539060b5916e880b14fc2024e218dbe2fd270fc1f9283d383e14593f49c030934a034dff8b0e4a326fcc30d28151b0e144935289b313643614df5834244f26b4c6071ad1081604793c683df07bc1024859806a216243ec53d0b0e21f26f5c323269d378638c8397227510e624f849d07fa10e26efc4db21d9377629a85250ca21ad42124dd9a2ce158c3d84dd58366076a6e2c42b27e5370e80a83a5200936f6266847a9b771b7c8a84db9899636926c9c4cf1b4921567398d9310aa3dc41238e829b570e746d4c73b1b4f14640e6437786ee160a22dc4b308b526be2a883b90776194421149a7935e129c25889a6935f26bc25589a49b4b0ee41dd8551083d364e7398e8f1ef208d47ce4d9187720eec9944d8b8b0e48846054d878a9613ea6bfc20b04d535e60a18593224935de78383051e0935d67fe900b05fa3e326b8c4c3218535b613b82a706360dfa6b4c4f707c5359613b82170549358632192d490f7150443d47378c3219a42f147318e62155c39b418b81aa062a6adc8352136062a6a9d30b27d5) (ReplayFast.packedGroup 6 0x42923b9c7730fdd1e462a78790abbf05bc8c555938a9e1092aafc46b2779513e304944ea82317acaaf4f038c2a1974ac94861a1a642d484e85bf10c13c0611294110c6139767818e5d081a3c02aeec59b079a11e2aedc64f0e2957660b78149256d0d6e97382b5270505fe1ad813b00e205fa068d0a30cce034414255d7a2fa3d1aaeac5451e8e20e48e88182aba705c40ed4eb79d6e03ec73250ad881a42b2ae8c1f903f60b1a88fc16f223d4d561cb81a10e32459428c91c69ee7152c1f146c39ee64d543618fba9ee73ddc7c5828d1ee5573e0d881daab9b004417c55cb849608fc7b7520fa41e3c6aae4d5c906020c2c7bd55c99efa0c147fa520fa41e4032a14c02521ce50a2ae3c34b22595096267864d284a2152918c593246157162c69124a5e3178c84586e905d64bc2ae1c25d1bcd57060c8818d0a7131760c39177082e145439c4a418a8a472a4f0c9e11481163e392839b05c6163c924419d8e3e067252ec3532349296ea6a83ac94b3141c62e4a1b87220eaa4f0ca5b14ba29642c58a1b13c215149359301906a45dc8b94a4b8da649d250dca5b14ba1c6452c86f722c60e548e5834906a2150c50d9301149556fe8a3813305c21b4c19555bd8e32492aaddd27b0bc556e637b8395299156de392924aa603154c2c5865314ba4b6c8ad888f0da646ac88293010b6556d62c5854529aa563aad9c36522094ade1b1918a910f1fa4443883d22ee141c95b524b86a6458a6d5d24b1b5620d2ad8c52b09c215dc0f1847908fe010497355af8a8a060aad6c3a103c556ae8ac9530ab531a2c2f144138a860fa420955a7817a031401255a5894e4efc979883497d307745f481e2a3fb0ed48fe55a3a3223d422cfc5b90b86167c104484989ba137c2bb8579109156867858f5d061a3d12acfc5fd07c5022632d8088878f112420583c69e5b106c1ee474989ce1d248784db586060c1c7964db39b6a36cc29c559d9ea20dac79a54978f6a1e843e59496ab37187c7c74fff8d1e11f27c7d0eb045a017429c4d499a92081a366c6cd1e223e3c1838f7a8d9b1b3478c83051e491b3618783031ffd1b1636286cd065905160938144ab3317dc1878037040d565e042910d01b21dac3dc55958f5e1eecac9c225000a09caac8d3bd083d563e1a991baa3470d4c8d151df8a8e477aac6c55121e6107aac5c1af03b505fe0bf8ffc926f061c84d81a1126d56260b981e501c6076aac3c5510b360f3490984cb0092107c0a590f301764a62ac2c05100ed032e010801501950c7618e9046837304ac0dc55838b0e16242c68b6cab0343ac116861f0845356e2c681a11ab616caabfc6df20a155f60d0918caaf7165c2cc8d28aaf32dc42538b789b2b16346ca912f106e16ca088d3cf022155de2f5840d00024fdc1e35575a0f64732a72c3ef29c955ce2ff821e85e71b24179544f8646513aab8c04d005203ec03a556f8bce184420786328fef17ac3c183c70fee1ea209ec5f90f3e1fdc09e82069d7b12bcaa7429b85363af28cbc54d232d55b63378284aad73ffc7c782fd201955a680483331ff5495638c8397034246641d6851924a912560c391770929559e19091e4a8030924a0053df9eea3e0411e8f6c85370a6c9ef82951da10a6e14d82971d853af67c58ebd27bd559688c8400aac71bdc1a255618b1212d42d952f38b46162497943c187822b72aa5c4db09be1bc2089c4b702254ae607381e30242416c0bb930a8a17142c2468824892b125c24a85152571205629a81da89831aa42604803895e200c41a954b102904f609e83c885ef176417b555f881a0f1aa16c29f285955761ca91f122e5556e1c9816b03424662aacc3632415555e6dd95558a0e4512aa9c58d24d5554609d85a683a30e5c0e844eb831a0624275524b835a1c9492585b483a345dc84d81d09007061c84d8802a6070b4c98148158b6616d42aa8814aa9f162c2d9554d872e4b0625785178a2e20d496051038dd6152c88153c787264f1aa83c53d2a0d4e9626793a49ffb14fc7fe53c389b64f0a6f0c58b1bc14cee096933aa73f05d49cf4bf182ce2fc2933c54124cd502e2c5940b290d551618d86c90de1549e2c595089b5706b48bb909b0e4a36aaa1dc16b2a4d4b0606a84af2a8a16d42ac85550a0a073c960943a9a87350c1c148158a122052aa5c5590b65205606a8815092955261a583aa8a27191438a41d1839e07442b18512aa8f12dc9f55545895e16cc28b8834aa871af435b847ca69f0d2c9a755418aba47a292ad2550fd154fe30486f0910f0e5c3f487ef110e45dc8d5861d0a2554f61a48714aa771c64a9cc34b22c53af614c8ebcaa6f20d42d95535845209a2a99c6010de154c638c8734aa5f1b4c89354a389c2137c17a46e3a9461b8a998c54506a64cc2a96c281013549963be91d1213620e4932529b80d64a6aa95d1ab226249969ca855924c954a62a28165073e1bdc9d88c230ab24172a93c6f720b91dd62a78774aa4b152c8db55238c9a1082a90d39902414bde97b888ea4e71b4c939529b86aa0612417c6d50db620ba948c7290d424a6a28bc187213603540e881cf0a2e4a42a8fc16503a152462a29486a53716a421884bf29224a6aa8ec35f210954666f382ca8c8f191ca8c547f807e51faa8dc6b1058d546631e85e2aa2f10d404d530789ba4c1aa8ac58b0e69))))) (q (q (q (ReplayFast.packedGroup 6 0x56d44e749838dde055a476c54128d1233647688cd130626ec2a289bf121e26f24dcc2cd1f9d253e09d91a28d03152c34048ed91da26ea487c395270923b62a9898311da16348e1890f0b5605c499489bf0de60e544a789b90a7a4e144de494f93060e541dc89bd228a54ec3698f6f129d470e4c188ed07720684ae38393129e46344dc91af8dde3dba8c4c54d09f541d62d581b3260d419e0528eb89edf1534b294ed3a49e1e12727c543246d1a7e0e1810f033e4b1a34ec69d0b7e1a7a6cac11b019931fe346942098f718042f14c778c125512639c65b1c1d1aae15386ab10a931be07e8e4e98d320dc897933498af521c28380a0909748cc90f41f183e218544254c4fa726087a5d2ce7904763dba597c1712c190f261cd86f707924922552d305111d28968f8924894370e54aa4494181ea46ba49fc2331fa524ee27696090dc717d437147db8afe11e21e4c7db0791062e597806518f631fc0c58aa506a6470a340c6ef09fd12f61a980648793059c17191888317019450d8a25031631ec82688410fe231fc1ca96210f3220d48bb91710abe492462b818707922e940b88941127e0e8495580d301ea55246398c4f27e64bfc63492e7029e54721e4cb2f031631ec83a904c831731ec50d8a25031631bcab08837225e0f249ae8b2e87930f245d281a1165d062e63b8b2f03161a0462b418b87922e9463b893b18d22cbc0d08c7b0b1a484c0a581510266166c1e68a1b144a24fc83385b31b2a20d404e909b1da612f40c58c72a0cf286c5128c7b128224fc25184af2b1a31cc0db9066879331ec50d8a2518ee2cbc1e48c57034e1a046378eb3ac965582340cc7b0b1a24ec6349213079a04cc92d8eb2879331ec50d8a2518ee2cbc49d8c69127e1a041e4813302a2052c3fc8c6f079a166c7598837225e06f404e84c91da74a64ac64eb398f6286c512858d127631a42a685b3095e59023fcc0a72ac241ec0de43c998ee1fe41e48c4e8ff305c449d8c6902a64212340c363189e0f240c791c0879331ec50d8a25165e31dc49d8c69242631bc06684b5014e55847668eb3106e130c35d86b50d7a04fc4048c731da23b4c76791f50cae179c34087f9079124ee50d8a2518f6551cb27879906ca2cbc63d8a1b144a21043f884b72cae4c3c6278c7b143628942c68837101244bc2a695f90dde31bc49d84fea61f01949879548acaf019450d8a25165e21043f88837225e04cc0a98c4f06960ec40de9655820e3a52b29c15309fd593e50d8a2510821fc40329621261f0e5463f5075906a426c82c8064943701945978c7f18f61634b2988410fe220dc89788350fbe593c627907518ae069c8d083910e4a4c3c50d5075a0ea31eab29c55318f624fc826926b0b6631dc2a18c692b0e31bc253933318e5593eaac8ba518f641d4b2756418c9a5902b28c1532bf141d683a8ba5238b05c40f291c4a0eb154c597858d128224fc0d0839318fe489482c918d2762571c37b88350f3631dc2a18c4f0b6622440a986ef18d24bfcafc84a30e7e13fc637869307aa129c83a8c72ac9f315c2268c7eac9b05c407381daaacb03d4852535b8dee1cfa9a6d35b0e692fb62a38beca3ef4ecc9a651418b2e029c0d091f7209d44863fd95648f0f0d4c8a041cd83421e1c89081cca6e313849b8564ba0f64d7218ec6c9063941563e99054a3ff0d3c8ff56498116410a1a3c7d7068d591e1a98167233f498c8cf91dca82300bca0856459f4609247ca5643ab963a02b20cd7118e54cce3269332a53715140b3929a8d4b166c3525247a48e069c3f2878d246155462c99550ac7f44bc931563d874e45ec60551d3a3a6468ab1dc04d081a01d49ba8636a13b015484e80d70ed61eb293ec46b24f944060209100ac7317f496b563782fa00ac03b54138c1e504ab1ac36905f158ce2a691acac631734823562f9e6a0a3479d5413a8261e0a878c03921e13c0630880551e0158b6308804f1e0137060938dc0827b213c429813d0eae01dab15c6111e0158a63a890d30f05589e79d8eb905163cd2b12c5d90d21588e14380ccac430b4c917561f87561fb48e891a2ac3b4b9c439561b8e2e44cab0cc6ef2c2f0d84aed561586ae4cbaa6ec1a10b1a5372a11d0a709fd4ac632683f51ae2508c95883d3239d50762c681a7014a5072632cc6503dd584e0f681e902e24aaa830c39306a64182b08c11f0a7146660d69198ac1b154cb06560f87d212b424b53f588564fd2b06c36503354f3e9e79302a6b316649ac560b8b1a02941688110ac1304ec91e5607872e48b2a2ad4551e8d5816170960384160caab00d4a10ac64902affc1b30b0557f609995f8a67b082c99e44ed8b2613b20bdc81b0ac605eaafdc3cd083957e63779524abd7034caf555f789fe04cc0de55f58b2604ec0df547d8ca6564a92ac4ad252d47d62cb80a728f9448e0b195ea9beb16040ed4de1829a46d262fc1a11bc10c368fa9274839f16641cb81a124aa4d546fa8c5f01fa0c3489181ceabe71e148979177106e1cec283926aabe3154c1b18198abdf05c40f28dd4abdb05c4af5c3a1255555662a9955898bf06841cb81c30f0a426c8bb8c5f0a320282af4c6ef232d044608885b2abcf0ec41a48198a337034c07e919b03c52e7e0d080a709522e7aaf2c4e70e655336a668a1aabc71b4ca874dbb8b2214fc6dd55e181ce) (ReplayFast.packedGroup 6 0x59c8d1835302664c1c4f091dd11390fbe45983b9116e22a437b83952a76472c451853d235e27821e2c8cf11760f140f488cd09d203541e2891d12120e541f744e989d223342578517073e3dba274c01b117600841e280f71b060ee476e855309d24ca445f870512163b842068e5489d30f140b1801b1176008407b8d81119a168c48e86f7117e242c1f485430a3647a4409883527e6155443143ef917e242c48b854327090f1645288bb119a47042578dab0b6620d40c39177078a274c4cd91710abe22fc4d583a127e6034cb0943c5895e36ac2d9883722b205c40d98553087e0f1444b89011346224c4e3853d1bb2258c1f786d309d2034cad644e986c6268c25785b31082203c41b912f106a061cb058945117e26b49f993030ac224cca2681c087df14f425785b310821fc441b91590c7220d40c384e91bfe1ccc39880390ac6157c38e871b0be2362c8cd93f309260fbc8fe48938772166c8d6961b20e90f162578dab0b6620dc8ac883522ee16ac2a9817126521bcc1dc87190e760e2cb0980d3117e0f148b8898b0b36578c8d643c5895e14f426a87191b5616cc41a91770e721a5c34a873b030e20e42a985a3076645c4474889312f637641f493f3129a47a42178363067e05a40b683c510fa13660998198878b0f0c1e2874b250220bc26c48cf919a12bc4758983119e2354605883522ee236438c9171118d23ae45f88cd130615142578dab0b5e20e48e888350b46005401180210036059c4d4807911d613541f491e90dee24024d4c1670a8a2fb409d89a923be0d4c4c54bed82ce2fb48d1897a914b22ec29d88bf12da2294472495f9d7a25d245fc4c91b212296452896b0b1a257c43148bb917614ec4b588bb0a76239445d853b1b2622fc1a9816713064cac4b84d93917614ec4668db912da150c2558dab12d616bc4afc83522ee25e4488d17312e922ee4668dab117624446c98901073e1bdc47e8719268e150c9824911917636ac466891112be274a7b7c3931345257e72292252a52150c41a8f6f1b7226aa488c8bb119a06846d59155238616cc41a909b209e268a45dc95f123a242437b8395117636e448585432396245a45dc8db1176260c0b38353265624424c1c3b9002a008c2a5859b235a260c983c59b1b0d257e4af95e0a60b23ac2a28db9117136f61a9932a938715148e9495f899a0ee40f28dab077a23344af89a311d2231c4cd8719260e20dc89791590e6a19d4a4e8479013a166c0de813b1315257e1dc81e51b5623344af949d1b7a19d49829307106e20e4897915923a2270ca98873511b21a0490d49c391aa270c2a2894ea60f3d1c7b753059b5623f46c989012a9e1c64a84495f83ca36ac04e92f712be23f4ade8900a5ef23547b7930111b1257e7a38837225e06f4099813b02721a044af95f92b7a270a4afd5bd12bd1a0609c868112c54bce2a185892761480e2c69202a59304cc369921ea287450c39a4dbd87720ef42cd8dbca58f097ca28508382e2420a927c38d294d48de9899262a43f16648e6878f1106463a8f8c1e526c523d638f88f49fff13340618ffea38f132434795dca10314f48404681877204cc09d8681138d470e25589bd1359364e25589bd11d514ee6c9853b1345364e6c9853b1326231c2a2839b270a266a8ccc835285d462e0838df0a2af5724ab547058aa61c140cd4d938a7623346c988a91346264c2578dab228b4bdc92450cd8a06209279fc3091e7d364e466853b1b2536ae6d588f90b32272a6d5c58b2385364e4cd89931b2626046dc897b0a8612ac6d54d93932643344c985431b2625ea866c4a71b57162c38f89a307364d224dfc94d26ca268a4ddc71f0b324cd48e6873500620204059875b272114ee4dd89bf0a76272c550879b112245cc4e749bb8a7626ec1b485dd00460e3446882f9139e1c946d581e511f222bc9b2895706c6272c2cc917322b6458c44488910da60d4489787f112524734a4a81332c0624f26d5c9cf02e223e49b2895706c6462c09989cb22e64c944444da58dbe456a597c1e5165d26fe489853b919a14ec8668da5122e233429d90cd1b4a274c1c788cd0a7643346d289bf1b5536966d2816b228936966d29251123936962c593ed0b66242c2518da4a28b162c38f838f035a471c8ab91990f26426c3f09159106a0dc41b98735231e41342d986c10602196c14685ef094e21ae372886b0d05433629d89bb119a22ec0d690cd0b163dbca3c88349edf4fb47b785b2a19b26ec46a4f6f9192128c6c848f5894e4bcc41a954e8a7726ec46683b9228a162c47a88d9072222e48af86d324924e14444853b0a7a44bc46790cd234123d62c5871f06d21774011855305f223d441a8837108245dc89791590fe21cd439992490da63dbc4e392c912c60d8c480838d0b164cd48d091bb075a0a640998351128a0cac10589329edf0ee427f94d7120123d62c5871f077241348f887850f1e1f7c8bb88830e660e3492486d3138e3dbc47a918112c547c62a988f50b164fb42d5817126521bcc38f83b9234216cc75e81330946487c1c891f0a43f36944d651f182e2456c8b286d3069213fc0cb81e513c123d62c583b9120223d48ad86d31ede54ec471514593a6492444791ab228a470e2c688fca28b16cc4dfc8cd0956128c6c889aa937b133c6c849bb937656dc4e949bbab7a)) (q (ReplayFast.packedGroup 6 0xc640f886c11aad2fb61458081125637a2524cd591c4a24ac6f249b19c3637dc524828b173e26c43cc4b9f84a2357a524c4e702661474295819909b6386c6af896d04a22a5a4dec2bb013526c604081f70bf60a1c2fa83b503e6137c26e8d9f1c7e0c6432e8e1304e61b043da88470c1a31fa4d7c3331bd126ae85a9390935310fc96549a7a1a6530a4d2d4c30476438a4c0c4db09c214ac28e815f033125d626d84e129bd18d63048714846f17b411b863492e7103c31b45fb8c3217ea4b8c4e708a231b23fbc40d0fed17ee26f84dd0bf649c24b7c04d020201d24b6cd9f02fa357a4b1c6152836257ea6c869a928b0154245941b0f5a1dac06c493f8816112c50b8651149124f67ee8ec305263eea49cd0bb289e46b249bc1d1106924ce9078df91e220c2c792492b8cba1abc85f827286ef0de41bb4887aa4e16d2288c397110d142e288850a8fef00bc3fb4929805e55da2eac53d0ba922762ca889c92471664a9849138b124c42488c5412c110f1e2f883c6920b0a54a0049038b1242021e5c5f9079502261468088860f0c1c6e048eb822e557a276c54109d923962fa90f091b31634abd443d8546354204cc099087923462cd9102919f168ca2e48cda8a6314a465c0c3297d0f2e01d83ca91934c7c550487f8b2e21fc2b0855f29624d7243fc597014e115c962880b0ac621fc39a48bfa79e218a45dc1a1292522ce0b581cc91570f541e8859c8e93166ca7f42418bea1d2211fc23f0482418c12982511d05090611f8e7f1f2a09547d1423f847e090411d823d1d2d090611f8e8704863f4a11fc239048208fc74748a5915622949ef823904823de2455c8ab2c8a09141268f9c91573db47b582531ee122961188237127d17ce2f99404914712bca0e489d89524fd244cc3031e7d225e07382ca912b094c31848938a66564a3d8c53d0f6120860af80250fdb05cc83e41bf8b26028c0a081be8e37082c1af82608e0b0d7c0cc40c9802a008406488c7130223a4454914f12f51a068d6832309f5175609d89388b5b05c48f8453b895e582a274c3e929d10f162c88da48197032c4e780cb1326032c47c80cb078a244c92b879b112245cc4e543c5819614ec1e284e912e622bc4e78dab13960e5438c91732a76458c444889112ae0d448ac87f1125254c4a4a8675296a24f21f8c3f1076113a60658992878b032c4c9853b01960f1427481e511a256f44e544e9abc225ca1f8c8210fd90f164e780cb919a0f1406584e90baa162425383f10b5a268c4de89ad0a86471446c8901240a1a048e945ad8a7625e21f8c8cd078a032c27485d50b1214ec1f885ad137a25b49f6883522ee24422d6c53b12d50fc61e280cb09d2175446684a70b1210ac38d86f728661bdc38d84a70b1203e42d683f1036657841d087048b5b1c6c2d6854307d2129c2c485a30b5e4d1c41a88390ab6061c6e2874501a6448a2d6d1c5137a23221f8c6f70b4615140b383530b5e4d1c2d68835107221042ad87d323a21fc48f4834523460ebc1f483f1298600ac11d87a68e37129c0d995e107160e54382c589077207942d988e9118e20dc41c854517d218e48e881830a4a14dc4a6870513165864377892309fe04cc40c470582ce151409d84ed23ba311440c86d3069225ec88289228bb71254a9b4515894e162428385150b5e49fc20b45d58baa26f44d345d5936a14ec4b788cd137a26944c0854307d2168c9f58839238a232c0b38dab0dee0e54a73934889d3032c1e288cd137a13a4486890b0a8650bc41a9177123a24248b9891689d323341e280cb137a168c274897b1302268c1f4854302d60e7c37b942f106a426c8f4855d24d113a61e280cb137a269c27489b5135a16242a185af106a426c82c890089d30f1406589bd134e13a44d28589186913a64de89a71aa50fbe129824d1ce90ece2a18781030e4662065c3c50a762334010801b07de0ecc07b80cb0d2623342578803121a245c48e87190a35032e0658917136216245cf88fc8197032c48e89b5095e4b04aa78835126e0e4c47440cb8baa1c6472085db0b9e243448284e90196240c348867f01523ac22eac4af01aa243448289170b12247438c851b0d2613a448193f5101621fc920451b8b1210ac9f28c5d0e7220d428385ae89d309dc164838b25b6223c8d58ebc87670f1427483b31335145e1d08453ac2642921d9c3c507de145c27488cd095e0ecc4e98895136210ac2c485b3106a20dc420917710121fc437b839522e21cfcb1087210e461a5c49583a10c9e114c7b0903b09a226bc0f64453a51217ac2f384528a2f14ec4ba84e9919a14ec1f784e90b1612bc1dc83bb0baa006c2d98835106e061c8bb88090a2e26044d192db27ea1c6462e838b00ca1a4c13b82c9058a034c1168dc50c9e1c6c4bd4517919a14ec1f784e90b1612bc2d98835030e20e48e88837101245dc1dc83bb0a364fd428b92f70e0a059c1a9931123be24cc4d6864f0e37153c2114705895e15562c593010b65145e46684af02e257ac6e2936d0d260e848b985168a3745cc4da45178baa006c4a289ad04ee26bc11682c489d3162c4b7895f106e44bc404915911ca0ee405391f526ba06f42b181330e661b4c27390b712e10fbe45588cd116e22a425385890b6620d48bb917311650f161e288bb11520fbc44c854511660ee4a43883923a2) (q (ReplayFast.packedGroup 6 0x9be137832b1b9d0c1e26f84e104ee0c1c73e432b848e357a183c1fb09be137413d8c7b055909be6af830700a637dc13782751b3e094412a8031013a38ec7218e1b1c6e0c4c15882e71c26363c71681f5024e01fc02683b509ce1d043fa8858860f0c846af82511c350b9e2bb84db0ad24b2c85c841b08fd09d60fd84df09ba199c30285e284df187c6af82551c6d01560298df705720152104c70b06590156137803300aa08246e7828705f608c4100879f0f7e363c11cc0fd05b1082602982391bed01560298df7047209bc019820900aa08c46e7405585f6373c6c7805501fa01fc14a82010f3a1e8c3b2876100ca035c89690ee84df014c6fb82b704de0c4c0298df70566384c714833d1bd109be1048e1a84730acc6f4420980a637dc15980531bee0adc6f483371c5107c614a8dce80a7014c0fe81f104ea188c104834904720cbc198828b05f6373c1378e3a847307c4104823905ce014a13ac2090472014c0f8827505cf0c6c28e83490a521acc38a4275813a08241a4828b04da0cbc152870704c622943cc426f897a43fc639420980a6082470d83131b9d082602981f1051609b417d857b0af208243da87a1281208c4a828385057a37a2104c0530516020426f84e1041100ce01980311b2d08e66cf81f10516020401882391c6638ec085865b089e02cc3b186b10e9a38dc2f3868284731ab40f8405380a6384a0f8c0531c2609bc0f88313051602046f48e3f1c3608e44958d5e84df373c0f882fb00a609d413782311bd109be17d828b0102137c270940904de1e7213ac28b0102385c6f18dc71a2608c45ca426fa16a0826b1a826e83e3367c029828b01020bec0188e1303e20c4c18b8e3f1b9e390c68985f727a907c60298e1305f607c4104828b010238fc70d8dcf1a2643fc25e42098636390a0f8c1f904da137c26e84db041209d471b861f04b617fc0f888490bc638b49658689214d09d6369832e84131b4c294851d24ed07fe30785e91129014e6cf805300660a2c04081f305f6049c0ff8d130f6a1ee43d08201041208bc12482310b7a1d2c0258de91bce38da0ffc30700a609d41b6836b06de0da4019812703fe09b404e8de9054a0b9a183c05303fe09d41b582e10516020417d84df09ba0d2412284bd06561e743d2879f216a20cc3df8d13060e07e49c882730caa16e42df84d3057a393430085e30c3e18c472544d383f2392472386230663137c26e929c860f02041458d13066637cc6f6830701fa0b046c4430785160b62029cdcf04ea0dac183833100a5120e0ec81e680a726bc0294481a51a0092183c053135e02041458d130f721a4c13a836b060e085c10a84810c3e09b404e8e370556094c6f8810b0d7638ca240c1f7010209b40f9809d0af615dc26f84dd09b613842f188490d12538c6cf8e291c5a00c409383b50e96012c4de8024860f0c1c1458b9f0f310c1e117918b1abd014e1458081060e014c1b6865d1a261ed43dc8e1b0ec20a2c040826d03e6027426d832104b2367c7218031024e120471692cb214e10fc15580b308d2042c71944818d820ed42fa874b108e1834241436d84ea0dac198ce29057a38fa029c30704ea0dac1b6836f06d2014c6cb41bb8f761f9c34c40539b92374c0188d4104460a2c04084d3057a0aec6ed8d850cba344c07e87b90f761d843b587e721de06ec1d181c901ae036c0258053091e570c4148dd70fb2183cab18698860f373c13a836b06de0da46cf81271bd200c41458081060e344c3da87472986357a183ce2903ee09b404e84df09ba38fc1738217055619842fd85e31c6e183411e808107460b040e48d8f01fa4272173ce3f1c520a2c04081f300ca0e8c16081c91b1e03f402a83ab01ae1fa43b4917700161cf44a142758516020417382751b9e386c1908d9f060e390a13ac28b01020bec0198275024e367a13ac59f292e09d2173c28b010209b40f9809d05f615ec2bb84dd09c212042e0879d097a1d6c01881270b760b9c2e285c306660cc413a87b50016012c6f481f90c460afc116809b057a00941088dd28eb7120419983311b320af46d145c1a16a09ba240c4811c7d0c1e18385bb8f9a1edc13744818516020468987b5216a1ef42e0875b0902367a25ec033048a0802240c7cb0f420a2c04081f305f600c409382e706660cc42dd85c50412002c02584bd045e120225ed0e5097a36146df82bb1ba51d6e14580811a2642d43de85c11c6e186612982d68b83367c040828b1a261ed442887cb0f420d2417081f305f600c409382e706660d442dd85c50b82081c005804b0c621864a018dd68c3338dc25ec48104b637a2240cde71bd107c61df809d0bfe37dc2bb84db0ad20a2c25e848103e218646b584510eb60874636804309ce351a3adc09d0555186604e8df705160aac04e8569077e15dc24084db043a1e6402182511b3a25c471141f1897a37dc14580350102357c08381f11c461144639875b016507c66fb820b1abe0a2c26d852b0a3a07c409984e702fa066455141f19bee17fc12d8d5f045e17d401a83b503ee137c26e81f10c32178c32a8de9020e0a2c040804f1c1e4ff43da875506a601ca25ecdf7051617d41da808103ee136c295851d0bf626c4117825b041629240f8813309ce066425e8aa283e3096c1178df70516020471f865d1a261eec5f68d471a9e) (ReplayFast.packedGroup 6 0x10e421b80bf0d22173430082f50d99219603088651523193c9da4865898e03a46b5817f00c2247c432834924862a7c09090410d524c249ce849d08720e2c2b580411b0e376c64e8cb9196e56f4557491fa68a0482432cd1f00c10fee327826280c305fc92183fb0d52131c0748a9f06ce35ac984920710ca43ac03086b7047e311c48f8bfb15220d4c21c8f7f201e3bc47d09011004e17b46a44c4786ce24cc6e393f128b52a7e0ab803d024101860fb806104350fee921817f01d21adc356886507fa0fec1b3822d047e2fe454a8b0f1836371c9b9417fa486375c6f180e91ad6131c0908de50d524c2424e920710ca15ac29083fd0e0e1c449d6815b1266376c0bf81fb26163704851417f8d860a9c6258799153e2c7c623817f1891379601f95729bc7193c6eb4ddb966a2aa46478c95191a53ac6494a5d9b8e29726ebc4c728d9374e25893ea9b93560c9354a5d980a2a445fc8b0b14ba30026e0c3a11b81371e1a5834f152901860748121017e4c2c9cf8060993b0eac3f791ab2b0645fc2d98c9d096232926e0c6a92739205635480e9098e1274432857f102936fe2b7838697fb136c9cd94ec97f730045fd84b117f936e66e582c29b57013c30893769b4f53bc0904d6b877a35aa6d2c56b0ade026a6d1c28b1f89367612d8d998c3e52e26cbcd590589364e3b587c28b731da43b687a10fce081c2dbc5b70b721a6a6c8cf2b1e6a0a2479d449987760ef424c80ca9b13097c3d94d8587760ef406584c725a1360e04782849b0319345554d739efa3efc1448fce9ad70eec24d80ca9ab31aa40658c329aaf007c6b9407b8b4601ea6a9cd531dce095472b4d53847a08ec72f493d927a354c6ab828b1da1355e7e38d5385320a347604d51803a0044067449b898e126a6a7c019001a057a6a3d2e703bd350686986ae98f7050c09c8ae898e748943c2461ba232186c4524c5d803a00440634c53801e4f12605c01d27b52e4e5fb8b9323b244245cf4b9397262fde7a28f4105fa0c0417f8f5d1e56513c7854bed86fe4d9c1c24b9f9e8a3cac1848f0a972b22043c681bc97272e4cad090a900220c6a5c9c0432892087e2e6821e861740047c18b9306160c2480e91091e392e4e8008f8305fa3fda4d8c1cd1362300a5c8c2eb0da12e362cd854b23592a8e551824b04a23de2551cfd3048e3e023d5c5ef0f5507360e68b99171a2bc4524ca49173929661c6918106d65522524c1a70b16168438f86f7073602848a293852be6222428185430a7a473499a882517222e5c099844324262e4a4dec39b270926ee170877b8fc206723a6c447137507360e481cc8b7f1a0c3a6877a839b16fc0e68b0d1632162c9538b1c839b07346068c1b0b7b0e6482c87930fc2067417091590b32449409989bd225907360d08a8f182206842cc816b0e3e0e6455081cd0f2604cc3f0915906e20b8452485bd231e2a5436983630651292689589bda8ca463a2dfc5bf18022fdc2c592a7180916fe4de85bf161926f6ae3915d180d26c658d8b9b2b8e3072041c59b010521e62a88878935f486c39a471d8b1a524ca4a960b033e26ba32cc71d0cb21cd24d7c0d3250526a61b28943259d25c60cc8943832605c40f44895906e558242ec3ad0fd21fbc42cd1772356315a1d3d23b074d1f6692e94928f9b0d7c19447cb8b1a496c82647bb8122445a3dbc5290cd6473a3d2c5991ec50c6e18d91e48ec71d8c082810d1ca91d8e73281031db11d862f6824f20891d6e121802928c1191e2a585388c630a340808089266e0b62306d59d1e8117ee0fc81fb058917de00692c28beb1a3c061847e8b8b003c95445c18b82455a2e1d5090b5d17060c786cc8b7f457457845bd835a52aa2ddc58d10c5167e2a28353071a4f821a0c5e70cae0d0431844d3831e4a1a25ec5990e2e15b4897915903824a8c399444b869640021dac0432ae50db61698fce86d71f7c3f4433184863f6a183cfa51faa08ec74c42e78b22456a13acda7014109be1d092ea84731c941c882098756459452c87ee84031c4413041f18e3e069ca4c837280ab076408c81e880a70d849ee403380aa09bc13a81f100a637dc26f84e1006608a410090c305f20822100c2770f31015610080550a4e14a4314803384de07c413a803300a637dc33381fb09ba137c2f18601065e02741b083070f31080613a87070e220cba019c26f05ce01540198e3b047208042288e2c8473136c100843f089e0cc471942019f1a195c71f403384de07c413a809d055a0bec01982e704021e7c3df80531bee08e43cc93bb1b1d0cc62fe8f2c85cf09d46e741f183e209d602a80531bee149c29482e704ea0cc41b5836c866309d4173826f00aa014c6fb85270a520dac198427585ce09bc02a80531bee09d43cc829f0663136c71d8e3f1c6e195c30785e70c62213c42183310d0626a471642758a4e14a4143836d214e367c71b82751c5a00c431482b11abe363c083963a86db0a6471d436ba74609d2173c09d06d60b9c137805506d90dbe2f8833086db38ec6af8d9f1c7e38b414c8107005217c4228833110b6217485587550ec2216405980b7000a04ec039436b84de014c6fb81fb013a15dc26f84dd0ad2199c13a829f0c7e191c35c90a708f6357c7168e330816112c610426f84de08ec6af426f84de37a2198c65708a21a0a195c5f10d05)))) (q (q (ReplayFast.packedGroup 6 0x27845b68c790bdf029416894a68b7f228c03241458bde0dcc1b8865b0b7e0512435ca9102222ee43ba886b0aaa348c0d3858d1a1e0d8c69389e116da34ec4a08d311d7a20d441b88410fbe44bc8ac87f106e246848a3962105c204cc369960318792db60d3858d22e24514af9889103861fc45b64d27899a030c0f281249a1f2f4c2aa8d23034e163465a8cb31a1e4514af9885d13c2042c0e1486b8aaa348c14381a70b1a34146839365249222243f09159033a0dcc893873505ca196c2f7886a914731244a089e1114633ea3bac1110eea2ee268fc56d0afa11ea66ac2b902411dd66928cd50eea16f468f4d25978a49346834d2387360e346834d0f818613343478c650c9e0d946d386be99ab34ec9268bdc97732ee40888ca9a4a6167c6834bb995920444574838d034e16345488725249a08e48b891452be62a1c1a88889112246840e189410fc21fc40188adf06e60eb4257808129352dd60d3949291e3527c19445558e4a1c7c69d41a9895e16ba088ca91035204445a588f1160206cc0b891c507422d640f189e101ea2dd42578b810aaa2dfa478cb5911e227841c98b81244a4b0441a8b752a8e10c48768b6291e327145ac88f1099a13045c08b751772489459e883525fe2dfc2c5871927da39045b180d30c9a4c8cac980c121e52ee60b586f7269d044608881a917722a425e6c6970f552ee666e8bcd1772330c62489e119b60e548b99385111e150c8d58ccb1d7a41a466a4c49899a49125e6c1a1151e336a4e2c0bb086a06dc070952c822306a46248110931303d406583a113124b9497349b78d0a56a24c4c68f130b03149fd41118b1a2a440888775036605c48e091c50742584c4f080f50196261497f89890b6612bc4db869e93134bfc0658171036626244e2869e931321043f8883522ee47144f09173072a5884a4a8988943719d4a5a49899876261e687818a930b03d48e289e10b1a262425785b3108226144c387f1196a0d2c1d84989995234c4a9d8d2e930f47144f082d105a603d406981710aa616345488835106e061c897898518f234c461e868f095e0d9432794ef0eee346494b856109b207024c2c8410fe220d48bb9173143632ca3bac58d17ba2ebc5ef917306c60e5438c91631112223c9c2835122b246ac2a18b970b662f3432784a311261dd2088c179130e262c4c28989178a341468381b302e247048e283a12c26278406980f519f6044464992ff0d3f09bc09fc14f2be10446257954f106a125434b86951082203c41b9159225e061c38c858d2a1e1cd436b86dd0f56171ca4980a50ea215840de869f02224a5c249813f059e5612679c4c928f932963f487ef0fa646ac90b926a975f2f7c5d7953b17b918d62ff863498932a440d48ca5072641643c9912f1a3e4bfc1b181a10b1a20f46248cf3292a0eac0e189e106a2027426080cb1a46193c135932304ce08449cc4d239876317c61e4c4984ee312268fc1a12b8e32d45478cb2994b06846524cf3a642062a652cd07151e3412632cfff21a2232a624c68f23620aaa250c4a1019523ce897915903861cd404e94268eef1324a3546898d1209ec15541a9989231940d48cdb198656f466e41a983522a420d5c0c326f506a62a281a916fe2d64a43883522ee45cc5c041a9835206cc0b385450b1a3d1c41b883922b247440d583a117d21ddc6838353030a23cc0d983a117d205d40bb89c5138e2fba64ec0e72646306605d923e97df193c47783610da609ac39982110e2e4ad2479c1b307422fa40ba81770a6a14944e289c7187a4a6c03889e11a32039c5f7477782ea05dc29a85251e8e20e48e8883722b220d48bb858d22e61ddc60c952f11df14dc29296168eef262c4c381670a8a0d5494d818513c201c40738bef19d106ae6828bfb1a7506a60b3854505f6327447788f316fe2d64580948706a60e4c9328835245606148ed909b005606a40d594cf028e01343bb4c9d9e8e20d484d9177193a32946798bde9a1f1a3ca5a4cf39e8e20d484d90591a0d3296a949173178932765ee90591a0931b623582ac98cb29d45738abb0b1a31940d983a117d214dc5748ac9072a1c648b99163270a22241a4854322b21dd45684c6594ea2b242c681e7150e41641c981a129ba1e4c84d912f106a070caa7809d0946042c09289e0989703d41644c4998922cf45bf8b592a762e02624cc491e8e20e48e8883522ee56bc6598c9322e632d2624cae7155a2b24a9d8ae898570e541a9854518552fee1a98bfa8f931c8411d87c90d5d2fee1ca854507562fec9254c47814a06f249cc54522e20d4c49c81671116223c8e891ab030a04342da4c2b92720ebc5fdc55729a92a465488cf297a70d2c1c693e12376142428390550fd12db608583ac95b331fca5a4a9195223294693953b1a492a466938d251a461bdc1ca8a91270a217438c89e10a860b4416991651a1e31b461583490ca635fa548ca911a4d2a7e38f8a58952354ec6528a9117a656f4aac8ad895232a445b648798c9a21e2548cd231a4e317c6924939a2e20d4c8944411a8ea2194282841090cb51d475d90768d03219485d8680923f4ecc1354865a76624e48f28500887331941e5417f8b560bd417894a30d9e57fa030c4c701d2490c0bf8061153e247c4328a910d5210e224ecee3061e3b5a21cc0e9098e04846b59309093a) (ReplayFast.packedGroup 6 0x2ac2396c17b1eda0e5437b95bd1dc62abc28491ca82f705ec5778d3d197613a61ab937282f705ec7198ee302ce2aca0bdccb915da1cb447640999db20e840d9817b013213a22fdc64f0d62191431d87071bce17ec84582c5172245b2274c1ed02c61bdc1ca84e904ee4dac17083852b461c5c1a491d722e113a61ca859310f613a44f1818b15d60b4472b44e9aaba47241f883510c9e54044ec4099813205ea1e0c5d507824caa1acc64f213902660738ed902ea05dc1d081b30b56164c1ca80991b8221ec1ac909d07e22a6c7238aea87e314dc292915b23920f06369953c86b31bdc2d2853502c614942c984d5274e23bc56986d322b62bac5708ad509d2413204cc3950dee35ac29581630b26138c25184cf098e133435a8ad30b3a0b2c16495d1044602642c1871722e24d1c444888b22b247443eb894f068a2bac5f78a9882f705ec1ac83a108a603d406580d303da3b640ba85350a4a138c1f8898904ee4dac0fe95a325ce0c4c1ee82a50cea0104ac88f63135e0f047a943f182c61e1c1f8835315da2794571853b154d0fc61f88aef265634f23c3c163214623bc369878713ca0b445534359874205ec22980f501963b640ba84a30d6a1af435d85fb25ce0f740b18593180241d4851835907e22bbc69e910714c530061b0821104d50f7613b8215054d05ee76c83a1036616ac7b080e72bc235ac1ee8dc12102058c6e1817b20ea428c1f8417b8a6a14949d388ef0da63b5c0bd95131801428e83a90a12656530455350a198fa0b34620509d8d6254626e1cdc31fb10fc61d883f10fde2bb48d5853d290d41d61a983511539370e83a83491b8541d60b19075059a0d641b09004a1030e849b581fd1c490f767b0852b09c6128c26784c7099a1ad435e86bb0236167416582c904ee02642c187171dae14dc29581630a4a138c36988ef0e2a3e3c1a485c907ba41d414d831f06b20b3489e8fd686b32a741ac8c40a0eb2a9c1ac8c7ca0d7117c06648f1834e1c941c888f123410e0637b8380a0c704cc95b48f1826623c2830cba7298a31f2827ccb91af22f8a822cc871eda3382808c2c9059609e499d500f94c2482c5f150019eda2ec276ec16706a63b748cf932b072a33827ffc69326293c961ca8e569b7b3c945f18dbd151928961698a249277488c192417b8b2605ea30bc5a509aa059c2a086f7129e1df48f4839506a61f4cab186170f0e0d0c360877f0c7245dc2c98f6d127645c25f3c7e90ac62f9a43dc3951db905ee43d817b09d93aee0a18eba8dc7413441b86390a7a1b8a7facf6d196d1b8e43786e324793f4e0d983a120d53e9607a95ec9f474bfc0b8869f83661a7a503c3c5145922be8aa8a06915b05c497f88af115a458caf692e706a2395450e4f6b872a3dac0d09061231a2baa71fd5bd22aa38fc7784fa186a22e6a7cec55324213e567b68c889f1b0d448b14f81a6ca32da226c44d17c249448264e2999c6591c5774e239c46413441a883722ee44bc7149249157d38a69318e2886230c4452d4f7f99c634f491b8aee8ed71dac06b4f7983f207dc1304f718b261b7caaa93169ec734b45778f631a393dbe5d98f6d82863cfa4a7c541129d3dae1ca8edd15153d8e0b3835324cd29feade8a7e92771c8c49d4e2584ee06cc07391c507423b6482d82c3070a0b240bb8e250c46422a7b0cd3d0a7a413441a88392136474482c894f17ca47145774f3f869656e2796c1a11e5a0e5c8c68a8f196d3cb67078cb89e4b068470783932aa22bb2778ca89151a243c5454ee39dc62acc5588aaf1dcf0e54a0c4ee386a63b74995839519713b868998aee9dbb04ec2a08df898031cb4600854115d530063968d3d15d60e54600472d8e322bb44d7872d0f0d3b660d983a117d13b5e2c9915b0e6622048d5881f209a13b457647738ee64852760d04d106e456440485931cea1fe48fa85632bc93aee36f87a49d630d448964e87875a1fac8ac87e90fbe1c7c90083730e6a1b6c32d90a090cf44bc3f088669d070b349174e7fa976507a73ec393034217ba73ac4b5014e362a202c3e9094a101272fcdc320161aec35e9009200e0d0630783409caf14f452d4e55829e1c12726d05b05e9392e22f846d0b0539261538de50555100600c816f0801391e1a8917e9c830d2c5574e239c462baa549c35306a22a4a54cc351153138fe29e85411511300609d8df890cf45646f9474d86a21d3219ecff51f3e0cf480047cf9f9e3f5419b8f968e9b0d2c600431185161d32171c2e310ce0c443e785090a0e41521b5c34b06d507360e68b9a9c67050c9c04e299b7a337a712d30b1ac9388eb238cde9c2f03a493c49af827615042c991a30efe44bc8ac89ae9c27571c5574e0f872646326dec1671b7937e61a9961e9be70674adf91cc9bdb1a3c35f4de98d2641b40324de3835e071a6edc1a7249d345e13b92ff06be345a6ebc3532259369eade8d389a9356f469c859f19b910de21b86729a634ee41534d2f82e6066a451cbdb114634da693c88f235655823bdc77b1111244e4898c3c9a4704e43fc4d19a2b244bcb004d1784164a7ca574d0f834e52825dccd1922aa345a451d1551a7121ae80482971ef91dd6194921d0555170e2c5871f0b850dae1c682e307520dac1b845bf821616ca2aac72516d90446088877517722a4443585bf071a069c2c685551892)) (q (ReplayFast.packedGroup 6 0x17bc7b88c4d088a22248b94445834e1f84a3b88f2878b164c65c8ce102861b7c82891a10a12141c82a878485c7164c26a82e31a7a337c65b8a5f0b4a069c3928391028607947ce834923021f543f187e50a12206c3c68829247a31240e284451a510b8e0b8855309c60b8c1e283911ee228b40f280e703b604746f18194878b0f1464342e38b2632e46708a6102861b7c0f28f9d06920b8a19ad12f117d0c46188836d01320cd4826883522ee139432f9249209a21043f8809906c60e54b109495181e21ec0c5465f9dce0cd2272c335209a20d48bb83630aa63b9c924920b146d0cd62728cdf0b26272c4e4955914be0e4439281a70bde49248b1818b11120d448978c3f2342454c9ae8133013a34a4347833489cb164c3ec887d119a3b4c2c98391034e17bc8d09153037e027c09b8391034e1c642d2859309aa1bdc924915b2392222444586d50db613941a887e122b22094492892706e6248c32f8720919b0e441b185530c9e23343c2878f22ee220c4ec48cd86c622fe924915b11121b4c209487d86c64724aae835105a2303462a887b8c9e35fa3ecc593074f0e9c1b1924922b62224369876fa25e104e3f088f0874f556451a431181320db41d3831119c6069c4e8855306c6274c9058a631cea34b41c6853d0b26250469a84af0b5e362c41b809d014a44bc0c591a10d1e04cc19a8c4306a20b4cb1e433586c605c42a9864f1caa082c97a82a904c609e415882af25750c4629e9487106e44bc04c859309aa104c37183110a7a521c42087f1106e456489788350fbe20e42d0859309aa2884608892d126250e40d38b752342454c8c791bb071a067439a83730cb206fc09b809f0daa1b6c19a8721a7220fcc3da46e382e2079407381db241a4ada209c53d01320d8c0b885530b261354597864f1caa0c4413386e301a603d4065841325cd1b8e04c84d50b2614f459786e30621104e29e9487106a1f7c0b881af029204c4a8e82e108260e340ce44138a7a521c42087f1106e45648978835030e335c66784132bcd1b8e0b885531caa14f4a438837225e164c390838d12ee1b8a390c64f0a7a521c42087f1106e44bc1b181710b2652543b781c10e424b7a3b7c1710e4704ccaf84721a39a1fe40de8c5919a60274105868f04c60abc15446e382e20e2c1c6905b03c625e4b0e819f23de4bd2188d487106e456489788350fbe168451c81a70e3e454c1c68373104e0c4439a43a786da34f467080992ab229840d3838d0b261b8c620835105a61f641d380a7013e3a1a371c0990c9e556453081a706c6164c2f78d7f18f90db643d809906da1dbc43e8ee7117e02647d2904d10821fc441a9177013205c42a985930dee0e547b691712c421cfc4ae8cad12b21c8c3908c030d2e0d9426c86e2917f3db4517487d90fa3fd445f8395135d22feaf68fa501a60d9432785530b26138ca9d915b22e655744a88cab12aa1b4c36a8889111a0b4438a9159102614cc49188ad193e33cc82988cd2b2522b625683e9252e583ca3a842d179921f65038a5e8edf22b45f38c01182e310c1698cbb0286164caf68fa501a634d43b784af1a5a21f445f83bf0c2e19342648420982f193c1b28cbb028614f42a985932bda3e940698d35095e16bc6ff887d106a20dc36983bf030e44bc38a923120a615849f98616980314f4719948710821fc46008a21180930062a9864f06ca14f4a4388410fe220dc8ac912f106a061c71981710b2657b47d280d3195e12bc760871d194e31443478bef0c2e4a5c209856123de579a5f7d4ef0eed104e2578593252e15842af8d8b03821ccc08384e708252f9e5318e33146122b65308be71f4a22b46994be7997234f41a58c4105a63aeca6948ad86ca193c69e8cb92bda034c1a58dd91d76141429f87eb102251d468d93531a56132463e868f219e09a21b6c87b01320db47d288ac95a70e54a538be707592766050927324e922b606583630aa62abc4ec88ad209a20d442091770fe245cc0c58395292a3a0c50f49d9abda03c41d092ff02e216ac9b582771fa64b94175857925ce51640a7821507ba305c6cb48ad87420d8c4568a5f187e54041a883951fa122b62a98719115a5404aae436d9f4a27642c9836d0a7a2b4c97f95ed01a614ec5318d2d1a6a310c169876e8a77034c0659487106e456429d83a11fa64b9438b92e70e6a19d41ee4ad381962aba1b6c0cb06c6154c0e4900f155e31041a8836c93b325044ec4a2186a248224ecc0cb25fe05c4af680d301e203b44c489d90a7a2abc29d80cb13a23e8a29dd48710821fc429d835107620b4ca81453b94421e6429d8c36955f4bfc1b181b302e2154c3278e5504ce09ba4ecc0cb139a04fc01249afa39250643a6494f9972391c602487ba38a0262396c63726ea000230bcd1d194238cc68d45418e323e320bdc64d0a9e35c204cc0990c2e05ec3968e2282f715040bd8aee8a8315047bf853d290e38cc41b963f191515065768d3d197233842a0957e8f0f0274a4e46178132185a1f9c00b108e05b41f987448c2f185c71185930e32456cade91730da6458c444888f069244bc3f091ab209a23c455e46179c52164c76e8ac115da069c38f838d0a7a521c8bf8a5b106a20dc1a490750fbe44bc8ac8373266a37cc145820b154d05ee5598e3315d9026604c817b1eda1cb44ae89590c2e) (q (ReplayFast.packedGroup 6 0xe8476c8d6b10fa058c29a853702ee24b4559834b12620d9c54e89150dce1bac61982c904ee26e45534931a74e1f9456b88371a322a9c83686930d520ecc571492d9e8e20dc68c961518a209dc16482c31b964e9c6288ca120da1a4c35483b3195d245e65384e915b91e6646c8d3d1a5647143cc467782964bba055c0ab0ced1e6665c8aed02720d5c4e689cf0a96039c1d08ed90a6a14dc0bb879906ce245436986e70dd61e9461987eb05920ec413b90a0922b152c84e87148f3304e432793a71a36151c5f881830ac61dfc89791591a321e940de873518fa1b4c04e867504ee1c5415482590585126e69c8cb5238a2ba463d882886b324b43778925122a24c449286ef0a96039c1d08ed91ad6058c29a853702ee23bc84083590e2a0d2424d8aef153a245c553449b9e8e151450688371072210409991d10fe246d427f8185076215ac853849b0f3234641668c428f331e6463a8255048e01c42538f91099e31aa498c9b515ba3d1c1a988410fe23b6484083b111de31c41668c30922b34f46958aed06a6273c76c908111de31f48508914925b113469d89c71a7255645748f47106e34648408c78924f2ab45e98aba924b05c40f28153256d245e16689159a32534a1e9c3d309fd240e12c87149037026421f881b089923ce90992c909f1206e45f84cd0982491440d87d991e223cc41481390fb123ce5608bd3156523c66708d3d153e32e240dd5f90dde04cc27c881b105216345608ae315ae468483d93ec9037206c57648cd8c9a523a45fc0e7074235ac955905b02ee327443ec1f903f60b0a43dcb930e16512c8da487194b232c2414c9c31e8d206e0998ce11a36151c1c68df88fcb16347a3926b0a862b5a3f1c1330da654923ecc59f19151cc625181208e43032c2d581f9023e4482382c133027257e43a48961004911360888d38842304cc8924203ab1601820e6c93b064d02661018099039a08446bc8f2c8623133cac942119ede3b9c80041cd839a026410893c704060c440d0844d231a337a188d1550405073604c821104060734188465f89624512188c44d177507361088099074607349e381e91ea10736101809904224f1c1d1831109c6197c2a081cc8cbf03e41b18179045e193c13590171d321cb4201840d2172404a275d621185d0cee0a7821506490846101809906220cec1b185930422455497481e914be39f48a0818b1a521a3c7a28351296a30fa108c59322aa4ba40d09059224a1e4c099912f0386272c4e492ff06c644b41a88c3f0c9e120413592f5031608440568025138a34a219dc705067512061b1887a8677164c240904d106e18e4897883522ee14f41ca917f28322f547d091710cbe193c2b1921b0da6070c09989031cea027419d8bcf141213ac9be47058b26120482688410fe220dc897883522ee1c141ca917f0cbe1b4c8af8fa1141252544c347058b2612048268837225e20d48bb92ff06c6138c1ca917f0cbe1b4c383915f10de245448b8fa1026645c497a826b0e2e306463b82112646439c6a1465fa2e645c47d0921b11de04cc19d4481872a2f8496d915b23920d44444955d0da62e64897915911de0ceca9881330cea06f404e829928822e8a101c099040612022deca532c4230c2101c0990622197c10193c72afa080c67085bd1a79197e18883630132080c5f28be30b262ef438f904d106e456439a912f266a20d43ef853d278e45fc52d8df306a20a64524820b174d080e10183630903413c32f8be51c662ed2101c2030902197e382865f209d1c166bc8cba8cbf38cc7964481840606842408e0f1a79120610184810cbe14f48de94868cbf3ac462044818342164c82c91250f2604cc89791590386027419d88ef0da61cc4aad867505325104830433b8aa61c12101cbe50676080c5da433b9c662f8a101c59317c614f426a82030676296c1a88b9d0c9e521c42087f1106e456489792ff123a24642a987210da623bc38a8e550a6612045d387d52969120648e8919292a3464505848117ad0cee1a88b9d17c6521c41b88350b42247448c838b06720cec8f4865f17ae34645d38d1703d2568a3eac6fd0df631fa32fc3e719e62f441f492d317b1080e5f1853d290e21043f8883722b2080c48e89190aa645fc1d8838b0cbe2e741668ba726d609dc70d82eb0fb21f5436994711ad91f6617585370dfa31fc9d483192be11f5638a86450c763e3c6cb41ab8d1e06aa32fcbe30a7a521c42087f1076220dc8ac912f123a24642a9864f0e421b4c38a865f0dfa1bec5eb8d1915b22e9a390c5930e661cc42b18675038652d414c90608cbf193c5f1853d290e21043f892ff123a24642a9871511de14cc37e86fb1caa26dca5a906126a6282c240c9c52732120230bd5bd17c113967588a9a878b0d4453e436d83420e4c83a9462862302646de80991c7e3daa171cd59077a4c6406541a983ca3e7204cc09906da0c4417183c509ca185c29e85931976338c0a181a710e24684696912f128220dc0d48d3489cb14f4a43883522ee45cc29e9487106e44bc719859319161c7c5ba8c51071a11121e2c2e3078a139430bd04d106a45dc9248f9489cb32ec531814303ca039c62492271a5a311430b43c58a7a521c41a91771c6645cc5f38b2f0b5a0e2c4a742e385c60f1469e8cdf248e32da1e2c593078a1c6482281a70722) (ReplayFast.packedGroup 6 0x20e26488cc809306a428c80490106104c696854b2bda26d44d981711f4a348475e88410fe2288461883650332112e0a5815125cd104e0d4851901060124af68fa50896128c25b84af0825112e069858d0b66582c42087f11442112c0fc81f7125e193c132444b9f4a032c07683a101a6166c468854b09b606cc2d588d5089631d461b868f0c9e0d9448f8bef0b3e14ea225c54b09b616ac0b8853907ce16342d98835030e3e941d0859b0366112c24b84931886062c34984290c9e0d9448f91c70a771c84a0f4413919a3452041c58d03da020c6968add122e0d4c2a295d707b30e2c76c90a501ea4e0c40a853a810707b48528ed90b1a152c29a80830b661f94251864d2bf5020e41b808301da05d40bb89830a96047c46b87051051020e8ac912f0b1a152c3a483d902662e34414921b1dc101262c6854b09b606cc2d58a6314a622d445b841311a2166c35281712ca2235452b853914620f9c1a587b701a6112c25184ab149e13e490983cd00920fdc373814b2b1a422c4db80910105112e2c685b3106a112c41b47b7836622dc45a86a514ae114c1c583ab0fde46ac2d993ed094623345274519835234ac69e8a610a2e1464b288cb906961eda46ac6fd239e422c93d47b782e206cc4e789cd0d4a34cc2cd88d10a9616ac1d091c109a6167c46a87b70dfa1bec8e7908b136e52223dbc0d3139e27343528d330b36152c26d85390f6e0f9c1d887e90fd6112e0c3844b0925235625184ad119a346a3dbc2d105a631f4620868f283e193c5f791208b3f152c3588c330f6e1b9c38a45198a2e234469e8a61139a273c2a581ed15da0d4c0b383a11db203b40789383023e1c141ec8b8d0da61b9c3d28d590fd61dfc510935323be310463e8d1b0d1e1dda25ec4a7122a4dba225c4db0ac210a425e85828827298452989e502ce20a4b0a81332bf228c21eac3d509fd06a60d489e1089a34e457487f92ac204cc42087f1144226a461e41a993c2113469c8d3b1226348c25a8cb510fe19d433f94b518f1020604080990a3206a420981e50a961bdc1ca964d0ade482c1a4870b24c25322209c1a90896104c47a859f157e2f4c558459f8b1a0e548e4915b2a764e1446a83490da6150c2cf8aaa882706a4225892505f61f242c6841300622afc54d88bd86a208e2018c58d072a169438c955d2392456c8b993852be62a4c44485032342454c0d391450fc24564412803106e6248c221828b0289104e3e4858d072a1bbc1b088bd157e1c9492495f30826222245ec81b0f920e543b793850a864e9455b47c9872a2af457591c90ede2a622cfd3a52209112e2cf87c901ce0e848e28ed9072a22f41b388d508962ac246ac3952392150452e48bd872a1bdc0b188bd15620d2caa487e90fa645dcab18fff0e7d22f61ca858d2a764e141f885430ca62aaa2cfc9250dde1f242c6854b07423b6429b8177102a167c1a483510e2a22f42fd459f872a1bdc76c8177075645948e487eb0ac6234c46a912f0386167c8408adb015a062a3e4c7c9238a23d65758e4123911f264928aeb23922a6440a8ed88a33020428c88f486873d1c41c91d1106a45dc3e985450dee0e541a98167185620a4ab1917128aa0d0c0c281350f9123d65fd887090f715bc0cf94ca90e356f4adb8cde8edf1664377836110361bcc050876f1111206e1b086ef0a96576a28cc08117f6146240ac6ef11dd146604085190dc51dc60568b9524811b8e37b839506a656f4a648139196d146604c85190101167e8db89c5029914660d486f7072a0d4cade924b075653244e585630aae1fac099912f2bf2070c69480ad2102062a1b8d16507561464283877083530dc42cf8815072a1bdc37189270aa605c40f281a90692532409981948dc7044421f858d072a1a040f286e306c644bcaf99083106e1c9466585431b911a0655d9145047212c425383510d0120562cf837115ca3364aac872510e1167e1ca83532bae0dc4adb8cd886e30dc40d9849b0b3e1594573459f8a8254ec5ff8b2f1559126e1ca83532b7a469469b43718b3e0dc4aac8ae686e30e5424d8a910b2e1c641b891730a8257cc9c28889111e150c8ac91ab0e6a16cc22784a7037a04cc340817103ca4ada340cadf152e4104568459fab7a2fec69b456583ca593224dc43f022234dc21f811106e254ec6584371aab20d666d38ae48103206c04c835901020dc424d88f103ca36b4597854b01ce5934913856f033e1a0440a887b191632ec65388f5195d126e1ac87d886e334e465a8bd319b9020604c881b06b2126c04088d9124a1e6437783710b3e16845608aef034e1c7c1c6907523764f843f587f10a0644bc8ac8565290a4cd22cfc54b105204cc8da856f0b3e2fa41c590752bad167e7a388410fe2058c1a9859f0762338c60882cd1e8e20e48e8854501ce35acada835312ee304462c95d7030a0e2c03892b9099e333a1b8c9250dde152c46c864f06c21c549d287e5106e44bc33d813306e119ee41491a115810dc627f82e5a1760cba040c81b11b202641ac849b124a1e6469e8ce115da069c38f94b305f602641c6835323761fa43f587df225e45641b88373266a451c39a82e5010219ec37289ab10d11e666958cd30b3e2b7224dcd3b2ab23524574435986b2126c8e28798922b49fc2d947998f32245c48a8cbb09d22bba48ac54b01ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317cae38cb4828b2f6cae38cb0810300c404c81a9066a04442c68145010232a43408ae8866b06a419a8d3883530da4451808185f602040a2c3630aa604442c68145224a4164099909b106a554c2d9854309462ee432692dd084905165ee8bdf22e615044448b971a3212045d0408181024cc45748c5f15cd0206543834317bd0126088844d22aa2f6a018c1450092020404c83a7067a152c01881a9072a0fc42aa83950b1a32241a58f3f2a92104c09987ef19a2484c8d5886319990fc61ca87190bf64e14a9d918516da32142a186d309f2320a0d4c3f1006206a451b8bd3145d06a61ca858d0e321504a9d95f31452283c0d491cc87e300c419e854b03da11141ca8bfb07e21b4c179915f1e824de4558444580622fec4ed936513b900c619e854b0062054cb2889a9088a0e542de84eb24923344607956122f658822dec3950e3217ec2a08b6d181111161ca858d088a28dc45e8a1e888b16342d28719270a45cc2a095f30a0622245088a17266a069c8a28443104900c619e80310dde152c1f8c39517f60fc42aa8abe87e32fec1ca87190bf64e145b68ab90a8613e455b403185f60e545fd89dd13c61dbc01843a7828a02640408049067a0e9c2de839507e2166438c91732aba54ec44482d1190e111462643f19f02337a1d3c3f102a6594446c83a7135217bc0538ad305a630349248b0922a517be694854118590e9e1d38a5e88ab152c3778de087e3115443887c8867b278419a81112ac23acc41a81a722ee45cc66d43359a6e166466c9249239254ec4448349066a32c20a2c049010202640a2833d0bde0fc22fdd5610ee61fe441b83bf0266456452584fe89d7223c44891ab0fe2558427545ef8bf60e5437b858d03660e847d295ed0a3219ec3719539069655242b187170fd21fbc2f787d32356062c93582770a12479c1c446e381960e544ad8cad089612bc2d988410fe258844d48c028cf7034c06583950b1a22c452a844b145e54e4aa4855f0fd21fbc0c391ab27e616cc52684a7242629422fdc3950dee16348b9854122b654ec8e5888f0da6150c8d58fa52bda032c28c85fb2ac23af465184f9193517ee50788a10cf50fc6040809900920cf41f8839503da16341b483a11db2429407a80ed02c6034c06585fb11a6278c570811f095e16ccb058f5f1082062c35d87f107ba552455845fb86a64cbc1a143f181320204024833d072a4e142a1953b2b7a07b42c683a11db2429407a80f10a6e0fc406585fb1b010cf60a2833d0a3216f41ca86f702e2152c26d81b30b560e847d295ed01961b8c4e48cb7089654e4aa485630aae1fa43f585ef22ee44bc0c5873f26ba1a4c694941f11a2166c90988d522411b8e7d280cb2bda4724a9d874d12a619ee22589a88b7b297ca9d8a2c8a3305c429d44558dc623d21acc3a1214a03b407894811bc10cf60f6839507423d420a2c9e1028a05c419e8111096a558441b8841225e1fc438e81112ac221043f88837101220d48bb84b5014e0e548b891732c42552497c818b1876286c659433d828a34dc4e085412a7630e45578cb0828b27841b481450222558441a884122ee1fc41ca91732a920d0c573414586b234da024c08100921154390867b02e214642c68099028a0cf40d38bd31d6632ec65385bd225e45648d087e3231d16f641b8ebd128232ba19ec099010205c40a2858d0a96338c19e8cd30b3f55843fc8eb30ee620dc0998563077e4564a568732867b167c19e8c108b3f16f4510433d8b36322c1a5897712f205c42a583650c9e1e241c5859f0afe06bc48f817f2c3a089c19e4789aa9216f63f791ab12823af466b459f845e166c468897712f216ac1c589410b3e335c7e784af1cbd05160bc858d05f6054c8d783632ca20efc3b98d2d19a61c7c0d3838d0bde31c43c48c310b7a0b4c3f487eb1bb648043ef912f22b2028c8d081450e691e26105951d10ce344441b85ba8ee7029c8f195608a3316345318a390e3e069c1c68bd3146259445298519296620dc2228a268cf7020402484550e421dcc2c687d90dde125c3cc95f909f204cc3f2907b0cf51dce5318a392b6a2792390c04908aa02043908a6119c20e3469e8599034e23c42f786ef02a60d8cb288c7d1a56029c9ae8ddb0f0a0b4c3ef8c412c0a0672390c04908aa02045308aed1a7a166467081a711e2563c3f5912f26ba4684382d5fd1a5514ee2a58e6288ab0124040809913c2113469c8d3b19ba029c25a8c692a9d104e8be956087b3136c468859b211656ea0d4c1331351012604c808103520124209853b096a029c1ec85970a9655843fc8837108204cc897880922b21fc49ae8a210ac2158c22a83bf09fe1b4c39989a9188514ee1ec81710b2e298c28c88371a32289caf680d302e222dc45a854b09b616ac1d08fa50896295c25e8693283e26a488c94b88a3322dc45a854b24d616cc2a184a3094e293c9588a5687b3165c1ec8497814e165c2a595610ff220dc099912f101245649ae85610ac641241df84ff0da61bbc3998cbb02722bba1ecc1ed14c627941a981670a8a5854aeb83d91461104e02481a91a7a104caf680d314c227344e78fa51a66112c4d48c4105a61dcc510441394c207b485280d315da029c4e689cf1db203d40768d33023e12a443f86750cfe31f41ee8cb9027206f43c28789030e4744a3a85052345) (ReplayFast.packedGroup 6 0x3af4ab08bd117b253dc5eb41bb977a0b4c1688b9d174e0d9432782771e9e3d347998d450c1e19740dd433d8d522f642578ebd10821fc45108b9d06ca3d2a183cbb5072a17ec8af9385175a1b4c2a184f9175508465058a092a7628020a2c58d034241643c9912f0386426c41a85bf2ab50126018808103d202640a2820913c20c1c0248211114501265ee8bdb0092349c8b9430797be34e4108c1a106210516108833d060e1bbc0a2858d18be581c61a89e30e4212d427c8ada867b084419e83430dde0f141a1854b2b7a0cf439989d709f217ec542434389362a1a108c211060e0d0c2c6839314c644948a081332bf234b21c9c6ef03420e9c27c8dd713ca3acc56e43439a7a2bb41c98a610b32450438285a6860f06844f0830706233acc08843079bae2b92108cbdf067a282c54684970dc620a2104c36302a6064a040c209006202041a181a9060e0c44108839708020d2421483d888031bcc96a81332b8a04cc21d4211841246a401880810686082418383110352084496a8d3d02661664892431183520c4420384008853163428883aa88030c44200874d22590c461b283110746568a183c20900620d0c0d4830708521294203c3970342101c2c68c5f107a1202252c537259e04cc1cb88b30de610ee1cb81a107e216645c480a088530824183834308520d241cb81a1298e0d241ec442984120c1c1cb803101020d0c0d4843b0746185c0bc80f9085110ee18883970876163462f85110903552433d443b8622101e3a683d9a6aa0fc2183c20906860e24183821180620d0c10481a9080214dc2c68211259d0c1e0188081068606a4104838909b6101c1d193c71c560f641b295c1136243ac18343d982f203e41ec8429845e193c1358e99202e1cb4207840d0806405480984cd2175101e188840087b316340d083d8880316340d0839307b320f41d5834b1d623012188c54b09b60d94327826b1ef209a41888715044e08a43738d5907b2422c2f18283080e083463f8e0d0d7e4fa433984cf087610040124407a18236fc8fb43d98196131c24c4389ab8e32e2188c54b0dd6144a104c031068602040d484450b1a08241ec831107122ecc7d0839522c655242b187eb0fde44bc8d581c324d602742a1937d179d0e26a9d85408623152c1b2864f25c20e24b06928504d614c429a87150c6a0c44369840722be13aa203d28520960e2c9e3916709010f6601882090b1a2ed45f2834b07122e742b38b9d176a0d2c2528b9d0b1a2ed41a58bd3177a0e2c2f7840707b22f42203c31121d650921eccbbd0a8649ac41a8841030e1fc41d882cd174e09dc1ec82c901a603ac5ec93f31b8a10a45eb859b099a17d21eccbbd174e09dc48d86ad0d6a1aa45ec84ab1ed23d9479b8f670dae1b743169072871305e42a580f9045e0d9432792e1250a399c7a687150e5a13dc20342098b1a0e241ec85bd04122ecc7d08b9b2a9213943f78223235649ac2a19425179d08262c685410e320d2c10445bd872a0f661c4858d176a2e741a583d90acf55243f487ef0fa646ac9358543242e2f44111942487b32ed45f28bd3177a0e241a58b9d123216341c583d90da61b9c3758d590e0e16f438585668b7b09dc274941f0592189c08c80eb06221afc5ec947317a1159e4dc8ba687b30e2c5da8bd3177a0d2c5ce858d0bde159c1c58bb517a62ef41a58b9d0b1a152c299831117a2150c9358837108244bc3f8887b07620f6438e45678a96136c38a84d3031e06342b384ff0a724344875885487b3246448e852f0dfa1bec27483d90d261aa42de83b317b117be5ce863b0c9a2f442a1926b10821fc41d882cd174e1ac4274c2771cfd0e262c6854b06ca193c134822307120e5427284e909d70d2c5d944e98c9e457c36987150de64e948e585430bde2eaa272cca507550e26327836504d2088c2c68bb506962f4c5de8389194a55221c4c91d0c9e0d941348f79071608a41c486e70dd6422c2f1828309d50e26327836504d2089c1358f790a961c5429b86fb274a06640a58151208e009487389c5050242ec8708388894b1c2c3838f391e9a09547334335894a4a5a0d4c4e5066a06a2272c33d09ca0f14a9d8a7e89cb2a342748bb486870204377834302a60d8cb2891af05ca116632692dd06210db633f80ad29664d642b0845886870204018868106861c8439f836d246a13921b6cc5f06d91cfe9d2881a8e430e9c91a8aef1bde2b521d3cc5f237a1f921a1c343074d0f165fd8a8a86870d0c39f872106a60f1239fc3430e7e0e94aae90748e7f4f1c1a186ef0a960e2c1ca8a8d173a3d1c993884102661fc48da83b129021c761668ba686870bec40d93a50e663d1c420871d0fe22f94ac783428e3b206c9d287330e3a0d4c39047339506150c7784721abae4724546471d86c2079c8c846e3826657e45eb468180620cf40a2c145034244b41a98a8f15d919ee7588c028c2f3ac44d845efaa762f422a0cbb50a822e2a2decbd72a762eb22aac1510e9113ae1bf9369070912067bc80cb09b605449cc8481224209849db82c289030624ad1444da2aa32e2222cbb117c254ec5f143f1ab8e32da19ac3f1066a581c0b2961519750fc662f93312b8e2aca1d3ca8b17f62f9219eca890c2e2f8a19ad5c7156106a66eb8e12828b375c5754081806202640408145175e06a4ae38cb28353)) (q (ReplayFast.packedGroup 6 0xc0c78f48718b565842433c11f03c51f6608681071d991df63be8e9d020a39621bcc7d91db503de1be86cf05f102de3638379076102d605a8003016d015e04a80f700ae435a42fc02900e900ce0198d7a907b39440858e9c905320a472880fd1cb120a608081071d59207e32b8334903708f4740405780ae03da40ac10d1ea9201e0ec81ea89cf390c71684e71b3d1f9685a8f028fc74324a6147d9820239a23e4c7c91d3e094480347c984aa094c74a47b7852e40ba3ccc7991cf209547c447998492091c74f4231974a091c1188e808c2b183c30a8faa8f13100c1f04721881a1c823bfc403081658e4811477d821a040477c477b8c2a257c357477183f6422cab6476f82363d623b0c85f0e090366026810301b11d36a7c8dfa8c1318246ac47498cb64cb4aca473f964e129c594473393d212d45894721805e17ac4b793751bf51c76308863310665652382c10105b11bb62f3845121591b8e30192d6815f01fc07d80ae8d434d5c32893968d370e7c6854681a1a64312339c5eb1bf518b6316838d072a2d42316cb4507362d7a2fac3911405141e2ca9530871f141c67c838f19a5141e1cb839d197d13662f3962a89a702940568a50876319bc3954343a4920e6c3bd417fac5e3d62055cf3b1d720a5479540a1814200c464a40a1806202ac0508d0b1a121c6409c817f0ee233d20bfc0311a12342c0bf9155178d05fe0508179015604e40188d0902fe0ec40188d090142342c38c88ed1a0602ac0bc813902fe13e467585470c5a0d0a1d8c0310da6487c45f8cc482ff0a1c0188a4303da02947858eb90b8a44fa066c5cd2c49028633980ab00622b2c05080cd02fe2f1c0188cf5034231cca50417f80620ec464a40cd815600c40508cf5015a0a1c066817f03d23ae20bfc0ab050e02840668031148633d405686731a121c6433f93591da2220435d880d1d9a22742598cfd20d233aa050c031014213bc5e340a18ce600c46848c95159602ac0bf8d0302864c5c2fa850710ee22048bb878d01420e2c2d68c47148505fe0188acb192a19cc0bf83b183ca4d948e08cc482ff00c456584070a9a05c40558287148602940bf8eb90b5615545118df482ff166c0188acb0a9a02ac33984d30062101c14388d10442290c052854d02e213642cd80311a121c642cc8c950f1e220c93a87350da6572433a8b8d236e04b40bf846305350c3618683b08cf700c405280ad147919ce0188d0a84ff101c13f463584f236e416440ab8156185e01884ef9a1212868aa8d0a87db0e7ca1d43eb992e06968aa8c988347068c50980711475068e036806b1825060e84584a0815713bc0188065178e02ac018861719ea32546848d0b0e3223b4681854b02f24d94662818314863b6407383a104ee14d40bb94d105924e9c6e54183806232549b28cc51a121c644768d030a9604e44c9898f02f203e405381ed037a19343c2878f22ee220c96d927507161b4c229905727064e1c9d688ab25cd02ae018861719ea32540188ceb1a12342c4c689910a8e04e438c859917e2060c1a181a3034a1dfc1f683eb225e45643d281bd0e6a1b5c36e80aa8c2f00c430b8d0a8c5b0f9c1f48e1719f9185e0188c951a121c644768d0311a2152c4c9898f0c2e13e41e6864d0992471c373841d0866432a30bc68f00623254684871911da340c2cd8ceb0a8e18b452180c3099a1d3c30b462d806233ac0bc80f900da07b4734461799fa0fa41a1c5a502ce1bdc0c1834317e113be01884ef00c917ee018806489df13bc0188c951a164d9466244ef8062342464a8bc71596342c2cc91c51f4a57b45218cfd01a617ec68186df02864c5c75d92750a0a14fc408888128ea33ac3c6881f19ea06f4277868f0992027495245fbabda03c40188fa519fa47145218d091a161c6437b855302e20e842d58993131e09dc26d844b0bf645dc39c89a90d26516416245fb8062201c43b92750da613fca9283bf23ea33d22fac6df24e917be7638fcf052a3df22eec175035e2fa22e7c20b04c916fe74480fb1dd509be0d9826e8b7b4dac17582771b2e1a341ee45a78d1e4fba2b4c0a509b313640de42258c2a0894a6c86988acf0a1c144828b1e564a8475c4555819a166c9e1454198c60ab228dc18f04d1144e263848089d708a46cb44e5936e11e2188c3110f2d12968dc961c89434ce41c2449b894e146a24bc6150d35090601c8240839f02ec0e740538dda014a240c0f51b81113608a8a22888b090cab740998776026221dc02d0ec110de3938b90886b164c48843c7805e0f1a214c5ed1209101e2a685548803010493e43f18ad256c209ed2e5256900de01b813c87b3090ca0943c58a62447a1adc1fb06b50ec62cc88ba874f3aac75b810118dd0e4e87984248713422c619948a868755043be433da232365a19ac48b12c50c464098144860f222c8b842e382aa1d2213fc4c9035257720e7c4cd216506ee350827f086d06a621a9213079a13240a5958c828b10ac19a40998b9e1774171408187760ef4250404986222782018c0810062026402481bb035205140e742118da646720e7d5c71462317c51741bb83520fc41c4844d039e22ba0d4c1a903d211145d782110b1a06ec5d98be506960e5479f9549082604cc3f78bd5242646ac4318bce837716342a9830706962f4ca9d833d03760ec43f791ab10c6) (ReplayFast.packedGroup 6 0x69c2c680310f0e451442c95f30a7a150c8a3873503862b24369844f27cd02b626b81b30062019404c83a11db227742ee852502c614dc0bb80ad1e8e225441b81810dde0b8c1398a0d026613fc8da90a70ada04f402083db0d220a6a171ced90a4a0e84972809905c506067a3883700620604139932b139509ce01889c11a3225b20c0c0310baa1b4c7a3883923a220dc31c912f0a8a10fc088813b265606041a487151c321adc13981a2815b135c0188acf159a00c437b8ed902c614941d092e50132019438c848915921bbc0568ac505c70b8c45f89cc89131c640188065118a23042c685a109aa14f482689d1106a20dc36a86db22ee47a48ac8d190e7254c456286130cf225044168ac7109e0fa4244862f1586193449cc4c9204d135e49c803100ca135c6648f47106e456431c912f106a151401880650b1a331c68c9531224e32fc33a86d31282330449f8cc32bf213e40998cbd038215740b386f723d524fe09d8273037a02944ae493980622b3c5668031127e24e4564493f8062019455a8725034e1bbca598ac527ce57e42a189e6927300c44d08ab489af3d1c41b912f106a45dc2c68031034e343c26b81c12bfa261a46ad2531a192196388877c82ab082c193832f025a055450590108beb16644e3439d8bea0e723f1c23b0fc51ca61ca8938852300c44dc4235846a0a42057c029015d1c8612a87208dc7179c6fd41bb8e5206ea1b7c29906dd178623a86e28133178404c44118b121042254c4a910c92086410815689bb14a446a440781323272084c109127d0fc626e83f08353101c0d44a15848636aa25ec5890979284e17d8b92942308f47804a0f8b32524a505c0f501964b9a504c215065e00f415249dd8e5247823bad351288e0a6a0cec719034e0674893953106e60b84369867504da1dd21d6c397075912960b8951d0292053c97384a4934314f44cec58d0f0d264e4ed81e5034e05c42c6926b106e44bc83181c089af343c26b4511872e144247cd1ab209a55844ee8b7e91df069c2c687871d6614f467b96511a09225647786d30dde17523c3d08924910db647c8031132502b62cc80ad26b20db444083bf0f1a57da391cb0700622f2a216c42d19911be623991008b8701940528171112a33e4b288d07209a20dc8978723037910b60188b5084e704ec21a81bd077e1e1a051cb5f034e0d8c2a9920b148e39d467c853d09aa26744d0858b0b42250468084af0b5e362c41a8837013e028c4e3912f085a070409b853d0b1616bc41c883509aa1c7c2d0940b0b861b6c36a87ab0df209ca503c0312b6a29ea4c1c2c10d7d216643b885911010a4e9248889225e1f848ac8983052654c24dec545137927ce29e89f2940b2f1c0188b028aaf15bc8fc43ad875a14463f48511213645dc2ac85571b51280e6868031170d28065fd8a7893e704ec4f2429385264cd24f3c13313cb55d4a4349e3a38a291a4eed65116e1276e29e8e1093b3154c38a86d32815275e0fd931b10e527462c59136939f301c86f8cc2939b07b449645d59e8e175441b89cb9a0a346408844d78222069c90143b7877e1dcc65f433f876e135c4e342738fbe209c21683f30f6a09cc1ba8373067e53943a249c9aac241e4ab084b5106e2024a4148959a3222521eac54907a90f4e2a483d2938f1c7c0d388269387450c92449c186aa30724dcc353069629aa4dac7252a7126ce38c8725169d06b60d68b44935f00c416a49ab96f200c467f49a9979200c458245e5a78e17924c3d24919f1260e392837292f3052497749778aae0fb24b6c3551829258e2c886df224d18d643e8635004925865e280311601257e0188af692bb28cc01889ee92b7281401889e692b32efc0188afa92ab28ec01889f292a7306423e434f869e2cd24a8c1a1176d253e6da8f43061e3c9a49dc39b156924c61ce8a46873f0e7c5e4439d873a28121e4ca6f16be2cd41e48b44925f0f2453c492da706351a2fac3970be90e761ce8a32924f103c702843a924705942a2914c916312d450a48a19162228248ac5c91229246e30282a30d2124562e8869091ef245447b49198062284a488d3d1232922868138e9d081a407a07fc911114203fa48bc28b1d992456018898e922705d4ac5491192223ab207fceeb01fe3f62488cec3020a3b32482c01105e1228608580fd1df120a61bb82ca852b373c70482951af51f661a78072806700cc70447c98fb23a2476181091fb108c645082311f2d1e663e48fdb1f9e095c744477d8f323ddc744824f1fb5040e3be81031d1117ce0f38f58818f003400b80c685230a442f945bf905216fa112c657044923d677e828d1dd123c686e94c2888b179c222865b25592186047829d2639040e0818fd886f30de479d479d881e1cb22f9c8610f3a17ca476c287018d1f6e2b787da914308c44508f7691b3013c42f48d7a156436a469c54b0a9e42e2466c56d21b122f62b792ec917705c40f148b588c643d2459c96d1c3508ce11996431f3d08ce11982352b963df2119ce7904663a52458c8b12042103c74d48b18812102c74f48af896612d461248ab91563dec17f8f1091570bf41848f188c4b1894ae048a38c1e17b412791d50875191e26d86468ddb01fc07d86ec914308d474445bf8b7e3b0a41ec1270015040e0818eea8fb31f6441e460983ee182243fcff91f0e))) (q (q (ReplayFast.packedGroup 6 0x1240188cc70e321bdc39c86930a7a4e141c58837225e13544b5896512d2020c1b181710b1a168434b86950146416c0f1819f036206fc4138a0f2b4a142c217848f00ca32fc8f4868f02da05a419c898505920b2c3a5827b1c3e20bc8ca8ef28147413441a9177009200c466387190dee1ce434a86970a7a4e1441b91590b1a54bc07880d307160124018904d106e44bc663896b12ca25a404183630aa605c42d580a3197a129470c85290df651649eb813f0ad2019209fc6fb042e365c13d91ce8147413441b91590c7244bc41a81870a7a13542c691eb24aa05140b681690ac210bc0df8a0f0e821d2c42b882f2a0e1cbc1e18d3e80c300c404180492ab205c45228a4714664bfc03092db0716114c09f8a0a80c305c4552853b13c10126041803100920184244809f82a60d8c9e8406180c201240b180a3034e020c0b885ab1d66027c26d8551015a00c40ee813726ca33e209bc4c90b360f3427c81a90dce139204fc031192e23cc64740618092058c05181a70106054c90986ef06c60ca41708eb3006233e41a18cf6809301841ed8163010600c402488ef1a19012604183630146193403081a70b1a168438f8eb302c2012409981370282135429e904d2816276441a883710721b4c36d86d50de61f7c19f912f22b20ca45ba93350e6a1964170809f0d060dd442d81f307e5058e03080830062058c4f08235148a0d8c3778153148e0ca4170834282c70184018858d0a7a1e1c52340a3810601840518163046a15342c682e30a8616ec41a883722ee44bc8d08133006216341e081a71d66261c8db86d328164d9468642e380620d146464235806228ac9b28a4682c7028c03081628147028c04181c582a60d8c37791af2ca20b92051c0a30062276c03081a70b1a49ac41a9177130e3acc17140a38062276c2c6926b106e44bc030883522ee0b8c5ba843f0222020c0e280a31a19071601889db1339038ea888ce680c3020c03084cf2489018604181e5080e249403080cb02e24f8c2a69183034e1634018960d091a4964213907d189204cc0a5838b0692009407195890ade055411a808303ca069c2c68031248a0474251809d038a44bc41b85af0a860d169b28cee846b16846468c91191e325c9f6842b0e3e20d441b88250fa61f7c8ac850f0a1a36346ae8dcd06e61cd411a8344891b00c4244c94926ca267a203c407010600c44ed85530912123426b93651a0d135e018957f09ae311467644d7806233da246c13324b112266248082888f154c92c44078106079422380610b1a00c46468c91080e4fb2223c0830062264a203c83522ee492464c43dd8e2221521edc1a70b1a00c40b080490a7a050c1e04163834e163401889db0782058c02443c18f0e32621acc1fd2465070669882ac82c316340e0816100910b8e9248a4683bb00c44df4155a89e434402193c0815b1bf4442408382aa57540188acf159a00c40aa9365156a06cc04189df118e230c0f680ad1c662b242a581dd0ff22b142cd86a5158e12bcaa78835106e45dc3d292db0da60e2c9c193ac83bb00c40aa80831c662b242a59365156a277c46181ed0b1a04cc0ee954f106a20dc8bb915925b6449c1c586d3061e114c9c1952509fe282c9de8ac5008e029c75a41dd896e12d45619213158905560568155074202b4018808303da28ac5548f4702aa20e48e8929b17f2193c0d98167129225349c181dd0a4a14dc1e08c93125a0b8c2b693ad0e16247a171c1b303ba14942d580311fa601942aa90668407083c2f141a38ac6283a0c2c27d17d9058e0a187ca81070614aea80ad02c600c40418513158d020e0188185159a2b3c38c87b1159202b40b183690a96068c56184cf0c9a020c562849b20ca1a4c0738ed905921afc29a8277050651bc34841a380622b3c38c83690b1a150c25583e927da419441a80e7117e061c4438ac51e1a19fc6f44185815a058c0188aa91932252464b85451e8e1c6437b9385106a20dc1c580e71db217748bb915902ee1ce434982c904ee01949ac8407191d058e0aa95d500622b3c9b28ab482ab00c45548c9924a63202030c15502ea01820aac0e9040502b61718f47107247442a28155015a00c41ac81ed07423b6404c85dd1fa609dc85292e50a4a058c0bb892d13121c9c07a82150b7a0f7463f82a50452187c9de95810346134474e8e6f030a3994129941686b3055405683a11db2039c04c85dd1fa609dc97281770e4e0b249858d651ab10b8e01888c71186055405682e303da2b3c1ed8ac90dde152c1ac43db80620b8c8268837101220d48bb88390a7a13544ef81ed159a055446388c306d202b42c685a10dee1c6439c90651db2177413b892d214a058c10a80f50e8a2b1c24684af131219c456242e3806202b40aa88c3118e38920c0d0bb0a8105560568031030215147a3883522ee0b8c4b38cc707b61bbc2a58cc928ce1bdc9c2873907161a4c2238155180d111e0b3803112ce25ac7a3883923a2151440c8355253604cc0c2895d236a01c42b78cbd099e4ae21edc031139e193c1b08d7e85c73d1c41b9159106a45dc2a280ad0b1a00c41ed871f2952451c4f989e50da61cd465481330a9657e427f82e3130d0f6e01888d485c719d404e85a1089e111c2fa8dad1c6207b4267911c82ab0d840aa427386c20cba0c0c031159a2ad4567893b0e3e) (ReplayFast.packedGroup 6 0x26448e8169074a547a03cc9d300f200c447e408181960ee40bd407980f2026448440798042266c011c545072e54ac611888f0e7a1a4c24c80810946034c49b85b48043005446380311171006e15c82aa802b005400d803111fa54ec480401b933623a41b6800b1212068454789a2802b0ee400a88e9129a266c8d7898b06da002c48491751345005601888fd11c6008c018801b002a00841dc91af00f20db4826848f106a236c9128900891f0054010801b0046002c480839507724e14a9d853d091e46bc03c429b85360192155c93d05560192247c9570016238a246c0cb097e1aa424c4489ac5e3d6479a85671e75109e267952284271444914418b86c2192c10940658bf601940c583951661062e596848f03162cc424693850a7a1514213848914d11236598818b270a12342a2854314d221e4592448f96620194246848f092a2bcc5fd955914d112566a5818a891f2c7c032953b03151236596848d13d6123c5798b31244a20d4ab09547164e53f4592448f9662123407a848f106a45dc92485171641123e596848d13d65584aa38b2720de2c92246c065165227ac59684af1662123441a917722e6062a246d54f0315122659488df095e12ac39f89eb2b0e2c92221c7e90fde061c8d587d0884f01940188b2a882333d40188b6e880f00c45b543f38016239a1edc949006223821eac921006223721e9cb8f00622bc21e1c8372b562d421e0c71909350ede4358fce870315142a18a70868b13346f6433f8d260e0219cc6432a690cae0b793f085ff153486893b323ca58ca172c0a113f1080e1018b4e85c7455c88d8932830b06140c1d08b21ce00941c182ef03050906197812d064d02b62a780ac846b148429a819a843f2414627421180160282101cb87125e2d020ddc1bb1631077618f8500836f11a46364185836e00740c241cd970e2c14a948a7883772c74533952915e105b6010816c835315340dd81a882db005c007801d02d906fe7c183031fed06ee868944f23ca13ec00893f123e506a62a690d12c6613fc8f98151043e411a0b1c1530a9a1bbc0e281632a3a14dcad94163865e058c194416da5ca50a20b4c54502ca16c49ca41638632508a0b0c6d3255d050e2278443269904fe79382ff1e5103c6a05821113c9038e14c8fd8814f0ab415582172225020e1979091054d01860fe81f70399012663f81bb0405002e024800b07424b92024c0490062259c005c0610106154c02481710b561634018813f001633244d18d0d193206cc7198d07014633e4352859b11a2340426e84af0c8e16cc1f38835106e57b40c3915901a6112c24991b70abe44ca051c58d0b3d002e09f80610106154c2c680310132028caf68fa501a6002c22580e319fe12bc2ed85b30d2620d441b8187225e03c43269213014e33da078c0831f4a00c467f84db2bda034c1d081b30132154c0b885ab0b1a33b49f981450ac233dca4980f081c7020c04c80a32bda002c22580d31f4a154c2c680310286038c201864d24260584678897d12fe12bc2ed85b30d2e1a5441b91592a62543c36986dd0dae0f541e985c70f562134143862f0442425a0b0d56102c61dca071c0f90b1a00c407185b3106a20dc0c3912f22b254c4a8786d30dae13fc8db83bf0ee633c44be897f02c233920a1c083013257b422580d31f4a154c2c68031192212bc2d985db106a20dc3498187225e050c3269213191e029e05384108287020c7d280311922136caf680d3074206cc04c855302e216ac64693f3028a15846478a0f01e3166c468806509ba4484a0f400b810657b407880d31f4a0e842a9804902e216ac2c680310016325c6828995133233fc0a1904d095e21bc41b85db0dc21b6489786930d2e1a544238c470f6a1f04032827104ee507c6fb9459045e193c94482d71f79002e04195ed01a63e942a9858d0062002c67d81112ac2029c41a8837030e20240a28ce90c9a12a2005c719010657b40698fa50062413471988351296251c64884af092a1a5c34a86f7001632343268e33006232344a3894b0a7a1c644e886db0daa171c426862f02d21fe4120877282d300c449c8c8e8017413441b91590c7244bc41a81870a7a13542c693f3028a47ac2b0842f02da05a40df8a0f00161d2c42d882f0e5e0caca8340a38132020c2a9804902e216ac0188cc7190238cc66184db035255842dd8cbf014632f20d4c049006238cc66180830aa605c42c68835106e45dc89791592a1e1b4c43d92db0716078c22591b7076e13fa0b1c3bf106e13fc8ac95e282c34fcc4568561141d04fe0308049010600c409f89e3199104fe04c8083006204fcaf691c51456291471989e1089605847d28a3e82c3020c26d87192bda034c8e283a10aa605c42d5858d0062058451d9213015a28f4253849b0b661a4c41b8d1900ca4b3c27441618a864fb44e888350da6061c8db8145147904fe02480830b1a00c4663895d0e32079407385ad248a489c1c584a30dee32f42a19346814702b409b406180c200c404180490aa605c42d580a31992268c68692ff027e57b41d0826f1fa603c472a85bd0af251620a0c553266504fe01885c30105028e04181710a76020c0b880a325fe026434f40a38092020c0b88031198e330c29e93850716028c6609069128203d465e8cbf03c612dc053819f1b15028e826883522ee)) (q (ReplayFast.packedGroup 6 0x76a1e1c03106a629da0d8c4cd01ce06c406181208527155432341f1856e16720d8c3c30d261334073887903ee1234018800b1a16342438c8599036257bc56586f70e72222431c91592a6219d476c800b0062133408f817702ea073c1fd859b077e10d468141b187861aa4246800b006213340738599036209b415b8d0b198a33f41cd85a51dea4054713848703e106c62468599099a07dc005803101ce21e40d88d0b198a069c23c859d07160a4a23cc4cd01ce21e40d8867d0ade15fc2c081d708f611e4161467d81ce21aa246c48d099a2d7492288851705123624683c3099a039c43c81f7056606c408f82bd0b3a135c2b7857f08f3089c348885708f106c605d81b12a2d123607388730786123405d81b12a2e0adc3168ec91faa1ab414c9018891b133492283c30d4621cc073828505860e2c2468b5b168a2d7c4de8a6e891b12344438a76891b123453d95b516a112362c5885d10b254c433e848d051a3ba43588a111f8921ce26680e710f207dc0d983a1138a16721e1c4cd01ce048407381f7099a21e443583c303ca02ec08f8ed890d7133409143c3899a039c43c887310d6226409181e5112a227c33a910f08ea4d5c164838b0785227e32786be913313348c9489596b629dc5c18887970a50d492543c387020f0c5af938516b90f0e442858b290e542c1e1488594022e1a43cc03f024121ce42b821d10e317fc35f486b899a00c40058d090b32342c38c8cc50c9e1afc33a89c290cf00c40058d0890af181410e868e88f716ac9b881f7004a158c023847a90970c7c189928a8c1f17ac204860f29f5211e2f5840d1429026e13c809a908352dc346405b80b6009241ccf8f058d0a1e1438d8280470a1c01140cd850e03323bac28727910d16143877480cb0d140324015802a01920c2c18500c90126024806482c70a1c0b145db8bb601920e0c1c100c906de0db80648107020c032416d82da01920c0c18100c920be1438914905b282403246f9850e1be2413c287259906760ce80648b7b16f403240c7850e031a412c28720d51a8614386a090430a1c89f45ad850e16b240cc28717f9173e2e780648b4f169c032433b86760192407d33d00c91fe6a2180648acf159c03247e59fa601920d5c1ab00c91f5672480648fa70a1c8df47d1850e3542344c68900c91f2e1438d568f77319403247b7850e36223d9c2870f751ec6143931c8f570a1c62e40d1850e0342226c28708991e9614394468e371c6c03246ab8d56019229dc53b00c91dce1438bea8ee30a1c6ca474b850e440239fc287212919c633880648e7b0a1cab64737a83e0192397c8cb00c91bf69bd80648de74ea403246e1a902019236fd36b00c91b6ea5a80648db30a1ca1546d7850e1eca36acd9b00c91b0e1438a2284370a1c10d46a5850e37aa34fc28724d91a5614391168d230a1c85342a385460192106c20d00c9085610a806484430a1c110429d853a0192150c2a100c903160628064853f0a7c032427b84f6019213cc27900c902f605e80648417082c032421d850e087210cc28704311a1e34380648d1f1a3c032468d850e1a42067c287019d0a161438284855b0ab403242a985520192107c20f00c919e63468064842f085c03242a5854a019205cc0b900c902fe05f806484fb09f403240c381860192053c0a700c9192e1ca937e8c87164436f83970e32555a0cbc17106be39540cb8d2f0292282cae780248c6b155438a42899bee38241448dce8c5f287400589e88c27434c3f245fba0523e1c14b8fd883073d6479582971e75005600a8182830b00540c240a7802a029a2f1c015281d012600a80488bb70054ad34137802a04da252c0150949175600a89d68b87005449645bd802a18d22ddc015122116b600a87708b3f0054438459d802a219a1c4c0150711112e00a844a8ad30054b0e4567802a1f5222ac01508a9137600a84dc8ac7005460c4561802a26da2aac015239d09be00a826e8a830054410453b802a31fa08fc015023d0d6e00a835a878b00541e2413d802a04f228bc01525e1144600a95208a1f00548b5450d802a51ea285c0150d49140600a873689ff00546b04093802a024a27cc01521cd077e00a81de89d300548ca414d802a0532272c0152115135e00a887289ab005484644a9802a178a012c015004912660b7960c892b2fdc8ec831d173d123e7c487b71fb512361468f9287f700544a9429b855a0a6a13bc27700c90fce1a68dc687b72f040188afc86570cac0cc413f87b6226409f43db9e0e3c2417e8f04877b042c6f843bb86960d3458743b9970245844b0436d8aa61c52153c2dd03d743a431b417b856204720b4c4f50b39043e0878169120e265c4cf915511cd05a608783f311ed044e1b283fa821f043c1ed80312a7623fa087c03111f5032e38586cc819307ec0fb944526a2019204cc2a70d860192040c56d271501e600a81fb2635008e9eb884b2b9a0872010ce91081a3faa00acd8506da008408980151152008c04c889e802b0264040807912f612dc010806d002a032c0f58e6d097e032203cc0210a8a01e40899487004621044078081002a026406583bd0776515c06983b903d6242c03684b7091a44d40878e6b121a1aec2288e70822701e42c580810042032c1de83bb135a22dc4d1806d096e4ebc41a88412136203ca2b80d30226) (q (ReplayFast.packedGroup 6 0x158248acb1b001630fa488c5810aea15ec2b7837b01a1216604792988fdb1fb40a8413f827e1c2c42c490d8d6a3352485c2b1024124262c5915a920b519c3928cc692033a5c7008e7691ff013c206802f2c5201d247ec8fd16922d145a886f70c5a1d3c5a791731482472c4478a6d0a7a150c8d5836316962d1cab0815308b227ba47ec8fd169614f45a8862d270a2d3a47ecb4516a21bdc3168b4f2a7629041f5965114d9156661a855912ed07c615c81f089db29bc0058aca835b06b40d38950835b06b457c415182a213b217bc5f108a21a0c85780b4844300fc2ff8220802f005c00c82f7050923ee0958582855b02fc156487f9e3e3e1c17d887f061e42a4816405ba516167402d859e81ab03546ad42a9812a022c15448078232201a04bc097212523ce7a98f5b1cd23d5c79d87211db50d6e1ad891291df306c0188b188dd7198c39542938dde043c37386eb05260ffc25443019f9e0c047e648e983ee07ec04c48e78e064a12293ca4313e2291c2938a44915f22bc45884b1143922ae33d88aa91cb00fc413439d873a380c49848b98d6622ce19283ea916330944588c20915727c40548b54914f24644f4449f8d5203d424f439f873e343244dc363128657c20a0c9fb028227f23ffd5f10a6e0db23dcc32707d51dae0f486f19172306a376d02f0fee408a359c8ab28b519b67448ec31fba3f6c77586ed1fad19867eb8e891fb61fdc7cb45a78cda198404c452991f600c44cb4141806227541ca953b22e64e1404f888f0a8614f48d5895513c2553cb2889f50282129c4fb4527801645544ad451d914e00c444d4283850612a2191c5e7007318442d240338a521c1c293851d084a14a426d80390c16137c37883230072136c965846b006514a62948711007214a426d92cb0b4e1cfc348835f0d6623a22d3c0390c16136c96581f709be35642d346b38a4e147426584248a570abc15540398a5600e4191831f0a5314a470c463d84b61b5a273c65b0ab900e601c851d0a4e1c1c211408981120404026876b0f7100e67218e091c5a1acc2018d9f09ce239401c87ff0eb218f4473811b1b5d18f6293851d083e136c4f088b3007e23bc201863d104e0b3c6c7896f1abd18f629581f70a4e147415182170c7a108a459c8ef04091ace019852b8a3a149c211870712ea14ac359908509b6139c45988228d6714742938711084518f6359863d1091232e43088ca91df132447348e983da36ba473c5270a3a107a411cac9006229d2269c82309a62dc2471c8dd048204b48ab83ea91c33f0c48b8fd88b2b165c2ca8b82862b0c54a2446cd865a1b341f548df82a646221f7c22b0c51095e12b83ee91bb0cbc49983ea91b70bec8ab90f912651cf6270812b0f8d008e14285cb0bb2008a307c73d0b05093601d824d0c1d2196380959a9047134c05489fa8c0b199c302868c8e9f027c59a473988de588a394c03d0325187635c829a8acb129c41143eb813e2cd464a800b07d62ea2275c395075e1fa43f79177235618748b8447989d61392223c2b3013109fe3a792910a1905560738912813f00c459f803116860554018827f14d62bd41cb8447106a027c23c80d31682126ea438c570a1245e204fd04d167a1a4c35486a716762d042c5871927da126c59b809f167111e60188447106a09fc5358b41006205548268b3d15ea043ca43954f0a862cdc9038b3b2a9a129c4f695871671111e0188155244a2bd213fc03104fd0556018844702aa29aa223c031168609fe5fd8b3e82ab00c413f85650ade06bc5978553088e2c2c905815510c909fe01889ed04fe0b445a0955d168509fe0188b4304fe00c45a183a10fca09dc38b8b410e7245c459d888f23563af459f427f806211e49248725111245645a08b3f04fe19d4a8a427f8062492444791ab0e4a043c39495612a8e41345358b39166e09fc59e43ed82d60fb231ac23d09b10b8e1ac8634826f0bec171409f813e04da275c5d709d5211e017884680c3018408743b18d9e0ec245bc1152c911e560fc88b682c70d8c0b142a9a7960aa23a4d3510549027e04f810e86b30d640874745a7a2043a38ec1fd0d9212a22d2c28d0e91157611e871c8a83043c2a044dd8a5e13721f8c57b07e10c46188951e8ab7156c8b843ed8b4a15742ad83ec8b4b169437b87450f29029e29d80a691ab15b46df48d1808223b2465cdf71c120a3471d48c7807e1f22462c2ab0f620262275c5d30b9213aa3bac2810049086e8688775043611f21d8c37d0761230e6e78e3b052e3822460c7631e7a3b7c0808e6c855b0834156468b9d423a2414b8e788a1b10c4345850c90e3181443848b980162c3a45bc08b00b20092456c02f0c1d22a602787a729850e1e27c83869133290c00589f08c47188c7c748959ab2227a443c36506d92216367872a90f30bf47a44873848a3a3a0aec55302b921ae00b805f0b3d0f065af8b5d16aa2d6c1e08b5690b3253c6bb8f0e849f2a8c42c824f1ee9044601881111a052176419909e90b3095455147398d52312a332c031136a2e1219ec679067a14ea13ad4950fd21fac84d917722b245a413a46478cca180c34645918c9e0d9413444ed82960092246c03114f5121e2c8912688f704ec276907f188d11e65998031190110d63368284869f33140188b4c85230a441a78a6e87f74c04a4841db823e) (ReplayFast.packedGroup 6 0x8bc16f87c110a206c405a820504160fac1dc81191d4240a410d8973205d0ee67ee80f9045e0b7c3e08851055a02d49be81812046049435e86b5205e40d4750840d0ce506c61ea82aa834702d40d182ab013200fc3e941a39fba08bc07c82b9206a0ac47d688f11d4102d607c84cd205202d47c58ea1005a068c0d885f302f23f7404c824701821ac41dc83d5822a3d621dcd0351dfa013424580db80e61d443ab90d30eca20c43e1941b01b61a7416e8fad072e0a261579018836302d414d41a3816a0a6c0e480b51f163a84016872f099a40a421f80f91fba026433e8247022a3bf402680c10d6240d4984848b01b61da43b687650b721d1c3aa88170f7a506c03984b905ba3eb41ab800b076e097458a40c1805a40a481786bf081e17b450a8288816b068c0d8843f01f23a8405a86912046527436b85f3205e05e449482551fb902d675081b1099a40a421f80f9045e3f741dc85f302f202d405d9023081624a4000902f0ea21ac412d90d3206a530c7d640bb899a07dc06080bb07aa594485c43d58eee19446ee90b12a3a052487943b9899a0eb6155890d113d068e7ee80c30556133407c8ea12646536c0d186b1056240d41c4cfad0d02530a0d1c23b05cd02d60bc84cd205210fc07c83eb0346030c3dd8ed1045e3a8410d902f081e00043a987570eba1f0c4d780b484371ac412f825b206a40247d6834b1349068e0bc84cd087e03e439f821b20465274750822f1252068a173c2b11f590a261598fac849b358c055416982d2100c6b4822b8d6e1aec45041698d4a05a43a486670d761804346822b068a02541268c5326460292126c4f709ea2162115c22b02d21a9435b93d90e1617bc1358257162200c4609422b8e1609340b486a50d6e4f642f782570455093635b86bb09ee1082115c6a502d21adc3698133045606ec13588ef001621bc58b422b8d4a05a43a486670d5a1adc35d86010d1a35f406493230842224c158804508c211c40728093280e143a0ddc1e9015505a6352824d13fe0a240b481bb045505a6331868502d21eca115c24d0d4a18043468465051211dc4ff86b7007a1c2c11584a909d21b1c37388fb02bd08ae0fc8267114a0f520ddc5d10bae174c300868d08ee1194352824d051227fc01e86ff045606ec39580910b0604ac01241bb8d4a1adc3859111049a35cc2eb85d30dfe08ac38482e7014a158c09481ba85cf174c12686a52a660fac1c480bb01161714af682e68713175c0a883f2849b00f4352860103f6199c143808f0d1a11d4237846508ee1adc3568821049a174c37f870b0e1208ac8888025025206eca9983eb117e05440f383f31e8906ee270808725fe186c76c81bb00622472126c43f050e07ec01e83890e3a1a9438584e90dce0fac0af8d75036a143c71a8dd11c5e38e41268e1c845708ac2b0430d915e22c450b84b718590b9e0f48d9084eb23d47754219807e1b0a0d1c2210e7e40849a2902f007e08641178fdb04ea409c17381a3022a3bec4508e9f005e0f1c9fb896e85cf4d14110902f1fb60a344308fc484eb08849a2902f1fb60a347e288610442046c7ab41a3807e0864117873f04424d142448f571ea63d640d18f5508923d5407c81231cd20ae415888ff115a3cc20d1cf531eae03e408b88f31cd20acc47f8f2e814b1bbc36982e7014a068c50189a916ba27ec5c182d10759068e0f486f903462c0c4fc8b85072e1c6413a41a3834614f41dc41a393a21c644fe82d11e7502960f480310a4e029475c9623087e044422981a3178e0c3468541a3a09a14f441b89d1225e068a229ca0313524c3468442e788a6588c37786ff0da60b9c018867b0016219c2938d7b1a0633d4685848708f619fc4408acb08b620340b88ceb113a1e4467e42e7ac46134c17388ab0a4e2d6c5aa867f096a3b4435d8ecc85cf134c173890916e627244fe44d3ac46134c5ae89fb05a23b0a229c6ef0d2a114c5018b5d13f62e0c5bf82d10b0e3c92229c6950dde1b4c22986f996b62d7c5ac871917e9114e34a86ef0e161b4c173858b121227f45c082d10a7a296ca0589d107162d4438b81b308a60e1415887ce85cf2df41738b848d2b10fc37786d30062002c08888670a4e342c243847b11022b2c3c680310a4e311c099889a886f07a40c14359a2ae1ee2011c0230536026400b86bf056e023c21a82b92c26060a141cd09148a12dc67640238536026404788c31aaa2084b1187ab104a1b3423683b10b060dec17c85d90509005e388863b0c8a193c14186d711ba238c01e87011aaa0264461808f002e057c34a802306b210dc1c440178c76191404785ad0c9e1b5c46e803d06b2238c01286f907d6455c00b837b125e1a5237cc08f064e1a545c686f906f6008a141c6450c9e0a6c10e87730506010c19442838c8a0d6431d864f0ee60aac49b82eb050524de32787730bfe08740078023055524060c781ec849f093c4804089810a0222499d27f1ba524c627b815a925f1be45c6492d83ce06c40f6492782e24eec0f149259f6611447db492183ce2e7a415c02d124d1b6623580410db1168e2d19475085620aa1cdc5e50c5a00c40058d0b07360d3a48fcacd17923424a948d0c923b2a545c78c1f2a52306a307c3770c1d036e06d800501b924667678da31fb50cb6196810e922f3d6479d82991d71158635b86ad28be))))) (q (q (q (ReplayFast.packedGroup 6 0x351405ac3690745021604280b19eb200ac01d876a810b3a847ee800702023bf401d8f590576406402c8e3b1c7a0e9480481ed031a0644a2c4007805600ec453803b0a4e1af47ee800720120e9480c8ea1005600b401d902f04d20aec77e8721204614ac235947f1f8e0214b1193fe80bf0ac415540079d423f74015802d016a097c12c902f1f5a211ca6188f120461ea43d690d300621d743bc87570f7a0b6402f84610e7e3b4421f82fb063e00a446c80b11e46100c00390b909c6051a05ac02b0076229a039c43f0dd900ae0398efd045e00b401d8fdd01ae049c8048ea1009a040412a80b50a3a40bc14e87d50bfe4b1c7e383131e4607cc042910d1ff600ac0be41279fba094475040d79d4201cc77e8fdd1da203f4155822f005a01341288255047600a4804902f1f5a17fc15792c701ae44e410e40d79e4608bc0398efd1da201fc016827701ae0c4c10f40d7a03200ec28e8ffb03ea049c3a1876701ae07241ce407380e63a820bec83d0f6901ce7ee822f04aa08ec8178d991f5900b67c5802d1d42091c7ee402d9d4208dc7d68f5900e60aa414d80991fba05f47c5803b1c7638f401694c303621ea411688210f3e408c79195990bf240dc10382fb06063fec14281d50ee21eac725837d21510a1601d8436846f01cc158809883630a6c7ee817d1f16530c87e81b0845b11ac020882682fb3a847ee807301320b9c0be807305363e2c1239029021a00b401d88a90816408c0f7c0410d8505f604c8f8b048e40a4086807305620e22039cf8b1dfa0a6c7ee80991d4200b412380732052122c06d87050f821ef43d088310b6e501206dcfdd20523bf4080808f0d2638ec71e80db02fa40240f78fad11520cd4207840b0caa40bc81182850efe11cc231882883df3f748148efd09160404349803b03de5434b1141ef9a9a286206dd0290916040402680da80e73bf47ee8ea102023e2c123802d009a0a6c0f7817900e61d4c3cf822d036105f601d817d10423c8a116cfdd1dfa3a8414d803b01321b6481187210d7a40ba0f7c03b03da3d620d8c43b03de40bc20090228347100c6b440dd8dae0a72060c04d1055017e7ee902f047a0b64423902308d61184348403b9fba3a8402f9023018240a4205802f034600ec07c822d1dfa048406e8ea1009a408c814840b005e40bc21086bf04aa25bc15e82b30ea240647e38c270eca02140d8839701ad037602686b1206a122c18d896f0ea21d643ab87651062205c3e180dd01b21a7425d82dd010a084c1d282891f8d08b606081a307aa0b7a060c05f20463a8435e902f0d6a3f7481a87211dfa04647ac40b584aa091c81786d71f15017e75082ad046e068c01d80b501f238f4116805f00ba0d5c1dc8f8b018202621dcd0bb2596224c6ef43578ede08da116c0411b9608b435f85c9099e0f82156c64d05590c6e128824720123e2c3db829d2b2e3f1a11bc1a3046e0b7e48582aa846f02d426790bb0535068e7d681a31d41086e86a82d9000a4afc3e041a3834608ec7ee41a3807602d410d81a3080608dc81190bb055a40bc20790290ede0a6a156c0b5217658e414d423781f2211c205902f0d7a40a210dc02f005a00ac8118f8b1e46182c8689451063255a20d1c04f007603e403a87591066068c8178847046e28548118f8b0bd2011c868903706420c6cab441a381f23f744548452807700ec327902e807718ac0d18efd00760a6c04c808f1fba02d4750826504360acc81a872120460a9e02080ce8437068c77e803b1f1600b47ee822f0ec24a3a0d1c03b07aa0a6a01dc0b501f2068c750803b205e086c12c84611f5900ee750803b05563b447ee822f016a03e4328825b21763eb481186bd2052048420582b911b240d44d3875084373a8401d82ab1fba02d4315826905623bf409084cf217624341f941a39d42082c1f5820f055a3f7411780b501f2068c16f87c110a2112410d902e834700ec768820f055a3f7405a80f9054e402412f8259205e3eb40d1875a854f082c1f5820f045e0d5c10d902f03461cb201dcfdd045e03e4153820b00760fac75083b920120d5c7ac811b043640a43ce902e877308bc12f8259205e3eb4308804f218d0a9e750845b205e03e41539023108e0ee47d642a788ee116c05a80f92176100c8178fdd045e0a9a1dcc45b205e3f7423d81171dfa1ad41dc447b805e116c817840d08ee3f7411780f90d7e06c415f8efc88ef116c7ee80b501f211847d6825920120e947ac90190236119615e86be88c340bc11782230c22211c3c1826920461ebc85d873f1066100c19086330bd240da22dcfdd045e02d407c865104b658e47508fad2046013c01786b10d7a40d481494c308161e9a229c6b1206900ee05a803b1fba08bc07c82df04161f041f5875508a6194412d825f2c723a847d690092046013c01787d888a73f7407c822f05be1f04428803b041e00fc05a902f1d42112631b81a3880610341f0902280773f7411780f91f1600ec81785ed03464a540168ea0834700ec81780990536023c7ee80b5019e068c750826500823bf415983f3a0460ee6390903480770a6c7c58fdd045e02d407c86490ca24b5c811803b1d42068c77e86bd2052102c0d8c2dd282a25ba0d1cfdd045e02d407c81a305be1f043d081b11f160a6c0f790231d4210ec81786512c7106c60d18fdd01f2) (ReplayFast.packedGroup 6 0x55c0c4c60f0bb90556366870b1171050636786c70d9904fe14d8287013103061ff83ee80970304087814104ee02642b386ad0cf21adc152804b07d645bc09f82c7059243ac1d0849503ce154c1b6954b02aa0cac359415583120c7436a8538827f022c09f855302aa1ca40c9905f02de15020aac115116e25c209fc13f022a07b2060c14104ee026433c810f01820d940fe82068183050413b82a500960d9c06091c5074206cc6058bec8183050413b80990d5a043c2b386b70d760a941f5836702f21c2c0aa81e9022a063c2e080f9058e0304a5190eb1ba257020aac77d1e5607fc7ab414187d605540a0821906ca070210cc3a304310706388877d136105060aa855300960fac11b81e502820a6c0e08c0b007a25c417880ca828308440f281410d761adc124874901fe0ad415881d5124e08c45878b1d00ba09c41c8901484e31ccc47742498d6e1aec10881e5028205c41f58c0b020622dc9de92cf10fe10843be830c828305e4293814105c907fe12481ff1d12228c7ef41ff83fe3a8c815810d0f3909267e488a31d0908de02581551e763cac09b823705421adc3568f351eae3d6c12481fe846f05c462d8553053608dc0739043032908de04c817104220facae981e1033e0abc0898231163a163c02e4155840e084402583eb027e055414d8675043f0f24101862d05220eac3f487eb0fde45dc8ac91ab03d62dbc2838b8482ab07b40738211021e02fc05c811b023e055409985f709ae0e2c1e4820305220eac3f487ef22ee46ac0f58b8514ee50d41b841eba922315c53d415581ce03e40aa871101821df47c48e791eee3e1c20781eb05b1055646d82f30d650306388870b0efa055484b830f093a42640608f1e82ab40cc8168ea501823bfa09fc20707d63cac09b81551e1604fc5cf41558b8a410c0aa90f6840f0fac0f3821f1e5604dc87c933f1e821c2c17e8f44826f3cac79d829b1d721adc3568f571eb617b41248429271e427a025c3eb087e1a3c397829b0132031413b8207009607b47ab8f3b1e56092409b821f02b643e4271933f1e8210e438584f710f1087e79589211e1604fe385830f1eb904de1ad90f705e204fa025c3eb0e5e1a3c14d80c5013209dc103804b02de138400c83eb043e08440d7835b026e044c1578926826f16ac2a99459077604dc385818f236e1df458b876b163a2c64a66805c826f18b409b88a50da6245458e915f1631087e0f48f571e763cac12489b107d6044c1b282af04331794185404b87d61cbc347829b013209dc103800704f6043c2ed82190096089c089421982e64fe417885c10e160a4c0e386b28097012c2a98daf1eae3cec6d88a130c6a1c0c0df8f2e840f1c44383813683ff17b484f884d109e42d43cf8d1300064a3a0fec3a104ee11e43f241f5841609ca085c2990d7a3f6c14d84cf21763f5c08581fd006207d45b041fd82160a6435e8fdb0536133c85d8fd719ca07d62068e8882170a6c21f844f02164e8406d41df96aa002c20841bf82e61fea0d8c16f029206620c8c391144906361ca8b5a82fb3f9c745840d1fc5051e0f39626824f049c11d82551f69049e7f782431f35042e22882991fad042645c816906b1041658d8b1d15e245d458c40db81b640a2071cfbf051a3f3a06dc0e31d99036676782991fb5035e359816922ad02c6675800b16a502160d983a1070901fe9c181f90f2a077a03ac1fd065901ce0df8f1c80bb301c0188b0c80770ffc29c805d0c5100b63a7809f00163252015c02b005a095440d402d805a08ec3588faa805b1ac474f402b9f2e3a243588330800f3d64003803b03da07a40bc8899005300c40a089f8800f001c81a86b50051009e01f802680533f740399028804f0ae404c4007804e00a40039029005600b4349803b0d7e096c36b8ea10d223b44aa181092045009e003802b005a1a4c7d68fdd004e01d475088f100fe40641d2900904be1afa03fc07f005200b401d82b504320aaa03fcea11f5a01d40039029005200ac77e8335128a1974001807f1f8e036c76840759fba00a40039029005a00ec0858105118e3b443618efc804f3f740039029004e01ce0868ea0804f00b401486912046001c8148fdd00561a4c438821d1d42009c20588a88053001c81480731da200a40858fdc80533a840398ed1000e40a4015802d005201d47d68fdd1152086c201840b087e42ec811407580ea01cc02f407580e63b44003902900563bf403f848b1d423f743828d9301b101ce0039029005600b414e8fdd1f8e01cc77e8105230d01ce750802d1fba0a747e38007205200ac08693ff05b2000c00287c10f7a1d5430980751f5a103c6ce902e800f00b47ee8ea1000e041c0808ed11dfa01cc0428fad04b2096c15d9009205e40641d280b104160a7430c8fc70f821ef432e8851216a07fc138903706d20bcc9a140b1805a01cc0428fad04b640bc7508fdd000e040477e81071da200ac01d88e5045a10fc81194110bd610343a640859d423f7400381071da2040477e802d007e00ec3618ea11fba001c0808efd1eb201547ee8ea104461a4c0168007020e035c76840739d423f7400381011dfa041c768802d0d2602147d680730162035e14e82c48163035c058407380761a4436b807311c9035e7508fdd000e040477e82b51f8e3d640ec80851f5a530c3d490bd05a2)) (q (ReplayFast.packedGroup 6 0x91c08d8711055a1a4401990d10186021c35f90bb259600ac44985490c450916122805c848f10f4122c77d0e22073e0e782451d12092c7bb424584a2091473c41cf9d2a3df41238fce837739a479d805d037309541288f570e223d120c5d5d90095060e345848f081a3e120bfc099011e033a0b1c40d1fad05567ec8fdb08123f5a0a5cea3204a103481841419d023e9c2068faa827f133c0584109876a066207bd0b10161035e1fa80b081a3003c34740298a4e00c44fe89fb13f20fec01440cb813a203a05dcbc300622bfa056cfc11f86102c74240ab94e600c4562409596f600c4680401b80361afa02bc1f903ee00ee42a826500b900a60148526802f052c2cd81510bb642ca007c00f0ade15ec2ba8581014a005c23a846900761d24055891101a206d40dd8511008a055201dc0170d0a180c23480a50e7e1a443278056802f003c00b88bd0536132439f860b008e0f8c14d8163125a245a00bc00f08d60254056803b0d7e1c1c00b403b8132023421a81b3007502b600780bb00ba025404c80a5015a0ae406b40ad812a02b40208c49019611340c140d78ade160402083c5013202342ba85a7086a0acc27c88552276005c149959e81970254007846b015a032c04c808d0d7e035c0dc837b0246358c383835881af026406b837b02a9035e2f293d2819702642bf85750af615bc06b40bb812a026406580ba81af0ddc1d140cb85661ac413240bb88d6227a056c00f011a234204ac00f011a010447686910e7e003c2358041014a16042b7889f0d4602b414382b909f2048c49683c5012a488485c40ad8d221cfc0bf80bb125902964748475019102560b987f28077079c0c1402385d60dfa007c023001e025423486030d0a1adc064803b0e7e015e469831b0dde13a487d90b88077003c04a802300ae4d4405283eb0762035c0658365007617143d2403b801e025430186850046032402b9351014a0fac1d880d701961c4c2aa86b7052a11a46be86ad08e21434272803b01ee04a4056912104c903de02b83b1019601140648774814b03dc1be80a481ef1e9400e80f7014b0d840844095812a1cfc0528023001e13342338033010e11742c1860b0e7e1af4155866f11a60d8418740a5801e008c1d680950c161cfc00780230c9e234c052836106361c54219853308fe166c67990b8822707b448b409580460a6a007c0230d22003c234829a801f008c348800f00af35f414d82950f8d014e2a78f72801f003c011869102261d2406488cd0c0615f42b985790ada014c1a2860f0b5a09fc1be84dd0d4e03040aa8109008a1c4c0128129223202b416583e300ae112c2ee40538e92233414080950dd60ec40a0810903762404ae98052801f008c00781138d6e2332007c0230192044c007801d0a21044e34880230e92032446686030afa15cc2bc856d068a183c2d6837d09ba1a9c06081550212011438980250252446444b824c804711cc235847505ca008c0e781130d2204fc04c85ad02b71a9c173413f8d2211d423585fd079e02c42fd848f081e1a2a089c2e508ea11ac17e85cb0c16181c2fe83d7027e026435f837d05661b34089818b02b50bf6011847308ea073c172846b05fa026418185ac85fb11d4011847305ca11ac39f88d30ae615e4474864f06c21afc33582e30dde13a46308621274d008e172847508d611cc01181f70e7e182c34882fd061a13942b98579113e19aca1f831b8c9e0d84171430d8d4e0c32187c0a505c50c3601186910c7e11ac23a86be86071a9c44f42fd91a6008e172847508d6008c30380230d8e23a404c808f0b5a3564173c63b0d7d0b9623a82e5118600ce26d803321710b9623a846308e6160c043873f1aa90b7e7ae8f2b061e3c2a16ecb5f0016342a162c6c70d9e0ca2156c8a105531084058428984160172142c549256509ce21892fd016109c6452805c849320147274237842a0a6a082c36104161fe419c832f04f616ea058c105016225645a98cef22aa33b210cc64f06c2084e105826a820b00c40828b6716d2084c37b8395239614f41c081c516c5084e0188b6916ce54ec3a7410599d600c45b2409f86a613aa02ec21900622c74477805d17f6299a02ec10500ba086401888ef163a4924447913123662bc444887f12356413458b854d163646ec04f954f0692166c9058732820b08640188b1d11de041411b824907a6489441a904d162e058c58583bb0425092611b821900622c7408291c513d20b44aae8b1a846f08640188b1d0dee0e544778a6714822c6a082c219006209dc11b8a67163604149d5809f843200c458e9173111e46ac477953b209a027caf48b16820b08640188b1b046e299c58e88ef07420f4c0828b172a76156404f965106c607140a984590e6508de4778545043200c458e890f1635086660f8b0f0de22e3c8aa8c1c840f3f64744840b1fad07fe2068ece83833a6c2288e5083133a2440d8e9e82d3219c5ae41598df61c0c37f82f906b102ae2b781b301a1014e2c0857d0ada1d2414d8667052a35f435686bb076205540b483590e261c0c0c48d1f235a20bc346815902b6183c0298f8f0156225c0f641898e920ec414d815502d20d6435b86bb0b0215b414a8d7d0c8e01140e08361052a35f43a480c90312282c07f93230efa18ba0c4c5810afa15b400e8188838316042be856d0b8a) (q (ReplayFast.packedGroup 6 0xa4118804f016201b403b962310420174236826106ca361c38691511045013e118803b0ca60172013c01b0052001c00a81030116013c3d886c3118a1a2c0208027021a3f5c7ef83c705621fd41188d411f2d013e0568403002a006c01481030116001c7ec8e9d0bf60b3c14688211f863c7c15c902b05623ea402794c30f5a1ebc3ab88332c6e1b8c80287b7204d02b600a801b0052040c04580b1015a1ec42fd40ad803602b401480150206022c08687b10d1502b60148103002a07bc103403589da2a0200dc035001e00540159357003500d60568015006a036435f86510055036600a80d9013200d4159823102ae4d5c02e4157811e0a9a06cc035015a005401f80d925961a4439f8549045e19449d380010d7e14d43f98549274e14d434f87d3019e079c04682bd03c5042e744828d1d09036615693570dad02b626684cf006b005400d8041217605fa00dc0150056006c266864f0559006e0588015005608bc003801b0d7a1ac41038297051a02b401a80d9203e40947c286570f6e096c8018fa7066e0cd480982b51ded036600a840b040a17ea01ac297045e39e412d8247022a39a200dc015055a045c08d86b511e5005601a8015000e055c00d80d90162058ca4e810b0d7a07fc765416381b202c400d8015000e055c06d820708160a6476540d98036063ca91401b806a036426780d9002a0a6c34880350242194400d40d9802a0a6c00790ba802b00543a480d9038230a40e080b1002a060c48c807702c610340c041c181b2063e267803483071ae406cc6b701b10606728828b1d09058e765828b1f81036600a874901b20ab496590bb0a921a4439f84250a6a1fcc01a8121024a039c0f341478ada198c42040d9801e0ab200ac6b7006a1aec156800f0029024e0838eb8806b00a42df816305560ac40498007028e1f2435e8035048603620b1c0290d761f220a3c7c902ae1aec0034113800e1a2c146947f1d09002607c82ad2c461ce4264800701620a5c14680090305001626480b0800703e4b114001800200d400184cf099a00ac13290bb0236044a001c03b006a0004001800508d61324089c0b100cb24d473440058002000c01a86bb000e1ad4a3f80650806044c79781811ead000e01a8001000611ac26480b1000a01de74481631fb500160008035000611ac26480b1000a002600488611d0900264308fc5081a3f02002c035000211ac26480b102821ad40a58615087e1aec003826d0b4a09fc0c085f12041000e01a80010d76001c35a947f00ca100c08980031f2e3ebc7d58f9304a2195c30a86e30bce07cc14688b7109a214c4198f13216a20c43ab87c52722351434c82d70012001439283910b8e58dc37a91648007000c7ed8fdf0bce0f62001c029020201dc32d800280ef06047e24003809e0a340a390311df6530c112892b0c261f8c3d480030ea242f403b8d4502f20e444039016828f0a3414941139d123a0474f8e850bce0a342734065816242ec26881410296121432b86150ef63a2474284970fce0a34aca403580021aec00386b505560a6c03280350052024c08981471fb606062f3962c828f013c08384d91d9d044e01485bf1d123a7c75185e70c22195c0898047028e06042018dfb056a21344198e9910621f1488a41478cae179c21f81470d05044e75185e70226051e42d8851213d00d607c84cd099e42ec05881410296051c7448e511d36070401a821a828f013c6d08fdb108e3f5a032c0010d760a6c00386b501b2051c0588157081a0194266810b21763b2a0abce8905323942032c0290d76001c06c840d02ae041c0328eca82af01947eb4147800e03642f38403099e00a403280930c2218cc426884f21a6210c3c181139d123a6c728836f1d45024e7408f97020e3afa032c29b0d221cfc134835f02250006156828103d604940908065000200543a490bb25961a4439f854904d20d7c21281dd090614d40a3856f17d10056090801b0c06199c3464001850207ac090801b055a0a040f5806500ba099485d92cb0a9250c487d84030416011c30582690242049406480f90cea1ab4a16824b0126005406f8000802b43ec20180f90002076400a81568003079c0bc80010eae09320abd1a70405024e0c7809302ae04b46b184d50407084410f4065801e01943478cd5055507ae15681eb001e030a0f5c02b04d209940f58361268907ae156802b04ca42ec13483610d4202e40158265040a0a1c09186bf0d260ab485d92cb0a92109429a826906920104067820b05860e2c1b281e71db208441e483ab04061fa43f7917723564d6c0f58b84850f00ac13282ad21764b2c2a4943121f6182c9da8041022a022c06782868527179c2ae428781ce260c7a880150bc90a06156802902061f2401d93bd055a1f24081808b10ea001c21f800f053a09fc1408fdb1f2e3f642228fba850304347d4902706463f0a13fce891d023a7c1918e8484a33e5c77286311f25077619081dc849b1f0c12682d91fbd09363d687c30d5e0b647cb424b9d123a747518e85077a3942123ce811d463a7440f8e5881f73a2c76280fb1dd909161998fcc823b49bc01440dd823a03720bdc17b056203761d38028805709140dd805d00561e6406e81152a3600ac122805d0f32091c30f8de5010e03742ff88e90e1e1c0435888492b3500ae122805d0376) (ReplayFast.packedGroup 6 0x153c058410f821e12a2090c95f176d03be67c803116e503562468ace819b16640ce40a3a92215140b383530b6101661178f450093096412f800080471634018809f0046068402480590d261aa405180d5019a10ac25383b30a2a4f942d980b1257a20d441b8549099e267c84d8187119e346493484170e2e09dc1c583e7070a05b414281b50c9a0e4a06ac0ef0091016602480230342027c2c6803100b2028c06a838b245a359c934899f159e426c41a85b327da129c05895870199035604f802300b2028c024858d01de033425380d52a6d03be00481aa81ab06842c6842b094e2c8c2d980d3106e07ac16440cd806207ba02cc049004606842d4883b0982452ca7a84c701d614842b5857d0162150caa98835213649a41c582c904ee206409040498046068404f858d006200a4024838b1ace4b0405192690d52426c41a85b32ac2218c251827319f101260f480290046027c02480a3095e0352024c029019a1a4c00492e504ee1b7c39b93ab059203bc02c85a909b6152c22a804b2766178c09782ef22320124a2c40cd813e200c05186a91eb5028e01891551a01008e0188907013e1c8c37b854b001209dc05180cd1e8e1514aea8835270a2ea48bb838b0dde051c95e86df0dc2008c8d691b50d260ba46cb804506320b243ca82a481470024051818502a608241b181c508b207a20c2c27706d2012c0c283650e160bfc86890b711aa58c4a28418580623d147e78fbf03d203e416d87bd216a211441f8ec70546001a051c0090a9600c4483809f069207cc07e8185014600a20c2c34900121c8c04f818502a611640e24185869209dc37b8031120e2ea4025834d00ba08342c8820f0672088c11384e5030a0e1c1c582e1270a4b6c2848347111507ce13b854b03561a3c0f482ab1a5e02f42ed87ed2bbd07be8aa8cf883d7346413b41e3836200920efc653016103f601881df07b503ee07d80fd0202041c75740fd9ca603f472d40ff81fe0776090802883af0aac03c80dc82ab10840aa80b0809b013474941d3856200ea0e0c1d303810736ae984ec82f705ec01d41c183aa075c26b418f880e33c20c1cb55096a2d6a0b4c4b70966104204fc18f0052027c0188169135206846848a030a5207044d5891f073e39148c685590a86341425381830161070604f8031031e00a45018169135203ac0e080b1067e423a0e0c09f0062280c68481691bde26a20c7c09f0062280c6848169135203e41cf855925820a0c25a89ab29fa33da0c1d58719ed027e5018b83013e28045ae409f96ba060c4d4809f23822d3c92489b5111e1d3c8d5904d04122dfa0c1c09f16ba07240b58a030dee489441a8b83039a41345bf8209269e1d3a04fca03013e14a40c189a9244a20d45c181e90ab241345bf818f016253d4ac39578831f374c2558b71098226aa0c1ca03013e2d740f280291706060c5a789b524921d3c47c888e8307027c5c181e50052280c5ae85291f4a57b44d580d3095e110c0c18835209a5584aa38b7f16e202c42259212830757b406983a1072a061c8bb91710abe1c5c94b87e501620b44b1083af00ba0d2c252874e813f00245ae809f169e0e3453c8b8303ce07b42a280e714061bdc4d9873b0f0e223c2c491ab16e216d40618730813f29e40b38b5d06a6060c4d483a1013e1f9436f871705c2280c32587d7060d027e0c189a903660e8453c8b8303da2fa42928535140615142d0816716ba1bdc04f82cd00ba144c9d389ab01620fa425585b5106a45dc2ad91e8830707240f34181a03a3e0c1828ff6821b09ec086417f80a6319c9a541638c9e099c13b86db0416051c34391110a2d0576096815d26821c520aec54b02b9055e2a880b081e70ff40794147842e19e404c41138efa570c118410d81320024343410b86c20c92071c3170e0e0366135805d019f093c12b8aa310e639ea066c03500622992063c36320bd02b63838711048102461318270801f003c68f404f8b0e36da026cff3081a3fb2010c0211fe100ae7e796551d8d006e7a98f570fee3cba00ac38f07b5002600a80090036010423a85e107ca136c2a496230f961f44067808d009a013ca5e85350a6614b420c81470e9613c427980cd005607ac48188dd0d9a0be417a826f20e1013e00a8009003611d4b1185e107ca15249d3802a809b1aec0044037884602c2013ccfd00622dda00dc01b001208ac21380b08037002400d86b70559006e00487390029002600480ad002a00dc0278091009a18f403b80b1004e132400d9623002902b6013801b002a11acb114009802a00dc0278091009a18f4013801b00520024116846b0db209d40808112812300dc00d88cb0029013e01b801b005200540438e0b04421cfc004404d802a00dc01f80270036588c3d888610d8611b40488007002a009c235810b003600a413a8101006e10fc02682210f6e038c7cb85ff11d2013c1628501058d013e18c8244809b00540048660806f009c00d8029002a026436c80370d7a002201bc099002a013c1598fdf004e006c36c8fd71eee023c345800710420ac478b8eeb009a02b403b848f0efa00dc37140ad80360054063804f015a08bc6f340ad804e005400d9623009e1a2c04c808f10423c5c21f80071eee1b647eb805d04ba0edc18494e10f461ff41e5870722a1013e00a80270036026436c808f0d16)))) (q (q (ReplayFast.packedGroup 6 0x1b6061825703b9019e0178031002a14fc04f8dd9192a008c0368067044e002438d406d8046154c0a78e5502e2002407c80bf0209019e0178031002a14fc04f8dd9192a019c035800904f202e43fc406b803a008c1b18031131e027c00a859301f205c4137856902420e2c6859249111244bc3f0915916ea0332033c0230062005429f809f1bb232541b1898f0aa6078a017c067005e01740378e68805f00c400a853f013e376464a898f0046154c0cb802e80cf008c01880150a7e027c6ec8c95131e01ac03380e1001202e406e406b82e6031a033c3632bb252940124063856e026201ac0150a7a164c01880fd276233e2011c015003600c456580350a7a391406a4015803600c400a8acb006a2b240118121249a2b3a028c17304c500be30b8a04802b00c400a8d03005e281428c8210808700644258050805f00c427780158aa60052016c0e10049005600a8121013e008c0188d07001645545e24015801600c469281a70b1a002c04f871f005a00548e69335026602740218063106a20dc3ef9159228e5454369867510f642dc155802f04da48641ba40638b42521c2d985030285010e07e924d01dd005604f871f034e0da42c6800b0b421e14897878f213620dc44194870b66545428185f5088203f400a9268805f01d41f582ab053609b4023860b06ea1e2417087cd25de017410e81b904f203e4012813f01ca03fa016c023024203c42a181ff171a4b24983401b82f2006c00581e70376006c7a38837225e20d484d800b0b1a00c4004802d024206b48ff81c3013a00bc1058aa1175100be2a2829b0cea542c04f402d813e006c0bc800b03ce002413b8f3500463cec6d6822f1e8e20dc8ac88350b1a1684018802d02222f140d089230cb23acca06402d9e8e20dc8978545001600c409d94f11bb206f40658ba8803705e40168125003601ac02e401b82f200b4092809f001216640178a050062024c79d8dad1cd20de440a806d020203d4475812f03be33f401b853507ce3b6409081a70e3e168c07e801b018a0aec03f402d805e28142d5802d00ba0d5408587110efa00bc50285ab00620024016805d06aa042c38887130e0602b402180b301ce263c10b9567063e018c7448e611abe3a7c09d823d1a063a04afc90b7236a43ac3c480b10226167a031c031005a02b40178a050b5601741aa810b06260c7c02195670e221c4c38182fb131a26444c7806300ce01c478b8e091fc23f347ed813b026a1b042f482430dca3e5c43490eb0e8201f42cf4071805a01740388031001202b40178a050b560d54085831f0086559c38887130e0602cc073898f04aa08ec7908e371f5604ec8758d030162167c8da8113823609e46d2410b8f323f3c74a8e1b0e1e1c0411d959b1f3d02b6018805d06aa05e464a836702721e640e783b51e35010e018805d06aa00240bc800d00a208540218c9506ce04e478d40518226073a016c09f001216640178a0500a2083405f829b0e9219d413682770242069c38f873510ee22043ef878d06ea47348fd82e10266042c0164051805e281410880310012263c1b0820b04264a7c056802501720142059c03101ce00244c781b904fe0374489805d017e02e401286bd044e173c050406b80d639a2034c1250371014605082790ff100be0bc81c903ce05940d080311cd23cec017809300da04041bc8815020e072c4758793225e57d40e181bd1a061614099819d09f500be004803102f207240f38165005e00a414580c30b2e33d2017c1790392079c7348165006200240dc802f00d23cec16a87bf0eba06842518051013a030c67a859703861e1484d869b26bd01460048eb901ba034c07581cb19fa1e5c1f48813028a124c21780b2805f00240188f3b05aa1f043aa8e69034209cc67a85970516128c0f58cfd085600bc75c957110be072c0289388805f128c2cb809d022e070c76d878b12de202c0179076851706840149361024509ce0f78272850f12dc013428582da02c209ec04102790a0e234878881273cec0498e68825b0b7c096933e81d303a40914281813211d43a441b99e7606e4734408f811e35ba13fc8c1024509c61b183ea84bf18341bf812084b706ac12d40d1800a1afc06882a8801f2334007868e82430d3c1388121085a179412f816b0dee06b4482905c84eb04fc1544273818600a2138c00b04be2d12133c6070449098e0c2853884c3055c0ca425f869e027c21680312a7623f212dc16d0441096608f8025030a4b8a0f6c1dd0052039c0f341e9825e035c05840f981f207a2092c0f903d900a609280288247048c01441ef83de00a20f5c1eb005104fe09f80288187030c0144257899a00a2128c4c70051045e08b802882330464014411b823600a208ac115005103ae075802881cf039c01440e581ca00a2074c0e90051037e06f8028817302e401440bf817e00a20f2c1e5005103860708028849f397415441f183f607c2126c38d2291092e1b187fe809f14f402742478b121592011c00b00450916302829e848300441ad422d8b12165203ac1f700e9089620183e28447100c1ef40b1884a02c2110c41d0161086e20f80b0840f130c0584203883602c20ffc3cd016107ce1e880b083df132c05841eb898a02c20e2c419016106d632680b083571904058419d8a9202c20c2c3f9016105b61fb80b0825f) (ReplayFast.packedGroup 6 0xac347806680f303fc08180c280db16ac2b880f9018611fa033c00f00564344023860b03ee01b411281a30b361b9c97a80670bb605bc967406d801e43441b2802b0c16011c041803303fe077ca9f80b10d8e14b411a92dd02be04ac45a851b0d7e0afc07f406782b611fc219810e8057003c86883650c16011c3c481df00ce027c1f5808300da4b3c843815d06da14cc05884a3027e03e4015811301e6162c8a28022805701e4180834b1d2a00ac08088b71ddd01e61a5900d210e0662036c17100da03e409f4067801e434430580470f12077c1b288e706da421c0c9400f801e4b2c377807906c657a410481530c16011c3c4819d03ee028c07c95f10362092c0b981ab004a019c05c80e11b49028e00792cb00f2054c1b1860b008e1e240ce8171033101e600780470146041407a8113045a151403c81210f0e03ca03cc20b00ba025c03480788147082c02e835100d2003c105809f0c16011c96587890156027c02e819d036a04fc06880f101aa028c06580b1012a43ac253812681bf039c09140d1a392027a063c079024102ae0558411292220d48bb917301dd025e0f381b880f30e8476c80e70bba05dc2de400f801e24b403c405b83ce120c0ea80df00b501e610581ba80e31c540e2853880a303e40dc400f81a2182c02380830416021c01981f710ae003c0288225038606b40d885db004a025c1554051801e082c02388570c16020c043803303ee001403c86b1018e02c41558535030a030c45a811d038203e2007c0470c16020c0078071044a014403c40718416054c0e18193033205c407c40518b02082c023885701a2182c0418071010e00cc0fb8669110a50fc3958979232e1b2c112800500a2176c46640c7853a031a068c46708e611c42cd860b008e089415580ff057201e60da80d080e301e497f820b008e215c038816d017a09f4155416d8c16011c04181f7004a05cc08ec19528a2066a038c04700f2182c041807102da021c01980f9036622d408e84672919047608e81d901fd04760b881b3051e0e0c189819880f301c4105806900b901c603880c302da021c023860b006607dc03c81ef08ce11741128583036613e40d681e70239070eab39451236d06b6023860b010605cc8cb81530642066203cc0c303b901c602381f7035a01c40b692ff008e030c04380330f8e0aac0728078835b082c02e81ad023206e20d6c0c3035a06cc0dec1e7005106b60618087006605b43e386fc82db182c0fb84e5035a05b402381bd0356014c05841bd800a06b62c0856d0416011c30581f7044a0174285800f00de02b474e846b0dde465c03f400f8186095c00741a788ca08fa0d2ce99081a404a0d0c0071d5a3bdc0c1c6570319002e0058182832f002c10f418d80160bda0b5c00b0cd9059600583c082c3002c1e4414f801606320a4c00b0521050e00583ba815f002c057413b80162d5a09cc00b16f904d60058a768227002c5ad411180162e02082c00b16a903f60058b5881eb002c53740f380162d7a078c00b170903360058af8819706d410381e880bf1aec02f80008047008c09040c7857203fa059c0f91ea902b62568286814304947aa407d801601f204dd2fb032a05bc0eb408382ae1534112407f824a024a03ec2911e8901c607284f8807f00fc6b7406d8a6a02c2030c1f500b900c6105810d03ea1ba42dd84ff222100b605f823680470e8436f401fa0b6096200dc5c90b9a029a009c01f002635bc064401584ee0482006c1030f9203b46b7400b80e2002c090806100da1c8a005c031005a342c0388bcb02d6005429e914d01a6006c0d0918d0716008c1b1800b001a0024af8827702e60b241618dcb03be084a016c01b00464bfc038800b06c61d1404f80150b261c6437b80092be2064c13b915502e603e4502853d209a4e1441a8837071645dc8ac92bd01061a4c10a802d059101c60058023003605c4af8406d8046006c1b1800b013e0d0c92482e11112058419440618046006c1b1800b013e232455083990da61e4c4dd83288037084404f8031003606945d4404f83be221a00dc09f002a38cc050400b8266027c01180310016263c050814f0292006c0908071006f05c4137401b8062027c8e68785213645dc550924905ba2812005c09f002a38cc1f580150266013c1df800b001a008c00d8035836a09d200dc0f906c6055c11a81b5006d003600d80150a7e027c6ec83eb001a413441b86390b26008c1b180610aa600240d88075003200940b980e52be204cc622806d006900661b1801880eb038413c80b903ba01ae35d82aa8037003400580150a7e027c6ec8023003600c425b80f91eaa06e402e83650c9e3d5c7a286bb0d6a0d740038f5b0fba179c42e406784f209ec01284e909520bb4194402f89c215dc2bd809b004900360118031002a14fc04f8dd9192a0d8c004800d0033053c10a833b01c60cba006c0230aa600c400a853f013e376464a836303620024006806700ba00bc4c7802500d609e405c80e10556077435c8798801b00240118067005e00c400a853f013e376464a8363010e154c006801903ca01c62508a048033017403787991abe2192006c0230062005429f809f1bb232540b995f102660064006806700ba00bc1b1898f01e608fc67e862b07d2101467a807101f212b420a826f10024c94090407181ca)) (q (ReplayFast.packedGroup 6 0x71a002c03306ca002402a80c508de23a405e804501f2047c019810f07d6001404f845f08da260432792cf026604446a780670e2e36ec029411180aa0024062846f11d202f408f92cf286e0542019c045024a001401986bd00c9043e0028033008a043c35e812500c9043e1af800904161af41354033801200ca035c06b024100de01b81208217145c090410782c60482081c36902b103f60d4812081f707f40904085810a048206fc36902c103663f2812081ab559409040d18dbe0482065c3690735030e7d28120816f57b409040b189020482055c26f024102968e0812081471cdc090409ba14a0482049d2ff0241023e6ea81208117139409040838e4e048203fc1b3024101f61c2812080f30e8409040778c9e017202fc04500120154034846d0066027c25f800500de017c2a98e8905a6094c09d811301e63a542c593ed0e1609c441b91ad22b2258c07e405f80de128c03982d30d7a3a3a02ac0550126011202ac04500be01542df405f808a002401980050d7a01e434782ab01f2155c09288bb0562017c03b823d028101e603b8e9f020e3b3a039c13b022609249d74071834a405a036c1430215011612b804480831a3c020404580121a3c022406b874206cc43e859c80c3055c10d405381fa013ea9d8110808b030c020c04f08f9007e097825a801b007c006800f0ef9007e007800d0066018400f80410462003c08680a50aaa0a0402980330c3e0abc15884a909be03fc061806900d6170c43581c11175010600f803300c21e240da401f801a00cc007804500820f7438388dc801b003c006805d04020034007803a802f1a3c35f400d801e00cc020801f001a017415d8033001e0104157810d0452089c019800f0e92005c05c806b81f209fa00bc06103f212a401283a305de005a020c04100e1007e03581f900660184007810d00ba08a411384a909be01e4039807d04f209dc15080250d7e097400f8129025601fc45a84730a3e14bc296806d1b6501fe436830b029a0faa03ec06103f212a414082c901161e546b7811504be1c74176812d07d501ce007803300e31d2415880fe803f237438e807311650036035803300c2003c02e8229044e007c15783a1013201c43a482810cea01f405c82af0e920104140800c80fb0104007810d03f212a40198d6f004a037c0f2807d029a065a03ed28b05da065a00fc03300c2003c08681f9045212a4046807d0d92023c11381f9001e0094041928b0346007a03ec00f0066018408681f9045212a403c807d011a089c03f801f0106023e0208749056203ec0ee408383f2170c0e08082811b03b413c82c8810707e42ce80e7056235bc3a4401f83f2003c14081f304f20ac400f407f8fca00cc030800f00fe097446e804526761e2413c828080ff1f940198061001e04340fc82290952137c2d586bf00fe0bc400881af0f8e1e2203fc00f1c2901f611385ab03f201840c086d107d6148c29b85330d8a0c9cae180450d7e15a4058873d0f1101e6019800f0d9e1b1c0c083eb064e09747ea901b1d32405c7c19015081e37f2035c1f900660184035805d04520e6c27287e480d701ac114805c80d70e2c0fc803300c2003c08684a900ba089c2f2827706fe1394177813d0e91018630185fd0d7d016e0468d6e808f08641f540338066080c007806b03a601ac0198203001e018413282af04ee016c023839b054203ea030c06100b901c604c83e50e9101ae00786bb01310186007803304061df202dc13f0067003c019805b0093046c024405b801e01ac02080498d760a6a019c00f0066012402087488093012404c403384ee01c4008805b001e012c120818b0066025c0304071801e01c4020861d02f501c602d800f036e1e242e6860705f21b3202dc05b008a0124007806b01720a6a035c049008d016e022804900b6003c3794047801e06dc023405b808a01240d1800f00b611ac20082230f1223a406c85cd062a01aca1e81ba80d7053499f83ea80b70114024804f801e0a6a024c6030505011e14d80990082023a019c6ef04cd00ae159803a802f13e426a400f809200ac00b800f21a2193c134804f113e00cc09280a1057e1d8a019c0170056003c868804f113e193c02d80470c16014c01980c325961e2405885350a6614b403886e70c11016e03f81ec809f003c868864f008e182c029802b002e00cc0fb82a30d1e1a1c2b3807f005203fc3c4817f05c6016c142871c8057005c007804f1262003c00b804900fa003c86880170092013c383802b024a046c08c826900f2003c868804703ee089c012827900d501e60d781750262416c1d082f280570524015404f802e003c0a480491d2a027c1f590d1045e1af435a90071f9e403480586dd213e20cc3e287051dde23ac02f4049801e434411780488057079c7a24017809e003c868802b002e1174233846b08d2182c023803303ee095c00282ab044a068c97a807901f2019c0b881c1076202dc33b85d480f3013c00b802b000a068c23584690c16011c041809a80cf03e42d581c10b05013e00790d106ca00ac00b846b0c16011c041864f0d120b8a00bc0670c16011c041800f21a2005c0ef804f0a6602c200bc00f21a20d9401580a300ce182c023808303ee08942cd91ed002e34bc03680790bb2225203cc60b006607dc2aa910b00f1028e347802a80cf) (q (ReplayFast.packedGroup 6 0x2fa017c005027e003c01080f1005a28141cb88f70036034c07080e5004a00bc09a8097037a547c02e87d30f36077c448827526b61a4c006402f804200b450280f1001e00040ab816f209653cc130813907d604cc321809e805b039c00dc02101e200840168005001e000404d92491112222c92f87d7005e04fc4468813082223dc00d80270856128c94b87810d261a5c01988910fe21c940a780dd001202fc00680b903b615bc0cf807b06d604e41f588df07860ea2019c005027e128c3f0800101361c9400788f70036009c0a7841101ba002405f800d0172076c2b7819f00f6093409c83eb11be04d41e181670a8e558c7399239103900b60108a05000200b40138251024500b6000802d001e0fa41f6853f0a8e04e409a8209013e54ec1f54021800a00840778035031e010401983db005a12ac2ac4033800a01040108035031e03bc000802d09564fac41a91770065010606980e7000a0084077800f07b60e5c024403581d60944017402180020084128812301d6008601a8021001e02ec04a83970082034c024c1d1106a126c04f4041a5e600b201ac0210b120004073809b0036025432f802c805f00040914021805e034c00080dd006a129c2c48001013a008409f8dd3106e202483b83bf0082025c02e80010c9e0192020c1c908561624253809d0002003c01780d3004204fc6e988371012115c33a88e9106a1f7c2a1809b071a002405f80b903b6067c029402f894e0004015802e806b129c2c480010082034c015813f0052027402485af0a0a4a4c408803510124b62024c02b094e162441a8837030e2024949907707ce0efc0304041894e10ac2c48001005a150c6e9802b106a20dc3ef91771012010422b804d009205c4ae981e1011e067c1c58053813e1c7cad283731aba0224703404d800200b42538dd3106a20dc4048589008210ac22b83e9030e12440dc805d244a0d043278f5680931c8c0078045a2e6027a020c001013a0372016c001027e048a007c0050002041408985a10b1200b40bc80410276003c2158045019a03cc37b80e70136073401980cb0e4a067c44490cd271901160208113001e010e0e4803880830014128802d0226041400081b91eaa017425881df01ae03da016c11301ea00b4066952901e500be09f8f54805b001408980f50a8a00bc0828001005a128c08b93bf106a45dc0798033a492026a016c1130002006c016402f800200a40028113020a0004128813f0276374c015883501a645dc04f80f317e6492404d80cc805b003c7aa402b92660512010c4a71ea9006e000825101d1003e002800e800300cc17d80010012011c02e801b03ee0854010855300ea024c138802501ca05ccaf8831901a207dc01982fb008e000400a8147010e00ac155811b034e18ec3588701109220e2015c0050d761a1c48d80fe8043031c0f3401b80660bec023805d0002005404c8749022a02fc05c86b700d6033c13881e6803320dc4048835030e12f4949869307ce1afc1108675077e091a000c0090001001e14483ea8003000400c8006801f0414253813a800f001c007805300761ab4223400f8092001e00782750002173400d811b02321aec35a80330416017400384fd005600840268657031a3fa474682431f31001e00d86bb02361ad415582af0066082c02e800f0196001c0168e531d52060c753402d84ea05f412a8ed5207e060c81c402b841613f46a9823f06425144007802b031202bc12a875f124a3ecc78a88d71f7100ae11d81888037003c1564001806600240208057000235640a382170055000602a804100ae0024019805f0d7e046c053803300121afc08d829b0416017415582790ba2015c00d802d001a09d40438555018200bc0128001008a189c02195c1012d017e004800d0d760ab202ac04100ae00240198119022a029c3538053801a0ab2020c009006618ec327805d00a6045402081f903ee07ec35595d08083002431d80530c8a14ec6ac84a904f61c04424804080a70324053401980660bec2ef800900a6038407280e703ce09c42a9801903c5014e37d803309be1af40ee8041800a193c02e80870d621c3c388959b058e0814119400182d6052c0a08001034239cc11d8e9e80670024020805303ce008c06c86cf0065014e02083eb013e037c0a486650b1608e4503404183ca014c02080090096003c13a80cb016a01c2020c009002a014c025800f0081014e00483eb0aa6012c327871100ba0424298806c808b0ce43cc805c808309d411582ad02360aaa01cc0f3019a1564089403381ce008c03c8e4c802f001447093cd048a036a002c0170012001402040178066002400b8039001e00ac1404039807200243478033000a0114154946d015900e6004868f002e00e41608063001e00cc002804502aa3a74080824e807300140228009016616ac019868f014223a406285530b860fc402980390fb606bc0e0800f020606fc01d403980121a3c0028045016600cc0508053002e02f4062843f117607c415f80cb1fca40ec7e5903d1f62179c11e803880a7002403f80150012001403e8099001e020200bc033000a002400b40338c560114019864f036a01740378e89008a01bc04f82d3128202b40394033808a03e40dc8076800b001402f805c800b0154004846f017a23a40878033000a0d940c987ed0932) (ReplayFast.packedGroup 5 0x5000e04140798009022616248a28005000e0414000800b0276002402180cd02260034349800300f2027cab088371012227404680150d760042006c005000e0594005c0050002002c09280070012000c10381050226374c41a917701e600e492480d4801700140048003040e001c08281131ba620d48bb80f300164924061400b800e00e4004c005000e002c0004003800e000400680030276035c24f80b2800700040598005000e04140008003111e46acab081128007001c004800f0d26000a007c005090a0592004c005000e044c08295610001000e0028007020a044c2c4842b001200340ab8001000603cc41b8809249202dc03c80150146034c3388d9d003100360028001000e041408980b31ba620d48bb800f001a04ea007c00701e64924058400d800a001c08281131ba620d48bb800101660024079802b01a6492405b400981420002001c0050006005a003c09f001a00240078001000e03c41c88fd505a60174a9d8046801b00240078007000203c400981252a7606441f58271001a0172009c00701e2002400989b507d5004e00281b900ba0024327800f0002004c003820b06c200c405a8091026e3d1401e82bb00b6574c1e14009801e002402e800503720054000801301f204942d58079016e05c404280ed0af2020c0088553067900460028099007e0aaa007c005000e000400182d11d8602a420840098012012c1b081068013001c10583eb2a7603c2003c001013e004400481f7001e001c00d820f00b203ec07c401b801e0024000809f0022017400a81b900d203e400d8079010a0fac07e87171c42013a00dc00100d207dc10a8093000200dc028400f800e001404f80cb0b16000411c841301dd001e0048001013e00441a58351000d00260028001013e004400480cb001e03bc209834b06a2011c02e400f813e002400080110b1654ec0c8823907d601741a4800d8c9e084a004c0050002027c008801300120fac00a810d0132051c08586bb0d6e1ab4006801f02d202cc050800f01c6008a008c00505a22724aae80ee80130bec004804a801f001400080150e92003c0a38087002602140b880a501f602ac2bc808b007643ac312882c801f001400e80111add0006002800f0042006c06980f1082200b45028397005e000409a831101d6009a000c005005200bc01088f70822006c069800101d603840728027004a05140b7904b102204e431c8ffd0266154c0ca4029800a00bc007802101e2104400d80d3005209440138145102622340224029800200a2017c001027e00bc014c0290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34934 : (runProg 6 (evenMask 217) (s34934,get4 s34934 0) p34934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h64 h68 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s34934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R (R Z7733 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z904,Z4771,Z904,Z904⟩,⟨Z1833,(R Z5347 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1082 87),(R Z4927 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1994,(R Z5598 u96 96),Z1994,Z1994⟩,⟨(R Z2756 u56 56),(R (R (R Z6797 u30 30) u68 68) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z359,(R (R Z4188 u78 78) u127 127),Z359,Z359⟩,⟨Z1311,(R Z5067 u78 78),Z1311,Z1311⟩,⟨Z2206,(R (R Z5773 u96 96) u127 127),Z2206,Z2206⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7152,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4560 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1514 u94 94),(R (R Z5182 u78 78) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R Z6105 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3434,Z7448,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R (R Z7777 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z934,(R Z4798 u127 127),Z934,Z934⟩,⟨(R Z1886 u68 68),Z5382,(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z3998,Z256,Z256⟩,⟨Z1131,(R Z4956 u96 96),Z1131,Z1131⟩,⟨Z2048,(R Z5624 u127 127),Z2048,Z2048⟩,⟨(R u120 Z2816 120),(R (R (R Z6852 u30 30) u68 68) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4274 u96 96),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1348,(R Z5091 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2228 107),(R Z5822 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3117 45),(R (R Z7260 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4587 u96 96) u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1612 87),Z5216,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6200 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3491,Z7525,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7818,(R u65 Z68 65)⟩,⟨Z998,(R Z4862 u96 96),Z998,Z998⟩,⟨Z1946,(R (R Z5411 u112 112) u127 127),Z1946,Z1946⟩,⟨(R u124 Z2662 124),(R (R Z6592 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z286,(R Z4081 u96 96),Z286,Z286⟩,⟨(R u87 Z1194 87),(R Z5011 u127 127),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2079,(R Z5710 u96 96),Z2079,Z2079⟩,⟨(R u49 Z2902 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z477,(R Z4364 u126 126),Z477,Z477⟩,⟨(R u27 Z1378 27),(R (R Z5125 u78 78) u126 126),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u43 Z2246 43),Z5895,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3317,(R (R (R Z7344 u16 16) u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4676 u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1742,(R Z5269 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6296,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3547,(R (R Z7598 u30 30) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3818,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z4897 u112 112) u127 127),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1975,(R Z5467 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R (R (R Z6755 u30 30) u68 68) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4138 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1254,(R Z5040 u126 126),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5746 u112 112) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2966,(R Z7063 u16 16),Z2966,Z2966⟩⟩,⟨⟨(R Z511 u78 78),(R Z4466 u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 Z1454 124),(R Z5157 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2310 45),(R (R (R Z5996 u30 30) u68 68) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,(R Z7372 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z775,Z4745,Z775,Z775⟩,⟨Z1780,(R (R Z5305 u112 112) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R Z6356 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3591,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R (R Z7737 u30 30) u94 94),(R u1 Z14 1)⟩,⟨Z908,(R Z4782 u126 126),Z908,Z908⟩,⟨Z1849,Z5365,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,(R Z4932 u112 112),Z1096,Z1096⟩,⟨Z2002,(R Z5606 u126 126),Z2002,Z2002⟩,⟨Z2770,(R (R (R (R Z6820 u30 30) u68 68) u88 88) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z366,(R Z4216 u96 96),Z366,Z366⟩,⟨Z1321,(R Z5073 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2214 43),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7178 u16 16),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z592,(R Z4567 u96 96),Z592,Z592⟩,⟨Z1518,Z5193,Z1518,Z1518⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R (R Z7456 u30 30) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z7783 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R u87 Z969 87),Z4827,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1890,Z5390,Z1890,Z1890⟩,⟨Z2626,(R (R Z6570 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z263,(R Z4012 u96 96),Z263,Z263⟩,⟨(R Z1144 u88 88),(R Z4981 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2053,Z5632,Z2053,Z2053⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6860 u68 68),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u94 94),(R Z5095 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z5830 u112 112) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),(R Z7297 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4600,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5237 u96 96),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6248 u16 16) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3500,(R (R Z7533 u30 30) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3773,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1002,Z4868,Z1002,Z1002⟩,⟨Z1955,Z5435,Z1955,Z1955⟩,⟨(R u120 Z2667 120),Z6618,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4088,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5015 u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2087 120),(R (R Z5716 u96 96) u127 127),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2928 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,(R Z4430 u96 96),Z488,Z488⟩,⟨Z1413,(R Z5140 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R Z5964 u68 68),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3324,(R Z7355 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z724,(R (R Z4702 u112 112) u126 126),Z724,Z724⟩,⟨Z1755,(R (R Z5275 u96 96) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6310,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3555,(R (R Z7602 u30 30) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z156,Z3842,Z156,Z156⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4906 u78 78),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1981,(R Z5479 u126 126),Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R (R (R (R Z6770 u16 16) u30 30) u68 68) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,(R (R Z4152 u78 78) u96 96),Z335,Z335⟩,⟨Z1286,(R Z5046 u127 127),Z1286,Z1286⟩,⟨Z2176,(R Z5755 u96 96),Z2176,Z2176⟩,⟨(R u124 Z2976 124),(R (R Z7098 u30 30) u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4515 u96 96),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1466,(R (R Z5164 u78 78) u127 127),Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R Z6012 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R Z7386 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4752 u78 78),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u43 Z1789 43),Z5316,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R Z6366 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R Z7668 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7756,(R u65 Z21 65)⟩,⟨Z923,Z4788,Z923,Z923⟩,⟨Z1858,(R Z5372 u127 127),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6484 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,Z4939,Z1102,Z1102⟩,⟨Z2017,(R Z5610 u96 96),Z2017,Z2017⟩,⟨(R Z2785 u126 126),(R (R Z6825 u68 68) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1330 u30 30),(R Z5079 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2219 43),(R Z5795 u127 127),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7193 u30 30) u94 94),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z610,(R (R Z4571 u96 96) u112 112),Z610,Z610⟩,⟨Z1576,Z5199,Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R (R Z6136 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,Z7474,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7788 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z990,(R Z4837 u127 127),Z990,Z990⟩,⟨(R u109 Z1918 109),(R Z5396 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6577 u30 30) u94 94),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z269,(R Z4042 u126 126),Z269,Z269⟩,⟨(R u87 Z1186 87),(R Z4989 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(R Z5638 u112 112),Z2060,Z2060⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6897,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z455,(R Z4311 u127 127),Z455,Z455⟩,⟨(R u27 Z1361 27),(R (R Z5101 u78 78) u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2237 107),(R Z5842 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7317 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4644 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5242 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6260 u16 16) u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3517,Z7540,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z4881 u126 126),Z1006,Z1006⟩,⟨Z1962,(R Z5442 u127 127),Z1962,Z1962⟩,⟨(R u120 Z2673 120),(R (R (R Z6722 u30 30) u68 68) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4104 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1215,Z5023,Z1215,Z1215⟩,⟨(R Z2097 u112 112),(R Z5730 u126 126),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2942,(R (R Z7005 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z500,(R Z4449 u112 112),Z500,Z500⟩,⟨(R u27 Z1418 27),(R (R Z5147 u78 78) u127 127),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2277 107),(R Z5976 u68 68),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3351,(R (R (R Z7362 u16 16) u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4730 u126 126) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,(R Z5284 u127 127),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,(R Z7644 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R Z1064 u23 23),(R Z4912 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1986,(R Z5487 u127 127),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R (R Z6775 u16 16) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4166 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1301 u91 91),(R Z5057 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2198,(R Z5761 u96 96),Z2198,Z2198⟩,⟨(R Z2997 u126 126),Z7131,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4532,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1489 u30 30),(R (R Z5170 u78 78) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2319 109),Z6032,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7406,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4758 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),(R Z5322 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,(R Z7678 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R Z7772 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z930,Z4792,Z930,Z930⟩,⟨Z1866,(R Z5376 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z6533 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R Z4947 u112 112),Z1111,Z1111⟩,⟨Z2043,(R (R Z5616 u96 96) u127 127),Z2043,Z2043⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z6848 u30 30) u68 68) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z388,(R Z4250 u127 127),Z388,Z388⟩,⟨Z1341,(R (R Z5083 u78 78) u112 112),Z1341,Z1341⟩,⟨(R u43 Z2224 43),(R Z5806 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3108 45),(R (R Z7239 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4583 u96 96) u126 126),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u27 Z1584 27),(R Z5203 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3465,(R Z7505 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7798,(R u1 Z44 1)⟩,⟨Z994,(R Z4858 u127 127),Z994,Z994⟩,⟨(R u109 Z1931 109),(R Z5403 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6584 u30 30) u94 94),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z276,(R Z4052 u78 78),Z276,Z276⟩,⟨(R u87 Z1190 87),Z5004,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2073 u56 56),(R (R Z5646 u112 112) u127 127),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 Z2878 120),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z471,(R Z4331 u96 96),Z471,Z471⟩,⟨(R u27 Z1366 27),(R Z5119 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2241 107),(R (R Z5856 u112 112) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3232 u64 64),(R (R Z7333 u16 16) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4652,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5262,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6272 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3524,Z7559,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,(R Z4889 u112 112),Z1017,Z1017⟩,⟨Z1968,(R Z5463 u127 127),Z1968,Z1968⟩,⟨(R u49 Z2687 49),(R (R (R Z6739 u30 30) u68 68) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4120 u127 127),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5030,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5738 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2956,(R (R Z7056 u16 16) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R Z507 u78 78),(R Z4461 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1427,(R (R Z5151 u78 78) u96 96),Z1427,Z1427⟩,⟨(R u45 Z2301 45),(R Z5990 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R (R (R Z7366 u16 16) u30 30) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z758,Z4735,Z758,Z758⟩,⟨Z1775,(R Z5297 u127 127),Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z6332,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3578,(R (R (R Z7654 u30 30) u88 88) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z166,Z3874,Z166,Z166⟩,⟨(R u87 Z1071 87),(R (R Z4919 u78 78) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1990,(R Z5498 u127 127),Z1990,Z1990⟩,⟨Z2743,(R (R (R Z6784 u30 30) u68 68) u94 94),Z2743,Z2743⟩⟩,⟨⟨Z353,(R (R Z4172 u78 78) u112 112),Z353,Z353⟩,⟨(R Z1306 u91 91),(R (R Z5063 u78 78) u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2202,(R (R Z5767 u96 96) u127 127),Z2202,Z2202⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7139 u30 30) u94 94),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z565,(R Z4552 u127 127),Z565,Z565⟩,⟨Z1507,(R (R Z5176 u78 78) u126 126),Z1507,Z1507⟩,⟨(R u109 Z2323 109),(R Z6056 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R Z7429 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4763 u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5342 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,(R (R Z7699 u30 30) u94 94),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R (R Z7734 u30 30) u94 94),(R u1 Z4 1)⟩,⟨Z905,Z4773,Z905,Z905⟩,⟨Z1837,(R Z5350 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1083 87),Z4928,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1995,Z5599,Z1995,Z1995⟩,⟨(R Z2757 u56 56),(R Z6801 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨Z1315,(R (R Z5068 u78 78) u112 112),Z1315,Z1315⟩,⟨(R u43 Z2210 43),(R (R Z5774 u96 96) u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7158,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4564 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1515 u94 94),(R (R (R Z5185 u78 78) u112 112) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),(R Z6108 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3439,(R (R Z7453 u30 30) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R Z7778 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z936,(R Z4803 u96 96),Z936,Z936⟩,⟨(R Z1887 u68 68),Z5383,(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z258,Z4000,Z258,Z258⟩,⟨Z1140,Z4960,Z1140,Z1140⟩,⟨Z2049,Z5625,Z2049,Z2049⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R (R Z6853 u30 30) u68 68) u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4276 u96 96),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1353,(R (R Z5092 u78 78) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2229 107),(R Z5823 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3119 45),(R (R Z7261 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4588 u96 96) u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),(R Z5217 u112 112),(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6202,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3495,Z7526,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R (R Z4863 u96 96) u112 112),Z999,Z999⟩,⟨Z1947,(R (R Z5417 u126 126) u127 127),Z1947,Z1947⟩,⟨(R u124 Z2663 124),(R (R Z6594 u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z289,(R Z4082 u96 96),Z289,Z289⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5012 u96 96),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2081 120),(R Z5711 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2916,(R (R (R Z6973 u30 30) u88 88) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z478,(R Z4367 u127 127),Z478,Z478⟩,⟨(R u27 Z1383 27),(R (R Z5126 u78 78) u127 127),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2247 43),(R Z5956 u68 68),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3319,(R Z7351 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4688 u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1745,(R Z5270 u96 96),Z1745,Z1745⟩,⟨(R u49 Z2499 49),Z6300,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3550,(R (R Z7599 u30 30) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z149,Z3825,Z149,Z149⟩,⟨(R Z1037 u88 88),(R (R Z4903 u126 126) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1976,(R (R Z5468 u96 96) u112 112),Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z6764 u16 16) u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z331,(R Z4140 u78 78),Z331,Z331⟩,⟨(R u27 Z1255 27),(R Z5041 u127 127),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2155,(R (R Z5752 u126 126) u127 127),Z2155,Z2155⟩,⟨(R Z2968 u60 60),(R (R Z7073 u30 30) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z512,(R Z4468 u127 127),Z512,Z512⟩,⟨(R u124 Z1455 124),(R Z5159 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2311 45),(R Z6000 u68 68),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3380,(R Z7377 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z776,(R Z4749 u126 126),Z776,Z776⟩,⟨Z1781,(R (R Z5306 u112 112) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6358,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,(R Z7660 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R Z7738 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z920,(R Z4783 u127 127),Z920,Z920⟩,⟨Z1850,Z5366,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,(R Z4935 u126 126),Z1098,Z1098⟩,⟨Z2006,(R Z5607 u127 127),Z2006,Z2006⟩,⟨(R u120 Z2772 120),(R (R Z6821 u68 68) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z369,Z4220,Z369,Z369⟩,⟨Z1322,(R Z5075 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2216 43),(R (R (R Z5782 u96 96) u112 112) u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z594,(R Z4568 u96 96),Z594,Z594⟩,⟨Z1572,Z5195,Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R Z6124 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3455,(R (R Z7457 u30 30) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7784 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z981 87),(R Z4828 u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1892 45),Z5391,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R (R Z6572 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z265,Z4020,Z265,Z265⟩,⟨(R (R Z1145 u88 88) u94 94),Z4982,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2054,(R Z5633 u112 112),Z2054,Z2054⟩,⟨(R u120 Z2867 120),(R Z6885 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4308 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,(R Z5096 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2234 107),(R (R Z5831 u112 112) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4616 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5238,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3501,(R (R Z7534 u30 30) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z1003,Z4870,Z1003,Z1003⟩,⟨Z1956,Z5437,Z1956,Z1956⟩,⟨(R u124 Z2669 124),Z6678,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z296,Z4092,Z296,Z296⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5016 u96 96) u112 112),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2088,Z5719,Z2088,Z2088⟩,⟨(R u113 Z2930 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z489,(R Z4431 u96 96),Z489,Z489⟩,⟨(R u27 Z1414 27),(R Z5142 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5968 u16 16) u68 68),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3325,(R Z7356 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4704 u112 112) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,(R (R Z5276 u96 96) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6312,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3557,Z7606,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z158,Z3845,Z158,Z158⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4908 u78 78),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1982,(R Z5480 u127 127),Z1982,Z1982⟩,⟨(R u113 Z2719 113),(R (R Z6772 u16 16) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4156 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1287,(R (R Z5049 u112 112) u126 126),Z1287,Z1287⟩,⟨Z2177,(R (R Z5756 u96 96) u112 112),Z2177,Z2177⟩,⟨(R u124 Z2986 124),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4516 u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1477,(R Z5165 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R Z6014 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3388,(R Z7399 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z4753 u78 78),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u43 Z1792 43),(R Z5317 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),(R (R Z6368 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,(R Z7669 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7769 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z924,(R Z4789 u96 96),Z924,Z924⟩,⟨Z1859,(R Z5373 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3934 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1105,Z4941,Z1105,Z1105⟩,⟨Z2018,(R Z5611 u96 96),Z2018,Z2018⟩,⟨Z2787,(R (R Z6826 u68 68) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z378 u16 16),(R Z4236 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1335,(R Z5080 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2221 43),(R Z5797 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7206 u30 30) u94 94),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4572 u96 96) u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1578 27),Z5200,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2336 45),Z6148,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R (R Z7492 u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z7789 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z991,(R Z4849 u96 96),Z991,Z991⟩,⟨(R u109 Z1924 109),(R Z5398 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u56 56),(R (R Z6578 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z270,(R Z4044 u126 126),Z270,Z270⟩,⟨(R u87 Z1187 87),(R Z4990 u127 127),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R Z5641 u126 126),Z2062,Z2062⟩,⟨(R u120 Z2872 120),(R (R Z6908 u30 30) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,(R Z4312 u127 127),Z459,Z459⟩,⟨(R u27 Z1362 27),(R Z5116 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2238 107),(R (R Z5846 u112 112) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7322 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4646 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,(R Z5245 u126 126),Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6262 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3519,Z7547,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1007,(R Z4882 u127 127),Z1007,Z1007⟩,⟨Z1964,(R Z5454 u96 96),Z1964,Z1964⟩,⟨(R u124 Z2674 124),(R Z6723 u68 68),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,(R Z4114 u126 126),Z300,Z300⟩,⟨Z1218,(R Z5024 u112 112),Z1218,Z1218⟩,⟨Z2102,(R Z5731 u127 127),Z2102,Z2102⟩,⟨Z2946,(R (R Z7006 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z501,(R Z4450 u112 112),Z501,Z501⟩,⟨(R u27 Z1419 27),(R (R Z5148 u78 78) u96 96),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5980 u68 68),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3352,(R (R (R Z7363 u16 16) u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z751,(R (R Z4732 u126 126) u127 127),Z751,Z751⟩,⟨Z1771,Z5286,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6318,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z7647 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨(R Z1065 u23 23),(R Z4913 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1987,(R Z5492 u126 126),Z1987,Z1987⟩,⟨Z2731,(R Z6779 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z345 87),(R Z4167 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1302 u91 91),(R Z5058 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2199,(R Z5762 u96 96),Z2199,Z2199⟩,⟨Z2999,Z7135,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),(R Z4536 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),(R (R Z5171 u78 78) u127 127),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2320 109),(R Z6040 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3397,(R (R Z7414 u30 30) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1804 43),(R Z5325 u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2529 49),Z6390,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3620,(R Z7679 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R (R Z7773 u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z931,Z4793,Z931,Z931⟩,⟨Z1875,(R (R Z5377 u96 96) u112 112),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,(R Z3979 u78 78),Z244,Z244⟩,⟨Z1114,(R Z4950 u126 126),Z1114,Z1114⟩,⟨Z2044,Z5618,Z2044,Z2044⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (R Z6849 u30 30) u68 68) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z394,(R Z4251 u127 127),Z394,Z394⟩,⟨Z1342,(R (R Z5086 u78 78) u126 126),Z1342,Z1342⟩,⟨(R u43 Z2225 43),(R (R Z5810 u112 112) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3111 45),(R (R Z7248 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4584 u96 96) u126 126),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u27 Z1585 27),(R Z5206 u126 126),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2360 109),Z6184,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3467,(R Z7506 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z7803,(R u1 Z45 1)⟩,⟨Z995,(R Z4859 u96 96),Z995,Z995⟩,⟨(R u109 Z1936 109),(R Z5406 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6586 u30 30) u94 94),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z277,Z4056,Z277,Z277⟩,⟨(R u87 Z1191 87),Z5006,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2074 u56 56),(R (R Z5652 u126 126) u127 127),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6926 u16 16),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z472,(R Z4332 u96 96),Z472,Z472⟩,⟨(R u27 Z1367 27),(R Z5120 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2242,(R (R Z5862 u126 126) u127 127),Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z689,(R Z4656 u112 112),Z689,Z689⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5266 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6276 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3525,(R (R (R Z7569 u30 30) u88 88) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,(R Z4892 u126 126),Z1019,Z1019⟩,⟨Z1969,(R Z5464 u96 96),Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R Z6740 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4124 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5034 u126 126),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5741 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2963,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z508 u78 78),(R Z4462 u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1430,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1430,Z1430⟩,⟨(R u45 Z2307 45),(R Z5992 u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3372,(R (R (R Z7367 u16 16) u30 30) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z772,Z4738,Z772,Z772⟩,⟨Z1777,(R Z5298 u112 112),Z1777,Z1777⟩,⟨(R u113 Z2516 113),Z6338,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3579,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z167,Z3875,Z167,Z167⟩,⟨(R u87 Z1072 87),(R (R Z4920 u78 78) u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1991,(R (R Z5501 u112 112) u126 126),Z1991,Z1991⟩,⟨Z2751,(R Z6788 u68 68),Z2751,Z2751⟩⟩,⟨⟨Z354,(R (R Z4182 u78 78) u126 126),Z354,Z354⟩,⟨Z1307,(R Z5064 u78 78),Z1307,Z1307⟩,⟨Z2203,(R Z5768 u96 96),Z2203,Z2203⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7140 u30 30) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z573,(R Z4556 u96 96),Z573,Z573⟩,⟨Z1509,(R (R Z5177 u78 78) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R Z6066 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3420,(R (R Z7435 u30 30) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4766 u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5343,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6424,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3637,(R (R Z7701 u30 30) u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R (R Z7735 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z906,(R Z4774 u96 96),Z906,Z906⟩,⟨Z1841,(R Z5351 u127 127),Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z6456 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1093,Z4929,Z1093,Z1093⟩,⟨Z1996,Z5600,Z1996,Z1996⟩,⟨(R u120 Z2763 120),(R (R (R Z6809 u30 30) u68 68) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z363,Z4212,Z363,Z363⟩,⟨Z1316,(R (R Z5071 u78 78) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R (R Z5777 u96 96) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3087 124),(R Z7173 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4565 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (R Z5186 u78 78) u112 112) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,Z6110,Z2329,Z2329⟩,⟨Z3451,(R (R Z7454 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7779 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R Z959 u23 23),(R Z4811 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1888 u68 68),(R Z5385 u112 112),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z4008,Z261,Z261⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4964 u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2050,Z5626,Z2050,Z2050⟩,⟨(R u120 Z2819 120),(R (R (R Z6854 u30 30) u68 68) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4293 u112 112),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1354 u94 94),(R Z5093 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2230 107),(R Z5826 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),(R (R Z7263 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4592,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1630,(R Z5220 u126 126),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3496,(R (R Z7531 u30 30) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z4866 u96 96) u126 126),Z1000,Z1000⟩,⟨Z1950,(R Z5433 u96 96),Z1950,Z1950⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6596 u30 30) u94 94),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z292,(R Z4083 u96 96),Z292,Z292⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5013 u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2082,(R (R Z5712 u96 96) u112 112),Z2082,Z2082⟩,⟨(R u113 Z2921 113),(R Z6974 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,(R Z4368 u127 127),Z483,Z483⟩,⟨(R u27 Z1385 27),(R (R Z5138 u78 78) u96 96),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2249 43),(R Z5960 u68 68),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3321,(R (R (R Z7353 u16 16) u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z696 u30 30),(R Z4690 u127 127),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1746,(R Z5271 u96 96),Z1746,Z1746⟩,⟨(R u49 Z2502 49),(R Z6304 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3551,(R (R Z7600 u30 30) u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z150,Z3830,Z150,Z150⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4904 u78 78),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1979,(R (R Z5471 u96 96) u126 126),Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R (R (R Z6767 u16 16) u68 68) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4148 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u27 Z1267 27),(R Z5042 u112 112),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2171,(R Z5753 u96 96),Z2171,Z2171⟩,⟨(R Z2970 u60 60),(R (R Z7086 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4513 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1459 124),(R (R Z5160 u78 78) u112 112),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2312 45),(R Z6004 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3382,(R Z7383 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z808,(R Z4750 u127 127),Z808,Z808⟩,⟨Z1782,(R (R Z5312 u126 126) u127 127),Z1782,Z1782⟩,⟨Z2522,Z6362,Z2522,Z2522⟩,⟨Z3595,(R Z7661 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R (R Z7739 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z921,Z4784,Z921,Z921⟩,⟨Z1853,(R Z5368 u112 112),Z1853,Z1853⟩,⟨Z2575,(R Z6464 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1099,(R Z4936 u127 127),Z1099,Z1099⟩,⟨Z2008,(R Z5608 u96 96),Z2008,Z2008⟩,⟨(R u120 Z2773 120),(R (R Z6822 u68 68) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z372,Z4224,Z372,Z372⟩,⟨Z1323,(R Z5077 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2217 43),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3093 124),(R Z7182 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z597,(R (R Z4569 u96 96) u112 112),Z597,Z597⟩,⟨(R u27 Z1573 27),Z5197,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2333 45),(R (R Z6133 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R (R Z7458 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R (R Z7785 u30 30) u94 94),(R u1 Z38 1)⟩,⟨(R Z986 u91 91),(R Z4833 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1904 45),(R Z5392 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2638,(R (R Z6574 u30 30) u94 94),Z2638,Z2638⟩⟩,⟨⟨Z267,(R Z4030 u112 112),Z267,Z267⟩,⟨(R (R Z1147 u88 88) u94 94),Z4985,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2056,(R Z5636 u126 126),Z2056,Z2056⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z6892 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4309 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R (R Z5097 u78 78) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2235 107),(R (R Z5837 u126 126) u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3163,(R Z7305 u16 16),Z3163,Z3163⟩⟩,⟨⟨(R u45 Z634 45),(R Z4620 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5239,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R (R (R Z6257 u16 16) u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,(R (R Z7535 u30 30) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R Z4874 u126 126),Z1004,Z1004⟩,⟨Z1957,(R Z5438 u112 112),Z1957,Z1957⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6690,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4096,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1212,(R (R Z5019 u96 96) u126 126),Z1212,Z1212⟩,⟨(R u120 Z2091 120),(R Z5723 u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2934 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,(R Z4432 u96 96),Z495,Z495⟩,⟨(R u27 Z1415 27),(R (R Z5143 u78 78) u112 112),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2272 107),(R Z5972 u68 68),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R Z7357 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4706 u112 112) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,Z5279,Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R (R Z6313 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R (R (R Z7634 u30 30) u88 88) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z1042,(R Z4910 u78 78),Z1042,Z1042⟩,⟨Z1984,Z5482,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R (R Z6773 u16 16) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4164 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1290,(R (R Z5050 u112 112) u127 127),Z1290,Z1290⟩,⟨Z2178,(R (R Z5759 u96 96) u126 126),Z2178,Z2178⟩,⟨(R u124 Z2987 124),(R Z7110 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4520,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1483,(R Z5166 u78 78),Z1483,Z1483⟩,⟨(R u109 Z2316 109),(R Z6016 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3390,Z7401,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4755 u78 78),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u43 Z1793 43),Z5319,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z6370,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,(R Z7670 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R Z7770 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z926,Z4790,Z926,Z926⟩,⟨Z1862,(R Z5374 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6509,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3966 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R Z4942 u96 96),Z1107,Z1107⟩,⟨Z2020,(R (R Z5612 u96 96) u112 112),Z2020,Z2020⟩,⟨Z2801,(R (R (R Z6839 u30 30) u68 68) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z381,(R Z4246 u126 126),Z381,Z381⟩,⟨Z1336,(R Z5081 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2222 43),(R Z5801 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3102 124),Z7210,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4581 u96 96) u126 126),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u27 Z1579 27),Z5201,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2337 45),Z6156,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R Z7502 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7791 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z992,(R Z4854 u112 112),Z992,Z992⟩,⟨(R u109 Z1925 109),(R Z5401 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2652 u60 60),(R (R Z6580 u30 30) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z271,(R Z4046 u127 127),Z271,Z271⟩,⟨(R u87 Z1188 87),(R Z5002 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R Z5642 u127 127),Z2064,Z2064⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z6917 u16 16),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z460,(R Z4329 u96 96),Z460,Z460⟩,⟨(R u27 Z1364 27),(R (R Z5117 u78 78) u96 96),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2239 107),(R (R Z5852 u126 126) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7323 u16 16) u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4648 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5246 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6264 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3521,Z7552,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1008,(R Z4887 u126 126),Z1008,Z1008⟩,⟨Z1965,(R Z5459 u112 112),Z1965,Z1965⟩,⟨Z2681,(R (R Z6732 u16 16) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z309,(R Z4116 u126 126),Z309,Z309⟩,⟨(R Z1222 u23 23),(R Z5027 u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5732,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2952,Z7011,Z2952,Z2952⟩⟩,⟨⟨Z505,(R Z4451 u112 112),Z505,Z505⟩,⟨(R u27 Z1421 27),(R (R Z5149 u78 78) u96 96),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2299 45),(R (R Z5984 u68 68) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,(R (R (R Z7364 u16 16) u30 30) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z752,(R Z4733 u78 78),Z752,Z752⟩,⟨Z1772,(R Z5290 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6320,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3574,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1067,(R Z4915 u78 78),Z1067,Z1067⟩,⟨Z1988,(R Z5493 u127 127),Z1988,Z1988⟩,⟨Z2734,(R (R Z6781 u68 68) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z346 87),(R Z4168 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1304 u91 91),(R Z5060 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2200,(R (R Z5763 u96 96) u112 112),Z2200,Z2200⟩,⟨(R u43 Z3011 43),(R (R Z7137 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4548 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1491 u30 30),(R Z5172 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2321 109),Z6044,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3399,(R Z7424 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5326 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6404 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3632,(R (R Z7688 u30 30) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7774 u30 30) u94 94),(R u65 Z28 65)⟩,⟨Z932,(R Z4794 u112 112),Z932,Z932⟩,⟨Z1884,(R (R Z5380 u96 96) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R Z6536 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R Z3980 u78 78),Z247,Z247⟩,⟨Z1127,(R Z4951 u127 127),Z1127,Z1127⟩,⟨Z2046,Z5619,Z2046,Z2046⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z6850 u30 30) u68 68) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4252 u127 127),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1343,(R (R Z5087 u78 78) u127 127),Z1343,Z1343⟩,⟨(R u107 Z2226 107),(R (R Z5816 u126 126) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3113 45),(R (R Z7257 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z4585 u96 96) u127 127),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1588,(R Z5207 u127 127),Z1588,Z1588⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6194,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3488,(R Z7507 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7804,(R u65 Z66 65)⟩,⟨Z996,(R Z4860 u96 96),Z996,Z996⟩,⟨Z1939,(R Z5407 u127 127),Z1939,Z1939⟩,⟨(R u120 Z2660 120),(R (R Z6588 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z283,Z4060,Z283,Z283⟩,⟨(R u87 Z1192 87),(R Z5007 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,(R Z5708 u96 96),Z2076,Z2076⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z6937 u30 30) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z475,(R Z4352 u112 112),Z475,Z475⟩,⟨(R u27 Z1371 27),(R Z5121 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2243 43),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3235 u64 64),(R (R Z7337 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4668 u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5267 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6280 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3545,(R Z7573 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,(R Z4893 u127 127),Z1024,Z1024⟩,⟨Z1970,(R Z5465 u96 96),Z1970,Z1970⟩,⟨(R u49 Z2694 49),(R Z6742 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4126 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5035 u127 127),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5742 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2964,(R Z7061 u16 16),Z2964,Z2964⟩⟩,⟨⟨Z509,(R Z4463 u126 126),Z509,Z509⟩,⟨(R Z1439 u60 60),(R (R (R Z5155 u78 78) u96 96) u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2308 45),(R (R (R Z5993 u30 30) u68 68) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3373,(R (R (R Z7368 u16 16) u30 30) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z773,Z4740,Z773,Z773⟩,⟨Z1778,(R Z5301 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z6340,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3587,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨Z1076,Z4921,Z1076,Z1076⟩,⟨Z1992,(R (R Z5502 u112 112) u127 127),Z1992,Z1992⟩,⟨Z2752,(R (R Z6794 u68 68) u88 88),Z2752,Z2752⟩⟩,⟨⟨Z356,(R (R Z4184 u78 78) u126 126),Z356,Z356⟩,⟨Z1309,(R Z5065 u78 78),Z1309,Z1309⟩,⟨Z2204,(R (R Z5769 u96 96) u112 112),Z2204,Z2204⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7141 u30 30) u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z579,(R Z4557 u96 96),Z579,Z579⟩,⟨Z1510,(R (R Z5178 u78 78) u112 112),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R (R Z6068 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3432,(R (R Z7444 u30 30) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4767 u78 78) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z5344,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6428,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R (R Z7702 u30 30) u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R (R Z7736 u30 30) u94 94),(R u1 Z12 1)⟩,⟨Z907,(R Z4779 u112 112),Z907,Z907⟩,⟨Z1847,(R Z5363 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z2000,(R Z5603 u112 112),Z2000,Z2000⟩,⟨(R u120 Z2764 120),(R (R Z6819 u68 68) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z365,(R Z4214 u96 96),Z365,Z365⟩,⟨Z1317,(R (R Z5072 u78 78) u127 127),Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R (R Z5778 u96 96) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7177 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4566 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (R Z5192 u78 78) u126 126) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),Z6112,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,(R (R Z7455 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R (R Z7782 u30 30) u94 94),Z35⟩,⟨(R u87 Z968 87),(R Z4812 u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1889 u68 68),(R Z5389 u127 127),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨(R u113 Z2617 113),(R (R Z6569 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,(R Z4011 u96 96),Z262,Z262⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4965 u127 127),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2051,(R Z5631 u127 127),Z2051,Z2051⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6856 u68 68),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4295 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u94 94),(R Z5094 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5827 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),(R Z7296 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4596,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5221 u127 127),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3498,(R (R Z7532 u30 30) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z4867 u96 96) u127 127),Z1001,Z1001⟩,⟨Z1953,Z5434,Z1953,Z1953⟩,⟨(R u120 Z2666 120),Z6614,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4084 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5014 u96 96),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2085 120),(R (R Z5715 u96 96) u126 126),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u113 Z2924 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z484,(R Z4429 u96 96),Z484,Z484⟩,⟨(R u27 Z1386 27),(R Z5139 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2251 43),(R Z5962 u68 68),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3322,(R Z7354 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4692 u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1754,(R (R Z5272 u96 96) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6306,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3553,(R (R Z7601 u30 30) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z155,Z3837,Z155,Z155⟩,⟨(R Z1039 u68 68),(R Z4905 u78 78),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1980,(R (R Z5472 u96 96) u127 127),Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R (R Z6769 u16 16) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4150 u78 78) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1279,(R Z5045 u126 126),Z1279,Z1279⟩,⟨Z2175,(R Z5754 u96 96),Z2175,Z2175⟩,⟨(R u124 Z2975 124),Z7090,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4514 u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z5163 u78 78) u126 126),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u109 Z2313 109),(R Z6008 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3384,(R Z7384 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4751 u78 78),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1784,Z5314,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6364,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,(R Z7662 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7754,(R u65 Z20 65)⟩,⟨Z922,Z4786,Z922,Z922⟩,⟨Z1856,(R Z5371 u126 126),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6476 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,Z4937,Z1101,Z1101⟩,⟨Z2012,(R Z5609 u96 96),Z2012,Z2012⟩,⟨(R u120 Z2776 120),(R (R Z6824 u68 68) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4228,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,(R (R Z5078 u78 78) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2218 43),Z5790,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7186 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z603,(R (R Z4570 u96 96) u112 112),Z603,Z603⟩,⟨Z1575,(R Z5198 u96 96),Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R (R Z6134 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R (R Z7459 u30 30) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7787 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z989,(R Z4836 u126 126),Z989,Z989⟩,⟨(R u45 Z1905 45),(R Z5395 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6576 u30 30) u94 94),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z268,(R Z4032 u112 112),Z268,Z268⟩,⟨(R u87 Z1185 87),(R Z4986 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,(R Z5637 u127 127),Z2058,Z2058⟩,⟨(R u120 Z2869 120),Z6893,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u94 94),(R (R Z5100 u78 78) u126 126),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2236 107),(R Z5841 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3179 u64 64),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4624,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5241,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,(R (R Z7536 u30 30) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z4875 u127 127),Z1005,Z1005⟩,⟨Z1959,(R Z5441 u126 126),Z1959,Z1959⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6715 u16 16) u68 68),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4100,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1213,(R (R Z5020 u96 96) u127 127),Z1213,Z1213⟩,⟨(R u120 Z2094 120),(R Z5724 u127 127),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2937 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z499,Z4444,Z499,Z499⟩,⟨(R u27 Z1416 27),(R (R Z5146 u78 78) u126 126),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5974 u68 68),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3339,(R Z7359 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4708 u112 112) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,(R Z5283 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,(R (R (R Z7643 u30 30) u88 88) u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨(R Z1063 u23 23),(R (R Z4911 u78 78) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1985,(R Z5486 u126 126),Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R (R Z6774 u16 16) u68 68),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4165 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1299,(R (R Z5056 u126 126) u127 127),Z1299,Z1299⟩,⟨Z2180,(R (R Z5760 u96 96) u127 127),Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R (R Z7128 u30 30) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4524,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1484,(R (R Z5167 u78 78) u112 112),Z1484,Z1484⟩,⟨(R u109 Z2317 109),(R Z6024 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,(R (R Z7402 u30 30) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1801 43),Z5321,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3618,(R Z7673 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R (R Z7771 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z927,Z4791,Z927,Z927⟩,⟨Z1863,(R Z5375 u96 96),Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6522,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3970 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1108,Z4946,Z1108,Z1108⟩,⟨Z2021,(R (R Z5615 u96 96) u126 126),Z2021,Z2021⟩,⟨Z2804,(R Z6843 u68 68),Z2804,Z2804⟩⟩,⟨⟨Z383,(R Z4248 u126 126),Z383,Z383⟩,⟨Z1337,(R Z5082 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2223 43),(R Z5805 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R (R (R Z7229 u30 30) u88 88) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z614,(R (R Z4582 u96 96) u126 126),Z614,Z614⟩,⟨Z1582,Z5202,Z1582,Z1582⟩,⟨(R u45 Z2338 45),Z6174,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,(R (R (R Z7503 u30 30) u88 88) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R (R Z7792 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z993,(R Z4857 u126 126),Z993,Z993⟩,⟨(R u109 Z1930 109),(R Z5402 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6582 u30 30) u94 94),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z273,(R Z4048 u127 127),Z273,Z273⟩,⟨(R u87 Z1189 87),Z5003,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,(R (R Z5645 u112 112) u126 126),Z2067,Z2067⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z6920 u16 16) u88 88),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z466,(R Z4330 u96 96),Z466,Z466⟩,⟨(R u27 Z1365 27),(R Z5118 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2240 107),(R (R Z5855 u112 112) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7326 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4650,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6269 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3522,Z7557,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R Z4888 u127 127),Z1009,Z1009⟩,⟨Z1967,(R Z5462 u126 126),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6734 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4118 u127 127),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5028 u127 127),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5737 u127 127),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2953,(R (R Z7044 u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R Z506 u78 78),(R Z4452 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,(R (R Z5150 u78 78) u96 96),Z1425,Z1425⟩,⟨(R u45 Z2300 45),(R Z5986 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,(R (R (R Z7365 u16 16) u30 30) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z753,Z4734,Z753,Z753⟩,⟨Z1774,(R Z5291 u127 127),Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6330,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3575,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z165,Z3873,Z165,Z165⟩,⟨(R u87 Z1070 87),(R (R Z4916 u78 78) u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1989,(R Z5497 u126 126),Z1989,Z1989⟩,⟨Z2742,(R Z6783 u68 68),Z2742,Z2742⟩⟩,⟨⟨Z348,(R (R Z4170 u78 78) u112 112),Z348,Z348⟩,⟨Z1305,(R Z5062 u78 78),Z1305,Z1305⟩,⟨Z2201,(R (R Z5766 u96 96) u126 126),Z2201,Z2201⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7138 u30 30) u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4550 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,(R (R Z5173 u78 78) u112 112),Z1506,Z1506⟩,⟨(R u109 Z2322 109),Z6052,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5341,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R (R Z6414 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3633,(R (R Z7697 u30 30) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R (R Z7776 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z933,(R Z4797 u126 126),Z933,Z933⟩,⟨(R Z1885 u68 68),(R (R Z5381 u96 96) u127 127),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,Z3984,Z249,Z249⟩,⟨Z1128,Z4953,Z1128,Z1128⟩,⟨Z2047,(R Z5620 u112 112),Z2047,Z2047⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R (R Z6851 u30 30) u68 68) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z401 u68 68),Z4262,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1347,(R Z5089 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2227 107),(R Z5818 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3115 45),(R (R Z7259 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z618,(R (R Z4586 u96 96) u127 127),Z618,Z618⟩,⟨(R u27 Z1591 27),(R Z5212 u96 96),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2382,(R (R Z6198 u30 30) u94 94),Z2382,Z2382⟩,⟨Z3489,(R (R Z7522 u30 30) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7809,(R u65 Z67 65)⟩,⟨Z997,(R Z4861 u96 96),Z997,Z997⟩,⟨Z1943,(R (R Z5410 u112 112) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2661 120),(R (R Z6590 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z285,Z4080,Z285,Z285⟩,⟨(R u87 Z1193 87),(R Z5010 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2078 120),(R Z5709 u96 96),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6950 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z476,(R Z4362 u126 126),Z476,Z476⟩,⟨(R u27 Z1372 27),(R (R Z5122 u78 78) u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2244 43),Z5882,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3236 u64 64),(R Z7343 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4672 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R Z5268 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6294,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3546,(R (R Z7588 u30 30) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R (R Z4896 u112 112) u126 126),Z1030,Z1030⟩,⟨Z1973,(R Z5466 u96 96),Z1973,Z1973⟩,⟨(R u49 Z2700 49),(R Z6743 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z328,(R Z4130 u78 78),Z328,Z328⟩,⟨(R Z1227 u56 56),Z5036,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5745 u112 112) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2965,(R Z7062 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),(R Z4464 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1453,(R (R (R Z5156 u78 78) u96 96) u127 127),Z1453,Z1453⟩,⟨(R u45 Z2309 45),(R (R (R Z5994 u30 30) u68 68) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3375,(R Z7371 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z774,(R Z4741 u96 96),Z774,Z774⟩,⟨Z1779,(R Z5302 u127 127),Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z6352,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,Z4924,Z1077,Z1077⟩,⟨Z1993,(R (R Z5508 u126 126) u127 127),Z1993,Z1993⟩,⟨Z2754,(R Z6796 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z357,(R (R Z4186 u78 78) u127 127),Z357,Z357⟩,⟨Z1310,(R Z5066 u78 78),Z1310,Z1310⟩,⟨Z2205,(R (R Z5772 u96 96) u126 126),Z2205,Z2205⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7143 u30 30) u94 94),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4559 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1513 u94 94),(R (R Z5181 u78 78) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,Z7447,Z3433,Z3433⟩⟩,⟨⟨Z883,Z4768,Z883,Z883⟩,⟨(R u107 Z1830 107),Z5346,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6432,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,(R (R Z7703 u30 30) u94 94),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34934 ok34934)
