import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s42783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 12953313433) (lf 954857684640227372) (lf 12953313433) (lf 12953313433)) (node (lf 17114325179) (lf 918836583665713180) (lf 17114325179) (lf 17114325179)) (node (lf 942187) (lf 7674701293364533772296) (lf 942187) (lf 942187))) (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 1144052856904466556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 9371810767442782191646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541313192) (lf 1153051256509267982) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671497359) (lf 3416479) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 7822284257551779889168) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 9298077842039919706156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 936849888971980842) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 107213658325020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 170427658059798) (lf 7379535382582227583000) (lf 170427658059798) (lf 170427658059798)) (node (lf 2023623) (lf 9371900858127027437632) (lf 2023623) (lf 2023623)) (lf 14020088513050675347548))) (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 878307492936286266) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 927853678659469340) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 1153002877862707212) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399558) (lf 3440975) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416811) (lf 810727101253779472) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 6862963506918730334248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 140749837598740) (lf 8389501035) (lf 8389501035))) (node (node (lf 44533509398541) (lf 107212047613968) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446778294416) (lf 9371900831738748370960) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448841) (lf 7600923348458071916596) (lf 5436448841) (lf 5436448841)) (node (lf 7852433461) (lf 1153025970023153712) (lf 7852433461) (lf 7852433461))) (node (node (lf 711652314142883974) (lf 116559171977244) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11584834533905444192282) (lf 9371846792941266337816) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564270233) (lf 9372081009808703979598) (lf 14564270233) (lf 14564270233)) (lf 1720444884831944766))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 927847081589604387) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 7822176178857304195102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1153018271025725452) (lf 16443613413) (lf 16443613413))) (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686309) (lf 7600770206279531741200) (lf 11879686309) (lf 11879686309)) (node (lf 59928551661581) (lf 7600923341861002149928) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8707628904894762926116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026940553) (lf 900827137522073616) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 6641539518842936737816) (lf 29140480991253) (lf 29140480991253)) (node (lf 680003) (lf 7379562422871689527354) (lf 680003) (lf 680003)) (node (lf 17114783975) (lf 8560226096787239862322) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877001) (lf 864777994168983582) (lf 14563877001) (lf 14563877001)) (node (lf 12953542837) (lf 927828389891653660) (lf 12953542837) (lf 12953542837)) (node (lf 1810587) (lf 17181376595) (lf 1810587) (lf 1810587)) (lf 141304359002305))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 1135017070347386952) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912811079) (lf 7600869293167915466782) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 1153035863212032012) (lf 16040911015) (lf 16040911015))) (node (node (lf 918813498284261508) (lf 3506545) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583345) (lf 7379508356586416799760) (lf 16040583345) (lf 16040583345)) (node (lf 130306960629957) (lf 7600896322462261133356) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 1153051257985663012) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944596496389) (lf 837759151089598488) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622757) (lf 7084324427007554584600) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406036) (lf 9298113878533520130106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8255266875) (lf 140753864425588) (lf 8255266875) (lf 8255266875))) (node (node (lf 1279072873654468620) (lf 1135014319085289502) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564735) (lf 900814488306286620) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 828752500516749320) (lf 14832804045) (lf 14832804045)) (lf 3547567)))) (node (node (node (node (lf 90119) (lf 3424537) (lf 90119) (lf 90119)) (node (lf 1581215) (lf 864790088797028387) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 1144016568389681180) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8781587002582412951560) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325703) (lf 3408201) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736873683535806474) (lf 6641512492847125954576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485861384) (lf 9298059819944828796958) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 828755799856988180) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480967) (lf 3539325) (lf 10671480967) (lf 10671480967)) (node (lf 3288702993) (lf 7600959357463881646096) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656582) (lf 9298113870836938735660) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577880243) (lf 1153049059365027882) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 102265520603164) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973658265) (lf 9297996766251510611992) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777753) (lf 9298086864632337252424) (lf 1777753) (lf 1777753)) (lf 16980599029))) (node (node (node (lf 1597579) (lf 3178789) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 954865386523361338) (lf 55528357437477) (lf 55528357437477)) (node (lf 2105537) (lf 954876376337989660) (lf 2105537) (lf 2105537)) (node (lf 7852597349) (lf 7674584201973245181964) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3375445) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 918813493921284112) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 7600833269868454576168) (lf 5167996939) (lf 5167996939)) (node (lf 8389500973) (lf 8560226080294565445652) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389090457605750796) (lf 878296495001272336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3959840787) (lf 774702701744455704) (lf 3959840787) (lf 3959840787)) (node (lf 114912858317001) (lf 7527172400960118521908) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664576181) (lf 8707800048277673082928) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056275853262868) (lf 138549404860444) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819325107) (lf 7822347312344609701912) (lf 12819325107) (lf 12819325107)) (node (lf 1007709) (lf 950373879711924232) (lf 1007709) (lf 1007709)) (lf 141304358985967))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 954868679756480547) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377215173) (lf 6862963501421172195358) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1153019370537369612) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906218149) (lf 6346436645261274316816) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 7527172394363048755240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 8707655926492527198244) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 954852740864573456) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 7526983234382605828120) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 9298023806540972556346) (lf 1728659) (lf 1728659)) (node (lf 25233883240) (lf 140750240546878) (lf 25233883240) (lf 25233883240))) (node (node (lf 2080612379) (lf 900806791724818462) (lf 2080612379) (lf 2080612379)) (node (lf 16980074677) (lf 774711497837576220) (lf 16980074677) (lf 16980074677)) (node (lf 1663131) (lf 1071984262045827155) (lf 1663131) (lf 1663131)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222823) (lf 954875276826345539) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 7084387480700872769566) (lf 13893181639) (lf 13893181639)) (node (lf 860263) (lf 1153051256375050252) (lf 860263) (lf 860263))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040419495) (lf 9297969740255699828752) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132676) (lf 7379562415175108132908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944113) (lf 8560081975002093977638) (lf 7449944113) (lf 7449944113))) (node (node (lf 29139004465157) (lf 864774695835664408) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 7822194189957278826520) (lf 134702591025317) (lf 134702591025317)) (node (lf 729159) (lf 7600959383852160712768) (lf 729159) (lf 729159)) (node (lf 16980598971) (lf 8560226106682844512324) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551960965571011592206) (lf 837764099630121004) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 1135001672419213340) (lf 4362592287) (lf 4362592287)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (lf 3178765)))) (node (node (node (node (lf 548883) (lf 3375389) (lf 548883) (lf 548883)) (node (lf 105563720712336) (lf 927848737702264884) (lf 105563720712336) (lf 105563720712336)) (node (lf 175926223028272) (lf 954868679756480540) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 1153049057083326472) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3375437) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 7526956208386795044880) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 9371864810638310735902) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 828760197903564820) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 7600977371862391160848) (lf 4362477585) (lf 4362477585)) (node (lf 1071970524325265550) (lf 7379535397975390371892) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566579) (lf 855785096081817648) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677910023) (lf 107215269134364) (lf 1677910023) (lf 1677910023)) (node (lf 105565532881048) (lf 7600923333064909127704) (lf 105565532881048) (lf 105565532881048)) (node (lf 729161) (lf 9372081006510169096264) (lf 729161) (lf 729161)) (lf 17249050861))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1144016568389681187) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 1144030862041055260) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 6494019602851450667020) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3490133) (lf 11476770955) (lf 11476770955)) (node (lf 11068532859376786292748) (lf 1143993478645252112) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15772278987) (lf 6862999535715749363752) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639757) (lf 9003074038853966594068) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956877) (lf 878304191582781456) (lf 9731956877) (lf 9731956877)) (node (lf 133603213615283) (lf 900803493189877784) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858284177) (lf 7822338320538517733428) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664330421) (lf 1153051258790969392) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893333) (lf 139648916504604) (lf 10268893333) (lf 10268893333)) (node (lf 12550824107) (lf 9372080980121890029592) (lf 12550824107) (lf 12550824107)) (node (lf 1007699) (lf 1071933684510777356) (lf 1007699) (lf 1007699)) (lf 140204578889967))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 1135012667535654947) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 7600833264370896437278) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1098979473544347660) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136196747268) (lf 3342691) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879669927) (lf 6862963493724590800912) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323595) (lf 7379508371979579588652) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 1044936279626416164) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 9371657641756916432920) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 9298059835337991585850) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206715971502168) (lf 1062963873617641552) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10671579275) (lf 918823944785068062) (lf 10671579275) (lf 10671579275)) (node (lf 16980123821) (lf 900812289282998300) (lf 16980123821) (lf 16980123821)) (node (lf 8389369941) (lf 828739306377019400) (lf 8389369941) (lf 8389369941)) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222821) (lf 954876383787122766) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893165191) (lf 7822257243650597011486) (lf 13893165191) (lf 13893165191)) (node (lf 860201) (lf 8781451897892126474254) (lf 860201) (lf 860201))) (node (node (lf 43431850270727) (lf 3449251) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819161231) (lf 7527109330774125920272) (lf 12819161231) (lf 12819161231)) (node (lf 8707854107422429315212) (lf 9298023798844391161900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315529777) (lf 1044936279760633894) (lf 7315529777) (lf 7315529777))) (node (node (lf 83418980840616371454885892) (lf 927848735823216664) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154581) (lf 7084360455804573614104) (lf 16443154581) (lf 16443154581)) (node (lf 12617996333166321254422) (lf 7600977398250670227520) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16846315707) (lf 9003056057440805912656) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572064459407374) (lf 864785690951942188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341883) (lf 900818886352863260) (lf 8523341883) (lf 8523341883)) (node (lf 2105565) (lf 7674638242969750470664) (lf 2105565) (lf 2105565)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 1135014320561684532) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 927851479636181020) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 6493920523659648335884) (lf 1990891) (lf 1990891))) (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 9371630615761105649680) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 9298113863140357341214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 936849887495585812) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 734170311808974864) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 7822347307946563190800) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 9297996781644673400884) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566549) (lf 1098979475960266800) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 112161125400604) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 7527172385566955733016) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 9371900864724097204300) (lf 14564368585) (lf 14564368585)) (lf 16980484317))) (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 900825483422752832) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 6862945487022662680606) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 828759097855049740) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 6862900443329807499280) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 7084387486198430908456) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 828753601907441700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731940489) (lf 878307490117713936) (lf 9731940489) (lf 9731940489)) (node (lf 1089970077883973778) (lf 1134990677302804504) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14027432081) (lf 9298086853637220974644) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 1044936280565940274) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10268876937) (lf 878296495940796446) (lf 10268876937) (lf 10268876937)) (node (lf 16845856939) (lf 837756396002066460) (lf 16845856939) (lf 16845856939)) (node (lf 1007643) (lf 116010826203184) (lf 1007643) (lf 1007643)) (lf 1153061709118554302))) (node (node (node (lf 2617319431) (lf 3522869) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 1144019866924613667) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 6862999530218191224862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1153029266142167052) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819243175) (lf 9297933711458680799248) (lf 12819243175) (lf 12819243175)) (node (lf 130305886871693) (lf 9371756731943835041836) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452495) (lf 1153025969217847332) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944596496403) (lf 734173610880778264) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170901) (lf 7084306412609045069848) (lf 12148170901) (lf 12148170901)) (node (lf 121510330671253) (lf 9371864826031473524794) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615723) (lf 140753059119208) (lf 8389615723) (lf 8389615723))) (node (node (lf 837756402512576650) (lf 954870333990141982) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551351525556) (lf 1144006672784883740) (lf 138551351525556) (lf 138551351525556)) (node (lf 8389369885) (lf 828743704423596040) (lf 8389369885) (lf 8389369885)) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3522881) (lf 40133852209157) (lf 40133852209157)) (node (lf 6789194545579406164104) (lf 1135023665269669972) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 7527136360068471586846) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 8560226076996030562318) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 855780697633505422) (lf 9371783738148436525072) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465414) (lf 9298059827641410191404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260282928) (lf 7674638261661448142890) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228276247) (lf 7822230218754297856024) (lf 4228276247) (lf 4228276247)) (node (lf 1777815) (lf 7822347334334842257472) (lf 1777815) (lf 1777815)) (node (lf 14020088513050675347548) (lf 1153051262549065832) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671546511) (lf 918828887084392492) (lf 10671546511) (lf 10671546511)) (node (lf 140200686117051) (lf 1135006070465789980) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752254075088) (lf 936849886690279432) (lf 140752254075088) (lf 140752254075088)) (lf 3490065))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 90117) (lf 90117)) (node (lf 1302681) (lf 1135014320024813612) (lf 1302681) (lf 1302681)) (node (lf 140200551866527) (lf 927843783054671900) (lf 140200551866527) (lf 140200551866527)) (node (lf 876611) (lf 7674728314962298044424) (lf 876611) (lf 876611))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 684626310076760080) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 7527172388865490616350) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108407095464) (lf 1153055654555844622) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13892722831) (lf 3441021) (lf 13892722831) (lf 13892722831)) (node (lf 3288703017) (lf 9298023783451228373008) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 9371864818334892130348) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1062950678538584106) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 94568939094044) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 170428463366166) (lf 7527109335172172431384) (lf 170428463366166) (lf 170428463366166)) (node (lf 1630359) (lf 9372081002112122585152) (lf 1630359) (lf 1630359)) (lf 1711436585663037532))) (node (node (node (lf 1335431) (lf 3473695) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 1581241) (lf 954875276826345500) (lf 1581241) (lf 1581241)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793767399556) (lf 3457359) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 837748699420655632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7084324435803647606824) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 9002866873271107174420) (lf 7315742797) (lf 7315742797))) (node (node (lf 44533509398537) (lf 734173610343907344) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 9372080975723843518480) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 7822284277342989189172) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 7674728336952530599984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 116553870237724) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909034) (lf 7822338305145354944536) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778333) (lf 9372081013107238862932) (lf 778333) (lf 778333)) (lf 1720444884026638398))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 927847087293972544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9297915704756752678942) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 828760197366693900) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 3490139) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686285) (lf 7822131135164449013776) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114947140) (lf 7822284270745919422504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 828759099465662500) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14027202705) (lf 918841536031588368) (lf 14027202705) (lf 14027202705)) (node (lf 64324987412517) (lf 6862900447727854010392) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 7527136375461634375738) (lf 1745107) (lf 1745107)) (node (lf 139654554599654) (lf 1153051258925187122) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 14564139161) (lf 864780749256523806) (lf 14564139161) (lf 14564139161)) (node (lf 12953542829) (lf 954849988058529820) (lf 12953542829) (lf 12953542829)) (node (lf 1728715) (lf 17181597880) (lf 1728715) (lf 1728715)) (lf 17249067201))) (node (node (node (lf 10134560903) (lf 3522871) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1144024269602144328) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528711) (lf 7822230222052832739358) (lf 4899528711) (lf 4899528711)) (node (lf 16577781927) (lf 1153049057351761932) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468623) (lf 7527082309176361648144) (lf 16040468623) (lf 16040468623)) (node (lf 121509793800333) (lf 7822257251347178405932) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 828755801064947750) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004497941) (lf 878304192119652376) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622741) (lf 7379472332187444281368) (lf 12416622741) (lf 12416622741)) (node (lf 9002984002601856041108) (lf 9371900854828492554298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114833147) (lf 1153035866567475262) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164980977407000588) (lf 1144021518340046878) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592315) (lf 918828887084204060) (lf 4362592315) (lf 4362592315)) (node (lf 16980353237) (lf 7674584199774221926408) (lf 16980353237) (lf 16980353237)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3473689) (lf 548871) (lf 548871)) (node (lf 1253521) (lf 864790095440904244) (lf 1253521) (lf 1253521)) (node (lf 175926223028272) (lf 900825483422728220) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370119) (lf 3424585) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532266470469812234) (lf 6862873421732043227152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 9371846796239801221150) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 9002776801278559600660) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 35737416572945) (lf 7822320286348798918672) (lf 35737416572945) (lf 35737416572945)) (node (lf 936862535504150670) (lf 9371900847131911159852) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315699) (lf 828760199782613040) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 107214866432028) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 9371783742546483036184) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385289) (lf 9371873840927309676616) (lf 5973385289) (lf 5973385289)) (lf 16980599021))) (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 954870335869190202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559281) (lf 1135020364117164060) (lf 17248559281) (lf 17248559281)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3391829) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 927820693310242832) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 7822194198753371848744) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 8781587009179482718228) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605750792) (lf 810727101253836816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7718002739) (lf 810731499300290584) (lf 7718002739) (lf 7718002739)) (node (lf 14027448525) (lf 7822320306140008218676) (lf 14027448525) (lf 14027448525)) (node (lf 134706483601589) (lf 9002947953457562779696) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573011789929414664) (lf 138546787147804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325099) (lf 9298086838244058185752) (lf 12819325099) (lf 12819325099)) (node (lf 761883) (lf 936823495659749384) (lf 761883) (lf 761883)) (lf 141304358953199))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 954868685058244672) (lf 11342766215) (lf 11342766215)) (node (lf 117111478853765) (lf 7084324430306089467934) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 855785093665898508) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 6641584550441164013584) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 7822338313941447966760) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735147) (lf 1153018272636338212) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 954842291477438480) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 7600770210677578252312) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1744981) (lf 9371810782835944980538) (lf 1744981) (lf 1744981)) (node (lf 25233883224) (lf 936856486981271620) (lf 25233883224) (lf 25233883224))) (node (node (lf 3959660571) (lf 900809546275553310) (lf 3959660571) (lf 3959660571)) (node (lf 16980074669) (lf 810740295393411100) (lf 16980074669) (lf 16980074669)) (node (lf 2056347) (lf 140753058463827) (lf 2056347) (lf 2056347)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 954875284275494988) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 7379535385880762466334) (lf 15503794375) (lf 15503794375)) (node (lf 860261) (lf 1153052355886694412) (lf 860261) (lf 860261))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 12819193999) (lf 9371756716550672252944) (lf 12819193999) (lf 12819193999)) (node (lf 8117504253868195217548) (lf 7527136367765052981292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 8707655927592038826022) (lf 7449747505) (lf 7449747505))) (node (node (lf 46731190509573) (lf 878307490654584856) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 9297933715856727310360) (lf 134702591025301) (lf 134702591025301)) (node (lf 729111) (lf 7822320312737077985344) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 1153049061109858372) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777399830) (lf 878304193461829676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 1144008871808172060) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 954862087988478004) (lf 303139) (lf 303139)) (node (lf 21475369008) (lf 1135012667535654940) (lf 21475369008) (lf 21475369008)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3391821) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 7600743184681767469072) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 7822347315643144585246) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 9002812830075578630164) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132547092496) (lf 7822338300747308433424) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1712209) (lf 7527109350565335220276) (lf 1712209) (lf 1712209)) (node (lf 7852679253) (lf 936849889374634032) (lf 7852679253) (lf 7852679253))) (node (node (lf 204823) (lf 109962102112284) (lf 204823) (lf 204823)) (node (lf 101716906541208) (lf 7822284261949826400280) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973286937) (lf 7822347340931912024140) (lf 5973286937) (lf 5973286937)) (lf 17249050845))) (node (node (node (lf 872488965) (lf 3326245) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1144021520219095098) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 1144052852273938460) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 828755799320117260) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3539285) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786243596) (lf 6198817656675055681552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893197963) (lf 7084360464600666636328) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 1153052356423565332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 864770297587589136) (lf 9731956873) (lf 9731956873)) (node (lf 133603213598867) (lf 918817891967795224) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448465) (lf 9298077846437966217268) (lf 14027448465) (lf 14027448465)) (node (lf 134705544077493) (lf 1153055656837546032) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462613) (lf 139646432993308) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824091) (lf 756691601501437980) (lf 12550824091) (lf 12550824091)) (node (lf 679963) (lf 140746884276236) (lf 679963) (lf 679963)) (lf 140204578824383))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 1135012670153392192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 7822194193255813709854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 140749837533196) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819243179) (lf 7084324422609508073488) (lf 12819243179) (lf 12819243179)) (node (lf 114912724082829) (lf 7527082324569524437036) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 1062950678135930916) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 1144021517400522768) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 6346436649659320827928) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 9371846811632964010042) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 1098992670636671056) (lf 2056315) (lf 2056315))) (node (node (lf 12550660251) (lf 918841536971112478) (lf 12550660251) (lf 12550660251)) (node (lf 16980025517) (lf 918826688060915740) (lf 16980025517) (lf 16980025517)) (node (lf 6241820701) (lf 7674476113383164837896) (lf 6241820701) (lf 6241820701)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 1135020366734786638) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 9297996769550045495326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047028777) (lf 936849887092932622) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583335) (lf 7600896307069098344464) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898083468) (lf 9371810775139363586092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047094321) (lf 1098979475289178150) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516071190675) (lf 954852741401444376) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 7379508360984463310872) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 7822338327135587500096) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 1153049061915164752) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579287) (lf 878307491996762156) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705567) (lf 918833285130780700) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777873) (lf 8560081958509419560968) (lf 1777873) (lf 1777873)) (lf 3408145)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 1144013269854748707) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 954873077803057180) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 7674512144379207122956) (lf 1925315) (lf 1925315))) (node (node (lf 110512261243017) (lf 3539277) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 711647907975233552) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9371900839435329765406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1044936278552674324) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 878285499884830736) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460905) (lf 9298086833846011674640) (lf 12953460905) (lf 12953460905)) (node (lf 5436465225) (lf 9371783757939645825076) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 140749837828144) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 112155286855708) (lf 10268893319) (lf 10268893319)) (node (lf 34638576115755) (lf 7600959361861928157208) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 9372081008709192351820) (lf 14564368537) (lf 14564368537)) (lf 9445872513900345131228))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 900827140743299136) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 7084306415907579953182) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 7674638245168773726220) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 7084261372214724771856) (lf 11611234445) (lf 11611234445)) (node (lf 42336231399437) (lf 7822257249148155150376) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 8560036937906308562980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11879456909) (lf 900799095143424016) (lf 11879456909) (lf 11879456909)) (node (lf 8929061900174174208146) (lf 1143997876691763224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027399313) (lf 9298113875234985246772) (lf 14027399313) (lf 14027399313)) (node (lf 1103514964915290292) (lf 1062950679075455026) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416393365) (lf 810737553727979550) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 864777994168942620) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 936845485086998576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153061708850118846))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128487) (lf 1144019866924638272) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 7084360459103108497438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8560226075896518934540) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637135) (lf 9371720687753653223440) (lf 11879637135) (lf 11879637135)) (node (lf 130306155323589) (lf 7084387488397454164012) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 8560226089090658467876) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443154611) (lf 9297915701458217795608) (lf 16443154611) (lf 16443154611)) (node (lf 134704470204565) (lf 7822347331036307374138) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 1099008063799459948) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279038238836817932) (lf 1134993975837745182) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 138551351525548) (lf 810742494416699420) (lf 138551351525548) (lf 138551351525548)) (node (lf 1810645) (lf 7674512142180183867400) (lf 1810645) (lf 1810645)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 1135023667417153620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453641) (lf 7600923336363444011038) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 8707800029585975410702) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 1071953479747289230) (lf 7379562399781945344016) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100948774286038799349235726) (lf 9371846803936382615596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385142991847472) (lf 8707655929791062081578) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108257235077) (lf 1144021517937393688) (lf 117108257235077) (lf 117108257235077)) (node (lf 3422871575) (lf 9297969744653746339864) (lf 3422871575) (lf 3422871575)) (node (lf 1728711) (lf 9298086860234290741312) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756268) (lf 1153052362060709992) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819095703) (lf 918841537910636588) (lf 12819095703) (lf 12819095703)) (node (lf 17114341567) (lf 1144013269854748700) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1044936277747367944) (lf 843877) (lf 843877)) (lf 3522833))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 12953313425) (lf 837768497676632116) (lf 12953313425) (lf 12953313425)) (node (lf 17114325151) (lf 954865381221548060) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 8560226073697495678984) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994520700901422022666) (lf 5829855753602429288464) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527523827993837576) (lf 7600959365160463040542) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925227) (lf 828752501322055700) (lf 1925227) (lf 1925227))) (node (node (lf 10671480971) (lf 3473789) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605713) (lf 9371810759746200797200) (lf 35737416605713) (lf 35737416605713)) (node (lf 113813078204559) (lf 9298086849239174463532) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1098979475557613610) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813074) (lf 107213926793244) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1396149972701069334) (lf 7600896311467144855576) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 2023575) (lf 7600977402648716738632) (lf 2023575) (lf 2023575)) (lf 141304224768245))) (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 918841538850160698) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559289) (lf 1135019264605519900) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3490127) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 864770297587531792) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 7379472340983537303592) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 1153025968144105492) (lf 8389501029) (lf 8389501029))) (node (node (lf 10035244958226898321416) (lf 878288798419763216) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3959857203) (lf 711652306021744664) (lf 3959857203) (lf 3959857203)) (node (lf 5436448785) (lf 9298023803242437673012) (lf 5436448785) (lf 5436448785)) (node (lf 112434676543674628493180980) (lf 1153029268558086192) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1261021641035644936) (lf 116561319460892) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11585104751532957909018) (lf 9298077831044803428376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761939) (lf 639585919447449608) (lf 761939) (lf 761939)) (lf 14093884496544365527102))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 927847081589628992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 9371702681051725103134) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 7674647252368028483596) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906250925) (lf 9297870661063897497616) (lf 15906250925) (lf 15906250925)) (node (lf 100344237589254090412032012) (lf 9298023796645367906344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 7674638258362913259556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7674638247921714299016) (lf 927831143100301328) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 7084261376612771282968) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 7600923351756606799930) (lf 1728707) (lf 1728707)) (node (lf 7852597337) (lf 936853188446388286) (lf 7852597337) (lf 7852597337))) (node (node (lf 7969822186296669536392) (lf 864777994370547742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980123835) (lf 1134993975837704220) (lf 16980123835) (lf 16980123835)) (node (lf 2056403) (lf 1062963868517163088) (lf 2056403) (lf 2056403)) (lf 17249050817))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 954875276826345507) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181895) (lf 9297969747952281223198) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 8781713105571002810380) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 3277173) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819194023) (lf 7600869285471334072336) (lf 12819194023) (lf 12819194023)) (node (lf 130305886822541) (lf 9297996777246626889772) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976881) (lf 828759099599880230) (lf 7449976881) (lf 7449976881))) (node (node (lf 46731190542357) (lf 864774695634100248) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187381) (lf 7527046284777389129752) (lf 16443187381) (lf 16443187381)) (node (lf 9003002017000365523092) (lf 9372080998813587701818) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 1153051259730493502) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279072873654419468) (lf 878307491728326696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356244511) (lf 927836086473162780) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 8560027915313891016712) (lf 16980353229) (lf 16980353229)) (lf 3178761)))) (node (node (node (node (lf 155659) (lf 3490073) (lf 155659) (lf 155659)) (node (lf 1581209) (lf 864790088998453300) (lf 1581209) (lf 1581209)) (node (lf 21475369022) (lf 918839882200645660) (lf 21475369022) (lf 21475369022)) (node (lf 1876163) (lf 1153035862943596552) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736881380117200906) (lf 7084234350616960499728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 110514274869385) (lf 7822338308443889827870) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 828759098391920660) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892837519) (lf 3383707) (lf 13892837519) (lf 13892837519)) (node (lf 4362477609) (lf 9298059812248247402512) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416656526) (lf 9372080991117006307372) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9224480056519836713138) (lf 7674647272159237783600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 105564055535644) (lf 1677910035) (lf 1677910035)) (node (lf 864792845361676440) (lf 7379562404179991855128) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 729173) (lf 9298113886230101524552) (lf 729173) (lf 729173)) (lf 141304224719085))) (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 1135009369000722467) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 1144027563506122780) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1153011673955860492) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 954842291477118992) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 9297933724652820332584) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 9002947938064399990804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605734408) (lf 810727102260609040) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031319405306755432466) (lf 837753097467166744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858316945) (lf 9298059832039456702516) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664461525) (lf 1153035865627951152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261056275853262856) (lf 138551552344092) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819325083) (lf 9298113859841822457880) (lf 12819325083) (lf 12819325083)) (node (lf 778315) (lf 950373879980359692) (lf 778315) (lf 778315)) (lf 141304358953151))) (node (node (node (lf 11074183301) (lf 3162419) (lf 11074183301) (lf 11074183301)) (node (lf 15503532199) (lf 954868679756505152) (lf 15503532199) (lf 15503532199)) (node (lf 125907571875973) (lf 7379472335485979164702) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3228003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218125) (lf 7084306408210998558736) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114897932) (lf 6862999537914772619308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960527) (lf 828760198977306660) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 954870333050617872) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 7822131139562495524888) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51132995510293) (lf 7600959380553625829434) (lf 51132995510293) (lf 51132995510293)) (node (lf 206715971502168) (lf 140750643200068) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 3959676955) (lf 900806791725080606) (lf 3959676955) (lf 3959676955)) (node (lf 12953493677) (lf 837761893560287260) (lf 12953493677) (lf 12953493677)) (node (lf 1126020867216195738) (lf 140753059340392) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3195139))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1135019269370642508) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 7527109338470707314718) (lf 13490512007) (lf 13490512007)) (node (lf 7047258185) (lf 1153055654421626892) (lf 7047258185) (lf 7047258185))) (node (node (lf 43431850270731) (lf 3408249) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583339) (lf 7084387473004291375120) (lf 16040583339) (lf 16040583339)) (node (lf 8707800064226900869260) (lf 7600923344060025405484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 828760199111524390) (lf 7315726417) (lf 7315726417))) (node (node (lf 46732801187861) (lf 900827138058944536) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 9371720692151699734552) (lf 12148056213) (lf 12148056213)) (node (lf 680007) (lf 9298059838636526469184) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 8707908152260916215888) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777399822) (lf 864785690750451747) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 837768490630152220) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810649) (lf 7674611221371986198536) (lf 1810649) (lf 1810649)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 954862082686738484) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 1144019866924613660) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1152999579327774732) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 3440973) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550758539) (lf 7822104113566684741648) (lf 12550758539) (lf 12550758539)) (node (lf 128106595131529) (lf 9298086841542593069086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 855785094202769428) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686313) (lf 9298077826646756917264) (lf 11879686313) (lf 11879686313)) (node (lf 44535523156041) (lf 7600896326860307644468) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679221) (lf 1044936280431722544) (lf 7852679221) (lf 7852679221))) (node (node (lf 253975) (lf 109964249595932) (lf 253975) (lf 253975)) (node (lf 105565532782744) (lf 9298023787849274884120) (lf 105565532782744) (lf 105565532782744)) (node (lf 729113) (lf 9298086866831360507980) (lf 729113) (lf 729113)) (lf 16980549869))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 900825483422728227) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 6346436652957855711262) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8707628891700623392780) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 11879686315) (lf 6346391609265000529936) (lf 11879686315) (lf 11879686315)) (node (lf 8634004080183119200394) (lf 7379508369780556333096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 1153055654958497812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879456911) (lf 864780748316999696) (lf 11879456911) (lf 11879456911)) (node (lf 837768498751226002) (lf 927825091356753944) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027432137) (lf 9371864822732938641460) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513980628) (lf 855785096216035378) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268893321) (lf 139651063988252) (lf 10268893321) (lf 10268893321)) (node (lf 16845856947) (lf 774706000279355420) (lf 16845856947) (lf 16845856947)) (node (lf 1007691) (lf 116010825973780) (lf 1007691) (lf 1007691)) (lf 1153061709118619886))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 1135012667535679552) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 9297933719155262193694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1153025967607234572) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 3285391) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879669903) (lf 7527046280379342618640) (lf 11879669903) (lf 11879669903)) (node (lf 130305886871749) (lf 7600869300864496861228) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 1098979475154960420) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 89620398440472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 6641584554839210524696) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 7822338323837052616762) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523849851) (lf 140751448506448) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550627475) (lf 927848736225869854) (lf 12550627475) (lf 12550627475)) (node (lf 105565599989932) (lf 927833887449874460) (lf 105565599989932) (lf 105565599989932)) (node (lf 8389369933) (lf 1152998479547695112) (lf 8389369933) (lf 8389369933)) (lf 3293443))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716705222793) (lf 1135020368882270286) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 9371783745845017919518) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 1044936278150021134) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 3506553) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040386703) (lf 7822257235954015617040) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 7527172396562072010796) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479568) (lf 140749837746214) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 7527082313574408159256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777863) (lf 9298077853035035983936) (lf 1777863) (lf 1777863)) (node (lf 9372081034555501134010) (lf 1153051260938453072) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10671579279) (lf 918828887084204067) (lf 10671579279) (lf 10671579279)) (node (lf 8523341855) (lf 927840484519739420) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 1153018270757289992) (lf 2105561) (lf 2105561)) (lf 3440913)))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 1144021519816441908) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 1135017065582231580) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 8707529812508821061644) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 756683904920027152) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 9372080983420424912926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1062950677062189076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 79167186239504) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879653521) (lf 9371873810140984098832) (lf 11879653521) (lf 11879653521)) (node (lf 44535523123217) (lf 7379562419573154644020) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852564565) (lf 7674701315354766327856) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 112163272884252) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115739) (lf 7822320290746845429784) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777865) (lf 9298113889528636407886) (lf 1777865) (lf 1777865)) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3162411) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 918839888039215168) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 7379454321087469649950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8560081960708442816524) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 7379409277394614468624) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 7379562412976084877352) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 6494019616045590200356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14026940557) (lf 900809545336029200) (lf 14026940557) (lf 14026940557)) (node (lf 1089973376418857106) (lf 6198817661073102192664) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 941365585509941392) (lf 9371900851529957670964) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1135041811574325428) (lf 1098979476094484530) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119309428007061) (lf 878300893987373086) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001528610987) (lf 900806791724777500) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1098994319367241776) (lf 1810635) (lf 1810635)) (lf 1148555360443678910))) (node (node (node (lf 2617368583) (lf 3408183) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 1144021520621748288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8707800028486463782924) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468647) (lf 6862999522521609830416) (lf 16040468647) (lf 16040468647)) (node (lf 114912724033677) (lf 7379535393577343860780) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1153035864822644772) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004465171) (lf 774708756306296856) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 6641602569237720039448) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 9298086856935755857978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833451) (lf 140753327554668) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478164980977407000588) (lf 1134996726899245086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138550948823212) (lf 837764092583575580) (lf 138550948823212) (lf 138550948823212)) (node (lf 1810637) (lf 6125057697579801018376) (lf 1810637) (lf 1810637)) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 1144030866671910996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 7822284265248361283614) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 9002947934765865107470) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731369614) (lf 7527136352371890192400) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465358) (lf 7600977387255553949740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 1153018273038991402) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117110136316053) (lf 89620801110044) (lf 117110136316053) (lf 117110136316053)) (node (lf 170428463464486) (lf 9371756720948718764056) (lf 170428463464486) (lf 170428463464486)) (node (lf 2023635) (lf 9371873836529263165504) (lf 2023635) (lf 2023635)) (node (lf 1711436586065756252) (lf 1153055660595642472) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12819095695) (lf 927836092177694764) (lf 12819095695) (lf 12819095695)) (node (lf 140200686117023) (lf 864793387331960860) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 1098979473275912200) (lf 876645) (lf 876645)) (lf 3178773))))) (node (node (node (node (node (lf 548869) (lf 3408153) (lf 548869) (lf 548869)) (node (lf 1302673) (lf 878304193998700596) (lf 1302673) (lf 1302673)) (node (lf 1144019871287689374) (lf 1135009369000722460) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892581) (lf 8707800026287440527368) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499207) (lf 3375433) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736881380184383522) (lf 6346364587667236257808) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485877768) (lf 7822320294045380313118) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 828753600833699860) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 4362477613) (lf 7527172381168909221904) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717199) (lf 9371873825534146887724) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 140749837778986) (lf 16846348531) (lf 16846348531))) (node (node (lf 954862087049461892) (lf 107214463729692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703145) (lf 7822257240352062128152) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108004269683425430) (lf 7822338331533634011208) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249050875))) (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 24741763391493) (lf 927848738104918074) (lf 24741763391493) (lf 24741763391493)) (node (lf 1581233) (lf 1144026463994478620) (lf 1581233) (lf 1581233)) (node (lf 7315726437) (lf 828752500785184780) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3539279) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 900799095143366672) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181279307) (lf 7527046293573482151976) (lf 7181279307) (lf 7181279307)) (node (lf 8389501005) (lf 9002893894868871446548) (lf 8389501005) (lf 8389501005))) (node (node (lf 10035389073414974177288) (lf 774708755769425936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7717953587) (lf 756688302966538264) (lf 7717953587) (lf 7717953587)) (node (lf 5436416017) (lf 9371810779537410097204) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 8560226095687728234544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573011789929414664) (lf 138546786885660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957843482) (lf 9371864807339775852568) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761931) (lf 936823494854443016) (lf 761931) (lf 761931)) (lf 141304358985975))) (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 927848738507571264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 6641602572536254922782) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 8707664920497642422284) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 9371657637358869921808) (lf 11611185293) (lf 11611185293)) (node (lf 100344827885064449117683724) (lf 9371810772940340330536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 8560081973902582349860) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1204243) (lf 954842291477176336) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 7379409281792660979736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 7822284280641524072506) (lf 1990867) (lf 1990867)) (node (lf 206715971502168) (lf 1062953978012991550) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 12550840493) (lf 1144001175226662940) (lf 12550840493) (lf 12550840493)) (node (lf 2056395) (lf 1098994321514725456) (lf 2056395) (lf 2056395)) (lf 141304291885248))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 954875282128011340) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 9371756724247253647390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 9003074034455920082956) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3309941) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11476983951) (lf 7822230214356251344912) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629901) (lf 9371783753541599313964) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944145) (lf 7674638259462424887334) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801155093) (lf 864780748853870616) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7600833261072361553944) (lf 101716973625493) (lf 101716973625493)) (node (lf 778329) (lf 7527172407557188288576) (lf 778329) (lf 778329)) (node (lf 16980599019) (lf 1153055657777070142) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 954855485616971816) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 954857684640038940) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 6494001586253917896712) (lf 778319) (lf 778319)) (lf 3211529)))) (node (node (node (node (lf 548875) (lf 3522841) (lf 548875) (lf 548875)) (node (lf 1581201) (lf 878307492533633076) (lf 1581201) (lf 1581201)) (node (lf 175926223028272) (lf 927847081589604380) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 8781695088973470040072) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3539273) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550774955) (lf 7379382255796850196496) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035269) (lf 9298077834343338311710) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 8707655917696434176020) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 9371846788543219826704) (lf 3288670225) (lf 3288670225)) (node (lf 1071971074416623758) (lf 7084387492795500675124) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 8707664940288851722288) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 105557613084700) (lf 2080579607) (lf 2080579607)) (node (lf 105565532881064) (lf 7527136356769936703512) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973385241) (lf 9371900862525073948744) (lf 5973385241) (lf 5973385241)) (lf 17249050869))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1135014320964337722) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1135023662652096540) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1153012773467504652) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 3473749) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 1134986279256293392) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 9371720700947792756776) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 1153049057888632852) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 79724190736521) (lf 837759150552727568) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 864774695634042904) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027448521) (lf 9371846808334429126708) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461493) (lf 1153049059767681072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261056275853246472) (lf 139646432731164) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16845889723) (lf 9371900836136794882072) (lf 16845889723) (lf 16845889723)) (node (lf 680011) (lf 1062965519932293132) (lf 680011) (lf 680011)) (lf 141304358887615))) (node (node (node (lf 13221666949) (lf 3195187) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 954870336271843392) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 7527046288075924013086) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1062950676525318156) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098442) (lf 3309923) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 6641602564839673528336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 7084360466799689891884) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 936849888569327652) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 12013707411) (lf 12013707411)) (node (lf 12416622771) (lf 9297870665461944008728) (lf 12416622771) (lf 12416622771)) (node (lf 64327135043605) (lf 7822320309438543102010) (lf 64327135043605) (lf 64327135043605)) (node (lf 25233784920) (lf 1044949475108126800) (lf 25233784920) (lf 25233784920))) (node (node (lf 10671579283) (lf 900827138461597726) (lf 10671579283) (lf 10671579283)) (node (lf 16980123829) (lf 864783491727163420) (lf 16980123829) (lf 16980123829)) (node (lf 6241820749) (lf 140753058463839) (lf 6241820749) (lf 6241820749)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 1144026468625399884) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 7600896314765679738910) (lf 15503843527) (lf 15503843527)) (node (lf 860233) (lf 1153002877996924942) (lf 860233) (lf 860233))) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040419471) (lf 7379535378184181071888) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132620) (lf 7822284272944942678060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726385) (lf 936849888703545382) (lf 7315726385) (lf 7315726385))) (node (node (lf 83418980840614172431630340) (lf 918841536568459288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154597) (lf 6862999526919656341528) (lf 16443154597) (lf 16443154597)) (node (lf 581655) (lf 9371846814931498893376) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 8781695128555888640080) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777367054) (lf 864785697394393132) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 864790088797028380) (lf 4228341791) (lf 4228341791)) (node (lf 1810641) (lf 828759097586614280) (lf 1810641) (lf 1810641)) (lf 3293455)))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 954870335466537012) (lf 352291) (lf 352291)) (node (lf 12953575601) (lf 918844280247222300) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 6272559594774731063308) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115115) (lf 9297843639466133225488) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769540) (lf 9371873817837565493278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 882806691967041556) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3539327) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 9371864802941729341456) (lf 12953460909) (lf 12953460909)) (node (lf 5436465229) (lf 7822257255745224917044) (lf 5436465229) (lf 5436465229)) (node (lf 8389566565) (lf 1062950678941237296) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 112155286593564) (lf 10268893331) (lf 10268893331)) (node (lf 864792845361676440) (lf 9371810764144247308312) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1777877) (lf 9298113888429124780108) (lf 1777877) (lf 1777877)) (lf 16980549853))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 900825489529700416) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 6641584558137745408030) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1153014972490792972) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 6641539514444890226704) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 7600869298665473605672) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 6494001601647080685604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026940559) (lf 864770297789153296) (lf 14026940559) (lf 14026940559)) (node (lf 1089973376486105250) (lf 954846689523630104) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114912724066449) (lf 7822347327737772490804) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135041812513980596) (lf 936849889508851762) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416393367) (lf 774708756708950046) (lf 12416393367) (lf 12416393367)) (node (lf 12550758555) (lf 810734797835190300) (lf 12550758555) (lf 12550758555)) (node (lf 614427) (lf 855774095529721892) (lf 614427) (lf 614427)) (lf 1153061709118619838))) (node (node (node (lf 1006706695) (lf 3506485) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 1135014321366990912) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9371720695450234617886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7674728317161321299980) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3375473) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040468651) (lf 7822194185559232315408) (lf 16040468651) (lf 16040468651)) (node (lf 112713566560397) (lf 7822230229749414133804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 140749837729828) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 107212584484888) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 6862945483724127797272) (lf 12148170917) (lf 12148170917)) (node (lf 102762974708232082422267924) (lf 9298077849736501100602) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389615731) (lf 1062977067757174888) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 954852741804097566) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671697354924) (lf 1134999473395925020) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 6241755165) (lf 7674485120582419595272) (lf 6241755165) (lf 6241755165)) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521225897) (lf 1144027568137027662) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 7379562407478526738462) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 140749837549582) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789794823) (lf 3539321) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583311) (lf 9297996761853464100880) (lf 16040583311) (lf 16040583311)) (node (lf 61028197523471) (lf 7822320301741961707564) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577299093589848621104) (lf 828759099868315690) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 117110136283283) (lf 1134996726496591896) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228276263) (lf 7600869289869380583448) (lf 4228276263) (lf 4228276263)) (node (lf 2023641) (lf 9371864829330008408128) (lf 2023641) (lf 2023641)) (node (lf 2072701) (lf 1153055658985029712) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 918828892922937388) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 954862082686615580) (lf 12953575611) (lf 12953575611)) (node (lf 2105553) (lf 7674647250169005228040) (lf 2105553) (lf 2105553)) (lf 3457297)))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 864793393975787578) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 1144024264971190300) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 8781316788803793485836) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793297612932) (lf 3408207) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131661) (lf 774698303697944592) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 6641602578033813061672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1098979474081218580) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 89619861569552) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318390276241) (lf 9298113855443775946768) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465169) (lf 7527136372163099492404) (lf 5436465169) (lf 5436465169)) (node (lf 7852564533) (lf 8707718983484380266544) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 113262784528412) (lf 10671546503) (lf 10671546503)) (node (lf 67624193450035) (lf 9298059816646293913624) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777817) (lf 9371900865823608832078) (lf 1777817) (lf 1777817)) (lf 1720444884832075870))) (node (node (node (lf 4630814725) (lf 3195179) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 918841539252813888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 7600815249972386922526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 8707655913298387664908) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559947) (lf 3359067) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 7526983229984559317008) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 7527136365566029725736) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 828755800930730020) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456905) (lf 900799095143686160) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 9372080995515052818484) (lf 696403) (lf 696403)) (node (lf 17114783987) (lf 140749837844530) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416393353) (lf 878304192522305566) (lf 12416393353) (lf 12416393353)) (node (lf 9224227823600260169882) (lf 918821190502694940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 127555697705043) (lf 2056413) (lf 2056413)) (lf 17249067261))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 954873085252239432) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 7527082316872943042590) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 8781587004781436207116) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243151) (lf 7084360451406527102992) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323533) (lf 7527109346167288709164) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983758) (lf 1153049058962374692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190509587) (lf 810737553325326360) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 6862963498122637312024) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 9371873833230728282170) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833403) (lf 140753461772398) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873654468628) (lf 1134993975838007326) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138551351476396) (lf 864785690750451740) (lf 138551351476396) (lf 138551351476396)) (node (lf 2072797) (lf 6493992579054663139336) (lf 2072797) (lf 2072797)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 1144052852273938467) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 9298023791147809767454) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 1153049057485979662) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731336846) (lf 7600923328666862616592) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929432590) (lf 7822338316140471222316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 828760199379959850) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 107212987154460) (lf 117110136283269) (lf 117110136283269)) (node (lf 170428463464470) (lf 7084387477402337886232) (lf 170428463464470) (lf 170428463464470)) (node (lf 1728663) (lf 9298113881832055013440) (lf 1728663) (lf 1728663)) (node (lf 1711436586065690716) (lf 1153055660864077932) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 855771350710796430) (lf 927848737165393964) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 900822184887795740) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 140749837500424) (lf 876647) (lf 876647)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p42783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab46e9462f867e002c10d862f0c8a0b24120462f867e002c3138e03085a086c70382371c1618bc11d837b056e37b41938245006201240268dd31bb602a426080d10c5721fc14543279c0e08f41938df08c530b1c6e9462784360144325824486f7381c19f823d1be2086c12083278c7e090e3778e048477381c19f823d1be2086c34386891c1237b415b8243047e380c0248dd309da0bbc2608fea846f08f43248e071be21bbc7c28e050cae19f2005cdf9046e0adc11b8ff904e638141338de90ca218a46fb82511bda3ffc193883f0f9e20dc124800b0476381c313884484770b2411bcff904e638141338de90ca218a46fb833f047a37c410d9013002e0064018804900a208ec0268dd31c06376c216862b068a382c11b8ded1ff60dec1938841096e13043e98e07119a1e5430286850d8908de80a8e031ba6381c27684c1046d404e7fc82731c0a099c6f486510c5237dc19f821b048e182431286450c9619247038e031c1610b438088451bda09fc0589012a0231f4c41c427f8436091c3258e030c8a381c11e8df11ba613b4260827e908b3fcc34488450fb718143ed88d09ff30cfc11e8df104360a6c8088ff91bd9404614d82671bd218a46fb833f0436404480b82470c12404a80bc33f20220a6c1338de90c5237dc11e8df1043601246e982ad1c0e4056349901385320eac1bb8e00a0230a6c11e8df10436005c05882471ba619141568e06a01f0a84806c3b11bd93fce34482868c533fcc6ed821b067e013431482470c163e0a314cff31bb6094419f821b056e37b46fc826704e637a47028fff0ca23e0c41f88410dfe1c143e787d31c1620dc46686290492002c302900b8d120b24703500983760e42803c6bd0d231a3c34885cc9fff0a6c11e8fff1be13fce7f98ded056e401619f821b200a182430583b10676009c14c5005867e086c123801700320ec419d86190531400e0248dd3002e08f46f8821b055a381c401c3b110053fce19f823d1be2086c8008ff31ff30a7c1508dd31c0e012432282469fe740046fc82731c0a08f46f88ff3067e3fe470586290436091c00c80310092014419c8dd31c061864216837b096e130470386c50f223832800c23d1be237e41398e0505923fc27ffcffb050e374c34482cb1c0d3ff63c787369ff702a414f82849ff3086c3828649048e006419c4ff786de090211ec2c1047a37e27f7c87f0fd136ae10d83571fdd369e21980510c96115a653c43300a2192c22c48038d260a623ebc7d7100521fe47c883c89e720dc47d884e89db13cc2de84ec8fdb23143f6423d84e2086c1218e03194e08f41b08240847b01346ed80491ba600c400c842d0436182c312863f0c8a192411e8e051c0e382c260854f088221f443f87cb0fa620f446488d31b4e37b410b868901520a9c14586af07321ddc1ee4da785ae0b447048de90d0e193c10a86050e020ce46fb4ca784e2086c1b0823e8487086c028864b048527e646989f791d220b23f1c631007608ca11bccd313ee0d046fc8de30fc6091c1208df104e6099c11b8e0493eb1a6c05c82988fc71f8c6ed8df904e2090411f86090c92005c7058299068a0ec46fb47e3809a08fc1388df884ff27dc7f98246846f37a4333830104b6329c13f823719a627d44fb89f9003200c40248051009a374c7f58e031bb618ac1bd8ded05de1d163748e0886f702a406887cb107a0a141928399066a37da068c7e910fa03440b68440846f096c653866713f636ac6d3836906a20e2411b82391c1637dc5b2874506f606b470688050fc622d42b8845d0bea127c67a845708ee380a7fac7d3119a18127f9c6451fe31bbc7034fef87523fb619a83370032182c1234feb9ba60c046eb8145022a2b527f4c2cd0d871b0c30486c69fcf085c02e82489fcb1fc47f1c90d10393db631e867a9b0b190c3cd4b098ae2208447888b886bb1c141ae873a960f2c242938521160d2c266c28b070a2e2c226c2c5250a3e3612588c5210cde3db2583cb110a362c1a7f0c0590ca209227efc74f1fbb10447edc8ef11e221ca3efc5f50be61ed42e385088fbb23cc47a87dd0fbe223440684870ade06aa7ecc8f31faf237c4464fd58cde2d1a341c66f18b91a0634186070d013f4e2a185970b0d379612d82531bc93f462958fcf8956142a7e6c4930916161a7abcfcd0de61bc47ab4fcd9e2a1bb478b47738d2a1b7a383c5870b9a1c1c311876d0e8512863b987710c4507467cb81ff03a200ba24dc4a10aea126a7e5c4330ab6191c22d46958d2e1a542e644b18962173434a85109f9316840e24fc7920222aa7e2c5d30aa63f0e0ee8fc1915a3efe47888149f7b12942624fbb89661442452c7df11493ee61068bba8f5f16742978faf1f6616f43d785f89f6f11a425585290a153ed6147831505f93ece2978fb188d2143a7d7c4690a5e142a7d6c76f0f713eae29a8fa98bba17e27d3c1ad1f4b207448688049f4717ac0e6875f03da3e863d08f9f904a231c48a4f9d83960e927cdc69b0b993e661db80b705313e5e0ce81cf03fd3e5631d867a8d631ac435b86229f270c4429280c702513e462f581c90b453e3e192837e9f1b16042bb809b09393e2e192834a9f1316543a545a387d23e1a2b3c53f0ace168c2aa4f87832a07aa7c2ce091c0e1b946f840b3815e02cc2e64f83829e0ce27c0c213045d) (q (ReplayFast.packedGroup 6 0xe46ed802f1c06374c0598559030d200e0058de3053a08841098f831006376c704803b05ea08bc6eb8829015623e441e82848f93002c6f186130cc219747048e050c5a200a0a8c3991b520054010806f00da01a43e48dd70e121c14198858702a2382a7f8c3b101dd200e110800b1bc6084c14e868b050e2104474882d045a08bc19f803b1f06376a3e4c2210042180e1a7833886cf02ac47341518016378c31a8213053a02ac142884111d220b411683471bb606f40c040ef844205440778021100505461108613069e0cda077cdf1048608840058de30426093c1378e050c5a0d9c6f6829d069e0cdc19a86ff0e0a051c0a98151029e382c6ed803b068e08ac414882b11f223ec3e4883d119221240078e0905e60bd470081ff1bae02ac14488e70c06004c1f1831301de38342128c5a801f1a2c327800e86cf090c17483671c09200e1a78334848737c4110800b1bc6084c6d4824311f220a41a78803100208bc018803f007600e47018ddb1ba610cc0a78181030e06f40d985591b56182c38587090166161c017846d08ae135c2e683b3066936ae1108f8290030d3c0058de30c6a382c3828800900708840058de305360aa414e82ab1ba637b470380b1100520060058de30c4a18c470387950e6d1386320800b1bc600c401f803b0072380c6ed8dd30866156c2704243869e090a314ce090ca61a2c7f842439bd237c4110800b1bc6090c19a8ff70016378c1cc8213201a002641e8835050e0a142ff80090491090e41e8de91be208840058de30426009c00c802d028e05440a78ddb007618a46d583370c16184c30c86ff0e121c147058635068e08c441788d511ca3fe44008299057a381c12187250eee383421283d8848736a42a5854f1c0611647e68242900337b47f886511c0a002c6f1803b04260d1c31a8231105e2354400800b1bc60d1c01d8da91c1a109433d83911f9a068c701854f02dd3fe60058de305360a7414c8dec9b57002c6f18dab1fef0a748064dab8732002c6f18213050e4032314c00b1bc620f441a8de91be2084c2ff8249001201746eb862907324034473c213053a0a12314c14f1bb6009c6f88221066e1c2c38487051c1618a4703800b1bc60d1c0058de304261a144738ded0d160a74704828505ee38041f183f10846349c3db879107b1239e15e82988c531a243438ded05de38221a8c5990b0d09fe31c867c84cf013c2ad8186847b18ec33e42378f2a1cf2068c2f51bad003e144800f0c09002e068800b04ce37e2080c1d703aa00ba005c2371bf218a41a8800b047a04043e78cce847b400406841018c5236ac6fc862906a209fc11e8237001637c470082f907d2311c0808311159d1f3e2128e0c8c5337dc6f480d104a209fc6f6823d1bf209cc70286510c5220fc3e7883706ee38047f38dd71be20bdc3a246299bd203446fc82731c0a194413f8ded046e0944005862911ce0e641cd8e0106c210541ea48e7842e0a1c14286010012003412484f3065918a613f8ded0c52239a7f8c217106a20f41248009051118a60548628999b243447548e784fe37b410b823720160a22427c84120223f9a1b4c68b1c110ae63e4801284ff37e415b83690d320d8415c839901a209cc702823704360a6400b80b104fd1f363e6801286d30da406842b981a20ae41b4c2731c0a08f41b3c7451be10ae61b38df706a208dc00582ef05720ec466642b99bae002c11e8df105720a3c6e98145022a2b721b3c84f06ce03441338de906ee380415b88e686cf03441338de9042a002c1b483671c16376c38081490659239e11b800b07563332427c0d104a2099c6f482731c0a194442787cf106e08ee10a824906ee017470082eb1bad08de068823d1be2086c14d82370c12191470382ad0542374c6f680b10532403c1d58df71c0237e41338844846f0a6c10d8237006208ea11bc29b047a37c410d82371c0e0ab447342378536086c11b88e79ba6012411d46c781ce1b1c3f0c7990f1602ca270c4e508b508de14d84e11bb608dc70587950fc121161bb8de88fc30dbc1ef87cb884637e2270c21b009a0db41234237853608f46f8829f1bda086c3498237047708ec12344d58b321582120c4e109aa173211bc23d1be20a7c6f6829b0016086c00b805120060a647018df7073210b4319854f04321c040a4832d109a1f2c3fe887d02e2032c22040d18436034414d82370476090211bc0d1047a37c43228e07055a374c11d82368faf23e4426463f835a18be3f0880e8c4f171c277437b8e4a05c43eb88e6864f068c10842458866116a068c0d104770d846fc40d1847a37c4068863f0c8a211211bc21b00920b1c11f40d181a2382c3138e030c6610b410d8241048a0adc16382c9006201346f68dd31c0e376c10b80a90d1213042a78289088220f447c887c81a3192410d82371fed002e005837b01a2382c11bc2c9046d034619f800b04360c9c122804d1bb601246e9803106f60a6c3138e03085a18bc31982b7059237b4703823b01521304144887f01a10c9e3228326908b3fc4702437b80160cfc10d82410c8a0dea005c845001637da7f6c605106e23ec465400ba00218bc0058399067e3fae10d8fec908b18bc192800a8fa723e441a462f842e37b415b82191bee085c8028dec80170cfc11e8df10436002c317829b048208fc32280491c0e) (ReplayFast.packedGroup 6 0x8a4113829b001e37dc10983990012382c38080e90c0a234443687d90652004a074c6391b5210b470184e500961b1a037c0010016378c16982e51be2094c6f440078002002c6f18213000e23a442080e91be2094c6f482f305e20a2a003c00104a2003c6fb800b1bc6084c41688cd036601bc16c82e11bd2382434586531bf2106c0038e0b04760e3c703833f09c208ca003c21306861c0400382328477002c6f18213048101be0d9882d000209440058de31be2094c1308df91bd2381432e806f1c0e08ec11e8e0a84830e3c19f836b0fc6376a11dc00f1bee002c6f1821306861f8c7068ddb083a08de1b1838e80df003c6fb800b1bc6084c6d482371c160d0c119803f007600e47018ddb1ba6139420a8363059a01ba11bc00b1bc6084c2708233067e10541c741b3800209440058de30c6a382c6fc841500630d941c740098f2a0b1420b83d706ca37e2000c00f1bee002c6f18213000237a416c82e505e60bc46f88ded1c12375c14e8285108223a4416822d067e0d041a18ddb1c16002431286370c62380c703855b046d00260078df70016378c11683431c16084c11784e11f0900060078df70016378c11d8ded0482381c1528243067e0d041a18ddb1c1637e4192800b1bc60a9431882131b523fcc004884111f223a44148839045e00c4000803f007209247018dd30c9a194421986470ab63f2c2718e0508b2062426b81870926122c0d9802b029a1c1a120c23b1bda002c6f182130bfa0e64120829d1be20b7c1708dd71c1202ac3458653109e0a32120c5fd075e0eb41cc823b1bda003c6fb800b1bc6084c121800906820d0c47c8ddb1c1620a412084e1045d17f60078df70016378c2fe8243067e0d0c7058df90f2a10541ec4243847637b40058de3045a090c4148dd711f20bdc31445fd847637b40078df70016378c109829b053a37c416f82e1082e375c704868b0ca63f9c41a883711f223ec41488cb0bfa17fc70586350e0208c4003c0070c0917fe3ca83da8bfb003c6fb800b1bc60cfc1a183d70bf71e54705423b801e37dc0058de3043e0b4c1768df11c12194c11d883511f220a42fd82a90556374c70383ab057d17ee0078df70016378c116833f0686382c6fc83ab082a3e1415e879507ad08b60058de3042608ac1168031007e00ec01c86310c6a380c6ed8dd31c0e382c2728fca801f003c6fc45599f0a0afe34980b1057e0a62210c7950c821b12120c00b1bc636a41204355816e1732074c2e106d2002c6f1821305be0d52072c0e5002e03a2120c6370c62380c703804f04823f2a135c6390cba09ac33e435582a6375a1a9c6470e6d0a2e7048dd7050b1a2c0a9424380ba084c12182490bf617fc11683b502a5090e1098835106e23e447d8829107e08b42fe8152837b15d42bb87de82a702ac14440ef8bb61582037c04701ce1f841ef400f80de002c6f182851c0e003c152900c801f0a14703800b1bc6054c1aa8e0b0c6a01bc1cc800f042606f46e98039069e0ec42108ded0d1202a414580ef10820d1c4748ddb105a08bc1288242837b003c161815300de003c110800b1bc636a40de8031007e00ec7018ddb06a63e0c3858353076610841ef81870bc613662e680b30c0506f60a983551c16003c110800b1bc636a426c8559067e0d1c19c8ddb0e161084023818703020f7c0de85e30b9a02cc2ae860389ae039a2acc00b1bc6054c1aa8e0b0c6a01bc1098233201a20a447c883d050a381c0058de300de0e641098ff289b30ecc03743b590fe20a2142c06f076a0ecc142435584420d543828338876b0ed4037428582a601bc1cc800f0442002c6f182131b52136425b824108b6380c6e9803f0ab2180c1a783b107521084162833907be37b430986190e121e643c885cd0f6e0a1425581110dbe033470487e90d1618aa357c8c51101180e0058de3054640322acc0a9014e37b416a8dd689b3003c16284d889cf1f4c41442858016378c109832104a209dc70282850c5a21044fb822e89b3054c110834f06720cf630586190d81054e037800b1bc636a4013801902a60cf414d83b1076a37b415182a51ba6381c073845b89b2139c2e6433d8016378c0a78ddb007601bc1978399001e084c40083b1084237b407783471c160cf47038ff3108223a44168393845e09441c7433d88420b143ca83de81df002c6f18213046620a447c883d050e0a1434580ab1c120b8c6eb406f801e08840058de304260d3c0778337066a182c30f86ff0e0a00640a78e0b1bb618d401d8347046620b441788e911aa234c472842107aa0f6415a82c50eee37b470387250d12152c2a786af00de380a121c1bb072d054626b85cc81df003c1a7829b08420f52068c6890d5d01be25b845a80db11b4017400f8442002c6f182131b5237c4007825104a609846f48e050cba093c00f802100da01bc19a833d067e0d4c1aa860b0c321c246ed8e0b1ff200ec31a8233106219fc46284751f9a2204701842d0a9e10fa037cdf10016378c00782531bd2094411082611c0a1974127806d00de00846d486030c161c2419885870726168433f400f9be208840058de30426090c07783991fe237b414e81510f92093c137834f10020ed470288030c3e1bfc19987051c16156441488f9107a2324473800f0156034470445598016378c1098da9045a08bc1a38031007e))) (q (ReplayFast.packedGroup 6 0x21bc431c90d0c0121467cf848a909b240447f877e908b1d5441b483f8ebe20da41ec571100a243445a4839845a07aa41bc3eb084b109424940b18162242a41ac90b0f4520be3b6876b0c4520b62a3876b0e192096486881d1f21200e3b784030f7920062a185e10ac11fa62a185608fcb110c2ae47e3832a0daa3f0c0bd03c11f7e35387828faf150c2ae41b38d1a06ca3e7c14f06691f2e0c981a88f93072c0ef47458326072c383c1a90d8f077c345c241100d1a1e0e4818f003e07aa051cfa50351028605080150145199620287b68cc72074486864d90de103a315c6d50db6188a314c165051714fc14546038eb61df2300c5e912161e822ffc5d908b517f648388c71032077a2fdc3251f390b4e2c7853f05a5156643d886289cb14fc2c7818f02ce06a44028807121a240440e88ab03d616ac2aa44e3921a242a270c11303b9135e3aa84938bd20fac3d0448b8bd20fd43d0445b87da0af217ac2f510311096485890d083b21bc206441b839a1d6c20bc5eb032a0c941f783a510ce240440f81ea882b0fac15e43d788d2127a1c9c90111fd0dae2f583e5039a07aa1b4c90305ba15521b3c8b105eb231c483877c85e322ac172c90111110b7647888ac85b723fc480890e85a715540d482bf9156240440342bd8bd21d5403788ff1202243c3d0428d88021eda145c555115a23c440a81de850b195c3da426f81e604aa135c70f0ef9090e463882484832404409423d8eb21dfa117c3e91f2208b62068227903a02c6486886e80df1d543be401f83be2074008c90d1021003e01f822e801b1784221855e801716540d64009810620d447c87e4800f199433185868003003c6fb800b1bc6084c6d480091be2007c000829b053a0aac1548ded1c0e374c10f8693057e02c47cc83b908b6001c6ed803b068205240068011046220a447c884d065a1c042108e0a802336a40048df10016378c00082ab1c0e0a746f6829b043e1a4c7cc82a91ba60afc1dc845b0c4a18d42fd86c4801b00246f8800b1bc600041558e0704c2381414d8da9053a37b410f86931f320aa46e982bf0772116c0d94007808e039a000c01f001237c40078df70016378c1098001022201bc0038de9044e3814130862d045a20a447c883d109a232411e832d002200340a488e71bb637b417482e71c12375c32781150c0a374c34380b1008e381c15e80de847b01bc0048df10016378c1138e0504c208b441488f9107a001c6f4801f042618041438ded05d21d1211bc2910c4508ce47a8229918e2032113cdf900de007c0078df70016378c10982291c1618d4380822706c6376c01d81490465089e0038de904de089a114c0071bd209bc1b282278f9e0e3a037ce0d0016378c0078df71bf20d046ed833f084a4022002c28f07bd00060378001047a37e4204801f001e37dc0058de30452381411b88e9000a0cfc1a08227072108de00f80091be2002c6f188410dd2382417482f51bda0d9c6eb4229801e37dc0058de3042609bc1148237045a376c414814911f221341c7832d06ca1c04705423d9bf2102400f800f1bee002c6f1821304a208a411b8ddb007605241c783651c1618d4380823384660cb43eb88288453003c6fb800b1bc60cfc1a08397044f06ec6ed4001803e00246f880011c02003c6fb800b1bc6084c1148dd706ee37a417a82e71c1237b43458287107e23ec424831304a209841134229800238040078df7108a1f2c6fc800f1bee002c6f182131c1a08a4474882d000a0cfc1a083431bb6382c3c7823b1c0618dc01f83928477191c2ad873c8453007c0048df10016378c420884b06ce0c4c6f6825104c20ba4113ce051f0a03a632e827e800b007c0048df1001e37dc0058de3042620b4428822d04c2381432e8005045a094411e40059c1618d43808233000a0cb200fc0011c02003c6fb839b1bda01bc17480091be2002c6f180e904a20984702865d1f0a38040078df7073637b410f83990d260af414c801f049d03a60048df1000238040078df7073637b403782e71bae03a46e981150016378c01c82a9028a084c113822f0c6218b47038e051bf20af41378ac8844f00246f880011c02003c6fb839b1bda01bc1738dd701d2374c08a80a70016378c01c82a905d2382441688e90fd603347c286e9096e1a4c15e8e05036718e436040e9800238040078df7073637b403782e9043e0e64004855880df0004700800f108a37da018c21f01620aec14c4009800238040078df700120e6c0188dec8013003c6fb80091c161c040058de30c6a0d0c109806f1bda001c6f482dd05b603a47048dd701560a3442088e9105a2144466832d000a00441198605054a193c703826b1c0903a616882dd06d237b2004c0e900123822074c0011c02003c6fb82dd108901be0078df700023804018c2d11089002670680091c0a37e431d82770cfa184c1b28ffc801300243708e068013190416287950d7e18646fc83650e6d001e0008e01001e0ddc6fb40018016378c109800104a201bc6f6800705360a7415282a3045237c47038dd305b20b7c17084171bd2375c704825701561a2c3298df91c0a0024146884111d22334018800f1bee002c6f182131c1603a438086048013002c6f1806f1bda001c1528e07053a37c400082d91bd2095c70282e11c12194c34582df1bae02ac02e82a31ba6) (q (ReplayFast.packedGroup 6 0x1f9422486c0a137058c827d04f082540de0d68809a06e202284cc1630ba6404639082d2872f0e5c1179010a12f0594169482587d220943264ff18bd63fc284ac3e91fbd424e439909191e223bc3a7508f848221c282dc5f71e4d4116186905a8feb4114095888b11e21fd2846c43b1ed540461cb80ef202213565b086710b2a135481ad035101940b62e9902ca1172d842fc82110a2614ec2998ce919da0204841c45f090d41f66768fd119d540462cf80ef0ce241f42c68cef0416404467987bf210a378c1c75011872e177c83e859119d2082c569858d19de07240778321061e422c1058ad30b3e07243f2908319d6039440880c70a4a24348088e3aa11703bc338870f0e9223ac844c90d103a3e1a82fcad301de3eac1908ceb01ca0c3c82f507d81de19c42cf907d19e61efc105908507920e3a843c3e10d923eb2842c0ef15a60c3c1908f150d023eac67580e5018e38e283ec0ef072e072483e50838b3e150c2b081570fca082c6758ad32027175c80950818dfa23bc47888daa02317ac289852f202233b283fc30f1e4d41f63388f87103a2434475874e8517174c145507b8876120283cc16d03bd41de7db8ceca0eb05b414547d5802623143ea4de38e62378a839c18f035141c625785cca0df02f40a2506d80f606b27c3c5eb07ea3e1a26ac18f09a941ae05e81dca0d309043f94db9890e202e7eb880a872f36e462580ef061a19c41cb8b3f20cf1654832c74f20c723bc81bc8f1206d41860818fae872f36e41cb87bf18ae177c2cf820b156a0c842fb80ef0ce2312c18683eb08223f7c43985910b1a23c46268c5311de1d243878de30fca0e3c62785251e250e5e6dc9061042236e42ef9061189603bc186867120c60f241cb48b1918e22c2831cf1b1eb2050c4668680a0c3312c077859f04162ad418583210ce23cbc3408fab189e039482fc0c71c811fee43d87faa0bb22b43fa5057921a22726dcd05703a61da410183ff040e36e282dc6711fbd36e62ef80ef072a416c185905d0bee1efc1908db91e223c4c2e683eb0a3e149468384ab1a05417682d8395064203bc1858f1aa0b70e540778321061a3c6c78887bf07d62b6a6f7c0ef014237bc03d807f16c5415682a86fa835f1fd409541a5835e15ac0d25057a0ae03ba407c80f0bce13f443d88a6a0b3081c569505784062d842ca903311ea231c406819309a9415627188d6a0a716e42d481dea0a30d140ef504f835241364568872a09714fc2c6816d0e42174c2aa47e58a861f92824c0c70a3204a2823c5430019411633a859100fe117c28e8486a08721e4209504187d6103281fc3211e2140f646f88dca07717943cd50398892157281bc873082513560d481ad02ae058c0b28081199e33bc67485430bc61cc426a5035918e23d43a74df78b1e37da6f1c5430bc6378a819c6710e9d40c63ad9020a05f063c41c502d82ca077a41cc5eb107140ae2a18de2a00b1d2c1b5d00511fd089e1f2818f081a089c1b55029872621c2813c5d911cb058c47290258d1606a2811c75f20430fcc7d0c5e91f41407e0b1871b201b16548064fbf8bae031c4048fbf03b940762ca85d90a7e059438c855520373dfc3a54ff78a7e05947fb501982fe05dc01750178cde121a80ac1cb11c9404e06381dca023242c44e86d101e61e7c2da84fca01f12ac2e64f838ba23e0a806c1a904661d2a805c81103c140260b685d30e420a2a802c90111d9400e40c88c7120d3e0e3aa853f0b1a1c647c150018eb63ffe38d877c9f433e840f54ffd8f82328a7fcc53f1fef1c642aa4ff38bb2165438c86289fe3198c0f540b18162103a7e5c15703bd3e1606381e09f07155445588b11202231c476890f120e1d1c3cf86e10ef13dfe7e388ec9c1b1c843a54e0186fe0e94657c85d10cf2404433485b921a216a656c3251e6932ae36a8bc89943138c4754c35921a22d42b84bc98e7e1d0431147e387d208b611687e296a716e42454ac98e1e1d2a466c59d0bf121e643d88789147244c373c8df114503be5e486e7041230d40e48195041e2b241068b53194223340778cad0b2e17646558ca982ca1c641694ca18f861f146578851195903be0ca81c90bd6233465680ef10a223c465788211f0e07a41f083ef01e632846548ca58dba3eb2466c595032a07242f588cd03522014486881d1f0e0fbc1e28ca099471d8c3db4c9f80fa06b2466c163079e327a373c6e7119a2b242fa859d0b3e32940508b53072a01f46ff48cd8dce2f246518e01040e30d2373cca3179223346518bc90406081c5a983951592064c3738cad01de23c441ac8731c0503be2ca88ef10121d2c0d4870f0e3203bc2a18caa8dcf080c5a98595040e2b246518e0d0f7e17dc65783210bd20fac18884111fbe3c4c43786e7121a20d2706cca315920c44704c3211e35381e063807d1ba1380e18884129c0316240ca8f91103a2434402859f0b2e2d4c6558df782ca06a2428c5eb07ea21426f8c71b0e9537b62f486009bd30f8c2064de382fa15826edc5911baf19bc3a74dd38a8e17326d4c0b3005d239e3aa848a81df055c0b280ef195523960b181de8c030fc43d0401183be004430048d583be004448548518eaa21447c348d382063eda468c90d1216124a466c22f1869232e2a180ee904f21ec413485f91e2217a456c8f1101122063538f7e90ff) (ReplayFast.packedGroup 6 0x23be2f084430fca13b42758641095a1afa474c5170d4e130c27c90571121237e24d90e30872110c87048cf8bce43922aec5430ab923262e990748d0f17ac34346298ba618a23eec5930fb9231e29f8fc4918b073448544e58bd61392461c3f31f45003e31b800e82a708540a9425984b23792460c25d1fc122fe10b8ffa90f7080c7dc41ed8bd607b2196c2190659092610a82488513085c1444287842e0a1a21ec42d087910fe216843e888310b422045578a7e155a27dc5e709f5155629f85548aa314fc2a847a18bd21e820f8c5eb03e107a62f581e883df17ac0f7479f8bd21e7a3d2c5e90f4914062f3850089ff179c27f44f98bce13e227ec5e709f908c610982308457084c115484790f6211a42cc87b10b116ee46385ba910b231c44247f9918e1fe240cc8c710311f4647487d08fff23a43ff47cd91f61f32415c8fb1055225e46f88968fef237c3fb48b791e222da45dc8f111dd215647888549173240445c48939202224a429c90110a5220e48688ba90cb2434432486d90da220a233c8c508cd1fbe46287ee8c0b23e430242b991f20ae2302c8c90c0922f646786048b77230c2dd48bb917e16ea45cc8c10b7515c645e8570916f22e42b84885917615c23ecc8b70ae1119e442846680271f6400947d18fa2004a810c75f039a4082874c19503d717ac0f547e58b3217843f247a38bd21e8a2d1c5eb0b4540e62f190388f9f08843e7435d8c920d72123c21b048d114e219845288b310cc22c470d8a8e1c327ccc21f1f3105562a48154847f086c11f424f843a093a2b2c5430ac9157e2a1855e8ac7150c2b144b5886e12d222ac43308a9115e219845688e710d42394299843e0a6219dc22106750ce61108338866b088419a433784420cda416c73f105927d610f89f49f5716747d550e782063f42872c1e90b6e13ea871c4690a62127a870cceb19da1a9c25284c2a1bf12ac27750dd8f1a13b286dc193070540e62a1872d20710a163a08284a023059c80850d988d2161a86bc867103d435621c8498a1a72144679500b8d3e13b21b4c72306d1207640e890d201543463338496a0b71a9c82d50cf861e1bea866c5d90f9141664448807034e15bc0c784871896149c82c505f8e46417a865c1c910a143264838899918e22621b4c53f0bb20da2863c8b1120d0b961728892a0b71b2437a48ff8eaa17643be43698efa05b41b4428d8ede0a32383c2f1090100361cb8cf101de22345b0800d0e0e165c67747078e0e167467447078cea422a006c88d16c21654077839719e219c4863908b19de150c2ed85611896081c5698321061e01ec82d800d0fca055c38781a504661d422b0d08b19de176c2a185950bb207240c7880d0e1e15840ab8706901b422c67785430b2a17643a888ed11ea240446388ff101a06a40ab800d0fbe33aa863c0ef0ce20e5c678888d16c233a48458cef0bb6429604090c6a117165438c88b51fef3dfc3a648b58b2a17647fb488d8b3e0e5c077820b15a60c84187888d19de150c2ed88b520b600343f28443037214d424d84990c76196c33e505b95a633c467586c301ca1a9c0638e3e916b03bc187867119d21a04293905b1e5d22361018c4b039217ac1058ad301de19c4446853f0b1a1d3c0ca88eb121a207445a81e90ae203ac079845d19da1b74852850ea0bf176483a488d872e33c482f8b61203a33bc2cb888ca0631b1c0d2490b831e40c2446ccf3072e33c482f8b6101de407467785db0b2a1d542f487c70bf219c43a788eb11e6243446f890b111a1e7c84586d1040e429467650c78a86165433a90c50e9e15bc47988f511be231c446880d090a069421c81570abd43162ca80810cea430e81a81aca0bf167c1cb80ef0f8e19c41058ad30642417c18786811e5d22ae3aa85e90a7e163438c874711d623b44868901121622ac47f879f0aa21de436884390d3e1a9c6768ceb095643062ee852b09d142fe3aa85d921771c6c85d50bd8b1a1c6485dc74b11da237648088ff0ef913564768746872f135407783970b1222721cbc4d501de0e5c18688dd082542e633890b78b2a1d3a46ec87511be237443988f111de1d8c33885df0f7e17e428986fd0d3e1e6c3878748a16b17ac0c781eaa163174c0b287c8913b19c41869064872f13541cb80ef113a42c441f90af16d942ce0ab87e8a1632d7c857c30d0b2a418c819489d8b3e135444e81cb01de20fc18686710406315c6f1c3e5107233362b58fde913b13541cb80ef19ce0c3433883d51bc6338c2c683eb1fbd1d9e666889c8ecb1d9c3b28622911723c444550ada09a06b2855c8730819206e43d881aa153174c0b281a50d161f22853c1c91f0d42161b183d49f0b1d3c43188ea9bdf20146f6c90d1216204e3af8dec8feb1d7c1f885fa89ab0e5c66d80ef0fea2d842ca86710c0233cc3df84d518960e541038ad306424214187859d1bdd18062f4875f0e9e23ac486890b0c011fd61cb8cdb039603bc1018c4b0bd61fd433887bf19e61d7c1f987a1121624344758fa10ad61d3a3fac20318960e5c66d81cb01de177c338859f0bf2082c2898ad3061e429467680f30fea33a47d58ceb0bae41243f9890110263e123fac07f0fe942960778ad3061e0c84297852b0d0233ac07280c71c79428e2cd8de2a14311c484fc0d9005d42760868fb08aa714fc2a9455d8aba)))) (q (q (ReplayFast.packedGroup 6 0x1e4108915121a2456e82387e508861e348acc4e909da12bc02380dea1a32f7c8688ceea2af12b431150d199e62d842f490d0a2ab13e48a9c5b50f3d43460b285d30a7e16540c98df7100a201c1148c351f8e23d422e85530e9e10e486851518bbe1efc3b185f90aee19928a7c5b90f41038e05980e2a29b20148a5cfe309c62d4e5a98f86a0ef03ac0799076a2931c840b3900c91e3165c47851478e1e1fa28a2c90f07263ee28a1c595217d45063aa85d90e320d9c45a513f8dce13f289ec7550f3d449607591248917122c6508f88a2773f1c2a8511f901a03ac88f512d80f22b4c5b0912b225a44e6674913780fa44d62c991338cde44c681a90a0a25f074c0ff512b95a633ac292912aa25b16745ef8cf100f22d842ee8fab0f8e4074677854311de411c3f28443008e037c01384af01660604274876d0e661afa895cbdf19e22b4c67580e50d86031c3538e5ca253009c0c051278c763e543098734a24b03cc67684ab0dba1432178c48905e21542891c8211142233a890d0a104663e2286ac58f0a7e063c2f58f8911d623b461a8fc708ba43542a848a5914a241a88fc5eb0916203448880f3116e33b422e8fd0901b0fd4406848aa2331a7c37c51158ebe1e8287dc43909d942ce38790b28a0f1a5428384b4a1c712bc27550a1832606b2486c45f09f5237e02284548ac31c64878408f895a173203cc08f19d62f7c2eb8b61040e312c0c780790a2624342908ce90b3a02642ca85610bbe43ec67787d911be06a22b0c079011e33ac2908ce90a2e33b4486859d0132438c333820718962f7c5b0856119e141be3d1880d922a090c0f747e7a22a22a2242d06f03d1023e5b082071896063c5ef85dd00f2144c48687e719da12ac4068ce90b26446433790a100e604cc09c808f1fa213bc275857508ba190c21c848508b2223c3ec862f034d428603c85130bba44644068ce90fce33b4255820718962f7c0e4890d16c227bc4f990fb19de150c2cb87d911e21efc679911f07e6336c3b4831d020617347e88145015e0754850511f8b26063c2f581eb1f4220842d888ad116e11ec0d351198fce33b425585dd00f2144c88c81311fa214342ba85f90dba1f1a88cc4ab0bba13bc27586430d7e1a34469c1030a1920363f388d319d91f9e1038c4b17be07245b0818f00f2144c486851b19d202647d5880d0fce03ac0f4881f1f8e446487d8cef21bb1f9422190dc901b243404c859d040e312c5ef81c916c2063c2ee80790a2602f44068cf121f633bc3f287d9223b1c3c80650fb96c216541038c4b031e2f7c03c8513121a174c87d816511be069a406d11b19de1f94221870f20b6203288dc5d902ca3f0c45a47e780f2146c674890d0132144c3f3511999e223bc45a8ceea22f063c0e481e8a22b3f8c0f4511389c61e7a888c1030289443e21d85530986443644b88aea217216c7c747078b9e10ec3838552a21313e437a88a511c10b9624082e50985405e22f9016833b067401751078eaa1e82882d0530ef9440e35386f8a203240c3be50ff9f8e22dc23c8552a1fb191c22b50898d921cf625585088e731cf430587389f8b163c38c85d11b73406c2aa49f78cde3d3a365c5b709f509ce0ce815484570bc4241407980f21b2c5b08595040e14ec2998c4b19d233b40c7866f08be36e40d640798d96050c5ef8b610b2a04442f782070bee14e429d85330be6312c6758ce919da07240c784a500f219bc22f822b04e633bc3ec81a9100a3f8c82b81eb09f20f8436486d119e6212e3b187b88fb3055c0b187e90e62333a139c5d702ca37dc21d8fc484572d840c781c919d61654486825119e21b0c35390271eba3cc47bc827306263b8442589f704551f563ea88bc8d972d841038c4b031e1b2c2ca890d035a08a447a874f0cde000404c8ce88d971f645ef82070d96312a38fc1030a1d1b2e87d8cef0b2e23c43df8cf316c2063c0e485eb00e6165448689f113da4224667816303524034402822911be1c7c38a8fe309c623d42d485a503d21d3c3cf8c3500ae19a433786d10d96119c45e50898b2e2d840c785df0e621fa40ab81a92112201287dcb61031e01cc48685d302ca237c6fb50f9903e20847e388b70aa6117486a48df8392237a87bc6e109f143d645d90b6a0b7199c337849b19d13ee62ec86029baf16540b288b51b8b0afc0d347d996c237142ca82071896063c0d6822911ea24343ec80991bae33a26e2c0730fb32d841038c4b031e2f7c0e48cf10bb2165448687d902ae06a446fc805100e3f8c1208fb88fb32d841038c4b031e2f7c0e48cf121ea33bc2ed85970b2a157c3f484390e1e1f64674866f0ea223ac4798fe31fae40f40f4848101d6117422f8ced1fa2143c82d8cea8fb333c45ef8b610b2a081c625818f0bd643d467785970bb21584823866719d61b0c46f849f0d4e224c22e8dc50fb141be075906ea1eb17640b2871905a6063c1038c4aa1e701443258246a1e319bc3a850ef8ec61ed2876c4a509f143ae3338280a1cb415c27c50e1898616d43bf5075809e115a7fdc81103bd1f463e880cc9fc31a7c2774fc5857e154a7dcc1e903ba03ac05e87e69f471b4427c4de58c7a114a3f5c4af005d1f463e887ea8fcf0c740a247cd8f9a1f9a486c00d17bd242e23484969203010c022855e91f7019c2c348f982ae158a478c5db0bf1) (q (ReplayFast.packedGroup 6 0x33a444f8498911b01e410580e515a62f7c67580c7001a0e5c6778e1b02da333c1c48e4c88b300343df8cf319de16342fb807917be174c2ef8203189607241058ad30b3e2234387878d08b2055c0dc8555115222cc7e39057103623b40ee8747017a199c33784ef19d212ac83b849f19da147c8cd44598e1e33bc2c68bdf08b2333c80d904a88b300343c6870f0f7e33cc677858d0bee01e45ef85d30a7e0e5c2ef8203189607241058ad307121cbc6788ce9119e024422c84e909da12bc06f4cf180f2167c04d9077038a46a40c5849903d210e489d881e911b33bc03c888d0372055c00687bf19e616342fb8bdf0ba6080c62581c904162b4c6788ce90a4e000429f85eb032a3e1c40f90ff104133c600687bf19e616342fb807917be174c29f8203189607242f5859f032a43e47c3488d8bee01e45ef820b15a6223467485270cde33c4667816d0e423ab2678c88d19d200343df8cf30b1a17dc29f807917be0e5c1018c4b03920e2446780731f0e208445d8747001a16343df8cf30a7e01e45ef8203189607241058ad3032a3e1c88f881f1042090444590530a9e1222467c07917be080c62581c90bd6167c0e291a903163e1c1fa8821048622dc48a845f0f464224676488d801a1efc679858d00f22f7c1018c4b04162b4c83b88c319b60f24667904b0e42406a006c0790406312c5ef81c919e2434c006888d11e2384c289852b1f5633b46748fcf0b2219bc387845f00f2080c625820b15a603cc8d788211142233a7e7cfcf0019416e31d8f9511df184c39b488d93e627bc03c859f041600342ed85f722562f7c44688ef19d216443378ad31f9e1c3c1018c4b224a46bc82d48ef8a86026c823844311de05ec24c849b01be11ac33c882f01653f3e2ed80790b3e1fa40be83de9157191c229400d99de2f7c67885d9001a33cc3e388ab1c2619bc7d58ce8801b33bc2c68cf100f2080c625820b15a600342fb8e131f5614ac6748ced01e6469482d4e1399e201e45ef820b22de2b4a006ccef0b1a384c387807917be003467885d90406312c1058ad32256449482d82dd0aaa055c7e7809b234a33a282dc07917be080c62581c9104206540f44fcf99e2472467780790b3e07140c5905a9c2701e45ef8cef19e2080c62581c91c26055c2c687190515384e03c8bdf19e2080c62581c919de163438c853f001a17642f5820b15a6384c039809b19d2149c33791a505e22084450843b19d61d1c4758195186a46cc22e8fcf0a5633b2709ccf119de1c642c691c90a7e01e45ef8203189607242f5820b15a6167c0e291a903162144679905b0a2617dc709907d227214d42958ce919da11e407991b1224544e66788ceb0d86220283ec7190b1a01e45ef85d90406312c0e4820b15a6154445488af05ba3f8c44b890303d244e407580f320f9416e67887190b1a01e45ef85d90406312c0e4820b15a644ac89281e9103e20847e388bb0aa21d1c21c905aa39301e45ef800d19de080c62581c90712333c2c6905ea38f209c47b51c5890211747e740ad815a037a8e1c8bb0e9547063b787bc8a1311a428451bf8d621d943cd51bd84820e4c88251bb90021c3c3a351b98b6a132289cc6a72272130a8dbc4a5110546d622f90ec8213116432184ee820b07fc0828109005d46ce22f9170a36301e40e2818b116d46be45d87469f9f15bc22f81e919da03ac7e751ad849601c28d5c4ff022e1bea8d4c5750b0607128d3c45f01e6233a8d2c8bb0ac1192e3258244a34715bc27d51a187de073487448cf832a233a8cfc6d109fe13f42b7919d8b6e07a28cdc45d08d233b436884fea3331a34360519780ca09ea8cac07d0326375a8c9c4390e1e1f5a8c8c07d2141463e2c08510a31b22b48c5c1931bed203e0c780f3101e06a28c4c3f32169461e2f48193110a24543cf5185a27e244a8c1c4f911461e7a8bdc18f01e6069c4569122a2ef117c0799177224537166e28554a2ef222c24351398b6a1de282cc5d102ce1c8c2aa4e5f8872055c2af4b618ade06b23ecc0bd09e101e672f851300f22b4c5b085ef0be644e48bb8ceb0b2a45ec6778bdf0bae031c3ec81e5102a205c12088bb112e460c676852f19d201f43379058a30716547de843915921f5a8c0cac90fd145ee5b0859522ee33ac03c8ad30b9e2f7c063816503ca205416e85550e1e45dc6758e5f17be01e456980c701ca17dc8bd517f899245f644b88168ccb1d8c332517b96c205947368e210e42333c8bcc3631ca545de72f851300f22b4c5b085350a5633a4676917580fa164c22f866f090e223c31790a0a2cb018404e513996c201e45699165227145ce3aa9150a2e303cc467516f99d61b0c8b1c0e50d4e458a8b6c09d22d700840c05169880a459e3b787b6a2cb397c29a8ceb19e21a9c36185f700f22b4c5ef80e522c7031c73451618f6e1ed41f086c903de13f48aec6e710450b4e0b382d2a2a31b443cf51338cce1272896c045008213b2868c4e90096116272fc07916c216545698e5f19d201f48994e5fa25a177c03c821122a22f7c5698b610b3a457467580c70a4a43443ec91629b5b175c120889322c1227e6d685d719e61174234846b19da129436884f91cbe227c36f82410d2a071c0ee51638bae16540c9900d03521c3c40387d70482224c21c916183ba457e2db84c4a2bb44b42ef859d0bf2) (ReplayFast.packedGroup 6 0x18bc61a88f708ed11e623c847f186a23ac3a6517b80fa45ea32dc9111025196632d86590b0d477e324873a859719141658246a3bb064c7c751db99320fd46d151258b9e44928ecc43b0aa5475e863806ea3ab0dac03751d38876227a8e8c5a91f4115662ac8916a39f064c80648579162215a8e6c3f11f1d472e390871b175947267c48ca1102547168029000995f064c19283f10fea32bc1bf4def9bde462a8d8d1b111da46ce38c858d0e9546c61c987191f71469e0e585d903c1468e45690a0a33b058c0d4519b8eaa0fcc7dc82db0f41408e0c781c92045462636381a68fcf22d43aa871906cd06260b28ea0830b062400c81848fbf04347db43878e321df2119c7df001a1f9c1c38232a2c733fc7d58cf6870f1f141048c5308460f141c342338412314c0e48d090466214468550899f7237161c9881e846734245b4820918a6083c56b87c30b2a063c0e4902719ae08cc1e0838799c60fbc20c8f48846716541c3823321111f9e00687e70fbd13860c781c90b1e05942e98dc50aaa22a44598fe3103613840f44dd7878a2d7a3f3c7e71bae16342e983cf16ba05b4892c7211b71375e104910d1bae072c1e28c48a21b07246ebc1650ba621b6363918a8fcf082410787e7167e07245438b6b10a22db43e1886d1f562d8c29385eb032a14fc2c687190cde1d1c4758fe320ae30d40f491b308ba03ac7e88b6690db2a1c5b586c322c62d923f3c1650412083c4368dd70fce3e968c58fa5214d375e7e28c548fcf163c0e4818f0fce34348c5880504523f8c47a81e90e9e03ac079866f1a0a1b747d98cf88fcf063c0e4911b116a375c08987e690db3f1456c443da24a2042009c0c7017e10f44368012870f0e1c88648d591aa204a3edc7db00ea004a8b7c5bd0bf142261c390890359458642d8804a2b710dc2e6447788ee1d3289dc07f025544e62a8843909d532b634986c48fbf00341078209153e2ed45948be70b1e1f7c6568be100fa42844028fe3234241be1e28bdc995b1f142ef8209176a083c54f859d1f5617e4289852f17ca03cc0c78cad17d60fd4368906ea1ab3e7c3d14cad97c612940c7876322c21cfc21183c5079e10645ee833717b60fbc65647df801a2f9c104820f17d21744594858f176a2a7c38c91391f1201cc03e88ed17c2167486a85350fbe2f8a89cc719224144ae1fd86dd0f7544967f191a0a23f16140ff510da06603ba87fc643093943e6430885f04862d4e4888b528cef19dc33c8622a1e3092c13c50d391763e22844c07b01dd1abe45e86af087941f633c8445092d1f7e1c987dea0ef19c43a8504981e6467427e4ffb81e6049a7fbc0f303d13f3e0e691889c271a9c5f14de58da243b2679c3f30f4933c612f8f1a99df1c6c7c4483390da20ca676c6d90da6188a675c7e90fae1e6c0bd8ce98c86115a0f5c1c903d5336e2398586999f3f5c4798746989706548104bdf91fa1de2569c0f3121927ce2a8910d0999227e2e78fbd221a1542446c899122922167fb855088b31d6c4414085910a23d203cc43909e1003603c820b15a62f7c4468ceb018e039422c800d0376394a006c89f19d201e41058ad317be223467580c70bae021400685df0406312c0e4859f0fd21c3c2c8866f235e20540f0489f80f2082c5698bdf111a33ac06385d7010a11644788513001a177c1018c4b0392167c2978ced01e6129444f815703ba27c64088fe320ae27be8d181e8913f175c2af8439098a226c40d81e0911b021422c88f10a2601e400690a30bbe167c7d5852b19d233b444f88eb111a1c3c4f6c59121e122363eb84db0f361da41ea445980f2003404285df17be082c569859f0bee116467580e5018e149423781bb1c9911be3c787e888b317dc0428543001a177c03c820b0b3e11640bd846f0fae1e143c684ed0ecb02cc06f446f8bee003403c820b15a6177c2cf808522b633a42938459037200040bd81750cde16443df8cf30a86080c62589ef13e610e4227846f1186336c3b4876519da12ac2e681d7005e221e238810b1fa11d9603c820b15a6149c22f889f110e1202237cce90cde149c2ef89ef13e603ac079811319da3f44238846f005e19ec3b280b31cb5116600685f700f2177c105859f010a456c674866f0b222b4c2938bdf0406312c0e4855f0fd210e43878747235e23cc4108fd72389021603c8bdf19de174c00685df0406312c0e4820b15a6167c22c85f90a2602140ab888d19d6031c0ee8811102e415c3fb88970b1a231c21d8ce90a5e33b407984a509fa233e82486e50991223600685df00f2167c2fc851317be174c1018c4b03923eac2958ce919da227c7fd408588b233bc29f807917be00341cb820b15a6233c67580e5018e38840b6816b02be333c1c4858d010a33a421d866f1cb237947314085801a177c03c859f0bf2144c5ef839704a2080c625820b15a6068c4f889ed08ea026c7e4852f1baa066c67680f3111a385402d810f010a02943e648cf801a177c03c859f0bf2144c29f8bdf072e3eac2958ce919da162c22f866f113e221c4548487209601cc66783891119227e03c82031896082c5698fe320ae469a446c0790406312c1058ad301e617ac2cf81c52362062c891445999de00342ef807917be080c62581c904162b4c2cf85f70f7e163422c8ceb01ca031c292888d02ae06e446384390876))) (q (ReplayFast.packedGroup 6 0x10ec53e40fd81fa12cc285468f8d1a1af434787b48e0f117c2eb8593087605942a987071152415c87b51038a4a440a8c0c5db0abd0e8e06280c7189d0e861d185b9074118a62c786288f070c248c0477b8ef616a43c151818d521be2460c3ef230118062ca8600842b085446050c384c20aa407747ff8ffe21027fec1cd21693fee30886c08cc319841274f9f83963fca779cc7d087631da776cef31dda32027adc68905113d1e0c790c29e0b3e7c3d24ef387ea0fc46344eed87de352a771c65304913b5635a862280c3018408743b5876a0a2275bc0391f013a266d38457008a0a023c0c75b07de17640e490e9103e0904433839303c20e9c153878085e716143da82f30f6d3a1e74c8ecf06823cda742ced306823cea346c68d0d79392e28c8ffa93e7162c4f94de7971a1f945c74ddf8b2219bc8d74ddd9ea23c4c3778f4e996b19bc4ca4bd1827205042754a0784120762502c0c71c9127ae3388bd084cb19bc65a426384c6098412d82651bb9098e4f5826304ae379a4f5ceb71bbd27a6014801d01cd21665688bdd018e337a3e0c023004a2f2234cd1a113b11256063812c86f314ac2fc4247848e032c0628af085d31c8442c4247954603246004031841a00c20c4c3ef1e4100c61bc8423079e1f041e2870907a23ff43b187b9081212547a48031140a2fb45b786d5245e06140c48d16806300c41238ef513d227aa123c37705d227ac14e82a1053e091c769868d0f2a48bc76a8185068a3a12123d23b030a1a647278e9d00920d1412386491eb51a6634686452466091a174c21d043627a414e8eb8806300c410e821f1dc60ddc77f40318e7e00c477f89eb05d248ec9178ebf0d1a0aac78142e9830a3a241a283411e0a477c75f40318afa1d8c34c8031247a48bc17487990f2e08cc0c28e4b06ee281a725ceed1de60d14743449588461f0424a8f489b0b3d1c1658e4a892b0de42138423079e1f041e2870907a23ff42be87630f7210246c2849524630e6c783522f8aee1d8c2f1872d245d12562bb87630f82102477f8ef50466178c396923b0e8215dc36a923524660604385855f08662f2410e8ecd1dda094c077827b04f212547ca4ef5853a0a8414f8ecd1e760b2c7214d858ec61ee434c8031247a0ba42f1879904663bd4503cf3b055a390a1bcc42708460f3c3e083c50e120f443b187b91ffa10241bc8f0b1e2249041bb82e91dc90de638487630f723c2c788837706f23b9410e8a0705d23bda503c9eb1b0a281c5f68b6f0daa48c40c28d1702ca3a326c2cd85165a262c36a9231030a30140b38e8c9b0b36144b186d5246206145c3816d1d1927ae11989eb246d36162ca816303523a344038185048248ec0ed82a31d851cb62f1872d1b0a1f5a920cf0b1e220e6c77b523f900e09040ed522fa46200a49174859a09605b4459885906993b867658e2d055a3b8291ec9f50d323e642e6523b8bc615dc10d921f048e182430692309db33c8414e82a1053e3b647b282cb1ca93bd67a483771de948de36a92318bc61d8c5e4872d246e1e6a75bc25d1d6d478e0e691e307de48c2917c577246648d45e48025245d48e6059804701bd48de2bb870b0fae190c91ac02b005a2f22919c01b003a2f22918c85d10ce0e820f2c5d70196078a0edc1db0b560792917c181005e10cc2af522d8f721eec3a0882ea43f0134028855ea39f183c00d862103021cdc3f45047917622b490f43818b321f94823870f02ae473a10cc21504320e02915d03d0df148a62d784f8a44f208c37388210bd6489a405c5950cde01f40d6880b0911489e079845f116e48962d784faa44716540d4521f8b2a487c7c452219176376a90fd0b30351223625286d1099222343cf521d8b2e176c90c87051b56486a90bc6410e6d1c2e3eb92170fd11c2619b870b0e121eda90dc7370c8e157a90cc7e90fae053c90bc04f030146062ca91a1039a208405188bb02ae460286ac3f521aa429a90ac74b19421e7a909c50f0a1a160c655c5c903fd22f62cc9046808f011c025855e8c0b19bc7bd44a797921eea165c0490595119e3db8cab0f7110fe3bc80c9237108f6261843f10fa08f4302405b8b5e12942538c35117a016c2335211904246822bcc5790b06127207fc47101fe142a8e6c195102615648e6520f85de07fa139c1cf04e521861f7819523c60734430824303e148363a5836b0f0523960ca81c911c9004e061801290af412c0b68856a04b409480a520b894a13f2904c58d201147968f191e52341443e2e387b8833f1b443d1419d833e06727d1c521094a117c7d150f78a42129487b910ea40f05942c792058392028a901c16d2403174c8ffc7211b711fd63fa8867121e204a6dcc58d1b7147f62c6859117390216042874ea3f70c9457751a38b2a468a8fcc71923d147de3378d2ea12f174c0c99096a3eb072485a51f38d4e47ba8f8c0c70bae07828f7c75b0efd46462ca9190a3db165403990a0a3d7117c58451e9a03615428f1c19523c5479e25a85cca3cb090c43049f38b9e10ec4f951e387de3e3a8f0c5bb120d45ee22f917a86cf0d9c2aa4f8b8d5a1dfa42bc8571f15471638d91c48e9b0fbc6334567809a155e324824688ef026424d41ab8a7e11dc45488b31f8e30d431788ed035611f43a640a3831e028c85a447999421d3a23bc53f0ace155c23c81ab100a) (q (ReplayFast.packedGroup 6 0x14bc2fc5335832a49f2999c6710e914cc67ee874aa65f1a6c25a4fbd8a323ef2996c3ed220d0b9622f82e4a657236488151858da24612994cdc523414c9e28c84faa64b4c0c26553238cde42da990c6c324c94c7e35386ab15b1232e2cb88caa63b1674234852f093101b621a806ca6370cb45a9447d88fa22da10ec71b04391fee09487fb11354c663f8812aa3b3173c8ec8fc711da376a98bc7f102514c560ab9180a627165c02392c4a62317dc72e530f819239a2986c66700e64a12405c5251015464e3378d1c901710ec40547519176222c3a8919309014c2e4398410a61319bc37e53078cce4a12967c59507da4b3a085c46902154a4e3379292a60b149406486ab09913f967f28128a2bb17ac8ae456d8ada22e28aec4a501e614648ae81e90ada22e440f40ff8a6603fa981c4390e1e48ba980c43909854bfe2ea920ca5fb19bc6b4436782ce0d9a97dcd0f2042349a97cc7550eb6352a97bc3111fe14bd631c867aa5e7065441c529d8baa4a72279c873065b22ec456885f216e3e24911800b06fe0e0c38081490659002610a805900110cb619684f304294bc62ea86ad25df103441c92ed90e216e442652eb8e5e1ca431552e9863e0512973c59510de21cc42d88bb115a0dfc7c4834503513ec62988fb0a5cb1bd484888da915f1b9c45752e3894a415c441856d21d94b8630786210e6d23be30388eea5bf183430f8736a5bb185430f874324bd37ae30f861b086e37aa96dc60d0c2a19ea30bc6590cf5087638c8d3c8437183c30b821d043619ec13d52d98cde4b4a96bc4e30f45192e248848f05020146028864a88ab11542298da7008a18f414052d5894a496448752d38ebe0fcc7c252d18d561bf287cd0f907ea0dfa967c74b11d649b67f184e324d94b3603d8f46a59718243058774829f053c19d447988f21e8230ec60f0c3a1b0223cc67108f14b2678b8ed30552393a963cda7245d4b162cb88cb21fa460222bc4911202115a961c6ab25830c240648e3ea57f11b41a844cd93ea1732263c4c70b4e133295ecf89238e468295dc28104f219747ca52b980f619c48984ca19942376a132c67104c93fe62c68ff8a56f1a9c93252b58a6612d2959c6090c321cda956c0f309f5485e9569216a563182430c8734a55f063c7fb4bdf8eb611645ef4f5f9e363d7c3748f58a55b182c30c86bc88b317ac22c52ab832a4032954c22920e5434e869890296a720845a952a7851e0bf2952c46906a1143e2118f608217041c287810b005d4a8e1fc8faca32f465c14052a19b223f3c6a8529fa3962dea94ec75b1f15465e8cb809ca5370fcc88a529987f2459a324c6490e6d10fe1c988930baa1ab421f52978cce127a94ac667093515762cc855ca5271c6c939929186d61d22947d03d10e94a360c79020a5170fac1f18c74a513103441c88710b720e4c7ff5287a052103a942c59d0a5e0f5a7a2c5f71e8933361f68ccd24e9378e0e68de2a2bb129407981e922ba13ea840d0810e9d4a0e93c8f30a0bb41740965281861a0c1c077441d87da1074937cfe309c649ba93fc305082549f61f688390b72109293dcf330bee3caa93cc5f71e5149de3bf91b98b5246e2808c5cf202149d61f684111fe2218e43785b910c549ce38d92718d4e1dea937c3ed24db1e842dc90b4a4d70f9c934c0b12475499e78985f71e3549967ae85f71ea1453e7f184e3229e07b27a3c5951e8d498e0e683e50cc5238644c88e099471efc6515261a4c21c6c38c8d22a4c334943908d7ea4bf10d42a28586a4bb1aac37c525b8a86178c3b180b29ff71634442427f84fe18e47fd50c39dae3c6c7ac90c31ca50556197819702a901c60cd8070a35b11b48d64f4d9ec23a842a78f4c9c1b163470652598a7e173c45c52579342269401749eb8cde27aa7ddc71b057911660e68458820f041c7dd525593ba278401751e98b22173c21d872123d1492e1f3924aa4a71d7c3689182a4a31d8c3db84670aee1cb2927c30708154936353866f0a42129422f9108a497173c924c719057944962ca81672249491e8638550a48b040c921c6dd0a1d3f663a88fd90901490636885170df147f62f484e3186a16c43d04f578b9e47626eec439245d21667ab8ddc848f091c42c51e3864a478a8f9c5d523e5105e0e68416a33b064c8ce51218b2a448283bc59520ed44c62ca9130901b065440650a18b2a42821bcc5dd06f141662ca91fc8427163c82c400f8426003a7c1c5e91f0546062cb91808acf0dcc2b350398b3240e291dc75f07ce1e82198c331105932a62ec8ca886d316341b446638cc607b21a8c54306a148de22f84f88a0f173405a8506a467019c246847291d312942ea88e886d3417c2dc83689433074c3b485e50b99280e1fd803093f727ec50186ab14d9285e9198a170e32286291ac6150c1a19f2919c7210e3629ea1b3c72306cd27ee35386a913f5223628b888ca18310cc21b90c0a45f165c2ed87d6a3bf10cc21b85dd0a7213a28d7c433086a1854306859d0a76125c24c80990cf943de219861f0c1a166c2af87d702fa1cda75dd0c70ef537ae3ba85cc84c71d7c3aa8a2e84bf026c87b42598cde25b212ac26304aa096475d825f1bd543de21984350b4212721ddc3bb0b993ba62c588c89d8f1da42e64df39c72393c1508e3284ab098c6f98ec704aa3ba2259ca6f14c6) (ReplayFast.packedGroup 6 0x16c458481f083db07bc0f6856f0b6e16e428088a30f49233e252851901e6175c06381c903d2229c40f882311261fdc467546387d6518605884d6a8bf07247f8528b90f237a28a7c3ed229d357e6af83f307ca35f26afcd4507da357a89dc6d11a95412682b8fe320910c2e185913aa35b108c1c8408d811a46b27abc3e9251516b62c58f5680b716b402d51bb8b2246ea0d5c593035546ae28f91aaa473150c91c51a58b164692675c5e319d5489e28e922685e3162c17847078a2e1c1a9f5d3eb09d5463e8c787baa8bb12b434e545b89c64a6aa2cc1951f41229e07988a709f9515e20091c091bb23744385455886e10cc27854538eaa1dfa14ac6dd0a5902ee14a80ba8d97415c7f180f303de07b42b786caa8a321cc9d053fb813651423b0c7610fa94c0634f93008a6314c49fd543f871250faa28c5a10af20712a27c389013608d418a8280a89b0fa4208515b8a8a456aa25c66f0de95126306861f0e7514b6081852d0a1b12ac286544781d60512a22c18f2445510e2a4802ea8831d6c125c6a90efd01c61258070a87f026c7e449efa0ae3f8c2dc85b513dd50f6228855ea33f03cc8cf44a989521f52a1dc157223941260799048a5a30c24968525d86124972824d0490ade13fa7f0c0bd1fc150e6354943786121bf2a1ac6dd286712ac29485089ba7100423344a18c4612846e95431894a50be07989ee9eff063c8084da98e42412c7bf87488aff15fc0cd8da8a85b1b44607542b82ca1552a14c0bd03b542660c790988057006c0158180a06b165433890351bed509e8238b52a84b117c2b8542387a60032a10c0b301cd507e1f78d469f4714847d186d1094a117c45091830b6222daa0ec7e90aca16646d3541b8c860912a0cc42528135024206502f8a661c7a124c7d304913e560e4902e850b0a1497a8f950f353ed607586c91f69139639084e4a82f089c60454158abe43f43f45413a1261032937c3e507da302223ec18f0b2217ac93783ed1f4223ac40290b50b621d3c005847d104105560b9815485f30c6414782f8a82306541f481eea81f16840bd8052a81b3f2c3f4540b8b521092a04c8710482414aa03c30d0ce23332a02c1c91071500e39888caa8031c3c46553ff82ae028a9fec5d703bd3f7618686711fb94fee2349244a7f32fec0b38c30a7ef243c47353f5917616443a353f3a66623b41c99272a7234e443a342e5a18e412a127c4a505c901a6034824ea7e3190c32087d6914f229c41381e8a5ff1a9c97f53ef8d1641ca9f6c51b21054e8e28d93a2a7d7190c35f53e98b2a02129f3c5d90d5a4efc9f2d0030efd4f8e8d08d42a7c31a7c6f982a7055a3bda9efc45109d53e9e0c78fa703d10d9e2e88366a7bb14dc9edc44309d54f6622c84a309dd491e21c9246a7af46846a050d7a1ae0e9a9adc66726b6154a9a8c71926a14f562c693d38ba21c643a5836b0c054f463378b309fdb103c84781e09dc73fb477153cf822a07829e6c83f171105560ea8154a79707349e34109821213aa9e4c70f0cce1d229e3c3e9278b06547f853c3a11e4efe2eb93bea78316f47d753bf819607827f2cfe503d94ef62e887190c054cfe99f840ca77712ac29684eea7734ee43f18b82a773089c60053b7844e30129dac87920814ece6e28602a50f180c1889286a7630c4420753af8872199c7fd53ad87d206542ea86a725dd4eae182840ea753174438c845aa01707843bd80bd20154e9e117939ea74b03140f053a388be12029d0c30708254c0e1f492ee915f10ec45791b48ef3011c070444b89864c0c3bc405388962404023921f00a54e7e3f18b2ca73b163438c920ca7370fa420653998d4e1764063852503c249de40b881b112e242493b51b58a2a46d28bec4a522fa13127fcc5d11ff14d069a08e0ca72f23f44838459227322c42519138a72b036c276408788861664036808709314e4e221849aa7230dac3bd4fdd9fba1d229c7c5d10c053326338866f19914e363ad92870ef9198e18880f30cc541c60809070a39f00ac8e7538b889e48ba9c4c5a70ef94e1e25682970d394e162da85a71ffd4e0e0799262a70321cc9bfc8bb0e914df61f49288a0c74ccc18690629f8b059c7e2537ba6f6147c2938b9aa6f72a3c28d8a92a56b14e495a53798ef6104c3778748a5131c6c206887311764ddc94485ab10714dde2b5874aa67f4cfc41c5375a44220d29b9d22110e50d4e2af83530fd14dc635680c923723e2a9b7c87108254db6449839321c24c0c3bd50e18baa43829b5d00303c14da681e890493e303cc25289f103c14d9e14782cea38715ac8e153659f22488441053638bae031c18881e126c3423c209535fa07a205a97bc3e9032a4bda464c58d0e4223228bfc0c722fe47c29aec6c724454d6e21c849a91930724464535987ca10329abc30b082142562c8866f21294d56338866f197922be457934ea6a710ec9a7534387da4d0a9a8c5cf087622163378884a64f1294993534f8b1a173c2a8534d846a0a029a5c8f710f210329a4c4491f194d1e0cd92bea68b12949825343a4ea15ac998534191762d4a6f1c30d0ce2378a7b4cf6908a7190c22948858b22221299fc56b26713e2e2ea8f8aa67b175430147298e5e1ca4311533b839a0f9499d856b10714cee1f2840d2673470c439507b8a4241ea3fdc52501921fec98253378b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x32441038b17032632a46cc85970bb6411c4398de924fe35641e38d02a963201c476871b295e4ddc5d38163244552be10194ad845e3242a55c17d119552a61178c26a94f36640ab8163280634d2a52c193208d4c2e1f281cd261513f6413891710461b9c07986d109f945be2ce852f22de1422a51c50d10671b243d1400f9066003a3edc0770fb550a60ab9428a36b46d42d654a187d2481aa4fc3ed28b6193227fc45f0a3a13faa4ec1650aa546d6454905723694326864877ea64b205c40d889712121dfc3bd85b526493e2e9df85b91f1550ae2e9942aa2034ddc911504d85ba16e4880412182c604840ed8815048222b443881a50246104a090c121023e104c82681a4a7bb23b447a88f7048208a443c816303b64f740d2518fa47e0692887c6dd21c7443c8c74e4b818e438c3f88e4a90fb02fc15c887d0881526e0ab81daa933147448654978bae031c7de54958bc61732a49d00311fd522e80181e2a3a7164438c91d2812302440e249f18392031c28c89f0a913438c40854798dba1ee29eec11d08254c2e0b380a2a59b063c93a47f9917646ca34bc69709691a76456930a8a6f1a7c34e40d98e723d8204bc7f910ed021e06c85c90b8214dc45e93dd012e05348a980d5010e406206cc5c90b8214dc22380d909d518e631c86bc8b97101408687bd0b8e172c288858303fd4ab63df9250a493174492450cf8376232a624c3a31ca50d564fa869306aa0a62623cbb51406315c59f83cf078a31246234caf8ce2433a624ccaf18914a06456919ca29b0fac208886f09c620943d188750fee21cc45d914ca387055c465514d8d92376c3688c4d18a23ecca1980eb0206313c7c98ab4a217032426343b58d122a5405483b49d7b3e7475e51038442087c1df50c78bce06543a588eb20ae30d42d792aca0f31b943bd41f1832a0fbc2c880f3039a489c0f848698eb61c6c19288690b563ffc8e288fd0ad6442a434c3a51c02470c4344fe9a5020034181c30306122b3275ecebd18c93e7638d872119313af638c8c6291f7066c47d4b21854e3af258fc4df1fd115fe0cb857e963319c49664b13903615c2580c597208d2b9e38c8fb9218e3fe240ed0a7018a2072018c3f9006108e633c823904f92b0e2e99078955b147c82441c3838606dc2c34a958c620abc75b494b8da251e48b948e78da21d54881911311ad023e57a8ae7011e2c044a588e716420fe40188b1f0e362c2c39c850e91cf2bd4573894b011e2c041e28b1f155a1d5438d91430bb21df454a88fd0402138c4738ac29617023c580820d1615092e2ec824a96172c2c54a8193011e2c043e18b210412488c8a68ac296172a54556816315ce2bd64a5808f07822c024a6c5951f09252e0478b0112960f3456b894b011e2c04104820d155a2b0c54a894d079e2c7a4a6caf507de17643ad81cb1ffa207c12088670726469c1d382a70efd252e0478b0112960824561494b95ea479457349498eb63e72047c08f158608bc5564947881e452c437423d8722394a047caad129a251c4a58949292e376c585859d29265254437887110e609044498393115a522458f85d929162bd40e9876f04062a542ca81931f1242dc6f887cb21421c3c38b87110cce19a4573816100e60cc49428b19047a2c4c2ee85350936127c222857b08d6023c311423d8d4e016c28b823ca9131efc1018fab152a2c4c2ca85d7233a2b9ca4483d301962b5aa49cb212926211458f5493a9262b5c1e5883f15e9524e1f58aad060e102c437887109c609043d094930b724efc589549791ee21e4a4acaad292a2c7ca458af504062a540c993a1203e2b5c1e38ae6a92b4e846f48ad707962bd2a49c3eb0f461b243688b19021a1436295850ca923058ca47c3eb283152368f9928ba5162422a45c3e329165234205548b87c61d6c4a3894b10de21c4439885b10ca09041c988bb115a522c33586690fc62b0c1018aad152a072c2ec8fb9219a469c0c990a1074e1dfc388803702b202a41c180590d121f52a46c75b291a522c3778de910e20e4c3bf85d91559523694588f6a91742dc54a82030fc62b0a86cd0d92866151c676511fa23e1ef2812c163204952260f081db0396058c57a83c915cd4b5e1f692d70c99521e17181fea90b176c427c90125891abe21686ae82a7213c0a95483829205ba118c62d0461520620286dd021a484aa18c3ed0d0d233629d88cc993f164c64f53178b4201b4017808b09310ff61fe8030a2fb03cc8249316a1c7415c7f181c9286136ae2eb88cb245e055c21c917d03b5025e04b85a10bc2110c45e8537281e12640ba806d01aa438a068c2a501a10d7e1af8daaa8ff05340ec53f38da251b2907c71b27e509ae13588ca8a93100c0e991671f5a161490741878a92150c0c3547d8fd251ee3828336a8f3228c27f5477839a06541f781f08107015c0198113010551d6825816d1166206c0ed54738a0e447aa38c56b0ade121a815c59b2055014e2cc8052a8df206c484806e90ff1d541f6887f081d51b682b84e309f951ae2ec82410726433490d8602a8d3204447e9467a19a3ee490dc157280120062cd85e12436200212dcec31da2096c75c542f82c61a1a485d0571fc650ba294c529121551962f187630f35454e0a681808a03026c94244fda2a613f20f7c1ef0f42244448a88b7048616cc0f841ef8b72) (q (ReplayFast.packedGroup 6 0x342a419c83f07d60c44138871f08222d9c5af886f021a0ffc271883324250c9e3f780f9064e1f143df800d04062a7c5948beb0e530c4438f43278fde03e40f38729064e0032394ca9f04062ca44c189850812177c18891370e3e2f845f5859d0ec617e42898665080a52f43a087b924a2182436482150e520f243cd8bdd0d3e0f8c2078bdba51e1be223dc16d1d4103e63f780f908f6083420482330b2e083c66a85df17b62a1c56791e526362b440188ada97b708342048233041e33543e28ce519422f6c8f2906e994308343e28cd1194214bc8f28e2f16be2d8c018922116a62db2650c597041a1f142ef91e519a63eac6508e2fa26e0f1466e4ca1841a2d7c650803116d9334e0ca8cd316ce233c5b24cd3839206540b19047104220547fb901319f933460ca8b5d226e33447d5852f19a511ee07c87ef001a11ec0888211032a0fa41888e2f28be167c2ef85f90a260c441f49095289a2f84437852f0d962f92717c311032a1efc8a4927517d5315636480eb0a1911ee07c847b29b22ca41058a9e88f71fbc07c800d0346084462a8f8117ce11ec3df8e2e88f714fc2ef88cd17c2063c2f5841d0cde2fac89893e9050a117c23d8be50a663dca7c0c1a30422315400685df29423e04466936519ed3e0600687bf083a342a62ac00d18aa08bc717c18f24fa2faa62ac5970346084400685df0f7e52ec46688f10a7252bc1178983044e2f7426cc401255908560d1839109b103e607c8215064e2ad40068475297e311e2c8862d98aa1d3a1cbc8791c050c9e1068c4684e30c441f58269a9ae193210ac7ef189a03e455a8327167e08340068bb506220e5ca6982510136315c3df8fab074603946ea8e411ca609c413481bb04ee38b47178e211cc600ec31682151f010c9e07c81a3188e0c9a38fc19307d649ac89f40f98fde177c105820f176a2cfc006819301f23134466853b0f7e315c41f85e907d64534682832d1222124c3d185b10d921b4437493e918a2117438f40f984162cfc107800d176a1fbc8fe902f18ae11d459f85df1bb619bc14288f51eb208a41c8918b01f2314a817cb3f205e00328fec7bf18ae40be0c98ddb11d6138c82b859107d62b646eb91fd0d92314422e902ea12b0c4484a5201a44e4682142c7630509455624f849b088e01b226cc4d9030a3a826ebc45f0a361b448aa4cd5879e0842669cacf19a6233c66a4d0d82c64802682c163283134060758f9299f31034a6b886e99cb23c4a644ca18a562d9c07988c31bad31567ed8e0297d3072423e4b6b8b2a41cc90d874a95b332843d147ef99f23154a138b6b03262b64107800d17d21fbc7c885970bb6411c4104ad995b233e462a942716d6064c6808ce52042468468688211a0a22b464f45598ab2477267cc20715b208240068be919f220d2684c439292d33e6a138b6b032622b464f8df719f234242ce85db208d509e1059426a9b308bc006542797d208340068ad9040631548a4c311104934066808d0d16d631548a485970bb64c6e0c794269a03535456c8b6b18aa340489b8cf8a2932dac62a818f1a124524119818f07320fb498d54d18a3e5342a6bc4e3033d341656c8cf90346079ca6a8d01831e068c00682330f8623c45f48fab0a5e341468054d588120842725c5191c95534e188914ca9a30fb40f654cf8d4e1d54a2986d1222623f2929c70f205515b6368856d0f3d47868f091f28adb494c2b6890e83db1b4427e80f303d944fe279841089cf141c8e040b181621e9210ac4e70429239e8b984a50da222344738913022a44fa682c8cf1a09335e0c788ce988f08246238c548457174c2c9822b2939136666b84d88b67489c45b85b31fed53360b39072a9970724a44d4892025532610884090465531e0638e4c8fdf1fbc5f454c58e3222baa61d21f0aad53062c9917780fa45daa5fc66f189952f62028466a977177c2fc87311dca428ca01817f0fae084426d853b19d152e60e48628a96f006c01592c4a95f00b400e8181258952b60e494a9a14e52a440f4f9b9f360efa1afc70506bd3bbe7898eef04a63b3aa32c68b034d497e4298806a2db010c8b648578e42215a778c19321621a2c6fb4ee58e6251920d0c025005a068492f42619de2098477254a9848247c22aec6910ab9136626c8bdaa0db064c836530b8486468291bc029005a07648ad505f8392417a7d3c0eb221d335e0b18cd6988f0824623407b80f607347d349f18bae27c266bc16519ad409e2c7930a9fcf07240c7902690770d943cd47ef96d63154a508d088ee7164491344d982ce058c5f342178a3648da07cc3632805017602e8fe701f21fbc41d404b809613620a8c5cd0ec61dca071c04b02a2038a02bc2170156015c15c479784ea0c823b2c7890f2e1d923e9c7d304291c0638080c901962a0a380ca91018a2cca362c0c9011d0dee550871b155d0d163ca92b30d8900f62a7803d02930524380834506f513ce97384f2a6c3309c9b094aca94f03147295361a97252bc68194a91b36080c5d38c27294e0c14062936103b552bea548d9b295e52daa5cc207162d52de1018ba7184e1654a548d9b294e52d620694b390e622b43e554a782ca529aa58c873111622b4a38d471193d4b9e0c992e6a95f0f2c1f18d58a953309ca5494af174d52a62ec94a91a6a52c40b182410726414c7ff54a9a952) (ReplayFast.packedGroup 6 0x80c92a4b018eb61c644f2c5d109a912ce03d833b096620fc3c4ce8513c60f94113866312f6082c4a944b380f6186c30a86df25b60e6419d84b30f8e2794531851b0cde3dcc1ed820712a614f418885dd1e5e0b1416194548967186c30a86df25b60cec4f284370bbe151419d92db0c36185436f87890b9a071c00e802514c619bc259820312f6081c4a98a1d813a01f470844b394c6164419d851b136a177c3bb8433003a10dc01487910f1e48bc53e8207201228741e980df01f213c45b1853d0966395a0ccc19925b91e264f28a630cde1e1c4da8433003a00b4101897b0f1248bc53e818302ca3aba4f2c2070da2279428d866f1ef617dc7b749e587ce250418892688cff03cc74146758ec648da04fd1a310e501ee03d8203013d0bd68d9836b1f71027e33a809f05ea24e233ac09f160224e203dc09f127236c44f2833b138e03cc03d896b0cea230c52e467587323fbc52b83fd28ee293c3fc882080f7165403d409f9b6236fc10389c7205e2644105896b031e27942ca801d0c2a183401284750cea020433f809f035a384440385f50f7e09041c98f3514ad36fe52e8dbf1c1e06642cf92dc9c1f0cec52e8db113ca007430d86150c1a00944b591af0cfa1b7c33886d11476027c0408e0e9b7f271c105928d12d536c66d889391b7e082c4b54dbf832641bc2ca81a31b6224e419d85e7086646bc96d8a3b08be021429f8dbf149e0e448c090f786e248ba2b3d1810ace48ba837cdb1127219bc817d1af147536c65808db105eb25ac17a87bf12d640bc2ca84331322064c85b88f50452462c0d49315149d40be4b581110866007421a80290cce19bc51d859d093a3eac0398a3f13220384063902f245e411e3879120a05f26444b5801d005a293c0c181651c410bd652b89910eb610cc0e585d91fe6293c8c0922f02ae1c3c17a90cc9b630e644c88db11fde295c1fe875b149e1c642ec858d09ab1df41c984d49fdf177c3b18203246d36c6333866f04be28ea580c33b14ba1b443af879f1222222c48986e7207a2c0451d890f0c36185436f81110bce0074014899103963f9c51f80e1094a031c2eb8db111713f9e219801d086e00a42ee8fab0a6a1f1c27584e90d76037a580c51f0b2219bc22f8b009f9f25e403e8a609f0b07349574f3d864a3cea79ac433219a3ee40ab81650e1e158c5274e85839a072c4bf4e33894a07342f385cf24b229c440f8fcf12a529de36894c494eb26d453e870714c529c60c7915c8e471d6c2ec91a7219a1dfc01b80a9019a3fbc7ad44158e461052523c75f0eb62a02513c5dd09e128461058924933f3bc452f4971810237ea3c0c32507c63cd219dc99f0f02289c50889710676291c71989d58b2a52cc6f447819d0a2754508897114e229dc3b789ff0bbe176c4cf878114e91b1e0e486c720e53a1650889710b2a0cec523899f07d238cc9024a71942225c479e880514e22754a228e33133d29c650889711d0a29d42ef8f81144e3cf440888eb08663e24387922f14e13cf67428a750bbe138c79e89d51f02204c5134f818ed227fa79ecfe3142225c419d8a47031e0fb40f5899e9d0b0cec4228a4686cf163c1b34a7194e242c44cf4a1184060cec523899f045e27524ffc1d322b50cee19d89ff078a29d24ffc99f041a25c47198433032627fc88e922e93ff08344b88781832632a453843fd8bb643da19dca27067628447428a75133e176410489d507de3cf44b8878102ae05f41fe4781944e3a1453a899f0412275419d8a110866460453883cd0e321e044ff4f3d9c661a1a742ce85140629da742c20d12e2165451383f1133e38cc902820913a90ff65738a708677289c19d8a71067e0ff496f8f3c87fb47944ea83fd1d093cf6219922e9d0b3a1453b433b805a187c19f833b144e152c3909449064a108c79e4ded9bda2042742c7f5133d38ce219815702ca46045384e2f8b8a161a685c719297133e67138e33054a393a672c5951fcd338e9f781da99ab178c3eb4cd3831e5302668c3c507861b0a650c13d01c92d9e00b801903b12d8e06580c5162d2d762ef85f8847f01341b6823e8b1720448f845618b161582580d1ab21052b5e71c8e27053a38ca463c1cb0b2610ec0638165118d2b46883871922892b3e2c890be93073a1474e49298da2444a2acc3f10ab2204a07cc0f9040e0852193c6d107d62b6210ac0f90fde085419348338cde3e1210ac209040600344198929042a260c0e58de910e209048f88de910e622ec5678b651f56376c5b14acf9bd221cc45688bb10e209040c990b11f124644911870f02ae232c8b1498396be11ec67186958b2e064c2ef898288f7462c4568834842b1da449488330412003410185df042a11ec2a185970e5a23c41e492390d2a0e447298b6d018e0fac5b28cf90a562d9a23dc215106608241018b6907920e445ae818508f508564198209159e0f2410a4acf832624a4104800d0bbe165c4c1d04710691a560e9915b080645a43dc91030d2a2f22494c8330412003410185df1252249c543898315b61d8c5678ad103a6100c8b487b90aee15f43a0873f07921a54311872d04292b3e0c98de910e221cc12090b116022b5a4c1c3eb107e341456883c9159d20ce104800d0406177c3df85f50bee20cc5438adb032620fc1f584f3208120ce4198b6d106a064c45690471bee))) (q (ReplayFast.packedGroup 6 0x36c40e3897f086648bc1e489d9241226f24f4c97f034636fc4ec8d0d079226f212cc433003a00b43bb8259230248bc1fe8e5691ff401447f425984b2271c4ec897f203a256c38c858d0e9623dc43c8e031421096612c89d913d227841068dbe93d310cc12c89d9245e187c30687770e6e01ec1e089be84b325fc12c8a0713c109664f4854b12fe01ec4df833b003a186c0168615041a1f1401881831f561b7c12c4a078e32083484b895a93d3152c4bf807b137e0cec00e861b0c3e00a430689d313d238444e791af124a03840638a4713c21af450387350e32399a523c9d312fe0cec03d89bf13d238444e791af124a031c00e802901c2152c30d802d0c2a0834018895b03061b7c5234e11a36a0594106895a93d31b244dc86d113c526e63e192a2930f274c4bf861b0c1a26e436089e90d56032c7324699a3be261c34c4deb9cf617dc7404db1886e15142ef8ec683db147c0f644158ba21052657c3f51e0a429a580d0a7103e09045614a758a3e13f2537c0c91cb9135e0c985e70a7e163c6fb880509c630d426b845f144629bc530480990121f2a537c5df1f01298e4c580c71449291e0b28e1e944f1754a674a0793a61a9c4f0498187d6535a4b7c70f02ae4412339c67321050ce614784010ede187c01683c706711c1e0b286d11d651a6621984370a721774275433986720efa2a6c5a1086610d424b8499013648d2259c75f22a101ee03d8399067600740168029004a12cc106854d0d32495c6df89ad0eb61c1c10487c31d0a25fc50e820f133a24842ea8a708e0f176c2a2802d0052281c6f5469980f612cc106854d0e0e1a6453e928d0412276234cc7070d320cec03d84b3041a15342ca8433245e36fc3878a81148e298a383c69900f612cc10683990866007401686751efa29ea34cc07b096608342a68433086e1ddc2ec85fd0d32207c12083931302469c8f9869f017a289c535469980f6082434c45fda30248bc0ab870f1b611536219897512ae46049178dbf0396055c38789791f7217642fe44b380f60cec00e861f005a183429f854b14de060c2a684b30eee1d6c38c87350e0e255c0e58fb916c623f44b784e322a225ec3e18fab25b63842383c54b0c3e183425987770e6a1c643ad8a6f0b1a01ec19d8f9f0e0e1f0c4da8a638da24852383c7770c36183450e899d0d7a2202259c01d0a9600b4537818300f60cec58084b312f2059453191af25b62984337851b0e0e3aa429c8a6c94c70cec014802512a2147c4cf82090f86278408780f31cdd267e19d861b0c2a1b7c54086d112a73acc2fb8eaa8967072c00e854b005a29bc0c1807b07320cec30d86150f8a19d436f895304b23eac104896f0966274a12cd2db14c605944bd8259133d298e7578eb30cde1b445314953873219d400e854b005a060c2a684a50a2e15b44a98a7512f519d62ef82090ce9254e2ef8399235e082491b89530ea61d8c719897a960300742a5802d030615341cc8957135a177c3e28a1d133a2c048d7820912423a144bf92370ea629c2580c43325b6265465a908c943b255c00e80251f564b6c4ca8cb50a363dcc29c8a1d1241153621985cf0ba617444ce89ad0f8a3eac96d8cb51d5e15347b54a6f841a01ea4c3c0db0d7d15b62f3875f0ad926061c982410396077c0b291ef14f5254e33a89e28f13178c219801d005a2c042af4599934a023c52f807d1c9512ce4ce902314dd097e38c8a6083331c6426a407b896646bc259807b067610cc21a859904be072c0cc859d12a61e2448d90b12152205487a80732265254e2f389531fce1d7c91d92d512851e261cc8fef27aa25420ccc25f0396174c188906f130e0664883858d14da1c641f19330833341bc2ce831124d60e644c08fef03321e224c3d0b1211e380a4c0c1cb220e25ba12fc9210b1a41bc4ce825f27a626b212fc5cf094a0c4412f895708264494438898711264c141e9898484bf147c18883991fde26d41f394d70da2235c65786fb1302199c12f4f7ba672104a2ccc07b067616644d28921086648bc8c0861f0c1a3dec18883991b7e3fbc05889b48b3312cc03d81cb0b32023c188906f14d6175c883c0c721270f8c7f6506f8866007421b80290bba14d427584e9059a037a2ccc5990866187c3069181245e3dee1b887368b3312cc03d833b003a166421985e30abe00b43eb8731030220fc7bd82030f1140be4388de89ef70e647f74db18bb2433440d89090c0502c63af83e70da202c2580cdb10fad267e3688f7a896701ec19d8433003a00b42598b01133e3df68c0922f1caf0dc40c0499f933e4b6c30f860d0e6a395c7be896d04b225d44bc851b0e323cd27becf7d0cde298480e8a5e9efb3df453d90b121ea20527bec227203a297c4ec8207226e023a79acf7d0bee3dc272bccb5135a269438c9291271d267e96d85e7003a00b43df8dbf0306267c4ca8cb512ae117c6e58e0f83264fa24cfd0590f7e1ddc7078e11133e19bc72b8f5901f20f4c8d64e57a1264e82708c43304b225d47be8eaf0a9e3daa707d4491c2209647074e11933e19bc707c3651eb136fe219801d005a46049178db18e620602580c3991fde0ff45804b638eb6179c25291e096030e647f78b0114c24f5452f4b01803a00b401480250b2219bc5b18b0124ae4d9410189d896c70e647f7801d005a00a401289ad26ca) (q (ReplayFast.packedGroup 6 0xe4c8f881db0b720a260ab826a84c3063c8bb425d83924e92020c0410159096e1128de11da2097475c42578bc250f2129c25704a6096a12bc2611d71094e12982571e29098e5858d8700fa2e8a12fce3b1c520aac72e41fb8e3231f20eec4050dba043487185cb0f4e447a0b7c2890ffe05ba053c0a701ee1f420a8c32507de07340ca942f0b52380203dc5d3018605ac0ee402983f6098c0a8807b0052097c52b89790b2a072421983e92942028c98a8a7a84bf07ec0a8807b005210cc12f896b0672460491781570e1e4aaa19cc96b1a16293a12fc1fb045e0542014c33b03f6098c0a8807b03ce187c014860d004a0ff439a820b021e08bc52b8a4f12721c640798e830bee147c73e41838eaa4f9a03dc61f04c618340c18737078201ea121c5910ee50686079894b09fa15bc7fb4183886648bc0a8826303f60cec0c191af03422544121820d0e75090e3e18fab13e229b20d0c33b03f601ec13181510306090c01281e7005246bc087860d0e3206843e189b91f561a3433f8881128506860fd818303ce167430f86150e8608340d04243886648bc53d91af011e07240ca8851119e29f4535822b8f863eaa0c1c1fb02a2098c19d820d086648bc0c1896d04be297c270820f1281060e219922f030608ac50b90590cde146c1218a6b12ea063c12c917715e9096630d860d0d31090e38c897902ca1dcc107895084574b6c33785a2830710cc91790590456090c28a801d086648bc01681830876227c75380c7041e059448d422b896e090c38c820f0455090e4ba820f0b31054619c820f067205444ce833b0486265428a845f03f608344ab818f0b2a079c2f3801d005200940878921013a03cc03e91231b4a22da121c151133a098c4d681fb03ce0cec30d80290c1a009435e91af0a2e1a9c087892101e637aa0a8c339041a098c19c89ad03f60cec30d861512ae28742ca818f0f8626d436f875522a205444898915235e1b9c12189210a3e09623b9c51d22f50ce619c89908a8b0c1443f433984c607ec4d68339136a4cb43b98910867307ec03d82630a8a0ce44c245a38a363cd219cc7731042168c0e383388ee726b445d88ad236626941fe8b6b12ad15164d684370a8a21144da876f032a0fa49788839133a071c2ee85cc8ceb2d742cf82108c0b1b4486a426380f607ec1318db1038e0fa42d188211fc622ec43786052762376c49091af132918160fd822f04c7098c03d81fb03ce0cec30d86150cea297436f86d10c0a17dc3b98a3b235e1534108477388ea146c33792db1edd18163b98a3b25b618123b9c991003a00a47d591af147e038449c80c71cd519d64c88db1038e179c3df81950cea24e410591af1b7e25ac51d8a4f20b2117c383c53f107a462a33acff7119e28fc7d58773147504a6062812884c70f1403d4259a33e24820a8d2db0bce32d44da89950da2117c3b28dc9116d01ee03d867504b205440fd833b14661f1413186d1195e262a33ac1510f86096603d81fb144208bc4c5415180f6262c03d815103f609640fd807b03ce0cec0148025021e24c407986751f56288c96d866f1cfd19d6498801d005203845318e1484b328848d79365144505460fd807b067605440ab86751446164428d820f126245ec12c467580f6262c0a8815703f601ec19d81c91f5646bc51289310a3252220a8c07b131601ec21991811456187c3068151145e1cd438c8eb502ca0966106896282a300a401681fb03ce076403d8433230228ac19d84370a8a18542ef820d0cea05444b18707146507ee4ad807b03f6258c4c5897f1b7e28ac0b2801d005a060c19d825912f628cc30d86150dbe1b4410389530a3e24c24bfc1fb00f6256c4bd8a331316258c517897f228228aa4bfc07b03f6256c4bd8a331316258c2ca8433245e1c3c47f497b9316258c21984d7145e40745158597230248bc1b8856289af262c4b184370a8a177c6df8763145617342e98165038e21b2115c97912a226b453d8a6d14c23f3c28c845f087608aa0fdc33b04b2256c0fd84d68e7700740168183067625e44a889ad14f6147c0b2899e83f716140c581d31b62081c0fd89870e761dbc8b385f113fd1cee39d8979108a25ea39dc433137a21144bf873a937b25441388a80930f08240e98db1086625ac52b89911952293c4bfd181287648ba26bc25903a636c430684d70412100c3b7912f13fe17742f88fad06720bbc8cc89fb077e0f7c1a78f5c89af09640e98db112b64b742ce859709ae081c104893912d6295c5278a3b232a264226bc25925ba165c2ce81d31b62256c03d833b0bea17cc4bf897914f62a0426b89ac92ff256c12c81d31b620cec39d83ff12fe146c52f8995203a25b24bfc3eb1ec5256e10182588ecb22844888dd68abf064c61a43738fae0dcc2af4565a5be06042b2456388660074016818125be158a39dca7d150226d480e897a84bf097c52f425980f626fc12c89e107921cec4f1807b137e09644f085df0676186c30a87650dbe1b442fb8433086e1e441e584e9130d1d9603d89bf04b22784219801d0a8a00a4012897f289246046df81bb0372082c6ff8925021e0f2c3b28e770226394a39dc07b137e09644f08433003a151401480250f7e27a44ad820b124a043c4bf873b230206ec0dc8e771bfe044c1e587651ca51cee4f0897f0c3e18341e4873a92ff) (ReplayFast.packedGroup 6 0x254401580d907f6087c30782210ed61d8c0b187370e3626924f1c209083625624dfc1cb0bb24dac7dc49bd9a623fcc5ba49b98b2e1c2a451c8a30d0115968d08b40805b26e440a401d805a00742198564937322b431948578ec6106c39c91ad1f3a26e442b8b4c9373058c74f49a59d463a2c1cd8e92933f00548b5495ba5223ee24a8c20d09e11ec60b6816317251ea600b91288cbf1924963463d82ae2612287c15703be206c48490008a0717648f886a7018e49da121c8070c65053e01080d90bb2256c3b587630ede1d4c2df814f1a1e1c6c3be89071206206445888bb2096351c1218c690ede080c7c48b7e8487343c2ec8ce50392140c5bf414f829e1dbc06c80210ed61d8c2df87c30412083462c8b6f0a1e165c12194a51029143e5b781850e72345c38c81651d69090e0e48597130a083c478815715ba404c689853506f234441218d14829f008406c820d029d140e7e5897e829f17643b787530e361df44838903103222c445d904b029e3e241048b42829f17643b587630ede16fc67281c9170e3f2c4c240d9829e0364010876f041208345928b2b08362cb20a7c0d90042256c3b78bfd17de2cbc20d887a81b31dbc0a78bed12b62fbc1048bb7039a1f0c2ca81a300421d8c8d683ef0a062fdc38c80d88a071dac3b185bf27fe26120a7c4f104121d8c0a7873909e2008438d87c30a1d112636e916e829f13c4281876f17721f0c3b585bf0ec626140a783250891181e2118f488a0716fc3b1876b130a055c010859520e618bc47b8df0882f059c608420182ce1c8474f402180421d8c3b78c0712b6304c4cf820923ca2f12010c021082e0804278c7630ede0f6220bc76312b6267c01084f1041a1dbc6a48753082d13c63b1820d18fd08ee31e863b0fad008630380210a06267c278820f0f86058c3b1876f0ea616541fd87bb0cbe07240c79073100a3f8c0f480eb21c608ec7fb815115ed197e2ca81630eda1d8c3b789dd13c231cc5628bc903960c948ce8857100e3264120885323e20d2c647870f2715187e0b192051f3a3a7a303c503133e13c44ad87630ede35240a88c7e8a071d8c3b7820907b113c64cf895b0ec62e542788209169d13c63b1876f17121d4c1f789510bf511262118f3e8477357420b8c9480431d8c3b783d90b7e1d8c3b5899f00420834224820f04762a5a224c15702da26145d6423b8f5208343b180210f6244ac5d5876f1712072c4cf8209169e1b24556851f1022532c56181db174a2eb405e8597047500863d887a90d92267c4ad87630ede058c0108d49041231cc0c7912b1aba488c402820f155a2bda11dc7b10ed61d8c2e385bf06a6197c9f88449047613c2010c1a30f621ea44cf895b0ed61d8c2df89b90b2e23c44c2865f0c0e4fc430f850306f2113c010450382c61ec43b189a50bae405440a88ad0a0616546bd907304123252281c5031c5e062c91149a58dba365230fc5bf1372165c0d187630ed6261432f93f10c0e1ea44d287b10d92267c4ad875309ea112411d861f004235d4104820f137900862cb85c70b8a16fc7d584f1008e0604010814b19b526f664789bd1629187e0e585d70c3e204480a49bd831e072c82488a71022169c80a44498c0e17142df870b0fae00840a5844919b5197e2df8763239e158c3d8876b0e6e20bc385865f029638ba4dcc76f0ec6267c1ec81cb0ec608244dc8151193126e62c78ac3250220524d2c99f0f521d8c3b785bf0a2626e447885f90b120f64107851f134926e63d48513133e1d8c3b785bf11e217e42ba85890b3a0f6428981cb02c61d8c2e38209041e26944dc850b01d626f42938c88937b063c0f4881f1042090445681db023e069a4dcc5271b1126960e59009011d267e4ad87631a4a267c1048c64933f1d8c4ad8d25041e1d8c4ad8d25041a1d8c574899f1a5a44dc5bd499f8ec61dbc68c8bf90396256c69287530b7e1f0c7d5859d119a083469985f915d22dec2eb8a710a5e34e24cec3e307d231624cac71917ed262e3788412930f1c6c8698ffe930b165c1a9497f8b360d4a4bdc5d90396522c7dc48dd91ba380a4bcc5d90ea616fc120839303be42cc3be496d919a08424b1d3eb0d85256e3b7876312af10241ec495390ca21ba4a8d30b10d5252e1f1938c928714ac25590d121bd09ee44f83da84a709ec12980ee92830f1c00648a38c7a126244fc77701f1220616684df194120f62b985cc8ff74f846f9829f1e051f469f08f168b43168415482ad053e3b022d0c5a11c560a7471a45a185420aac7114505a6c235da260c5a101360f5a25ec57b0a0a17321dec3bd1eea12fc73443bd897a130473043bb877a0eea3b9cad70ee63b0c14f8ebe8ee70aa41518ef68ea31c649a94129861204a239dc2150d4e2b5239ac76f1ba5186e2e8861a8c6716543e5403d8c6600f2038c08900e118de2c7949c8c63165ca4240d18c62034201fc637007d1b7e2c7942a817302e49974431a18200a202dc43100b51a662c88750885b17a47d14013885a004a346c51f233d19fe18487fa8c9716348ec461f8bce4b8a30dc58d23f118562cd8cea8c1b149492e45cb8a4a4b422d1c19521f1115632584548883176c989403f807e11022ccc79f114613fa270d08923410cee2eb833b0b6e16d49f291f08677175c06384c922fe225c2dc89050efd0ce606385d50482)))) (q (q (ReplayFast.packedGroup 6 0x365c67f86c301ca1aa418480c51c7d2bd66728d30950303cc0c785eb0b26147422f85b38b66448a13aca81191a29f46b9827509fb083c047427594ce2e8c13a91371b0d09d65338ba31502323453e8d730f8a063c13a8d990bbe167499b8b5d1846364c28981c909fa3fda540ca8115af081c0474a8184ea36645338ba304121ca46b94a6ba4421d9213ac2751746299e101820d191a29f46b9427584ea08240188c8d1aaa47941e78d3084eb068c3b187bf0bbe29ac5338d7314fa32345738c231aaa2b5c0c98de907c62a046988873011e22b41888c9f1b0e1674202866508ce3d247908581072a20ec13b827521fd2b9e0e9840322d21eec7d64ad794fa32341018ba31587058c0c983e31f1e45849114a8194fa081c6464a7d845e308a536c3ed0eaa1092531d13d2086245a530c07d2962104a52fc6a7067529760e5875b27cd0eee05c83ba86e7369c1b94a478bb6165c82d823b0b5916be8c185af230d112e36887550baa1a9c2529113112223f422546738b2602043394a3b87720edc519c0b90b991ec62cb921727e216b201fc5dd201d003e007803e89bb460426e88f0882f1ec420b8b2e8fb31f647818cf905463b4a517c543008e5082512cf3f1dae0d0c7b040ef81de21ae76b8cf11bfd039e21c9294804f009c00c80e68e9b150ca4a45a182da412c157cfc103c90a867e1904a853b148421d84c6840b16841574049841a289402483c507a20f3c204823305421d34435829d07e20fd468b8c5902ca081456e87fb818a00b40ed429d90d61d3415083cf144a06141e884090466012414e8427084610641e28e950ff6059468b875f066e0824631486b8e9a0a841e88409144a08cc02483cf084e106421483c516de2de43af83f10ba63b640e58337074e2d04435820510324e94544474d854201243fa83cf0852106421183c5009228940c282e9170e05b474a8049144a0f141e783d10852108c21384090466061415082e9170e05b41fa8b43040a2a2c1848e8c85d3058c75042a1879e289402483c5053a088c501874d05420ba46b142a19406012451283cf078a0f443a682a1030a0a747f58423064a3a423a6cb7d1a7a1d34104920718cd28961e883cf053a257e8798566854f178c87994c319a90a860b68163175d0a7e150829f054e3a3a150ce19054238723fdcf1105420a7c6c247d18ff61f4244fc3f3240d155e2ab8eca855f257c44f82af1641227e71282a51c611d3668d82090e990a7614e879987a2227a3c5d14b1021181e013801901bd155e77e82a31c810aaea2d8810853b109c2118429078a0f446e18ed71e360a741558f070f321e2c1aa41818372010c0c04335855a3b4a024c049066a106421483f10c0d0cde0e690d723410cd619a84190852181a19ac3d1078a2f740248427084610a41fa8bb9040a2a8c1848f1a85573d741558ed685973c6c783829d05420a7c76b8f5d0596394a024c4271406108c1e283d1079e2fac604833500922fec1928a2f1dea3bfa024c3cf078a1f3c501842908460f3c5fd8049119630c43908f60866b0f3c1e883c50aae0cdc19a8619004e0a622abc3cf14060f14211842917f630241928f3e80930f3c5018bfb078a30241e88beb08461e540248557055651ec79e455797f63024213842328f628ba024c3cf07a20f142118a03084e1e5402440b7816e51fa024cbfb18122faca3d83251e7a28bc51282ad0aae01247214a2f864a3c2a512c3251d99288e1f98606943b0314a3a4a1782c61654671488d8d562232509c3011dc20aac1548e6894231ea48a991e6940f10a44a9c4271e611b6e36d874128ad1dae3b587030f791ece483881903b518ee31d849c8a23171c3d985108bf70f8c2fd89530819194632887d484c31494353826093f705947df8df693d31f9445e870f13c7055c30749bd831e42d49368fa1104e22448dc89170dca1e8a4d2c5d926b925ee3b783be92bf16847648efb054638fa4a8c5d10eaa42f244cc0c7103222648af91f091a7176429280c70d4e09848f844cd9f32133242bc6791f191f6667c82a7055e3afa3ddc57d28e5141e28381fe8c7b3c6476183431e1502461c480908c1f17648de45ada45e41d446545659f8216b2241c593111622b45b084828a1f03cc63b40338bca13ba004c033001113c62f090de84c316dc2dc90c9099108860e59398829f023c89b8c8681b31ccc3f440218a66234a00ec4f1041200744a880d90042053c0e585d90a1e1dac3b185bf130a215a00ec021003a25441108b790e32053c3b1873909e20fec3e182091ece0fbc5a04221804203640a784f112a200740c28221039616fc0b285950f86082463185651a5619bc107808f0a4e09842818d37137a06f636e81bd06f115967d5859d119a26f42fc808f0a26140a253c76b0eda18ac253422184422b9c5bc422187f61f0c1048f9f1d4a0fbc631401d81b200840a7876b0ec616fc00e822123e6241c40c863d219908862b284f1029e16fc10485971182317a00ec597004203640a7876b0ec6171c2df835302ae007438787370c82156c3ec897a803b1dac2df876312a2007411084f107f61db43eb844f179218ac3e187ba8acb13c44a880d90042053c10494691fc61592110c951029e0364010876b0ec616fc015822112be3e7c4c28a12844300840a784f112a2278c010814f09e2) (q (ReplayFast.packedGroup 6 0x13f61208b0a88570b6c94d40d5841a035220fc3fb28f1035610480d4829f149435387550baa239a06ac0d5029e107c1e28c04883f03540a78af5029e2e8a06ac14f09fa301410780d50856140a06ac14f1786083c04784fd180a30bc06a80f1083e140c3e18c310eaa162c614852f078603c42928c2f0d4e2f9c36183091e51162e29284a501e646148a84503829e03541e18502883f053c107841f011d140e0478c2f01e22f9c0648cf889fb053c617820f029e2f0c0478503039a1d6c06a80f10baa2cdc5388c29031e13f460d93370a5e11a48b785bd0a161b2407581e9104e245c2c586dd1861162e3ad8cf28a07053c59b87c316d513f60a79137166d0c5e0758fe3222d060e0e48182829f082418b83c5029d0c5e18b8b4d041e2eb404780d501e20fde29281c90a050c5e27e820f011e035407880c7029e0fdc3e28c991b1a14940e4818f119e3674297858b1b46288c18b91db137a3c72511c0d501e2102436180e504661aac72e458b8f86162a3e2c20f011e035419d80f08b171b7495144fd841e023c27e847519c513f6107808f01aa03c42918a5e885b164c0c7842c829f082427e8d17029e2e1c3e280d501e2083c696808e8a33516c2c5414f829e280c6118bae829f083c28c85df0f8a335c51193371896053a66bca03011e177c3e28d9f266e0fe228cc0d501e2083c04785d70a32280c66b45198a3215b6252856c99af335c64d4a23a51a324a27ec20909f920360638a2289fb13f45d68b87101a2d3227ecd1719e233fc69880d501e2088427e4d3190a231c2678c0d501e233c43e1820f011e34b41108c9919c6063c46784491b3934b6638818f119e149489b8d5b1a9e14bc2118f549a2f07240e58c7099ff35849468c9899f303c436180e50d4e39a2678cd631b46187c64d4ceb8d56393a5b0c6e1216d0cee353852506752c861c982411f152c2e0e593be901b0354078861fa65247ca2d7c5d90e36135208dc5d904ba1c6ca3740d582360f1406a441f99962cda1fcd1371b1d08ae3aa81898b26117c36885ae8237083c047820d03122cdc5858c2f226e306c7d584230f86107c2158c310eaa0fd44068f4502363c420c4c20d19d60614104820f01aa0624590822b029d062610691ad0e7208240c483f9175a476c69d85950c3d0fe60e4885116c10626107808f041a0fe43b787c30f6e3eac2bb905919c63ea41bc81890a262ea45bc8b9d08be1c6c8634ceb878203525b0cceb175d068628f81a081ab083406a8b87041e023c67887c516c133c606a8c05170e35841048c710392083c04788511ac61f0c5b0cfab226e353a511cded234d0ba66f680fa81ab08345b080d50812012420c8233084610a410483cd030a2c84511818f05d240846184a2394462eba174ccf105d12c865908c6299e32314675cce51a792d863e18fab041a082406a840900921064119820f079a023c00e87b7029e15dc7d483790a2633ac60d866f16c133ae671818908362de20c4cce5226e34aa06ac20d0312035459b8c31251a2c2a06ac1890396012420c84270852083c10480d5011e0c246578f2119320fcc6d141898f863eac104818899c72eb489b8d8c99b7092c9b4878283131064213820f029e023c184818899a7076c58cd0690259053e0a78b188b331b442cc4b6b96d630c2665d137183532d63ad8caf8bb2092c80193a4991b06549004c2398962d325d1cb3716d74a345e14b61966e2f0c60d8cd318512c865e18b4d1936450c64c4b1984122d32585c20917852bd65018c3085230a445e44a7d818a0c147f64a6998fa35fc8d0875b1b8a092a533c3f107c6360207dc1cb274903563af875b1b4502ee06a84af03ae03ec05d4a65878e314a530c31f26990ba61748d3a90fb035484f46cf8b0644ba2bcd3a50b72092a273c579225d0c6e06281da84eb0c240628e3884c74ecc8d040f194ca29a413a8d970636323407882090406081c2f885f50bee35cc5d1808f184621146cc866d1aaa139c367866710fa01cc24f826290fb0c6c64682091ae6080c5d18207011e027e188809f08251b3e18d8c8d04062e8c1048d73040e023c188906689cf100c3b781d30b0616042bd84e7225d19b67018873115a22ec4388393048217643ad88dd0e221f248d3877f02c2056405f86a1216e19ac33487d50fb6064400540f184ea365c18d8c8d15ea17bc5338ba314fa35cc61188451b3204ac6aa875b0bb2081c04783110a2629945348e0310e221d412083930fee40f43368d87266e364c3bf86a510fa1bec36780f090fb09d46cb8a7d1ae60c6c6468c230bb2081c0478e0310e20e4c57a85ef14ce2e8c4228d99025635543ad877f0d4a29a453285130cda361c99b8d9310ea1fdc120866901e104ae3b78ae681e31764188875b0f92469c301877f02c2056405f87110d421f6c3ea80f1025519b670188750fee21cc456831100fa298464f81a5025a120c336818d0322058443e4af594fa35cc5338ba306363234103808f06222bd42fc859d1b0e19bc2938a6095eb29f46b9831b191a081c047831104ea365c4228d990b7e170457a8f2d080a1edc3dc8585290d2bd653e8d730636323413a8d97108a3664103808f0a3e52046c94a7d86360824646431b94fa35cc18d820d17450c6e53e8d7309fa308c13a8d9715ea29f46b982751632332c18d83cd0222) (ReplayFast.packedGroup 6 0x3545c980090656351c041808f226e4ae46b58cc3001e03c429280951b0210bc6bc852f073510be2eb8777094a1b4419983f98c1a2384982400f81aa2e4c004832b1a8e020c04791371ad6084400780d500122e4c1958d470106023c89b8d6b0a6a147c1cdc3c901aa06141c88d23082e3a62041c39b07f236040418b5321aa22ec45686d1264642dc8508d79261a35aa1fcc5df0b2a1efc4668d6b050a19bc99185211b9e372c4758f730abe14cc22f8d78873703c41cd80831b02435436486d10a5a35e21cdc5390f7e0e6a195c0d51726072c19585d707f2023c89b92b90a4a35ac66180951b02204c300856d1222199c6bc88ad23da4a1204ac59d01aa12dc2ef8a4f14961efc108808d8ec6199420284670b0a16043dc86790f7607d404681d1012a113424e432b83261ddc07883f9011e44dc6b58fab0f7e360453385591026472430089110cd622b442f90a106fe0e0c19587250fa6238a1fcc0830bbe4a348d08d8110421efc45d88cd264635aa199c3cb01f105be402880709c609048299150806f04347e8400f8fbe35e2004c00f01aa002401b8b87175a05bc4228bae82df2eb41178b4d02de03c456b82fd9c06423c469416f975a08bc5a681d3040e07740478ba91c06147c438887304820e4c45d83171bb62da45ce8535078e0e4439c8b7923963d4a01bcbad07c621a43ad81cb0bb219cc6f4886f10e22194120839312920e9c8d387c90efe0ca40548689006e05ba02cc1930bb2072c3ad8de907c62754700886f10e221cc0b081590656216c4328241072622ec4568383074e469c7dc877f216e428402c80a90e2e1a243284009801e002417e82491ac2074c103808f06221c7c6d181dd1b3a100c2ca8193213634ec89b8d8d14f229ec701906510e221cc43a8667112622ec45687f70e9642843878073066203dc0788f93292e03ac21c84e681ef167429a80f685fb08bc64c42498326002e2ca83e31bd24b9c437887310b622ec456838306fe40cc3a590b72142016419586690cd61c9412488e28013003c2ca80d50012023c701887110e609041c988bb115a234c07889bd001621143a58df1216e4284387866700e60c5c17e808f226e100c0e9876f220617744ff83f90b3a14d424d849f01ee111c2c185810e1a0ccc08243f99a560f1c67b43178bb215e2005c009011e380c438824111a603c4422800b05fb1f1c7d583f88017380c43988ad214201cc45d90b70cce44dc438824111a603c443783110b2a10140058a291456353c2ce8535250a127c24d8d5b0b06160422e846b08da111422385e70a3e20bc0e8855f0f861ef2005ce0310de216c0c982190b2a21cc45d8df1217221c41c9824110ca17640e5875b0cda19cc1f183a7234e1dfc217854113ce285450083b5116e08d46db40098012081c1178845193500262ec85950012081c07a8193045e407c6498c6308d203c435385bd190e167429d82fd082641944398667115a0c5c039800a8b7b179c337932308be23b470783930b621dfa234c207045e275c07a80290b2a14e42348c870b3a0bf4209906510e6199c33888bb18821d2c04c870f066203da234c5950cde419417ec30714c903d620085330dba49142c091c0801304441178009040e31c2004c1930b2a37a41f1886f10e221cc42d8241117622b41c191a71bb640cc85b80090015003e06a8b93001e36043e380d51afe450c69180f5011e44dc6b58fab01e220340638d47078e33e207ad0cb0107081c63e400f81aa2e4c6bf800f0106074c0c98a4f149607746bc8207011e44dc28f901f1ad6348c07a8a5f01e103d62ce85d90b2a0f1c29a800d018a0c243549081241a199c387833101ee01cc82e90a08107035463e800f04222e4c6bf85bd0802064c2ec8a4d149203d407886a705fa35ac2ce85310a7635e428b80830efe11a43338671062e026466144698b6217ac2ca90b725ca383c47584f713dd0c5e24f849b0b02117421c94570d9223a217ec6a70a42376c86288eb11da23cc6618fe3164240f488b800d1f6a512a07ac6db0bd617645268a49149e292c29c82951af20e6c2fa84691ad6020c07a85b105fa330c33891311c1e01cc22e849f114619f217ec401063a0f1c04c800d0d521dec387833101ee199c33b90b70daa0a5c475831705f903de24f849b0b021114315945681eb092c4a040838392165447e890712063f8c40c82291176445c0ef81e1214240cc07a80f7010605840ac87cc88d319bc6ed845f11da383c1c983c70b62092c006439b851a15dc7d4400f81aa003c5c9424d8bce19bc28d8ddb08be23ac70790572451003e6bf8d47001e1c4211bd43308d241f4676400f8b2a17648e28d230eb6072c5278a4b080a081c0478221226e32bc95c80f11ad600346618535046a0c54a408d790a3e1bbc7898ec51e3a0d3c00783651e1a3c8c4168377073611147738ef9049a08da377c5d90e4623d448390b70dde1dfa391c8190452078408e90a08e2335fc6a3875b039617645268a4918fa29a4a0f8ffd0d0e4af419b881f1042056438b871104820e4c45d88ad03c247cc3bf90b7214202a439186a10cd21f6a511c5270eca222c3e249bd81aa0842473c1e704211f162ca807d202d1f0e1718dba8ce71764a20863fa0524e82040c673010218fc44745bd97263394691458b91a63262281d27703c5))) (q (ReplayFast.packedGroup 6 0x4f7c080426b8bb209041c9949b04d527e63df83f70421279e398922f280605fc2ef87bf1dca25b467449d9808e487c16749d78622527a253c40524a1119e253846693ab0b8c79649bd9692112c5a5484d909a323a443c887020200fa4c3c663011d0ea61d487ce92f32114645484d908a32420bdc17b04ad0a4e080802f052625ea37ac6f5221223642da884c8ad315a4872497589e6515a4b9c0c519a51b3e54b949115d1142e29584ab07fe0434367850a929310e47de45fb87c650242fd4943818e07ba47cc5430b6e128c4bc85cc91d3031c130939891c717040e3940c91c3150c9f8900691a72c8443893a0919f49c438786a7119e1dfa468c50b0051233e8709053087223e2451c6910d7d1c5e08880f9060a1c5a391d3a10da21c8a1b3c75506cd21a63338500906f179c8db4829818e1592388c3eb1fda1c4420748238a9e076a2b2c56503b5203600283be8bcb17948df4803963203ea345c11102ca462c345831a8fff209462f47d387c6346a3e6c51f02521b44a3687f08f87312c55b4445888a2a5a3dec5dd12850c2e1f5831118861034138886f10ea325427187f70f461b241858c8f0a4a3e4c24a80eb00fe3ecc644430b8a1a50cc075830b1911085653e82148f674f0499b473d8a561cf2392c57b1fa11c8e437887109c60904829879e8ddf174c377471787d608542078a7d0e2321bc2dc88d08d3b0fac34e918a8ce70fac339431b86360852386c0c50f66092a377c629209a1b7a36ac20716851ade29c93948aab475c2aa463f8c7e092a344c3c7167d19ce0b2858f296919b621783d48617149c185435786ae0812328c3d301f1132e35c8ed48463153c265405780ae20a411841798e5e1adc81d409182f202422c1c7bf0b050c5e1208393062d162e29590de8b0715b417185408af3190c24d42bf8ba637dc15f86368a5b14b4401456d88063eb22a0d1690a5b100c2c2912e89ff100c0e983be874f0e9c5a744f38dba00a431540d1952a27e406844e7814e27ba234d0030ef5111e1e389b6888b3bc457b442f8d7640ea1fbc5391f510e9e7788c72871f179c2ca91910a3a117c4029057244a157a186c241205d06862ec8986811b13cc20640098012023406a83a7085e080c0d08c410ce20c34105808f071e326c1f582711fbe4d5c649859110de21d464384e30fee1e8c3648444871f023c620830d07ee0e3c8318ebd0f7e0f2c704442f80120e9c04681a10406082c047842f19360fac13893b1192621bc439887509c622ec3fb87a31bb61b246438445a8663ecc68080f0885f0c4410189d713b210041fb841310e221cc44988bb1bb6321c21785df0f7e328c39a93371f56215c6498d0901e110be188841310e622ec4388393048232642c58ebd0e720c5c078877b0e92314c29a86ed062a3caa1fbc3c91932380c43883c704820e4c18b8c52874f023400481a10416023c1d3820318e10e9e0d0859f0346080c188926b0396326c6f4800f10e221cc64c824111761efc8f88ddb16ba03c429a8c868343082c0d041ef8396424a0d0d149011d003e701887104820e4c18b886f10ca17640e583e30eb6433480091a71292003c1d3408d801203540d080d5011a360400481c90416023c0f794a901e107be0e485e91f0e43540ca83f5104e1b2436889171af2528c295943301d61cf46b5845d0b2207ba19bc68120fd0236046800901aa167c101820b011e31f40e487bf16ba065419b8d472342207c120842f0a6a0de46b581f11af1023600480d5011a06861018c7c811b00242cf80d51afe0724105808f011a36043e381a11af20de4222408d81aa00241fb808c888b4e6407843f781aa082c0478195039235fc2ec83f701e2111439c9261088e35ac29a94351af2147c7fb8f53103e0e3c0df83df04820c5400081e1023a49ea223c1950392376c22388eb11da3f8c12093cf03d111160ca81c90bb211142238d6b286a35e47fb881f048209744a04447832a19bc2938ddb11d623cc7f1903d1fee07a437d8c551af111161848940866f10040e48fad0d921b746bc88cf01e63fdc07888231f561b9c27f8d6a81872ab4475408d9afe0724105808f1a8e1d6c65785d90346507c8d091e5066e207c12088670726469c8668949001f1dfc06180a91eb61ffca41400ba11e076a004c009001e0354005808c885f47c4078408d845e2d340468baf07d620fc5c382070796023c5b493b110e220dc12085b9073716a49d2408d92ea25cc2ef87630f7e199420285770b0a15f423387b916ba0e6c5c381d3079609242a48ae7225e17340468b6887371efc6f483e310e23d24120839b0721023635b872f05c6134c1c887d08017003c004800b011a16540c98777040e0f2c047821506224e8438f909b10e622ec7c4870f04920f2469e424983a61da41ff91030bbe3e043df8ae70e6a1adc3cd408d845e023464d83eb1a0a0f24631408d8bbe03543df84011f5a084436486dd119a324c1268c868017003c00480d500161ddc04682491ac61c7c1888ad6811b177c3b187bf0cca10142bb87b9040e2d7436486dd011e144c0148311226e4ae42178a291a9e32ec7d5808c885f37a41f188751e9240f41c891191075002e3bb8193045e002c638439b8ec6177c3bb872f0f360f4c35b80f9161603c2195d3c3274102560868cab1f5d020e0e59362801f) (q (ReplayFast.packedGroup 6 0x195c01c85bc8a6f016401c85db0b2e14dc103867b0072016429b82070cae17642ed859715e218ac43888ed0826529485b8815112a240c37988ce8c571a9c2ec862a8a6f00e42ed85970a6e021c1178c728a6f00e432b822f077717642ca85db0b2e31b435394a5241a20544818536820b5294082405980720eec1038059152e195c545405980720eec10385db0b2e016433dcaf7010f04dc6f4405980720eec103867b019a021c577893b127e0162043c5d90cde43d44398815082610341f0808712b6486c866408782ee081c498892f08ce17dca40808715e519ee0d08add125624b402c43bb87762da401c89570cf61b3c1c08d508d9f089c0668c888cf719bc87a882110e637a47c88c72877700e44ab83bb0b7a195ea35902e8b7b08bc5a143bb8812084406683bb045e31ac4e689c900b10eee2ec866f21ea21cc0828413052a08bc0438c6e820b240c40a9466807300e408285bd0776195c5d285db0cbf165c2ff465786221c7c2ed85970c7f10242ff85048b7b0eec2ec831111d2518c9b044478bb2104c531887110e60e4c45d8b6128a50eee20485970f8e0de47d582ad064d0dce33786d120aa45ca193c311082621cc9108b9b04e22e82156c311052f165c2ed8413026f52944394105881200e408881048073176c2cb840900721f1c47881370422074c15688e1052e2a5c59183ff064e14bc58683eb0e3e2b643728f64864f2a5c59183ff055a074c2ed8597064e02e43a994a51222124a193c6cf16450a5e2048039026e084419384090f8e23c429785970bb6074c15688e1052e0dcc4228a9886e723c42898595088e1d5447f863f0e1e232c1e383630e76499214bc4090f8e291c1b9829703423de43378ae0864f102401c87c711e204dc10882ad0a260eec0d08327108a111e204850511a60f1c56d43bb95222a4c2258a98864f2b94571844b15d50ab620487c70b2e3eac1bc82ad16362c8c1938b0c855b10243e38fab0b2e0de415681d311e2144c2ed83bb15262a6454786d10eaa45cc22f918311f2243a1ddc4090f8e0f1c2cb83791f5617644228b0f163a2b6c35485bc855b0ab41b9ca8915320bee5678a8e855b06845728aeb14d62b8209bc4090f8e23c42ed85970a86081c1fb88cd0a66050c09b813d088e0dcc1e386c3055a03e451d8204855b102422383c70d861f1c478851305f60ab40e480110a0a2db417fc6a714290bee20484470f8e210c2ed859706e6150c9b3865f047619ec32e865705f60eec17f484388120724500818f134a14140ab86a711960d947ae465f8cbe1a2642293608cbf234c35394bf1ef1111e20485db0f620f7c2ed85970a860a3c9b389d90cbe505430c877114210ab64de8b508073102401c81058422041453c4297852e06843538a90852f1a9c5714039840e00e44ac8207108608bc14b8b4911a61a2214bc22f0bb6165c2ca94a510e62054209840d07c217643b7859701ea00a405c81c70b92238c0f0870f0e661cac9068297055a111a421c84312b32da42ed8597294a21cc9d083c70fdd210e12c85d9045e210c3b7895901fe2d2c0bb85390db603345a38fd50cf6164428d898b16323d3a421c5970bb65294439838101ea0f1c421498b8e1e1cac5904843882608bc2ec93a1189a3144043c24d0dca16f201cc039010e2da404385db0b2e1024a528821102a3e445258c65191e071c0b193fc810f08bc20483910bb603d452581d513721c3c90b80871692210c5a54087845e17642ed8597294a06844c58815112a240c4678c5e807300e40434b69845e2d3a043c5970bb6473c2b184091496075404389b90e1e2da45a79365173d2da60c9822f201a058c63240398b2e176c8e785630ede03fc90e8409072208bc525803903aa021c4dc870f13162d2c28d8b46931717642ed85970b2a52949068873131518ae120839324e214de3bf870f2386414a14bc6db0ede18ac31182970a6e48325a6d3a101f12c8636d876f0c56188c9c3869f24192c661b188ca95eb04040024ae78e3617640ef860f103621c4476890926f125be45e87e504820e4c4b741a18e3606840b185b90c1e2694476937695af115c8c04a958bb6165c2a187631dca1cb41e986c123321a440fb87b894fb101423340b98bb6150c2e680b9065e0efa2b3c76f0b2e1cb474482810796159a53dc7bf11e21cc477284db245d29e610181d30bb6150c3b781dd1496173405c84ff065f0d641ad88ca82ef1ccc9c5410587fe074c2ed876f13fe440c1ff820303a6176c2cb85430ede292c2e68a65095e06740828177065d29a62719468865f0cbc1394a4ba43a001245fc72d0e69210e353851724c9033645e83710fc902a61b18a4a800b1004002897a807310041cc8539096e0f7c14d8319051e036c789897b1e0239342e488bf015213bc42182c90fda3b3c01c80cc94cf08ec33d4a6582fe095a526cfab0a6a293252fc5db0a863eac221940f0a6a43740599316949f17dc7264a4d917a50a486e4a4b86ca232a524c319028917fe06385250bae380c438887704822922008c5d903920fb42ff87550e1e232c0ab80109493226472f81da80170f2c07c80cb00164e82515c157280528a6120839303be486c3bd4a158bb2032c99293be94031764a18921b0bfd21f67f1946888e300fc238810081ff14e42ed8543095600fc07f81d510fa) (ReplayFast.packedGroup 6 0x146df85970bb6150c204811100023eac29a9039117a1f94221821121ba1ea401587270f1a13a402384ad033a11ae311846b0cb2125a193cc5d014634ba156cd11107e34ba090cb81107e2e82000c1110812084415684090722000409080051b7e1cec3b1866d28f63cfc20292511e92087c91889608243165c2ed85f9000a1ddc2a18a190796134ca5380f8800300142ed87bf064e1cec38b86bb000214ac86f80bd0ed620fca4891371a21000600287bf064e1cec0908001017a1dae0e78873102a10340ed81630fa5073e2cb85db2949000619380050f7e1cec0008121907e52441388d14800300143df83270e7600040438d1a80030c9c00287bf0e76165420483910222165c2ed854302c604843c3878f0fae1fa44dc916d039e17342678e4d00020474404473b9c0621bc43984e31176376c5c0881317410c9e00285db0a86074c3b4900f064e0f2c38bc00502221ddc07c8305088d0c9e00287bf064d1c1654c883f15151b969b0883f17051b562068fdb1f111b3e367883f15322b0c57546cf95f22a2ca488adc89ff45b431840e18b2e176c02380e10f5211021dac2a5076902b609880ac87530d641d4412f8ede13fa020c12f008118de2e986368cf70354608417b8b3605ea196c193065919062ea93248abf17449ce40ab8b2a157a02ec0ab00b90d1632083448a2b14548e9465782ce47fa12ec5d904b918ae48191f28b7b31ac8528c388a6f17644748b4889f31c144bf44a181661de2223c41310e221cc12088bb0636486c7c443bb8bb6165ca5288211f210dce1f5940b0e2d0c5e68d822718cd028e2ca81c9259e0fb438791c30145075e9ee8f88835f08bc5a841558b222e7a085c1d7095e128205cc92f010e246200ac3ed28321034a02815710e615ac46588bb1591003e4f188ec800b003c0028014810703cc0d74005881200143e388f1001e080c10585db010640ac387810b045e17644748409017214d44228504821708bc4228ac68107176c041822f0bb223a44268fab26ea25e2041c22f010502e62ec937511ba1d5464540838bb22adc563871b217e01bc2c888fd157a138c99b9173158100160078005002b080c1058015062220941058203002a0c442ed8597082617fc4398c8f1176376c64488bd08861f9429a81b92792126a00ac22f1589001632b80050bb2003c101820b0bb602e4815817d002a23a404188bd0215020e38780830cde4fd441a410b845e31b205cc00512ad020e1178c6a802b08bc55c40058bb2003c10183fd002a23a40028083077602e411789d0810705f445e85db20561c3c1018311082621c4439831711761d241e3822f297d00162ec801511d20c44204800f040600143ff871b082621c4307815723020dcc2ec88e906221ffc38d841310e622ec3a4866f10e20e4c3bd869f048223742dc81e1017a0c5c67a8cc91b4e0c549b340058ede003c1fe85db0b2e150c0bd8005117a110c3f2853502ea06e424c92e108da41c40364005801e00541888203000a055c2ec841310e221cc120860f1176077c38d81c91bb63172002c5d907fa176c204918111962004227870f25c21c1439a80050bee071c2e4841310e209041c981e11fc21dea00ac00f0406082c1fe8083002a0eec05c822f124502e620085db281e05f48c0902b0e561ccc0aa876f0b2e0d7c27984910116042c08080b8877705f48c085db20561cac399859721fa18c400d835f92ea16141b281c4802b020c204800f0406082c2ed8597002a0d7c353862b10e223b4209837302ae06ec1178ab70e362b9c3a481c70de6238493243738bb6503c1fe88cb12fe4b8439f8705268e2bd21afc22f157d0056007820b0106080c2ed85970a860dcc0ab9181119625fca0a8da711de1cfc38280150416080c1b98157051a515c2fb86dd160e11cc11781c31d0e2ada041c00f0406082c1fe85db06be3eac041902b02ee1c3c39583ba81073eac041435f801e080c10583fd0bb617dc1af902b02fa05dc387872b117a0eee2ec822f12462af42c88b2086bf003c2cb817b0406082c1fe8409010622f422187e503721264970835f08da2bd2041c4010b2e05ec3b783fd0a8610241b98157119620049708705000a04040cd888701050dce2ec822f156e2af438d8ae70cde16442dc84d48107232c400873f0ed63f4c364845d045e2adc5608abd2442146c4508903270a13e201cc66f0b22146c7ec40118476185a007c409001e1f1c01c808300220bf69e68bb08023195c2ec88f10a26165c5c580110daa2a2c18888e917063eac1bc8b8106e62e12041c409001e1f1c01c82fd0776111c204883f044e141464e8083040e2c8a223c3bb0bb6165c6ab8d65088e17fc57b4447840e23346398be91aa10eee2cb83f71f560de41dd883f1b224dd459143bb95ee35746b28a231aa10bf6223808705fa0eec103884515f10eee7ab8f950775111e2cb83f71f560de404385db0b2e04dc29b42fd86220bf422393608a6f2be45778a6b15e5021e2ed80598b2e021a007c05900720c4429b800f171216f45d285d7128516f601c8537001e255c5c48de910e622ec6ed80cd173d003e01c853700b2152c2ec88e90b7a003c5c145bd8a96003c701887110e622ec6ed89e9170104de09b8e028a6f0ab402cc059007214dc2de820715222a5c545862b205d16f629b8b690a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x400587310fca081c05180b9010e2be489b8d528173000400294030172055ca4740b9800a000420480b9002a06ba05cc0050002002ca01815701462e2c05c93610bae0c343e440b9800a000400587310fca081c5d093751531028e00283c90001005653d89e680171efc53d8a948003002c00a8001017203840eb80a30b2e176c1f594a51222067c3d18c610d92040c7d941d78172001420485db001600044b687bf002a0eea070c4090002084205cc00b000a00540008b410812176c4b687bf0e2d000600a80010b2e176c10380b901c2075c2de883f0e522b720ebc0050002005405c80e10bb6081c2cb84090f7e0e440eb81fd018e394c92d877883fb021c56e41d7810e344a070c00501c21ddc1e580f9060e1c7a070c5db000a075c10385970b7902e600a85db0002081c544865f16e90056002800b0002176c204801512da1efc05c80e103fa09947ab8d0484cb058c2ca93610bae1b1c2eb853b215e058c2ca859718ea31143e490250132204440a82410ade415c87a88710cce104c1eb86f30dd243b464b41fd8172176c2cb94a503f903862048015042102e62ed800b002a10244b680b9000a165c2ed948f02ae11ba05cc0050bb6002c00a840912da1efc0d74015802a058ca4780e1002a176c0058207000a36fc2cb82650bfe0ab43df80b9094d0ab62cb85db0bfe175c0b1859515f2072c3e490252062204440a82410ade01cc82b90f510e2199c20992850de61ba48768b1c84cb00540b18001000a36fc20493610f7e0e4436740e1802a00140b185950eee01763e98808802b176c10380010b2e005402e87050bfe1b9202ec0150bb6081c00080050b2e10243df839101c217fc02e8a8a81c310241c88b8300bb17ec192815728fa3cfa00ac2070002176c2cb800503ae00543bb805d0bae0f2c07c8701060e1c4202ec777008e2a4200ad3610bfe2a62005c01500160ab402e80e1107e028c62c40e1802a002c156805d04ca00142ed83170f7e0a1407042658d0619bc1138d1081c31efc8d68f5880bb0ab40058015000200143bb85970bb603843ce80a3064e44dc6ed8c5f214a2adc47b88bb0a4221e43b293a118c203e42998103051e376c475885b08120e440c98f011ce60fac1c18ad90ca60172070c2ad0016005400080050b2e176c20480e107761efc14285f90722050c0a08f590ace09921ddc3bb18cd0ab60058015088e188c3ce883f055a44dc1038adc8c47081c070c001001600142cb85db081203842de87bf050a0e447298f590cde34a40638ae08b7b34d42ff8aea888f081c00287770dd62b8418883cb088d075e3df812a8017005400085970bb6058c0eb8623083a20fc0058c6b0b7a31b433793751bb6148487a8ab90fba20543b2831d00e6076c63780bd0a664442005c0150c4610740eb8163000200143bb873b0016320a39dc0150dd70014336c7770cde43d4391462383ae0004a5b80050b2e176c20494d50c461efc3b182850bf21cb40a185ad0e4e0e442798f5e8c47075c00a816300024d842eb850b102a07f480a81df039231d2285c595115a43d4839846b8cde322a0fec0050eee1c8a0ebc207002a00040eb949103f9075e00a8001000a165c2ed84090f7e1d8c142812b0e5a142c1c885ad0e1e51ec0eb91fb1e7d07f600287770b2e176c9b085d70bfe2c3c33790f510e620549d0901501f20f2c57c401583fa11ac00a8b470963376c9da88f688d707f400094b7000a36fc2cb85db08d61efc3b182850e5a16b438784b10a162d1c99d8b808a1700143df84090cde188a258c7bf0e6911ae0fe81ae845349ac0238b6e83fb081c00094b7000a36fc2cb85db0a8608a43df87630bf21cb429e85ad0e4e33b43da87b90b022f240fb81fd096108a600080050eee08a4547870507964884a2880f88453165c2ed93750bfe2e62023c3cb06e500060028dbf0b2e176c2a180011f5614d481c88bd0fca110c86e87a9133e00ac393878d09d2011c01784ad029611aa000c4090b2e001428589f9000236fc3368229064e1bac39d883f0146316434189bb0ed243d407f876518c11cee002877718ce47dc11390f51a361c8e43993a106651bae55b80a315d508a633680050a1636fc3bb81630e7614e43b5841d107e08a44e58c6b0ed20f2c07f80f90e463212114c1630b2a00143bb866f1bb643d447988f510e620544888fd704524e8420981db20a6488c07c80bd0f3e15bc35d86eb21f612023b5c5970cda165420480050a1627e43bb876b1916063c113909b1aa61f4e18383328ed7165c204800513f21ddc33790f510e64e8420680f907963d5a39dc4090a160842336c50b0cd91c5e00a8b7c8cdb10242cb800513f219b45d08015168d19b600287770cda005441f8ddb168623dc1e58879169919b62048597000a27e45a880050eee4884439935927420ccc5c5450b840e000400285db081219b43df82850722142c570866f1eb1142e20480050cda0e443df85db0002081c2858dbf02c61b3e750802b094d19b62ed80050002081c28585430cda2b84575866f107e43d456e876503a61da48078ae48cdb176c0028001040e142c3369491161d19b62ed80050002081c28587770cde43d443993a101f20f2c367450b88122a3c337850b15321efc142862387223d62285cddb11d622ec271876524762a4c2858a8a8003) (q (ReplayFast.packedGroup 6 0x402380130012174c005877703de072c12483e304290926124828787a6011a124c0050406319a0f7c20318e9004e00580010012004c57c8ef11531004e00080090016011c3bb824901f20c1400980010012174c062830503dd004e5188013171509260238005000200241e98311050d002e02380050002002c2c6824906160f243b487bf08021ee436e8029051a080c2ef8ab713760c44832889d1ef61cd43418c370e1e3eac42b879b089a506a185c2490406011c00283c918cd092602387690bbe1ddc000840906161efc20086db051a1ee410885770afa1cfc7c0824903a6160c095854107962d742e682ef220625ec35880f909a60d74102430b85fa002c02380050eee03e41e48aeb060a0a1a17ec3cb008d0a1e5be8a1b00262baa023c22f05fa082c1c1832d158a0c441c1804706e60cb441f8c73051e0a6c1f58001193216340028c6513be276c17e879d08124cc47ef84110e261c7443784e309261e8c3ae864f1fea210414387c71e0e0e241854231818e0fac2e9858d26623f7c208886f10e2138c120889309261e8c2dc85b50dc208c4809432d84060bf61c18047000a000400482fd169e0c3641f858d07d61a748c5832d0c5e244447b87a30dd21d3a17ec207000200241c18047061a1e7433982fc861b000400480470ce60c341c18047152e0f1c1b9430d800200241c18047000a0c345bd83eb011b064c0464383908a011a18bc58d0e321552023c22f0706082c02383170706080c5624383845e0e0c18b800b074e081c1c18317008e11140054383845e0c5c1c18203008e082c5624383845e0e0c18b800b0a7e0eec10380f5169e32540c9918b0bce0afc402862f087202ac47b845d08be42dc64486670b3a14ec24b43bb862e011c005858d000a2a5c5748165078e1fbc183880887070c5c0238b23040e327218bc22f062d0c9e28d9308862f002c0238317041600141018ab70abe4f5455c86a9078e2ad218bc00b203a011c0028317040e157c30d869f08721a9c3548b490d6e2cfa18bca89062e0f1c2af86a9150d0c6e1018ac6862f4f5454542ad8cce11da023c22f008d0996354846904b9090e9c084128107469404140478622002c0238243062e09941568c730396001463281110ba6163483283e30cce19bc33882151912513c621431784ca0e9c156c31105590c367788b7a855b080c20282ad039604442e9858d08f641941f181ef0cde19c410a80c7173e2d6c5d28535062a1f7c78e851f17550ab65c48a2d002509961888265000a31941568b4f13c227742e9858d1ef64194209870f0cce19bc338887110ee0cc46448c430482140404d8c9501ee147c64780c710462262156c26513b6004a132c31103a60774014876f0806440c10181110b1a00147bd906508261c3c333887110e621d41208893115a1fdc8c58b7b17560cc41e3866f0a3e1fbc18d8b9f018a153c096949700e603dc5d24243831a002a0fec71903af16347bd41919ee6449c7bb418d8b1a040e38c83111ef5011e023810304063272081c0470016174c00287190406319c1888103129631d2081c7190b1a1d2c47b887924fe0f1c62b40478016011c53f8bb10622004a023c005008e040a009c1650ba616348278413031a064443888731b7209047e388ad21ea1c740ed8637034a11fc0094103a03a4f545c540478b1a1c6480e8b7d0e9623dc43c927f078e2db2005c0010011001600092030011000600280012146011c081800b03ae07f40f3820b0f862b720fec001000a428c0eb81030416080c55b41d7a292002c0818047000a0004851831124d606ba005c22f0206001400090a30b2e176c0eb820b0016319c55b87bf1f5617fc62f41d7800a00048518103001631741059375156d06be1018c58820708bc02380010b2e176c0d7820b04062ae46f4886f10e6216c45d8102835f011c00285970bb6380c2ff886f10e221cc42d82411176002c0d78a4d020631b20d7c5970bb64dd4701886f10b621cc45d800b008e31ac081c3e30bf63e3c0ab914726ed02e62cb8433005210c466a878d06f1028e36886fb11ae415c2718dd6808f08bc05180470002002c2cb85db0172082c1f5948f2082055c43788730fd2138c45d870f033e3f743a48ac110d22aca05cc0a3008e0004005820b09622af2051c047000a000400580a3041602e2051c0470002002c1058ac6808f00142ed85970146040c31f8777008d040e2cb85db000a028c00585ff13a6274426c40a3800a000400587690a86082c0bd80a31246249405c8ac7291e41040ab886f110e22f482b84e31582375c55e40b9924a248c26c40a3800a000400580b901460c440bd87690a86104c9ba8871048229344e789cb04e2221c64240b9801600142cb87bf06f23eac014937513961362051c31100160014209937510e2322c1208a4c802b0a04861400b8406000600285970bb60004a0181570172002c2ca871f07d652943e589110c5e1e8c47b86e9216d002e05c8595000a0004a0181570812002c00a810326c2175c3a280050172028c0058409000200542ca940302ae31d41f492048207102400280010016005405c940302ae1cc43bb87e50a1621cc070d3a10ca1002e10380050002002c07093610bae028c05c85950bb6165c39887d70872500c0ab81030e8a2be2081c0c70a4a36b412140e1800a) (ReplayFast.packedGroup 6 0x29d4368868d0dce244c89e42fd839200041f083ad075e432ca5490d503da35d43648d7b0bba143425e873c845f0fd411742f38002207c410860f067222ec0ab8d770e9622f42c88d6e82df05bc3cc816f05fa000400682f30002349c1ae8d230002462c40284e307960e0a1aec5970002177c1e5835c85e705bc17982fc80f3174c29f8fc7117218dc251807885e70004179800c874f14d42958afb14d62bfa1a4d38b22ad0bce1a483cb05e50d260d18391040e0f2c1a4855902c6000457686330bbe0004402880709c6090482981db0f3e02f40638d430d76162c89d8d448693177c0b181a30002352c19283d70f221e3c15685971372486479d83491f2e081c2fb8b051e6e043428f8d7c8693165419281cb0326058c1f091dd1c02217442d85a90482214c43388eb03c60d241d09033076905be17e83a702dd0f5e75087cf1e7d0e9e10483d718ca319c2ec83a707ff1d542ec85950b2e083c55b83ff11d2317c3f28443117a1c3c0ab860f09aa243c33391730a5231821ffc20f156e165c2ec8c5d11d2288c62f8c6108520de21ebc20903421fbc64e87f5078631ca1ddc1850e7246b410043a78fce03521c1c8131a1d0dce28b844a86571b2484e416f85fa05bc0008c5b18fe450c640416f834600041c8816f001206149308739061b059474f416f8002176c2cb832b02de0c348a1835d9a1e06a61ae881282df0cac0d1921d0b2e176c00081d307fe20343a98771130a055c0b78d250bb216540c981a9294a18bc488890311ee44f45b0877e82df176c0d1921d03a60ffc4068771130a0cac0ab82070f8e23c400091430c662c0c0b791371af614bc6b6435da94a2442195c0011a4e06846c142fd85fa1ddc07c832b041a080c19682f2822f19bc2c885270b321d9422f80a31116045c243432d8eee0cca195c3d106170f2c15f42fd85fa0004006820d000200341048b3e84c31494130850285fb0c2c195820d04120bf2195c30b057e080c179430d800235243fa8d2485e70004179430b86160834101800118b600041018c7f190242fc2c88c7704162aec000820318fe17643e388e91f5631e2185c3c300022d1410383ff03a62a340008b950bb22e5c5b890bf24061c6c2c88b9300de2e342ed921d120e203440c85c70ee226140ab81db0bb6000405e80c7171e14d49ed42fd96a22d043fa8b4285e731a464087f518b50afe0008b7f16e21fd45cb42bd8bb20af2156c0011a4e480c6c042878d4e2e3a118c00116062b7c582822f8bb23eea114c667216d07be35187d4835f1c3c38c902b0011048638c89be81c303942f09238808f196411d867c80171494a6340058ba6175c0784001845e0484105800b01c2011c41f8ab90622001400580e1008e06bc09082290712000400485d30f3a10247ab840703de0c547884229808e002c0708229107e30e2114c00b01c20004004858d008e1e747ab9044835f20fc62c4047835e0484105800b01c2011c3bb8005156e0bf41b94121800a002c07080010012048441f830d1685048609081af8792011a090c00b000200240708005061a2d02070c203035e081c11480e1000200243ce883f02421c141888271170a08c43ef8b828453011c1e580470792011c3bb800506e62a2210ac51b0145038610380e1035f0004339800881c31e740d78705008e1ddc0708372814719bc05141ef808e1ddc07c821510c64eaa070c28701c106be00080090b1a011c3bb866f07d61f4c7ef40e1800a038441f81af226e2b720d7c1af01c3011c3bb800515120c44114405191560382005c00b04160142070c4530f35014615680470bbe002c0f787bf119a014400080090eee001415f90b1102a090487a887101c21a0a15fc1ef008e177c00587bf119a0a140288777000a2d045a38fd507a603e41838f2f026a04ec0a18e6316ba3dcc06585750a362d247e88b4a855b01440f780470bbe002c3df88cd050a00040048005055a059415f8eaf1eb20d8c0c242bf8d0619bc1e48c6a855b2d0c1e48b4083df0144000800916a207bc7788c7483df0004004800b035e322c29d918b032618bc15f903511ee10e462282ad216d039e0738636835f19b40234051840e002a009c5e708be383a005c00b002607bc10181af1572000404785d30b1a011c3df8203000a2adc3b18de9113a21c44398ab3048222ec1c487c91bb61d3c0ab8abd0cce4fec7d5809b287e0144179827c835f06bc195800106160022195c0010016004c0d781cb0012174c2c6804703de1efc10187630eee00144ce83111fda3dec10a80c70e1e10bc62f41af8026002c0f78005035e0c4400080470f7e080c638858d0b3e2d743b185df1ef62274832870f187219bc3cd838918d60f4c4408fab189107be000800903de0cb477881cb008e1d8c3df8777000a2a1448c891b151229f40bc83d315220cac07c432d83de000400480470ec61efc0028a8b157224bc4988add02ca462c403824107a6076c123824982f229f20f7c1ef29aa011c0e580010012174c3df8405049246b418dc3e31e910c2e0e585d30493011c3bb83e307a608520f7c0470f7e177c20481ef168625b489b8c6a83df0004004800503de0924023877707a61a2a124c0470f7e19942bb8b5d0a261d8c20287b90d92135c2ef896125d60c44701879b10ea1a7c91541ef88f62dba009c0130636))) (q (ReplayFast.packedGroup 6 0xec41d58f9b0236068c3c787e90fae26e4027814b0422150c0ff810d05ce284413c87e522d908fe0d1839105360f7c1ea876900023434004859701c208fc72988f1018a0e9c23d423f85360f7c2cb83d50ed203844af85df03461e3c3c887e913721f640a582d5075605be897821082ab058c00087fb1609046e0d1838d02c6000408d82250ff62b3208dc29b06060c84746823f1d8502e60aa8151017201240b7820d023508be3558e688237046c5bd87550392083c6578a888237046c14d820f01ca1c0421484231ca5046e0e483ad0b2e083c2148fab11e20de4289822f088a046c5d5422f85f62a5a0b7c049041a05bc11780d487371aa43558ba4857f05b48e58eb485431d5438c858d04af19bc26a422f84122d041b48b4e82df083c0b78209169e14dc542416f82de08245a0416f841e05bc1048a8482df082406285970ac6176c8e78543169e1d54135870d0e36243c0ab89bf22a2261412b8b4316961dc444340b982aa054415f816f039202e4117800500120e6c10581c9000211ec15083af1a3e0c2435589f123e2149469088170fee225c81e8495053a172c03993071a390a8623d81c902da0a821cdc00116e216845c7422f845e082c117829b12be165c2ef81c900022dc45c786ab0bae032c0f0881128b62dfc3b48a2f0b2e177c1a188cd0e5a39a43ca85ac86871e3c3c892191cce38ac1a18e46845f239c23d829b01ca0724000839b15fa1aac9df8817112e08bc4788e690a261e546ee84c6845f1e3c3c888cb0376393a05cc0b9039200242e98001092e08bc40e83ae892f0724000920916e102e60b78001092e082c2508b7f0ed202e2250c00128b623ac4088ddb149a2e3205cc0010416259c05c80ff0c0a2e4224bc16f03ce084414d895f0b2e079c00083d50ed2038424b839b0b2e0f5c05c893515fe08c457d85910cde146c10a876508be284c44584810f1e377224bc7950f2248bc26d867487af177c1bc87910b150e6e0e4914b07ae20441cd4493a92609721d9c6a90d5635d215fc15502a20afc1d9849288f7000423d44938002080c1058c5b1576287463e447b818a032c57e43b38b3e0a6c000820304162aec06283df08f6124c0008c790536167c1538abb018a316c2ed854307aa1da439680e10d5639a43ca86c1219e28941d986908927000455d8fab06f231dc63d8309042911ee000820304162aec4e189c70b3e1e1c3c780e1119606ec52785270a4a31dc1188c78857f00045a28b71057e480c5c942bf82de0a6c2cb82a7040e11ec15f88f100022a3406285970a86177c14d81d30ed21cb407085cd09262e3c3558e690d221b02249cfab06f213445c68b9114260852243c5970bbe181c0708785137111ee0008207151a0c2406285430bbe0a6c1ea87870f1e074c2e688cb0946055c0ed8817112e11ec5c785d7260911ee2a184b7007e379c10a8b9082df0a6c1ef415582a205bc0aa44779f8e23b470643d18d56131a0b7c16f041a0f42237c6ad1cd1111e35689f2888b072407981290fe21fcc48582410b4e4e921e8c16f00922df40b78bb10e36083c1328a9882df00040b78b96854b0004062820b160905be2cf80011a4e072414d92091b0205bc15382a523ca352a152c00104162c1406281c9241236042cf829b0ed203841e88e531c5a06ec8678e210f2a0d047348e49054a0ec471b43d186121e3c3c888cb037606e47278a4f1c4e39443ec8e391ba21b8c1a183b105aa0b5c08c8e7082df0004693820b160a360c38d826482ab0554106820916a105560008b970002080c640415182de05540a883d10392214407c43d199b2339407c415182de05542228151088e432c1e183d1251a3462226c01f222d111e0b78155088e0546222816f02aa054422683d11a7d11360e48ff301aa165c2ed88c10786346a0a8c16f02aa111467283c307a205446b2444b831e07248e88686888b05bc0aa8445031e000486584471a4a0f2c97d444782c60c2a222c15502de000469381511a9606841e58d828863055c18544118b3613e43f4430b83920f5c8a5881120a505560b781550eee03e41e8830a87af0fd4a2c430b8eee0c2c07c43af84162b7a1c1c54309410c2e1c185df0392000418583af07ea082c56f94a92296516468f88110b521aec0f081ed017a162c69043af86160e0c1eb83af045f08bc00443d78416072400083f522964354a2c85a311d620442d490510e924ccc3688ddb0cce2b3457f850115f50ebe1e583d70822072400083ae882300043fa914b1a82204452643d7a4422d4a1d7c7f52952350a1c1c0011a4e47941e58d4a8463297c0ba88bc82ab05bc1188383041a0552117c1c9160105560aa90cb16f505561188155041e08bc54b41558392482406a81c9219606541fa94a916a6452c2d18fa1174a22ec40885a903be41440ab874b117a05521c1c16f04620e0c1068b7c870705bc118820d07050eb690480d4870708c45b68bb108360f0c5c542318462000469290cb1a4d0bf64748d4285e7516ca34423185fa0bcc3e383910b3e0e0c1fa820b04610e0e0e4800121960fd4a5481ed1aea0de46bd42f38f8e0bca17ec7c705e60f6400082fd07ea08bc118820b17290bf617e83f51e910bce0008195172e167c6c185d903920ab438d820b160a0bcc4748ff71aee0de46be435d8bba0b14161858a8673) (q (ReplayFast.packedGroup 6 0x4fe4a2244db8002102426d823789a2089c23e41f980022ce431781f9046e151e1038bc4846f14e40008227180e17d41e380f9060e104c4378873117608dc0669221183908de0008c2f0a7e08dc9918c1c846f17ac37580aa83f318bc0008b3908121f1c55794d50622104c43788731176222c45690b917ae1bc460e81f9019a14fc61741f98bea17dc00089ad13521bac3798c2b1f6e50cc11b931d250a07e43d585471f991bce2f380aa8c5f000459c85dd17f218bc1038aaf0622104c43988bb115a1b9c617859700022ce45fc841310e622ec45686e7294a30ba373c7210dcd18be20483df07b21f1c00e8001167226b44d485dd178a063ca6a853901b617d431780ff18560e0460e866f214a146c22f8bd70d32448c18f94468c5f000459c818f17f2165461781850e721c84a6681670c5e3ab482788f70de61d22378c66f00fa149ca3846eb88ba08a424f46e782ce4402372d0a5197d1b3e0d48d428d7f176c2cb86be8513240c14446bf83523522345c04717de2cbc3458c0c86d7011c5f7836b0cf51af61b6836321e24062245c6bd0eaa1c647c1816509162eea35ecc131f4a31fa303d0cb16890fd65cb83f50c0d1ac61f98aec8d3b1d5485d469b800225445e1468b8e361a0e67785d523a919f62ea80f08a8b15145f34353978e0d4c619467380022a6c55083ed251119b60009335178919663368c0900020f8c32c90aa8cdb00043aa83eb08490dae3aa8e0d06d6172a32fd27f0ff221ca32cc8bb236652946184353a6fa2fea029c54311960d4c02988bd25661dc408091e68ca700041ed83990c7a18fc422808d178d193e38c83e90da918fe0008c33083a2f1231ec0011672211459d4639981a1d446054627959a2a348528afa8c47059412f4607972e2e549248b9285b70b6c2e545ff9876231465c45fb8002239c59245e38e32124a2f0c0090cf5172e2e883868b8b000455885c5155d17262ca818f206d10de00084368b8b2544047443795622abc43f8a9a85db1b74014821f05d910d621a843711a116fe38186488b7b110c7b645a38f6a51745e445a18b7e189a2c3c41716e10bb61768466838307040da858689e3302c606867b115e303a069cda709e2329a067c73d0aea0de2001c0cf0006034a2cdc57d0b8a1ed22bcc6bd0c7215e22b3cab1154620fc55245558e022ca229bd42d18290fae29b83e307d6302229bcbfd07e23052285c5250a422a9a281cbfd165e4a3460a450182fa18c227ed49f185913e624b92bc811b0fa4046447d98122ffc21285b908f9136e5928bb9178e13641f3875f129913663378bbc89af19bc55e44d1a4de2ff41f98c14898f2a940798c0e897b082c54d44b1839a2d8a250cc07155e112c60944978e3219ea225c1cd25ed10c62ed859711810ffe38c929087631754a2943af98f21a9c63f43ad8e1e4cf21c6c38d1aee0f946ac43a78a0a0e3463683e718f10e361f683f31a850d0e1a180f90d5630921a1c6a91c250cd66ab8ba5251a323a185c0c501962c52181c36f06da507217dc60b0c321afa0ccc75503310b9e00085d70bb235d20c1c0011afe03c40c18c7c80f305942e9824120d601e2168c001171e2dfc1038b4525360b2e27e890e855b3bcc63c42a98bba17a4019858b09462e442dd891522a1098618480a284bf174c7fc88b305ba206c48181e30b720e1a12dc5d90d4e031c130423f8cde06620ffc719172505466a387191a91052e0008c7f137e31a208dc0011576031c63c40b989da13ac2e488a2808f02e40a8829b0002011c11f80491a4e0f5408d81a30002052c0c28d2302ca068c1c88ea082971da42ef85970002068c14d8391294a2d4c62d8207055a2b7a08dc04900021e4414d83d50ed2068c1c8811b001206140b28e9d1b6a07fc3558c5b1a3e074c01f8d210da2093468e82070a6a2b7c28f8e988237012400081a307221e3c14d83d50bbe165c46589b902ae052c0a681ff0236316c1d5912f040e03ac0868adf0f9a348211fc15104b602e4023823f05360f7c06a81650346061439c825f1d6a08241858ebc84bf407469f425b847e054402380b905360f741ef84230412083c2cb85db04b6097c15484310b2e176c14d89850ee20ab691c94a68553432c574425f9a7e2baca52881504b9096e63283ff18cd08fe0a8829b08520f7a112d3f1114505560658e4e808f054405c804702aa035402481a307750556024829b07ba10a42cb84230536257c10788f11dae109c289926705960aa41dc80e11ca5011e0a880470171046e14d83d507be1da43c78791009f178c2a1829b054e1f5c02587d8808f013c14d83df0bbe0f543b4816303460e4408d8047119a3a840c2859712be23c439683f71dae081c0a181410b5a089495d8154808f046c023804e83ff0fd4225404785360f7c3c8878f03460e442ef83d50ed2058c68680090a86165c4af87e924321f5c4dc87a9029605343a6804b0fb21a6c95a8207008e18f40ff825f0de20d0a0ffc2a90669011e2a1831d05a204fc0aa804704b50556000830b1875046e02782ad0536165c2ca83df0bbe058c0008207190241cc50b94a50c5e032c40a88f71aee29349918d6e809f068c1c88155047e013c6868008809f0a6c1ea83df0ed2165c4af80e1009e394c76b82a91e35013e14d895f07aa0f7c3b4859701c21dcc1db85430bbe) (ReplayFast.packedGroup 6 0xe048d98c0480eb165419f8001277a064c7c490a10e9e1f2c10c870f00ee01d433381571196268460d89a30b3a14d405283e306fd02960ab8329064605c413987fd057202948aa41dd80ba07743c6c0010f1a208c40e8841953620969be8aa0904700045df937d17e51f3e18887cf2655207670187cf10e11e363bb8001040620341bd8aa915061754353878c901b0004188841310e221cc45d87cf166633bc5f947cf87260004292927324e21f3c4ca47f3a43a0a3c09741dd80ba1ddc20487c7000207743fd83c706861f6c9b7800107261dec38c87ff0baa1fcc3bf8a9b0b720fa497947ff8e321c3c0008409177e03c4a5588e68ff700043fc8de917722a8c188944c8ff3000443788711fc60e4c3f391a1275a30020eec7770002080c3f883c703a60d0c3ed81dd0fea2ccc541855f0fe64dba3fac7db08260004438887307261dec38c87e90fe62aac04785170f9d1fce1c98893000214949b887cf17cd1fc600087f11666523459647f180021fc46f48e0315451fc6000887110e622ec3f88aa3180214948d987cf18091fc6438839310e647cc9de87e9839e03c22fdc4090bf51f9e5df91f317711f7e3548307249e3fc42d592ec8fb700041838311153d1cee39d8aa08faf0004206841307da0c4455847cf8d4e4db23e4c4af021d1e362ca920c87730ee45194783a802023a39dc213011d1c5e0e686628a171c6c89044bd8da2147c3c143b18d4e0ec202ec05d0406142c3df8001097a0f241e980f90e2e2f1c3888bb88e2f0174105850b0792102400087bf09a20f4c07c850d045a3022286c3070002527c96b840f15461b24368886f10e2300c271914f11261e8407585a90b6a14349828c00897b142c3c7805d0b3e000425e83cb01f21c5c5db820b00022a6c93f83d190e221cc44988bb1c1a376c5e18bbd19aa110c21c8bbf0a4a03241e8471780ba082c28583cb01f21efc3c3805d00021c5c5fd8ab1060e104c4388873112622ec39d475d8a3e1b2a39dc307000226d44d89095278e383460f85ab0b6e30c41189305184d1c5e28583cb01f20fb418389468e2b0c1c1f680011542534496b840f17ea1b24437887109c6453c44987a101d616a42da850d260a2fca25ec50b0f7e01740008715178e2ee491d83e7122e21e4205831109791c561058001266a30242258ab08d0b0004a03883f179919ae0008bed13ae2a82285c00100ba10243e3850b04062f141058aaf062219ac1e380f907d24bcc84a944d0b5616dc60e886f10e23f8c4499411260a03cc6129435185519ae188840907be18be209886f10b60fa40ca92f306fe071c191828f080225ea285c001180e080c5e2820b039a4bdc55744b5840e2aba076c51f27e5017602e862f0f861e343c787910f261efc07683cb01f20c1c1e480010bee17d410380e5082621c44398893096a1c5c3eb843921ea19bc60b8aa70d56142c88544b5860e104c43a903d10e622ec43888930b2a000425a86ab0cd62ac42928a6e8cd71aac920874f0cce4a1424d8aab0872149488544b588121c7c28241ef98122ffc5358c02828f165ca5240ed80ba18bc3e1878d0f1e1e443c387930f7e17dc2fa82070df6030429280ed07a603e4072875c81db1bec06085250622104c43988ad117621bc271905700021c0c46589b902ae1ea40a681470e7643d40d291010e9a1bac33386690cd64a1425a868503de48ec4d789b317f630b438a932701da1f6a0f7cc091bca300a060c0010812141441f8c00806b1294188841310e622b445d88711126149400089ab134e16543e594a520ca3e248508035185e19a433587130a9e01d42e7815b1f7a130c06081ee8f1b00042fb85f50be2081c5578311082621cc44588ad0de2307420988730b2a0004a529065185e199c29f92850f1a179c61547c38002102459c8b330f221efc3d183c9079603e4355820701ca1c041c88e4e8f47000459d883f165918be02e87a30f1e1efc114877107920f2c07c83070002104c4398875115a18bc81e88cb02ae511487a8bbf178e199c26c86ab24824a145e042298f7e08a23d1c00116722f143cec22701191e3643988bb10de000405593230dd630723c2c5250ebb1aac53741f98cde0c9479c405d83f21e3c3df805d0f0a0f241e9875d01f1004e337853f00251d7600082070eba0c1c3b58001259a20fc5dc47858002081c1148771079603e4183841310e622b431787e51196055ca22877989b243d2317c8ad117600043178bb71c1a2f0a3b8c0010de61daea0b8bc68de7000441f841d177108a60008b3b266a2c9202ec1f900ba0f4c07c83c90f7e00042fb85f50eba1bec182841310e6222c45682290de21ca2114c41310e622ec4378001019a1bac38f8c310a7e08a494286f318591d760008b3b0e8b2cb4388c30724d501760fc87bf090e16543c787110e2e232c0ab805d0e77000437d91370e53307c41f8bfe8e2f16540008703079603e4183841310e622ec3a5870d226e306c3908bf08e07165437d8311082621cc45d87030e091c460008711060e0c4454f83cb0df51c463f2841310e61c7c382470d954238340474705915a22ec0008bfb0dce30c2381c001107e1d2c5f6872118091bee0008ab1107e2a8a243c00116561efc59d8a83062217dc41f8413165a21cc1e588bb1c1a376c59b8b31090e4372317c001259a)))) (q (q (ReplayFast.packedGroup 6 0x240c45888bb0aa21d2421c86670cde126c5c642638eee0e644ad83db0cce19c45308b5881bb10a402e85f701ba0d941b188cb0af2098a144c58d051115e61b283631196002480e91b10fc20bd62bc82f48fc3080c16b857915d90b5e2ec88e905ae15e61e3885285af1c642c685d918d2350c0e4855f0e96186c34f88ed087209043f084ec81bb17c42fa85f708521ddc3e3805d01ba2a941318543065e0b5c5fe876f078e003435483090fd62cbc108877903a6100c16a8c0b1f363c5c1c085788fd7263443142d7954a0b5c2968b2f0ef2302c1c0857fa94a18ac606452da34221ea16bc81f10420e4c91091f31816033460642638cf6125c2c685d104c60f1c5fe86030513241c48188b1117615443a484390cce19bc24d8c0a84c7214c33d41158cf6174424b826281bb17642f885f50bee10a43bb87c700ba037408a8009065e15fc108828905aa2bb4474877e85ab04bc16b82d50a590a262ec875b0512171e2ec88e90b8e1c3c7dc895b120619bca528733971e03345c645c78bb223a44658157219a205491088511bcd15fe08a80090eee080c1fe902b02fa1c3c399872b038a46a42c2819b032e15fc2e3893506be2bb22e3c5d90eee23a42e383c7001a09944e189748b8f0f6c16282c3143e350c53287eb09dd15fe4ad86670cde127c2708c76822b407442983c710ba0b0c16283c70e3216342ec88e9022a2dfc5c78fb9248e13b208ac5d911d20b0c16283c70e32163410191b11a8631a41ae84ed09de07246a284390946147c2a8890b115103762ec85f10bea17dc21487770f8e017443b83c701ba002408a8aed0eb615fc144ca8d294a0a24428457fa05605f4387836f235215fc4ad41158bb223a408a877f0b8e1c3c1b7895b0cce19c41409355019a32fa2e3c8cb02ae171a3bfcb7f1a861de40668d408b8f1764474875b219a205440d89090efe1a7c42c866721ea48846f341158bb223a4101902b02fa1c3c1b781c52352062c2bf895b0e92350c63488eb11da03340e48fe3048235040f481e10a4e0454789457f8cce19c43378281093e32f206ec05d08521ddc3e385f70bea17c443b83c710ba017421487770f8e40742fb85f50be221dc1e382f50bb223a41e382030e3216348d88a1f1442350c63481c90abe0a2c30d869f02ae10e40e284e909da171c06e857e90ef17643bb800d07b61aa43b7884d0a860cbc0708275127224d44348a8d042216540e9812f0b9a1b6ca40920d07721c3c416834890d324d4431d02b02fa1ccc395835e909b2134006485da3622bb217ac71905ea2dfa426c84d0011214e426800c891f0a0413c848f0cba3db2428d4a5102a4332426c6a90abd137e3548309018a3c5c71c84df0d85210e0e4875505e62a2c6578b5e8d7b059446a431d9456002205dc0bb063a1af4465836506de4aea404d11701d629223efc193042506260c48afe8ef3149c03e8df88427059491f8df683bb2e3c4748a8c80eb0c8471f405d80ba01d40ee87df0ef2082c00082130ffa01d43ef805d0eee10240ee877904261fe41ec42138fbe01d4204805d0eee1f1c0ee877907be036c00e83d904b214e4105800112fa2edc592871b0b2a1d2c4768fc70726084c3bd8bc30d3e03fc2768bc108863dec5de907904991de610580010ef220241e387f9108302941838b289013082c3ce81708ef300043bc83c7176a0c1c10c47798002082c5928bb91bd20004438887307264ef45e180cd0ef11f7e02e807503ba1bc400088230f96082c3ef87fda6fa2caa3efc6a70baa064c98147cb8d4e17540008bb70e3648342ca87ca877f04041df46f18de21ddc1e3800106861f7c10587f9166617541f4819525dd1fe61cc808c8fcf175498147df878e00045df8bb50baa157c1838bc30f061f2e1058b248f071654906870f1196055c40446f1856e1fe49cd42b780022ee494587e683bb081c03ac05d0eee10243e381dd00ea0adc194c001108200740008311082621bc4388873072622ec0fe86f10e361dec3a486670dc21e0c942837f06511e0e000937d09b11bc6188841310de00045db8bf707d24bcc2a1875d038e00fc5fa437f8a6a4e4a194cbc3155a30a215bc05d0eee10243e3807507b20f7c1018001056e2a845418fc50fe6023a15bc05d0eee10243e381dd00ea0f641ef820300020c441c8841310e622ec0c6832916562cdc38d9063243a1d24593812f0cce0adc15a8280865322ec2ee80010b2a051c6f88bf680eb077402e807506520f1c198c7db0433000420988731176376c8d9833107d20862198c00106fe03345f0833117790dfe0008be717860cc60ca87de865301d40ee805d0eee10243e3800104e62a6c15cc7e3154509ce000831104e62ee484a83e9289a2ffc43794350eba300a139cde910e221cc1c993bd1176376c00087e304332f0c0668bbc80eb07742ee805d0eee10243e38001040601d43b783c70806074c4ff87db220602942ca8273153e1aa47bd88090abe0862052c00116521aa4209855f014909ce1e387db0002165420988731176222c45686f11f121c3c38c8331101242dc0ab8667119603dc60d407580ba0774101800102e2165403a8aa307c652d49ea86d50433055c3c1417180022cb46f493d5014b21cc59b88bb019a376c59840758002380c437887110e6216c1c988bb111622b4378807517fe) (q (ReplayFast.packedGroup 6 0x485c42c866720b61d24a0788eb05263f8c1f081eb18f1037622880dc8553176447482a9102a240c0ef905303921df438d8c5a8553215445d922105d207d468f871b26660d343a482a9197d0ba668e871b26660d343a48cbd0553088c87541f58fca4f241bf4123a4c21ce478c8dfd02463d4a0f9c19b032e0376085802e816f2fe41008b3880f3017421480dd00f2304c3c887bf079202dc1058503040e2eea09dcc0f14d6302a05bc3d3154a02dc33d94032146055c1b18b2f027607440668c0a816f0f4c0068aa5079214fc2c680b7165e2ff460a875f0bd20fac0c988130c0220cc48889130cce302c45b903d250a167422e8537093e183429a8c0c83a32a940068c0d01ca0324675413b8a4e19bc03e87dd1bb502de5528bfd182a1d7c1018bbb09a24b4c419866718164a140f68c0e80f30374214805d00f20d941b188cb001202dc09d820b040e05fc1e48b7f221a31a20bfcb95221a31fa09dc0b700f20d941b188cb001210a402e820b02761efc103817f172e4434640417f8396174c35e815598962d1209dc0b700f20d941b188cb00120374214805d172a443405dc20718fd02de02e8429016e0f4c00683c90f7e01e41b28363119600242e9858d01762bb46a580c50276080c3ef8b7e82772bb42a98c688177017421480b707a600343df807906ca0d8c46580090ba6072c05d82030bee0bd2073cb9705d22a3205dc5d30b1a084400683890176312c35b40bb990230ec3af83f108f102de03c836506c6232c00480dd08520174260858d039602dc101838918fe33148d091c7206502de2e9857880f310a402e80e700f217d42f8820b040e02dc3df83c91a9631a45bf910d2636002205bc0e70852037403c8207041617c42fa805d0f8e352463f8b950ede0f1c886800d001202dc0668d750d860ecc5178154816f0f1c0068d6d214a331405b8d750766148499040b794a6295c05d407981ce10a402e83990bee17d42f8820b040e05fc3c887870f7e0f4c00680790012500c1b6813b019a28bc3ec89f5016e1d3209dc13b118206a4640413b972e2e345a2875f07e616444194079840e082c0e5853f0ba601e409d910d02ca32040ef85e90ebe204427188830966128c8308c7a8277174c2c6853f040e082c0e58399172e2d143af82d125a60aa4333813b10b101e62c68079221a2e5c96c8b8c82ff039c103820b0be217d406e842900ba31fc5ca910d1182002203cc58d03960e645a28c8118ee05942f4875f1066192c6ed83a700f223b2073c0dd0852017407385970bb60cbc0bf85f703a21e443c383c907a6428c91c8aed001a1e143bf41d194a61f1c5818d490ede0f1c91c800d04ea0b54431821082ff039c2ed85970a8610a402e83990bee14243c787910f0e1efc1e990a30f12500c91c800d04220db40bf87d9043e27d4266874d00661824308861903ea07dc0f985ad03a21d0c95f45098bee072c07385db0b2e0374214805d1606142430d8b950ef21a366b694a5019a20548f88d748c37080c8d08c7e8a13207c4108241244247c46b680cd1ae9039e214805d001216342e985090bee13043df83c907a6352c576800d018a154c634820316fe05943bc81db1a82205416e80e721e9154e0e481e1102220547f1905711761a343a78ddb1a8a199c9428d40898317dc2e9858d01ba10a402e8b031a920f1c00680c509821f7c5ca44c1878e0034062820318fe07240ca81e1102220547f188bb1fee1d3c8198ddb1af6199c66284c11ad9142600485d301ba10a402e81cb0bee17d42f8861b0f221efc1e9800d0aa60bd617a81cb0ba614fc5cb8a8d0bd21d7c07d8811102a138c44188bb09661e7c2518ddb17221b242848b8c8aa700340e585d30a7e080c2a98c81157617a43af80fb102220542718883117612cc3cf84a31bb631ec364850918ed154e00681cb0ba616343f081570aa6077c072847b1022393ca2d86ab0a091f860e2818b20421ade582843d01f5154e2e9815722b2077c21c881505ba154a30dc1cb0ba6163402e8b030c362e540b2877903be35b440a82dd26b643d230dc5d30b1a080c63f801f2352468441088bb1bb61d3c94b8d6c803f072c00f42ab855603ea2bccb9505eb0594436424ba31a205200fc157003e468206ec42900ba0374125836506c6232c2bc836506c6232c004820b203a0bd2218cebb1169092e06e84290eee1f1c02e824b0af2082c1038b2f177610c45fe83c7001a1aa430d8c0d0d86499428b80f5181d186e2ed8597131a26440668c0b214a02ec5e7457980ba10a406e867b0abe186c34f86a70d5210e460686b700190bfe7f180bd1011098e247922e8497098c00485db0b2e150c06e84290eee1f1c02e85f70416081c2bc824b060609e417f876f078e28bc00686c30fb20edc32ec0f507710bfe2ca85d918d2350c36386a70cb909e65a28b8f16fe072417f8940849715e42ec8777019a1f842ca8279078e0034354824b0cbb055c465870f2419092e2ca85d90d8e31dc33790f5102a240c829824a84f303342ed859707b635048528cb9063e08d495d828104f248bc32e85bc8fc31ddc12c80cd096e259c5bf87330ede0f1c33780ff001a2e44354851b1e9e3d4436d92f48af351a47f185db0b2e46840828b4484c71c642c685d901ba10a402e85f7041640741318b7f078e0034354877b120e) (ReplayFast.packedGroup 6 0x74411883d70275034e81088c328b615ac26388eb1bb61d3c9838c0a80db2fbc9a0867a807310a402e800f0b3e01e45f787c707b2304c00e82030e362eec1058aa5007217dc0368c0d0a4a49cc47e89031fc6415c45d922126ee1d246058667093e4a1422e9171181d01b62ed820b17de304c38d859f131a26440bd80d318161f94221837f117a4acc4778499047605d4085806c81a7150c552898d1322149c33792210e92228448188eb110e2a9460784c7293227bc9c44039801e017421487c700f2080c5dd820b154a2fbc609871b0cf617442fb85f1051249cc2e5877b181a16e42da869f0072302c05a9435181d02d628f890b11d64ddc08f87488073149c3378ffb0e9210e447584e9121612ac607400f885201e402e80470f7e0f7c01c820b001e34945ca859502c617dc1038c7f20e6285c17f8804801f017403c8429008e1efc01c820b07b20f7c00e80530b2e176c8e785f7040e003c5a2806b8342316a007c5d90392003c035871b03422e3c907927316b223f44838903063e3f8c40c88bb03c24ddc242406b839217645b88d1f0b2a1a9c363815711961c3c3bd88fd120e240c7f188191176445c0f0907701d602f49748cb2801f165c2b185d902220a6c25b80ff01b601ac38d81a112ca25a45c880a7171a07d400788bc814f1c6c0e485d90cde146c3a4922111d623b440a89030c1e07843be816902ba139a035c4b7141228345b88d210b2a063c363815702b205844659181117a1c3c47785bd1a3a19bc28d845f27ea396c053912280ab1b2437a403980f210a406e80390721014e93080090dde0da45b8403981ba01e421480470f7e0f6400e805d0b3e080c01c8d25160631fc0e492090012150c2ed85f7036e06ec465918108222614477873f0386014c1c18d75242e149406389f11c8a386c6bd8341254a034c7144053a302150c5298a5702f622f42de84711ada35ec23985270cde03cc0358e78807301e421480470f7e0f6410180dd07be007402e805315be24e449a8abb0e3607242f881bb06d200242a18411130a1cfc0e1803915fa49cc47e89031fc622ec3a490e90cde0f8457d828f281e4d1c1df403988ba460421c8543126a24e40bd88bd08e22bec01c8afe80a701e421480470f7e0f6406e801d00ba17dc2f881b7037603dc1b480090a86261439f81c306d200244c2873f0dfe232c47792e1082246041fe85430e361764101859f11d2015463c819b242e072408e940f254a3f349a38d710202014c28f80f30b9a128c05a8e7b1cf2065408fc6e1114d04765238d671b4e149c3378edb06823d0202ac369001246042a1871b0bb205ec45e85bd08e211cc0cb805500d609041c9860f0ef61df40b4815d0d4a1a842dc81e1017e047451c8a351ad21f5428f86690a1e39e208ec5270cde38140898e7881ef06ec2ec88e91a3e03dc2a188cb2302261445e870f08721cfc68e81c30a4e19bc2c8845d1fb103de1018c5b0392176493087390012047407b9285275e4c7207bc73924c217644748d1f0406316c5078a0b0b3e348428f80f3023e39f433380f7093e1b6c305861908da042c087411d9a3a149c3378e0b0e923dc4476868104ee0904795811d03c1066e0e485d911d2183c0ef881f11da20543a493772442199c7fb8d67250a35c20cbc81f11da1d249bb866f18ee35a40e48ff6823f4984004874911d623b44f783930b95037603c8429008e1efc1ec801d00ba037408f8d25172a2c0c0b185f70bea17c43bc8d6d02460e040054123a4c21ce40c28e9e823f047c56f81a11519047e00e87bf0bee08440e985d911d2047c0d0871b06d22e3c0048543007e2e4428f8f5311de048c0ab9181117a16f44fb8b8c82473d4c6fc8e990c1e156c4768f4b03ea1d2423f8b8c823f17644748d1f16e240743bc8009055234744b788ec81bb01e421480470f7e0f6400e805d0b3e080c06e8d2514ae294c5818c7f0392482400485db0bee002c0bd8197023e4acc47781572302071422781f280172c0c1c1800b1ae9047e2ed81c90246205445081df03b6169c05e81970336376408f8e98833705ec5298a5702ea156c27584af09564c5c6bd8d6d0a3e2b4a0cbc5430b3e232c3f2938b036235b430b852713ed048e45d922103ea35b206ec05d00f210a402387bf07b2080c2cf83df0bee17c409182c50582088c56f8939126a2aec1b481c900120a4c0ab88cb230210440e28983256623bc323819b032e1a9c06e8afc85271c6c2ec860f03be23b440d8749121219bc9398afb03ea2bf2111c3df07b20b0c11183fd0582176402382030b3e23a417481571196460420881c525c24acc47786470336065c06e8d1f1d0e149c28f8d671ae2503c14982df0f5d0ba62ec88e9056a0b0c16082c505ea316c63c871b06ba183c63d88ed0a3e4ccc76782e91ea10bd62ec88e90392077c40a881b10aa22ec910890905521c6c999834d0e921dec37682e99c9a0ed478042a99a3e07d468e4223a4c21ce46fe8f53023e3942091c2030b3e048c56f8939126a2aec38d8369039200241118157119646040e292b311de191c0cd819701ba2bf490b927310b2240c333937e84471c6c2ec860f03be23b440a8749266621543338acd069a088c140412382460ff42ec82030b3e23a415481571196460420881c50e1e4b8495988ef0c8e062c0cd819701ba))) (q (ReplayFast.packedGroup 6 0x35b430b866f0a4e396a00fc0750852012c3df8d4907b6080c0e584290f7e2c0c63f801f1aea10f48f8401f88521efc63f8061003e0022030c5dd08521efc81580cd0e1e35b46ef9210803f003c21487bf18fe2c0c0da81bf0bee167c0308a5314ae0b2416286b90d6a2f2400f85270a3e35b486c8d7a803f007c04d8cc50ce20c3c77780e91e4d007e6b6866f003e0cdc6624061801e10a43df8c7f160606fc2fb85dd054a02f42c584ef1af612bc28f80f300c239ca152c05f1605012e214800f0f8e1e441e483d30406012a092c0c51005012e3e390a30012174c006812501ca17dc152804b15fa2c141d282cb22290a963c2814b9a8631e41558d76824b1f1c85180090ba60034039814b160a352c64082a5061203ec40b87f7024a04b407580f30a4e35f47db8d6e8297003485180090ba6052c1d282d798962aea0a5c0c5029631a40e4878b036d052e3af80fb1022138c77687a080eb082c2148777001e052c1e3820300ea00043ed82d70662039436183430822026c1908e3f089e176c81583651e2d113e07886c517cd104628083408663052c1e38203066201d21a0c001076a023c84a8c1a85af1f6c0fe407588521ddc0a58203078e167c007800d0d520d0407286c305ae01d433d83f30bb605f406c8ad680eb167c00485db120205f40d792c50ef611d4483881900e90b5e072800d0d52163438c877b120e240c40c88b11176469403a844f0c7101d63bb86c3001a11ec16b809b1fd201d21a0c14b078e10a400686a90406003c2ee841108a219ec81580cd0e1e0d0460544518bba1aa421481af00121dec06689071206206445d89ed05ad104600686a90b1a1c643bd8903117646942088c0b089f026c8198bce8823152c42642d795f6097463b414b8406052c16b87fa86a34604318848d06a10b5e0a584290eee1f1c16b827307090b5e0a584290eee1f1c3f182730749052e214877707b6052c5fe887b08520b5c30f8c0c85af10a4552800f00e6177416b902b02fa03348c0870f181610e42c8866f0a4e333c24442d78bba1d6c21484970cf614fc2c685d10b9623f4483890308b222c4251855108720b3429a91a51815052e10184290eee0b5c20880090bb606bc1ff814a88231c643bb84110297046c0a544118e320ffe1ff84e105f90b5e2ec84290b3e003c2ee81af0bee06fc0da82d70012150c06681770c2e074420883fe83a30e0463485910cde0742208c4110a4e110e0cd8d408823066c4fb8d4085e3176433791a505e22054481843920150b5e2fb842907fe46c416b43ff874a066c1c243f3981a00343c28aa485fb00042ec82fc859b13a416684ea87e3312c5dd43bf947a00044cc43b598fa00045e143a595da000455143859576000454d438198ee00045de40a195f6000455340119202150c050809d232e018c008437f97f62cec0c2820086eb2db47cf8ce680431b24010434d99124a346a843418b2219bc9c8432384ba11aca1c431d95064b0459942ff8142150c2cb817714ca02740318617232e0dbc1b688ca85eb2bdc9468ac485d31aa496442a9972e2e545c78b9106e62e5c5ca8b8f171a2e4c53b8b90852731e49468d4285131d6c29f85d10b960a2434f93d911f90a263ad853f0ba21c642e58bdf2272241a143d45b1a8909e63aa8b91097a24a446b4261951a2e5c5c68b9126f6098213bcddf11b508c682c8b95171a2dfc0ff8b930eb619bc4f2422581ee2eaa111c755022d07d60049261297107ce13c8b8f03fe11a49df41e98bb200240ff853f269e12ec22c41d58eb6176400481ff0a7e16349cb8386836f06dc0f041d18eb613520e1c5f70f0906de0ed85d3063906c619785d911d225ac4b38b7f171e1ccc3ad81770cde164429384d50e1e48bc465882d0872055c86688151116120422e845f172233b439e407b822a176c815852d0e1e207c410839323e630340668ddf1815017e0ca81c90bd614fc2e9858d03c220447f18c3503d23fdc22e80eb248635ea00fca5514a24684410885f1176207c7e388670482209c1f78195039217ac29f85d30b1a01ec2b8801f03c2077c05f815f00be15443a384390cce19bc9fd8d6c80bf1c3c38e871306ea0c8c1c283a500be19543b0419ba34213847f1871928d200220bdc25d26be50e20b0c309140d05666198bc502ab4a34603413b8abe2e4a08fc48108be2e4208ecf851b8a5102085c3ff0b9503de3af811681a705545bf4079850e2e52025c04b160901762a1822480971ac455d403997120fcc5a7400f80ba01e4214800f17de00e4597804b0f7e00741ef83d918261c6c2ca85f71f8a19ec07b82071776042c60580d30b2a07d445e88f502ae4aa2085c71b131a2644337874911da23cc1c98fd724e61dec606869f01b603fc2768c0f08724e8a07bc7bf18262fbc5978fc50cf617c42fa85f7154a08440e9913718160e0460688e10d4e14941c88f5081a74bfc606404b8be217d42fb805d0852003c60a8039165e01e45f787c70f1e1e443c380d30796003406e854319aa1c2c0ea804b01ee2a94103931b177503de89b878518161f9460640dd8b2a178406e85e1030a105c3908eb11d5a1b8c90a40dd8b52195a069cb2f00db30545f7855917f900e62cf805d085201e4007898d132200e43c787910f0e1e4c3df8c15041621ec03688cb0376034c5fe83cb2472) (q (ReplayFast.packedGroup 6 0x8140ab821f076e036431888cb07721cac6768fb0815f10a400783c7001a1efc0e48073019a02bc05891351ad902c63548044815f201c850409788520f1c00683990392079c2f58b950d5207cc21483c7001a2e543548967001e050409984350be201cc25b8097008a03fc39988891722164433793ec812f12dc0068b950d5217644b28139028207fc004877b0a7e163447e890712060a2c45888bb02d6154421c8bd10b86128c05c88830c4a1d5c3ac91a50d5e19a43a3409380661efc0e48429003e003c03980930b2a063c0208009012e0b9c8c48157208e232a04bc4290be217d40078073012607240c7804100121efc066809700e6066c89a8d40812710a43df8092812f23046a44093972a066c5bf4033839210a400f800f00e61f1c023879107920f4c0068075027e050409c80930b2a063c02080092806055c1b681a7040a201440389f51fc6090401991f5277e0e32049c4290f8e011c1e481e701a62e5a03ac42903ce007c10840458bb228a2020c58f205a0594a32401f80ea01143bb800f08521efc020801f01060f2c07c87910126082c10183848127000408880e504062efc35580c925861e5c727401f808201143df87910f1e1ddc03a8001003e003c1058097079603e43ed80e501262ac41f6840b10e622ec38688cb02ea0602049c09303864d82049c00100e60fb4a03809317a6333404d866f182d025e214820b008a1efc03a8001001e134404b8ab115461a1494d809b12224884050409780020c442058873266a30249108de3183e026c5ec4093860e1494064840f012e04b2020c0450f7e1e3c3bb80750002007c2cf84290416010404183cb01f202c410193a107a20e12041c00104062ee441f8bc68083082c02287bf0f261e1c3c8878f0eee01d4000801f0b3e003c04183cb0fb603e4020809315622aac1f68268808314ac0204093800201cc04993a110e621d445d87f70372232c0578e0d185102be28f826e8107082c02287bf00ea1bec03a801f008a1efc1058083000210a426883d50f1e167c0078311081e21bc3ae808907ae0d740df81b9058e3a3478c83471d85022600084fd1805020e000866b17f5011603a8001003e10a41ef83d90f8e080c0228bc50416020c5574045808a007c03a820b0f19011600f842907b21f1c10183df00ea00041058045155e2f14041c3110c5d0116105801f0852080c03a8001001e01141c28bb706221c6c04184d90485020e000809b20c62eca022c20b0bba007c21487c7003a0f641ef80750b3e003c2fb81bf0372037c04184ab06ba0b342198045015e1ce404480e30e363c62044c09b0112086c084810101ae510c2e640838416037c0df800100961ce4041837b20c63c6418a8a9c810706fc00080730106026c071871b20c63d4c28f8bd481c700045e58bf70e32418a041c00101061c6c7a985270a3e3062041cbf117ea2fdc293808281bf000418888248163080c5db409380022fd4a688bfa80eb082c00f8429001e01d43c787bf008e024c5528c0d0a4a2fbc2fb81bf0372232c33d87211ea5024e03a87bf0852007c0238c15154a2fbc3c987870f22167c007807301260f2c00683090bee21ec02084c7181e03b428f9318812721ec3df8c15239a2ff203ac01f0852003c03983df07b21f1c10180750126304c5818c7f1aea07244f880c70a4a47c46bd88170fee1254093830101d6100436e92a68127024c5f78c0d0e3649cc9078903179e22ec04d89ed1815024e3e38203011600242ed81b50372261439f83508117022c57e8adf05ca49ca045c58d0116316c08d816d04bd022e19d905f1a3d01d600f842907b21f1c101801d0b3e003c2ee80751a4a304c52b8c7f0392482400489010372022a03ac5dd003e10a41ec87c7003a0f7c2cf800f00ea26445f7871b0bee06e404984ab059a10e402280af0cf616342e884770aa1024e007842900ea007c5f7871b0f8e06fc2fb8aa5181e012c28f87391ea501d62ee801f08521f1c00e83d907be167c00781b900ea24e456f8369011e2404045c0af009501d600781b90bee1774214820300ea026c049808b0a9a22f4930873900120da45058cb302020c3c058835d1b7a00fa058cc5b1a42147c0798dc71cfa1f242e64075801e06e42fb85d90bba10a43e382030b3e01d425582cd086610e402280af24c200241b488851a3902be2a18801201e188439f88fb020101d6039804b24c200241b48d2118b6347428f81c905e1012e0dc854310024604309873f2466070200fc20b003e01d42cf804b07920f4c07c82030fb61efc3c88001085202bc07280b10bee1e149b08bbf074e1432058c00115622a8ca4f8a9a815f1f6c3df87930f0e1e440008429001e17dc02080a309a2017c2868ab0814700045e38bb901622f02020d12d09560f5c274804101be02bc39280e280c32f1c5e080a31779017e00084d10a1a30249c18c2c8097007c00080750096080c5e2404b803e000403a8aaf062210a43e3800f037e012c1e393cb180d012e0008aaf06220f6c1f49095183a100404d903e803f082c03a8429003e304c3df83c904062ff41f88c14803f01d4214804b0f7e2c0c00f83c7001a031402f83b301ca35d436185252621017e03a842900961efc581801f040631fc1e3800d018a1dbc2cf800f0bba17dc0da805f0012150c06681772472) (ReplayFast.packedGroup 6 0x27c1c240258066007c0058001164a0094541831100461efc59c842900560f7c595871b03ae1fcc59b402b8016000400f8033164a00940e980230ede2a0c18887bf16720f1c59486a90abe2cdc2cb85db065e038402e82d5014a0c72012c00b003e000454180230f7e2ce421483d9165a0c4400083e327aa102c59b887110e60e4c91091f3166203345994023804a081c005806708521f1c3bb8023079603e41838053004a1e4c3c387910f1e000400f800f072200ac465871f06fe30c2015c777079603e40e98f81008645b40c287a90056061c0ce859d0fca013c1d580950771008e01182070049008e0058429001e01cc033859500461bea033c053004a10a43e387770016007c24387c280a7009410384290f8e1ddc1e980f90792002c00f800f00e600040298b3b156216540114053860e1c7c0008744804b10a43e3877700160004019801f178e2c943b883cb01f20c1c000871f1649008e00083eb2762064c856400b806610a40058bbb040e002c214802318261efc60a87930f0e1e443c780331776007c597800f00e60094029859719aa232c0ab916d0fca12441c183f3079606945fe88050ebe138c259879f0656303a029cb2f17de1efc60a85f701b90096214800b0046304c3df801f165e003c03983c9182a2ff440991a31221002e0118033003e10a4007800b008e1efc63f83df07b21efc5ca8d2502c601cc0d288071f8e1fcc8258d7e8017002c10380530f7e10a40198c81003e002c01283c918d21e441e9800d00ce00240e7865a80cf072c29f85d302ca008440888a903ca078c31b8c79017a10e429c84ec80431d7c2f484e3110612cc3cf84a3004231ea029c0330046002c21480ba804b10a4012400b80a6165c00583c90f7e1e4c0338429012e2c140d48aec812f014c214800b07a60034a01815700ce003c03980c5231d014e033800900160f4c1e48429001e01cc02990a915d9014e214800d001e01cc062819300c9002e03380230852003c0398b030f8e014c0e58d49078e1dbc00680c50326448489b80650e1e35b400488cb245e167406684910bb60d8c005405388522c0c00780530012165c2ed91370d19019e011801f0852003c0398b950f1e1efc1e483d3001a025c004940302ae2a34062830900ce334c2eb85271bcd025e00685d300cf039c5bf40658b1e0594a3281da80a701cc0c980408047007c214800f00e6008c59780530a162fba029c0330852008c5dd8207006610a40118bbb003e1ddc3e3800f154a014c1e3840303a6003435483090abe17842cb85db065e017416a8f1f1e1e3c5c1bb839504da3baa029c4290046007c5978bfd00a6165c2ed8063019a15fa031caa500ca2cba029c42900462ff43ad801f165e125c33d85d121a60e1a011c4290eee00cc00f802307be0f643bb87c700c6014c3f9806a80a71ddc02940638eee1f1c5a287f300a5008e21487770f8e00cc011806700c6025c1e3876f001a1b0c35480af0012165c2ed8303145e081c2ed85430d5210a40078c790196190409f93bf040a071c32e409780c6019c01184290066003c1038777075e31a463c80af23e600244838903103222ec86681570c62232c04c870f20ee30ea033c023085200cc007807300c6019c1e38207001a1aa40578009019a44d41c040678046081c21480630bba00cc6348f9f0012165c0824063804610a4019801f004b081c5a2402388521ddc3e3801f00460f1c00686a900c61b0c23d80e51b5e009405780090bb60cbc10881d3025e17dca4083b880c710a401183c7001a1aa43bb87c7003e003c2ee8097015e00242cb8901019a459404e806300ce3f4c3d6816e815f1c6421840978bba10a401183c7001a1aa43bb87c70ede00cc00f8b45151a074c18480c5012e1aa409d40238852007c0118025203a00242ed8597085202bc5768afd0173529431540af8bb6165c21485c705f900962ec81dc804710a43bb83db0f8e007c00785dd015e40740048597120203340bb809d0046009403180671fa61e9c3d587410e7e1f0426584ad28ba17dc15d84ee815f10a454684290eee1f1c0d88b7f03961d6c2ee85d90eee07fc00482310c0614fc2c6859d0a6a241c26a88b10cce26fc2a880bd087213ac29484a31722179c2dd4097865e0b542cb923900ba38fa019c0330f3a025c3df80330002007c59c87fd003e025c3df803303ce17ec0078001027e2ce405783c716520c1c35480b916661b0c93c85210a2e2cc42988b34817300041e38840815f007c9d38032812f00cc0f38429001e01cc3e38777012e17243e98770812f10a43e3801f0066079c11440938d4e1f9a044d4d1185501d60008aab06220222032d137181500ce00f842900662cbc0f3800f00e608447a386710cde2f3c04c8c0a8067003c214801f03ce00cc3df807507b20f7c14d80930b2a07d40c782110266176c2cb91cf0ac6240403981ad100a3f8c8fa83e1051e0be40328101243a25ea049c1c9172a2dc42ec80530b2e176c48088e701262e3c907927316b2241c04c88191f965052049cb9500a6239c0888b710e36259c4b2896912d6007425b80ff1722029c5c68099117a2d640ab93330c1e23b203ac0330f7e0724214801f001e01cc04983c70ede003403a813f026605042fa85f1027210d404b8595031e01040048543015e0b9c36183032312))))) (q (q (q (ReplayFast.packedGroup 6 0x35404280c38782011a042c085205a072c6a991411aa10216408881509c60b7445a8d9109663542029c20901aa011c0b2840907820f3411980c503b6204440a8fe305ba22d49508c88806f004c024800b1f5600dc598801315062cd40298b3b0cde117c28e859112aa00a42ee8b3907f6119c04280d50b2e08ec2118f58810b08245928719218d014e0058fab1662014c1e280f71659014e0058fab1662088c59c4037802601242ca8013001600dc104913715562a6c33785e708be063c2118dc1010900de2ca802900163eac60e8aa7183200dc60f8209177a014c06a841901d200745f887b90e361b24061874a81d3002c20c8fab1326039e0bb846680a7063c2e8871905a62fc41e083cd17fe04745f04037a2e6244448988bb207a33bc25e8bf1079a2f82009c00b00a6004c29583790cea15d401b40138422004c00080530bba002c7d580e7171a19bc0748763050a03fc5b883911b5217840768b7f07aa0c94217947b1e7103fe3b1800112ce00a412440e98002011c130942281cf004c000802900a6002c7d580e7126a028457f80e9020600040c98aff08be179c2c9870681d319bc2c98001160a42443b240e78026000401480530016039c3b1810501fe17840748a43094d041602980e70ec6004c000802900163eac51b80ff0207129c2f040ff8326000484b82130e1e0314217800c81cf004c000805300163eac073807d0a4e03fc2f0804707a6500c0068157061225ca07fc52700fa00042e980ff008e0f241e98d45001a0c2409240ff8a4e00043e28a23111209047e3902d2096072c69383c91a95039e0008d6f1ad2011c1e483d31a8200340e584b3018a243c12081b68027002c7d58013181e302c59780e91549004e108802900a6002c7d5801301ce25545418b31166a0c4410a84a71675039e005801311e2144c2cb802900a617747d580e7123e0284555866f08be1a643b284a71561039e073801281db014c3b185970eee177400583cb0792160c4af80f9247215241c8877281cf165c2ee81368027002c7d5801315064f4482c862c8027002c7d580e701422aac009808e81cf00a4029913700163eac4c98c1b1c0621cc45d88ad0dce2fc41e480cd0ec60922066c0010e5102f61828f7a80a7002c05e81bd042203341ec8053017a002c7d580e701da2a345ca81b1046103b600580bd019a0f6402980e71f5603b407f80a115fe19bc2f3845f203a383c2f080a91b8103fe00580bd00a603341ec80e701da44dc2ee800b1f5635047cf85e10b2e171a076cfab160635ec6b680e98a4e45d2073c0291f56302c5978c13131a2a946078bfd0a4e1f143ad88890726172c53e81770bc10336066821081c715dc14640cd817a1dbc00580530bba3eac8b481d30a8215b42bb857d0b9a03ac2fc82ef0946144c097806301c617840668b8d172a2e442b087671219033680e8b031af60e3c6b64053817a002c0de80cd07b200a400080bd00163eac02988e701ce0e1448f8aa3014219bc3ad810b011e05dc53e40e780a6002c0b89137000217747d58bff1c061d6c43888730726172c0a38c1a80a7002c7d58052819b002c05e80011f56239c066838515060284555856d0d920932066c00b1f5600040668b3127a2311a066c00b1f56014ca6a800b00023eac2a0856d05de04bc0668ccb01c70cbc90e40cd8b2a040a029c001183a2ce4557807d00a502f600580cd017a002c7d580ed01ce02f40058fab01c64be40058fab01d203fc2f08127020a2e3408b8b90824f0e940808afe820b44dc6a08d69020329a425940ff8bb20e1c80e8903234a2e32073c0bd00163eac07380ed960a2e5c89b8d6e81cf02f40058fab01c6002c7d580e70bc223c428980e9008e0f1c00680ed04f22a32076c75501da062405040ed8eaa031413588d9121e454497e943881d3302c5978aa51446303a073c7551f0617441c388fd09c644f429b804702ca0f1c130800c81c72e545818d7b144635b200fc01f165d02f600580bd019b0de42ba8037042102f60058fab017a144c06680d681bb000441f81ee81af000460f8b3b156230b43e28397111d03360058fab019902f60058fab11e202f2069c755000210944a883e7180902f600080bd019a307c5588c31234a20d2066c001108a02f66198c1d16722abc5118c2a809f000402740bb98f631f42e78094814b03cc73a409d960635246b68d7b0ebe03cc2cc40978ba219f204ac4a50da20fe2043c5ab0ba2326c4c38d9e80cf18fc59c405d80022cdc20a8b2a80b300042a283b4809f301c000883f1865010e3b58b3a806730249ea8c30804b0eb481540238bb6165c89094a50e1e2054a4d88ca803f2ff460a84972391003e57680c71a85002e019800b0002008c3df80250a8e002c00f80250066003c021820700022edc039850a808700941038043078e002c0008033176a1aa4183801f0abe2f0c10c8bbf0baa1e0a021c025040e002c00f8033005700045dc82b70bba4f5402c8bc2803f002c000801f004a00cc1038b24804b009401187bf00160004019801f0852003c039802b00a6013c1ef83d900860dec7c488ed1f8e1fcc39d404f801e01cc00580230f7e00940298001009e0f1c3ed809f153e1aa42af8297011d014e000809f155d013e214800b004a010c1d293d5010e023a021c00b004a003c039809e8057) (q (ReplayFast.packedGroup 6 0x52e46098037844e301a001c0a500a61c7414d8111006e19bc28d8f731cc21a041288235063e3b747968eb7106220ac3f688490006000418940ad985600046bd4037806e35b2052cc7f00022f12032c00b0519014e0048c2e809b18fc2458d82806f089c6a8401784ba41a40944015a4be0d2a009c00b002600541bc857722560054009800b0a5623c406a8049019e1b247d58017009a011c59c8037167501360248739030a03542118209040201342e9816500ca030c029807d00810196632831718cd01365fc8bfb006f1d5416d913c802f002c1bc85751fa217742958049041215cc47884ab019e3eac1e083cd006e005c00c81d90dae00fc3ba92cb05f61ef201bc0ad021100560268037002601940528a03006e01940268013014a082454281c900163eac54785dd152e039c00e8a890e36106c54583c32532108c21385770e823ba406a895f01c2299c008801481cf01940268013006e029448c80290016039c032804d152e004c1e08a8b0eb600dc2ec800b1f562a3c2c8823f01a9029654c8085152e029402380d507820f341048843150902962e98a9900163eac1508a8e80cb013401b8029002617740058fab01d2150c47885970412108c213804908320194076801d239e1edc3dc87410e7e299c4c287a9133e45b408780a5023a0f0c265947f0b9a134c1a4864925760b3c330828304aa2d5459e91e316ad02965cf8bab169e19bc05240ed80161064024842711e200a41e6817701da002c081895d08cd03b6014897708cd0196023804907820f34032800b0092109c10488f102062db44218b3e81d3013401b801300163eac06a9059041203a40c280ed0eee1c6439c937b020a3ad40b68b7716822dcc6468b6e820b0824204800b1f560f0c11980c528ea2d0407f8b7281db01248d6873916f64a7c0b68e9e81d3004c104803701aa0134204800b1f560f3c1e083cd01621c6411980c5137e09945a140b1973e2eac5a781f1171101965d88b89044a2e7a026c01300ca082401b80290bba002c7d580e90a86165c2118427009210640768105016200748e787b70f721d0439f8a67130a267c8b6810b009a16fc8a983490b99042e140866104aa2acc6728aca8163002c20c802902ee02c44a284668163002c10488f108320f340bb85d90a263eac08581c9024e02c44938466824f05dc00588f10a26165c2ca8fab11da2224093845f0cde12048dd843921ed049e49e846682172af426b8923156a117c91680558d520152082c00b0092165410480291f562c6c5868ac50bce117c0c7810515d2058c91186c7100a169461a4105801601244a780e78832039a076c013001603a420c8049084e108c47885970a8601941048037005217747d580ed020a042c00e91cf0f6e1ee43a0873f14ce26143d4899f22da04741e1947f0b9a0d2432492bb0cc2095465b8ce5187d04764af82810cc2137c129410b80161064024842711e200a41e68177020627f4233410581da004c00580e908320124213842311e2144c2cb854300ca082401b80290bba3eac082801d239e1edc3dc87410e7e299c4c281570f52267c8b6810b078651fc2e684cf0692192495d866104aa06842fe8cb082171b244af82810cc2095412980c503b6204440a904911161f1461e410580161064024842711e208247d583c1079a05dc08181050392063c5408ff710fa3372082c9b708cd040e06283090d52390458f8a0681db004c00580e908320124211859700ca00a42ee8fab01da3624539807d0cde119c3058177047626148b68dfa81db004c00580e908320124213842311e2144c2cb85430b2a01941048037005217747d580ed003a473c3db87b90e821cfc364898502ae1ea48b68103078651fc2e684a30692203c32492bb1912310c0c980808207165c07c80e104e903b60058049084e108c7d583cd01da03e40ab80c509ba03de1848e3881d3004c0248013006e03a406a820900163eac80e853f0b2a2c6c5868ac50bce117c0e4818f162640b2074c04901ee03540058fab084603a40c287390402064c6548d3881d3174c1e083cd203a362429380e881db03e406281db102a205c44587f701d903de06a820900163eac21180f7030a1ce4100901d0203443463240f782ca10241e68233018a076c40a881711160b743fb88b501db147c3e2812901e63222020c1c9031e0102032c03700260194042c3cf008d019601b8013010a019458e8b1b22862b941e08af3251a08245604065806e02140098065008e002c2138423041223c42898fab07820f3417f80ed01ee362c64b80ff1a0d03de07b807d1bea0404462830918a104066378ce101ff19bc0bd40f79a9a231464240ed9b4235749468c9480cb002c7d5806481d303e46c48d5d061201f4092406581aa1024104805300fa01940628233079a011a032c16503b6019440a818f05ba22d464a40858026177404280e90b2e082402383c101da2b1c4608af881db165c17a931b02022ae2074c013010a030e06a820901da030c07440ed9646342c56340e982ca174c18b8ac5113e2bda042c01300163eac0428a810a3a082451187c5193a2224445824111b6011c19183cd18ad02160058fab010a011c005820911e2144c1e083cd01d203b46458d5319f6072465a40eda2e61b443aa84e319b651a466e40e9869a3642042c00b1f56) (ReplayFast.packedGroup 6 0x3406281b71022205c3fb812901e60a1c6be40178002005c00683c7011206bc0308d7d1abe0af2030c00125f21764030809d8b22095a044c09d1b0501866b783391ad9005e00080171afa35ec0d78492802f000407980170f9a360a02fc00115760e0463d8c81022e011c10a87550612508c05240138bba002c001859f0bf2144c1bc8203041a082c7d58013154a2eec6058c0f098e012e22f85910bd606542d940138bba002c001859f0bf2144c1bc8203041a082c7d584b700be012c3bb8013003a0a14030808907aa1aec217870f20c6030c3378f79019e3cbc1888aa323ca2a82067c2b505820b0c7848edf01a2398a061d33b17fd02263bb8fab079603e49d0886f10e622ec0448ddb154d022604390951831021e3659087155901861c2838109b2311a009c04b0eee177400580030b3e17e42898379040608341058fab002601841e584d100ea103437d875d10dd018607c87db00c22a9c5558215156101869d0887311760224a688ddb1831012e02f85dd0016000c2cf85f90a260de4101820d04163eac03080c3010e037c19481fd00960d02061c38507022edc5e283110b221c6c7bd406180261f5c437887309c601849968089a442307a030c4e320ae30746158dd71865017e2ee800b0006167c1bc8203041a082c7d5805f00c20f4c1e4828501121f6c06193cb1545030e06193cb1805030e0799263212a2ffa044c38509b20c44797832107123d62030c0030416018404482b90006082c02f80610112030c101827281872abc2258c0681130f1c00580030416080c0308fab0fb60864043caaf212a3072030c05f0006080c106820b070a2f14139838506220f1c10c405f80c20f4c1e4800b000608347d585dd0416080c2cf83790bf2144c00984d10eee03e428687db00be2ac2030c5dd0016000c2cf85f90a260de4101820d04163eac009806102fa232c3878087078e13440448ab118121c5c616408989a201d4a68819f154e377c48840878026021c6198ab1185a307c5f586a9062209dc193408787da1f6c21b9461011101860098061010e023c61880b7a9a230a2043c4d1004230cc5588c09010e1c64943406180260f1c0308c2f011e016461840618b1a00846198ab1185a307c38c85d10ac203cc33788eb13de1352010c3ed249202245574013870a0c4403040038006002c0098207041e14e44788021016e00040048b4511922dc205bc0210006002c0098207041e14e44788b25165e2cdc5958721007e2cec061933b165900fe1f6934b1c190086001800b00260fdc2c485770aea081c107853911e217747d58021079200fc0008009168a2e345bf853f0bd6439c0ca91a123d62e4201fc0130016177429c88f1041e081c1fb85770b12000c01083c900572cbc9cf8b24804300840008b45172a00ac14683db16fe036c0ea402b80020fd2010cb25165e2cdc59c87190ba2116c59d828d07b62cb406d82888007002c0098207041e14e44788021000600242e98001221a195c62d40038042000c005801307ee15dc103820f0a7223c47d5803f07aa1aec06d84ed0b42329c2178647019e02dc2f0853f005502de37980b6819f036c35d90ef06320bb416740b7981230c45e3902717f500fe00580130a7223c401080030eee0fdc2c48577040e083c7d583cb01f200fc2f08bef1776302c0b387210bd6063c0d5403f851a00fc05b841d186102de05b872117f60c1c96640b7831e17ac9678c1f27f206aa01fcbb7076a1c841838f7a8043000c005801307ee15dc103820f0a7223c41e4803f000200242e981650042328c1f0920718d2072c436402182ca174c00083c9041e081c0108eed0d0d008629f81650ba600046348c810396077c0108810807f004c00183c90016083c1e9827b07ee16242bb82070a7223c47d5803f0bc22ff45dd8c0b0a7e063c0158ca307c23ff441380b7052a303a05bc5eb284900ae103820f1776063c2f58fab18162ff41fb858909a230547fe875f1042209c45b891708be1e940158c0e807f0fdc2bb8573041e17747d5803f046e43bc65186c907c21d8c0c7840d1072089c43781c70b6e2ffc82b900f042e300a01fc3f70aea081c10785390bba3eac1c08bb9107e2f1c26c8285060e3dcc797851b026a3f445e040038016004c107800307b20fdc2bb82070a7223c401f828d00a7014c2f08009076a29b46184053a03a174438c804d031e0b4c4a88bfa809b2eec34d8bc6807f1ce40c28053014a0e4488680b680571b2406740038016004c1fb85750ae6081c29c88f10bba3eac026803f0016004c103820f0a7223c407080030bc200249db83b48007004c005820f01c20f6c06d853900060fdc2c482070bba00ac80e8bbb05122ff2015c0030e32004c005820f01c20f6c06d8fab0a7223c41fb85890bba0004015828918062ffc28d866f032100ae00982070055038602680c38016004c07183f6809b000c0098207041e14e4026401f8bc2407400f404d801623c402685e100122114618404d8e320134a5c864f09163052026d01d177621145e340038016004c29c88f107ee014c2ba8573040e083c2ee8fab009a000c01fc0cf095603f436986d91fa2096409893bb09d604244b18643003600641e3882f03b200fa001c00b0026083c10383f70a7223c4029804d014a15dc7d584b700ca0f6c06d80ad0006))) (q (ReplayFast.packedGroup 6 0x13c2e780010e32492c22d8bb88043000400b8021185e080c02c83b5078e0fb49448bf68043000c00b800b003e04441888525040600843d9852f13aa45ba010c0010066008451380a48097000408880e5009601561a18054809700043f793a9176900ce00080ad27522f0200fc001184a03c404b871908b6080c5df40178066007c597801716fe2e5c0238b2f0396000c5c780c70bae1d7c088800b23e2204440b903d00962e542ef83d3001a03946d9883717224cdc5c685230d5619bca1b404b80060cec5c7403b8526141200fc01f0066005c01d83d3008e01b201dc00302220394019800d002e0f54005803b1aee032404f8c15001a000c6bb80c902220394005804a8077000c08880e50066003400b83d5003e002c01d80c90112002c001811101ca003406485e1017e030403e8c0b1bda2c2a03ec07d0876375446f8e588183173c00580030222039400680c90bbe4cdc0258095181d02fe00680c900060444072800b17fa012e0b28e21210a394a01dc0030066005c00f85df007617842cb86ce807700cc0018c0d002e37bc6a1401f806600ec00f8c1500470cec6c1401f8076005c01980030016012c05f801f0b2e176c0d48bfd1a82031c03e8022817f35246098d6d118e1afc2f0404b807a012c00f88f10a5e08840a78c0e80970bf45fe403d9a92304c0e58ded23e100ee00b8033000630342828d75203a17842cb85db0d9d00ce00b87a3002e00cc01d8695007900662a185df1372232c3cd80190d66284201ec1110e0500ee00180c10eee0f4c07c80c9060a044407280010016104c729887110e60d941b1834f06c2224c7368e211c9238b431a803d007605242e78fbd0096033403e85230905012e2ef8001266e300c3888c2c8067005c000804f0066165c2ed86588067013c00080d30065005e00b800300962e3c59780470bae0f2405ac8e91729012e00b8003009602d43458047182902d60018111078e039400b800d00961ddc00580b50d5a015205ac00302220394006800b181a407423d809f8bc202260548e528097005c0888003001602240238c0d18260f2c00680e50095022600b81110006002c1e483c7182635d400680e5018e1b0c1d98e68802f000c00b8089103a1a22044c77700020444001800b078e0d0c07286c31cd208442aa877700020d0c08880e50d8639a404f87f50226043474040178622005c00081110006002c03f80890bbe0f2c07280f900962ccc6109337226e305a044c00116721c7c619407f8222000c00583c9078e3094030c34301ca03e402ac6c3261d012e064823c802f000c0888017079603943bb80f90792177c28f831109ea0004005841310de21cc4c0936101ae2cec38286ab019225b42a18e6903a61e542ae40178006012c1888001082621bc2718017103a45cc613404b800213d4088800300160f1c1a180e50d8639a400b87f50aa9005e00082711865004e39685ac800f0c443ae864c8007002c001859f06f200a4106820b0026000400b8007039201543b1806100962b7c49a9209011e1cb404483d500fe10ba044c93500521cd2025c061002e015400980070002177400580030b3e17e42898379041a02240258d21014f47946a2404b9f561774106859f06f217e4289808901e6012c07980011a82218468e4089800207243b18029079600342228d211486482445f800880c3015400980070002177400580030b3e17e42898379041a082c7d583d30792428c00680090a7e163403080a115fe0e9422f85eb032a2c248d04061839200040628445036e10f46a240558026001c00b80010bba002c001859f0bf2144c1bc8203041a082c7d584b700aa0f641ef829b00c2028457f8adf126e24cc0538b0280c307242f5800100c235ec6908d69148229142ec83690e3616443378197032a00243a485af0482011430788eb0b621d5c3ac81e10d4a05740b48c35017e118423187d480c3021c47e80f3009607240008d6d1a3a176438d877d0ef6017e2da80b480ab001c00b80130002177400580030b3e17e42898379041a082c7d5805f01422bfc581866f0bb206bc02a84e10749015622f805480bf001c00980010bba002c001859f0bf2144c1bc820d1f56017c00683c700c235ec0cd8d4480c303cc2cf85f90a26012c00084431ad9017e00084451af603fc6b44007802e004c000800b0006167c1bc80290406083410589c300be1d8c0038c5b00c20f54634842f0396482463e872d00ff1c9c35d876309e643bc14885a280c31d8c00089c315760f2c00680c528ea22fc63e4007802e017c3b1800b0006167c2ee8fab050a080c1068381002600041bc8c7b08be179c33785911386082c55d80290bf2144c1e983c9214605e40068c69076a0c2406281cb0a7e174c0db8125102201cc03f8c3b071230d40c581c506b20db41b8882d04fa17946e6800680bf004c000800b0006167c2ee8203041a3eac1c0866f06f2270c00b802918fe017c62d83d906d20a3439a8c7d0e7e08ec4bf81bb1eb1017e0058003041a177410180130002167c1bc8c7b1f560e042ec845f0cde005c2fc8513035e074402ac3c70802003402a8fac802f004c023801300163eac001820b041a080c2cf837900be000400b8aff0c0a2c1200bc01300163eac2ee800304160834101859f06f2017c0e480010bf2144c00b83d30792) (q (ReplayFast.packedGroup 6 0x5c02484230412083400180230072007c03083c30bb623c403687b10d4e3d72036c52f00da01f40a78075166901f62ea8c09185a37042584075918a053c601406d9782053c5e340618006001c0058049007b108c1a186c31eb9007e0038017004600e40058049084e108c104820d0222000c5f9801f1e361c6c1e18f6101ca257c5f18345142500e60248209041a2f14619806d0092000c6128427084604441e180e501f2032407b4023800e002c0248209041a044400183c1079a039400f802300420444064824716522fac4628bb48047056459c401f9666309c6128bbf118a300200bc007041a001c02480170046031c00480070222000c02383c1079a039401c803d0e32007c1ba403d808e01845d84039800604440118007008e0f340728017018e0024204803d000604440038047079a03941e080610016082420c80391ca901860018111079a0394005816522f23882011c00701aa008c00b800b00c21ce4619871900df061459d93f91d690186003811100060f3461980e517d61c6400f4023800e035400b8007001616342e7802300de1ce403087550e321df40cc88fd09c644f421386e91e6501be088800307820f34072806d0e32007c59488c517b901b60aa8b388047005c2e780070046018418b8209164a059c5db406197f2449459c402388120444001800b079a0394011803d8e3208cc00fc0030016032400f402382220182010c6c3068639a200bc007002e021400b800301e200846cd901d174d008600b800301e2001c01081e70006011c1e083350e3240748cd8b828043000c00b80f1000e000c02383c104122d246368f9f191d005e00380490006309c00b800301e2001c5998c2506ce4a345f983c11801005e001800704122efa003c0170b3e002c0018007004235dc60a8a5914b6008c1018b5d1902144c4f881c91afa47c42978815102e35bc44582dd112e00cc6c090a3008d00ce3378591018e175c21d882920f64d4c14e84c502d6057c23084630e3a1c4c35184a88047305400180231aed00860038017004200f4019404b8372213a01ed0a30016177c088804710f600f45fe9021118615ac26392d3266e19bc605403d8016000c8518047181a167c5ae85df0ed20f2c517872d001a03243558e690f2a466430a803d1cd500ce00b8021000e00cc025405998b651d41da404f81e2347c4648c788097002c2ef81110006011c606867b17de21ec390804b07962ff4461945b098e22a499b93531815012e0018c0d0222002c00680e5019239b43ca822e8067005c0058021000e000c1e483d3001a167c5ae8513040600cc002814b009652b400282ad18d2226448a8eed2229012e29780bb13e2072428c8d4480670fc45fe4021800e002c001802111e200cc0238c0d18262fbc3aa85d50e3601bc47e84e3227a00f404e8c0a807b14bc29b4033802e002c01088f10a26176c00380a920561c3c101800b0066101c7768f488067002c0888003078e0034072803308f6394a019cc0d182621ec21f93f68043000c00b800700660084025804f000a23a401e404f9a8635d40788ad104060e9a025cc0d17fa304c33d85cf092e01bc10188fd28b62eea019c007008e0dac6094021800e005c1e38021000604441e3800d08f603941018183006652b40068003001631fc0fd801e806735d42f18c788043000c088800b01ca00346068c130192125c00fc6ad1cda39a49588420800f002c00b8001003e23c41018021178e001c0258c1f006613442c8866f282500ce005800111e2080c5e3804b183e16440018769079600cc30a404b8eee000c9b08513000204442978c2d06221f5c25280f310de21c4931890b112630242d593050665001e00580170002007c1018021178e23c4003804f00963024268822c809f005c010800104060d4a025c001183e16442ed83c7205600ce5f5870f0179001e000852f185a0fa40034021802e007c00080210066012c04183ed0622275c207937317fd012e3bb800b0406176c2cf80030ed20f2c30a8a2f01f21c3c3ca830500960324117404b80024d0c5df40338eee002c10185db11e2167c001852f009e01d43b483cb145e03e406486ab1cd21e548678e528043005c42282030cd9007e00080170006008400f93611862307c0198203178e012c60484d10002080c1168bc68097148c1e583c917d62fec06487210d5627ca019c00326c2000460f8c310b1a30cc38c901b0ea1007e0008017003e080c019804b107e3012025c01704061ddc0008111062249ac5dc83ed007e14343288bec80671ddc088800300160f2c1e480e501f200cc99a83b480670c140008111006603240258e6d0e421c545db404b8b1a1c3c7bd403380022efc01f8bf2803f000400b8003003e00cc00180170016007c0108001040601642c685cf00960f1c03693510d3a2fc2036cc1d23d22fe202cc001185e306c02c85d50b220f1c34e8bf68043000400b800b000600849b08c310b9e01b43bb85df04064cdc5e38c2d094a03cc33f80f907963024268871680db00040108c31031a30ca010c001002e002c01085df04064cdc03a806d016e0ed203ac20302220c4405183ed03da01d2036c003009e173c3bb800107960f2407c809517ea00fc5e0404f80022efca688c208043000400b8003003e0084019c033108a30ba019c0170406) (ReplayFast.packedGroup 6 0x1b540ab870f0e32232c078407d800602140448003181a2aa403e877707920f4c07c8c01060a4f2a03ec07d0006164404481e7181a2aa461287ff0105022603e800315522efc1019137166501f6001807d010b0f341e78aa917c61b0c1a1816080fb01f400380030016022404280f111e2176c2cb81e71332305c6068211184a05f481580d923021cac248835f0ff50226001800b0bbe0f246008aa9182e30340e6933707ca198c610408580fa000c5548c0d184a163438c808381060f1c3f18c008107000c60680bd17c501f60038003001601f45df80f10bb6080c0958aa9181a2ccc60083e327621fa4439407d80062efc29f80070006002c101899713362aa460b8c0d166616342ce807d184a005c2ef876316ba0f4c60093370a262f8c1838c212572380c7bd906503260f8c2f3886f10ea30d4387871d0e2619a442d903d08ca1e6c86d869f0df21b34771407d80062aa432f8be3078e4f54600407581ca1b0c96180f880df0724226406d873639a202ec0011a4227c462d404791d22aea007c6df1166206c0b280010c52076c0e5847b001a0f1c007403f801a1b0c1d9930e8077032423740398196111a015c1cb0071008e2a5800102ca161a00fc001171a0e0484c8d1c800f007c00080070006002c02380230eee0f3c2ef83c907a603e40158b050a0a00fc6a5820b119a36040e58b9700ba35ba015c01f008e008c1e9877701f20f241e780070006002c015803b019601bc00488f1027a01b2037c5df119a082c16880cb02ca15940008d41251a081c1c0403b841600045c78207007500ae1e9877701f20f241e780010006002c57e83a501ca11ec2eb81cb0ebe00ac050806d011e0174546820305ad01b6005808880bb10ec01c402b8bbe4cdc4468afe8047008c107802a807305941578636805700ac011801f008e000400185051b0600fc6c0803904162e5a01fc01f008e0004001800b11e2176c18180a90a7605040a1886b009a331a01cc001015e3e7c35689411a9500ae011820f0046007c023802b0072082c00080030016002447885db060602a4289853b0a66081c0a0813d028621ac01f8043078e01342ff8b58809b4aec1314043801a1b0c3568a13250500fe0008b8f1ae208ac6b340399f0605941058001040e181a015c023003e0004001800b1aea00ac6bf88f10a7614cc103820b1ada0aa4056842d014900ae00f8023041600045ca82070915008e00f8047000e000c01583c1079a008c5918af915b6297458b40238006007c023802b079a03941e08007007200fc04780a9041a082402180230196091c1798ab480870bd454b403f803e002c0018007008e00ac1e6803f1f06059410686c301ca2a1c1cd87011cd100fe0058003000e007c023802b078200e41e680e501f20c2c361822e80732c545788039011e08241798abe80732bc41068f9f152100ae00f80470002001c001800b05ce2c1457e8b030056023c47885970bb60c0c054851306e60ec43538aff1206241429788bb207a02842c8866f0e8e1bf438781af060248bc3138011091d00ae0008b030eaa14fc7c183870e32059447e8907151a138c4588203227a4d4c1c286c915f607248b7883715fd007e01580490056007c0038003041e08345548ab115420dec5578683150500ae00f80070006002c015803f00721ddc2ef820b119a013447881430a66010c60a8c1f1676488439184da8087000c0218c0d1776302c597842d181d010e00588f10a26165c3bb8003008603743b483cb0e5a03e42d686ab060e1e549414053981a2fbc33d8bbb1efe2cba026c04d0a0a2fec6189125167501360268c0d17de19ec8928b2e809b010c02683ed084a49f42dc818f267e2cac3908b36809b2edc5de91e91785010e5df841d166500e60058003000e007c015803f0072010c478853b041601342828bfb2526307a026c003108a1a2a021c739009a010c10e820b00dd013610580748087082c029805c8073010c01c403f95522a6c5588aa515420fb43398aaf0bbe19d4289803f0df61094206808f0ed216e42d485b510e24cfc449870f245e4c043cd402b803e001c103800315522ac4550802b155e175434e859504062a0a015caa51562080c54186fb07961f6c38f401f800e000c00f802b079e0f041e6804d041e2aa454d8ab1153e2a8c215929c809b083c557402b8056007c00380030016013447885db00fa14cc29d806d181a14dc607924d181501b6105877700da136c31e407d95522a6c5588aa504221754929845a809b00ac00f8007009a082c54d8ab1154a4ea4047404d80561ddc00f804d00ea01b40699417167501d65978c15091619ea036c3c70eee194a015c01f000e00ac02183c907a6082c1d280f915362ac455283e70a19010e1058aae8057007c0058039079200ac2818bba8057010c2ef896d005620fc5dc83ed08f9019e9dc8bbe8073019c609401f800e000c005806d11e2165c2ed83030152081c1048aa9154a1bec76b83c9078e00e46508a9f1ca61ab41518f5d003e3c1a036c209000e01b43bb82070b8a2a92036c209000e00e410385668073001c1e484b4802f0f246124007802e011c00b80070016108c104820d0222000c1e083cd01ca00e4030c0c7004500e608880e51ca6044406283a3048e2d949468d028047002c729401fa7e232b200bc0070016)))) (q (q (ReplayFast.packedGroup 6 0x4cdc0438c2080370c247984017802e001c001800b00361ddc2ef8763079e0f4c07c8021041623340098285004a2cbc33d8c0b0d5616542e785210cde10ec0138533049e303a013c66f0a423da458840258016001c00d85df00422334001802507921d8c00983d30eee03e400b80270a2604f40a186ab060e00d4364859b1e620d541838f1b06c2155a013c5df119a1ddc07c876303ce2d742b985750aee43bc65182f705c2491401780270166076434b883c805f051446f83071e5a3c9425f8e408043006c1e9877701f20f241e7802503ce005c00586750422428c0108513154a2ff433d80c906121aac0e683ef23423f9440f84c7112614bc14e8c0a8043006c01283d30006039400580070792177c3b180210f360dbc3b185df0f361cbc41d877701f20c1c3ec81e70ec648dc10f89f505da119c2cd83e100961732010c01b07a600940f383cf0422000c00586750be6428c00383c90bbe1d8c91b87950c3a008429786dd08a6166c877884b06aa16142c08107006e0c8416f8389012201c4017817303ce3d341a040378016006c01281e7079e08441e9877701f20c1c00180e51e36002c1e9877701f20f3c1c483611fd2155a010c01b004a079c1e7821107a6000c0058675000e177c29e802106020c8404d8389006e166c42583e105b208e436086910097071c9e2403785c24664651864310ad0086001800b003600940f383cf0cea14f41e9861d067a084407285f3000e0f242ef8763246e1ddc07c802104fe06cc1c4867721de1a4c2c2943f06da1dca010c53d03ce08448518763006e166c87785810042012c7f48f1a809711547c64021842206fc010849d0d8209145b38690806f079c108919900421f6c78d40218c8a190c1c481bf1fd212742bd83550aad006e00d820f041600841ed800300160c6401b88f10bb60c0c05481410a76013434089eb1eb100de012803700962cbc27c8bfc8097009401b81e700ad00de609803716710086001800b078e1b0c1a1802101523d72010c003078e002c003801b004a005c1a186c30732082c10780f508023eb4364803f0042016c3fc8062804303d40148401051a1dbc105820f119a14ec2e091030e6a00841ca8f5c807f304c0468b38804316042bb80990cf2127a00dc00300360f3436180e50832109c211820d00ca002c010804b11e2165c2ed83030022013434083cd000e002c89586dd0e82438c034803f04a5012e00d802100060f3421386c301ca108c1068409046600fe1e683c1000e002c20f912b0dba1db42c0810705321f4200dc07b007e0f6c01281e7042201dc2cf8065002e001c001800b0dba01fc2ed80a902fa012c1fe92c5038a46a400d830301b211042c284670d1e1ed428882eb05be0b3a03fc07f18164d4433d407f83ce1fea03dc0650006002c29e88f100fd01d62008ca480cb001c00580650892008600b8003079a109c03a85d506861b0c0728419041a0f04012800b00f6176c181832f1e86281c0108f651426091c1cf839d153e2f945388b2880f7175420480d5046614fc9618aab09622a8a03ac075155d019601281e7042201dc001800b00fe23c4054817d230212447e4858500ca1fec012807b17f90196032800680ef009403b84a080ff00fc01284a100fe04545fe407f804a12840f380030ff500fe0128017000e000c1e3840101ca000c005807f007e2a9203fc00306861b0c00583e91ec901de03f8aae80c7125c278405b96722cdc59a94c51661009600b80070016009410782071776016c2ef83c907a6233413d8bbd050a136418385211e5e050c7b9405b804a081c5e2820f1776015e00186f0804b00943bb83d301f2000c07283cf002e002c02b8bbb1536084406483051c820c841c48e5280af1ddc1e980f9079e177c00b833f000e000c005820300b6263c5528b2f0326020c33d8057181e4cdc4058c0a80af173c29f86ab061214940c980c90b2a179c252867f260a224444a889b112602ac456884711b213dc850922320da0ac415986f700ee056c02b405b800e080c3bb83d301f2000c1e483cf002e002c0418063150624741d2808f0b2a0f8c2e781930fb61aac9278f7b296a4194437887110e61c74389854f0cde19a444988ad014242842ce805b16ba144c26140838ec6177c2a185971dca1cb48cc86c1109607dc348406387a6018c00b407d880a1b7442540638a4a1ddc07c86ab060a001c005840510961b2401acbdb0825004e2cb87310025009603e80170006002c01a802510f6018c5dd8a9b079a039402a8bb480c7005c1048bfd00c6176c9ea867a80c70824597806323e616749ea8903294a1782012c03500fa005c20480831772084401285db27aa0ed2012cbb9081237a49ea8871076a0e4c01240838406000c3f8403580fa2abc5e28c070412080c6098b39006a176c2f685ef185e14fc1f18193182616542068873117622b43a78c9f2142199c60e8073250a1bac05685e7116d00d659c820918262abc00b800b226e30742ce9337006a02b203ec003078e039403e800b0782005c0418bb515361ab4064855f1ca602a41da408380060f1c072800b000e1524095812f0bb60d3c1ad8e531ec21c64227407d878e002c00383c1002e2abc05287ef0a920324097834f1ca5005e001807d0416081c1078c0d0106005c0334083966616545df83e9296a) (q (ReplayFast.packedGroup 6 0x48868b8e804b005c2e9854b001e0724000800300a6009438c94b900f21dec47e8907103222c49df81e1001a07a41e38b7e804b079c000817e8043239c007c0170002000c005800f0012176c18180a9004231e42eb802b0416428c01283848057176c4788211168a25b40a08143070201343378c3b0d0225c2010c00b000e000c54a80070006176c005812b040e080c2cb801705ce0084015800111d22a3405c83a48057176c0008d49172a2c0c0e591f1102a205c4568897232218cc6b68157266e460468480ac8043001c00185db001604ac10382030b2e005c0008afd1a86171c6ba400f801e082c00180170002003c1038c790a96002c5a280210eee177c1e483d312da31a407c82ad0055008600080a5075e02ba007c0170ba60004001800b001e31e44e289c1070a149403287770bbe0f241e98c6901f203ec40a881711160b7444b8033260a0e04252802080cb000463c85d3004b23a4052400f8406005c0008003004a1ddc1e980f908f6003c3ef8a8c801f0094003800b00fa00943bb83d301f2001c00780170006002c3b185df0ba6000433284050b0a15f44258507038e4efc40b889700ca4d145c8406584964efa012c0170002019400683c7004a0e945468f9f1605009600b800100ca00341e3800f002e174c000802501690196003800300160a6c1ed80e50d8615042b6854905c60d5c097400f802e00040018b8f001e1c646ba83d301f211ec3ef404b951227c45bb403da132012a01cc58d007200f45ba905f174900e662f80391691018e05389f100b747941d2404f8002013a02bcc4f19fa2b549578b6480ab152c000823280a707240008d751fe62e3a012c54b002e0004001800f02a21c640e580251605012e0e48ff3020100fe14f8e16807b072484c8ff31a6500e60d1854b077500de06580370e3200f45498b9b0a4600e201ec51513e22a3a01bc0b1152d00c68d08d44805f02941018b94804b064c4fd4021a66e31ea00bc021041e002c01080250bbe23341058017000e0074001828500620f540178c0d17de302c5fe85210cde0e447a783250a663ce438483a928f63a6c00c8416805f00c40058007004200942ef88cd050a082c00b801d00060e441038037005e0fa403385df119a082c2068873007a165c39685ad0e1e4884061403d807a2cc48f48b36807b089c2728c04806f2edc5f68227165500c60058007004200942ef88cd050a082c00b839100622fbc60580350cde061420b8e9a8063002c00b8021004a177c4668007050a081c1058391005e0cb40188035060e0fa482c93a120ca4b9c9e8403587960cb42ef8007003a000c005854311e2165c1538a2f0a66050c51d877280632cac5f883070b2a19bc832402f89b23d62012c021002e001c001800b07b2081c0188025005e0e6401a828d0aee03d4014820704160e449be898d181e014c39a85170bb64fc495b4035841600fa018cc0d10463092017c19517de2fcc0498bf8804b2efc5dd87cb178900860108017004a08243cc802f00622abc5518aa108362a6a018c017000e007401282090006002c0178031006a00dc01e841b10c203cc20f8c2a807b2f142ea91c50b2a08345924037980e1a9c2ea871b241a16541068b2c806b000c00b820900622edc5fc861f17d900c65f98c251802106c5df402f804a000c00583c30079009600b8025005e2a8c5508031005e2a940058017004a000c5548aa11546080c1c88a8307c60c948928f491e7e023c1d4947b119500c68f28a9a805f005c01283d9000e000c005802f181a2fbc5fe803123ca2eea018cbef04062cbc0c9898d13224044253867a805f002c0018017004a0f642ef8021005e00d433a8513006e0c44209886f10e63f8c45d804b00624cdc6ed8bbd23422ffa025c311082621cc45d886f20ae219442d8fe3009603cca08404b894a2ee41f183251f1e0df41d0856b0ade1d3c82284fb21da19a43668152806f2edc2258bec806b005c005802507b2080c0038391000600bc202807d0e1200a401a878113122cb49289125180900d618d8bec805f2fcc600802f04062ccc70183e325cd00c65e08bf523ca300a017d1e5177d00960108017000e000c005832d004a2aa45578aa106f6175420080751f5a2aac93986a70d92145c25288fd0ad24832012c00b000e005c0018025005e100403a8fad0a4a1b240188bef1776304c2638c0f24e62294905403188023eb436480750a4a00c418887cf082602b4043886e80631f3c5e2402f840604ac1c885ef0a4a3d52012cc0d184a208c101880c80430a6c00b8007004a008450183dc8043005c00380250042000c14d80e5001600c46688343005e2abc550837b0baa483c9068a9d1eba16541c58a82805f002c0038003053600c402a40258536005c003801d0006002c1ef83d50bbe04ac0128921123e2a6c5528aa1060e0fa42058873117638340478597117d0096005829b002e0f7c001800707aa177c09586750a260084064802517760c2420080751f5a303c364917c804b0084005829b002e0f7c001800707aa177c09586750a260c1c2008fad0d921aac01a40218536000c55483090006005c5f98021181a08245df802523ca3002012c003000e002c0188cd10686254a010c0031552005c003800b08120f7c1ea85df02562efc33a83e9212a144c2058c1710de) (ReplayFast.packedGroup 6 0x2009c00b0006005c07286c300260152002c005240e059403783e11f4d003e006800300120f3407286c30412002c0078001169e2a1401d8b3e8003005c004820901aa003400183cd01ca1b0c000842704664b0c06586231589003e006800300120f3436183c1002e0354104800f002a00dc02a4015800614f400b81c901ca002406a800b205a205416e83bd0c6d003e00b800d000600241e680e50d86002c00786c3000208cc009c0cb00d9003e2ce80170392000c00483cd01ca0354003800b240e0594020902d07c201cc408881505ba18dc21c800f0f6e1ee42be8581093217bc00483cd0782005c000923d084e08cc10280cb06da00fa007c017039217ac00480d50a7e000c002800b0ea6220c25c84bb1cd1003600483cd0782005c06a8003000a001c104800b001a004c903816500de0f84075910f0012005c06a800307820f34104800d00260724816881505ba18dc21c88111fc60104039800502ca01bc02b800f0a262c1c08c849b162a199c8454013974a2e0c5b287010241003e0e4902d102a0b7400788b51629003e0e48445018a446c6ca400d969240746474009801e177c00b8007001a0074001800b0026167c101820b16ba002400a8019003e008491b805b039200048f888111fc647948748a1f07c24942010c00f0006004c0058017000e003400e82030bbe082c2cf8b5d0012008430a879500320e0c196847b045d00860058017001e177c009820b003e006400a8001266e018c00785df00164cdc0148007002e007c0098019041607242eb8003001a0074101859f16ba0024396851300020cb423d86ab277e205c44b84c9094a290c39a401f8026167c00b800f0bbe002c1058007001a0074001820316ba00241c180010236007c63d852f050a0e043378e62803f005c000800d0026080c00a800b0006001c00e800f0bbe082c2cf8b5d0012046c1c280190bae0e0c2898dab003e51ec63481cb064a47c472188170376225c4a49180803f00340098203002e00044e3800f0016082c4e1859f000e00740018b5d117e002200cc00b0006001c00b800d003a003c00982030416167c5ae8009002a1cb40008a3f077e31e48f287351a850056009859f002e003c2ef800b0416001c006801d0006080c5ae80090706000468f8adf018e017429782852326398a004c5130002002400a81c92412013c5048a0d15be47c402e8815102e14bc44582dd112e00cc68e40158002046c02c4013801e177c00b8007001a007400080030016004c46682850032165c39682070b5a1c3c1c8803528f6007c00a85d7000200842ca81630d8e31a40fc838080432dfc8f28b44803f316c68792bd16e100662ef88cd003a00240c28023040e007c00c843b0722014474b4019800200ac63c40138422005c006801307aa003c2ef8007003a0004001800b072200842cb872d0706006414284ff0b5a1c3ca3d8025002a394c06383a503f22bea012c0011a3e2b7c5b88e071a3900662cb85df003a0e0c3c4872d07224cdc00c870f28f6009400a85d70002009c01780c7074a2a340169014805f00040ed8e43102a0c94456863316fd009e000816316fe2a341928a04802b00045c78d430b2a058c8ce8325002900960008a0b14f9008600b800d0012000c002800b000e003c2028023003a00042ef8ca310961eec0e381df102a22b416e904b0c662dc2009c00f0bbe001c001800b0025003e00b800d0006002c010820b040e0e44007800911e2176c289853b0f6200941738027256e00046928b950b2a2392013c0011a3e2e3c6728d74804b00045a2806b0149008600b800d07b2001c001800b0042080c013802103460b9c00e8001005e072401883fd004a1a9c19d804515be24d40ca881f11da1c6c90781eb0e92376c56683e10cce2bec3db93490e6900c600080090116014a017c001008e00ba013c2e70002347c6ba8afd18f21c6c0278195004e01d46b8402791e2144c0e48ff7010e207c47e804500be1df2010c391001e00242ed801382560842007c0010a96008c091400d802e001c001800b001e079c00680090bb600843b190a312da004a010c00b002e003400488f10a2602a42ed80030606165c00781c900020b9c010820b119a14cc0a1813d02820134340802700624d54021886b1b960f1c65c8b63198100c65ca8d6d015a33142ca818f0101009e5c786e51acd00860058017001a00242ed859711e2003c0f38001000e000c108817d2056460406c870f08ae0084012833b10d20ffa012c1c900022c0c4f891f1015a20447f1807523423522010c017001a002400781e70422176c001902b0e1e00040128d74801b005c00781c90002000c00585d30042167c00687770bbe0f241e98b5d041603e4289847b036e204440b8fe3112e4f8c355829d09921294018933727ad0036010820b004e003c00b80070016014c38c858d002e174c00786a706761dec47e8907103222c42a885d30a7e072400093bf03c2003425d83c708b20e92029c1c90002294452a8b0313e247c429280ad102a205c44582dd112e00cc2248d6c804f008400b800f03ce00040018d750e32082c012cafd04ca00341e383fe804316342a58017001e079c00080070006002c01080250eee177c1e9896d01f20a1401580cb0d5644345c68521087619bc14e8027112a14cc445811e8057))) (q (ReplayFast.packedGroup 3 0x1b0c2ed8303084e108c0068003002e00241e680e5084e004c07c830b061238f2009c5db00060c0c00483cd0016109c21188f1002e040c077400f8d862afc6478c4f0d52006a002c00300120f34361800b0002109c0028a9116ca0e6c00d40058012108c1e6800301ca176c3618303084e0014006cb1505d22b52002c009079a0f04005842711e2144c2ed8597002e000c00281031182337a002c0f9088a3652000c0070012082400b800300160354000801d0072003420f8004801b46b40c287391d7a0c345a08b4f150a05b412d4005830a1ce401e82bf00950006004801701aa001c001800b079a00340078013000a) (q (ReplayFast.packedGroup 2 0x18ec39b4005800a00241e683c10412005c001800d0022032c0078ab4802300241e68005001a4c7c00180e50d86002c734400f8196091c0cd80f8801b000c00b8009079a03942118060800b000c00483cd0002176c181800b084e108c2cb88f10412003c002852f0022013434080031992000c00483cd01ca) (ReplayFast.packedGroup 1 0x2410780090092002410680070012000c005800111e2165c2ed8419000a00743db87b90b021cfc4c2841f0f52150c29e86970b9a0534385818104ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42783 : (runProg 6 (evenMask 217) (s42783,get4 s42783 0) p42783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6319 := (m.poolC false [17, 30] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s42783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z809 80),Z4347,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u87 Z1613 87),(R Z5140 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2499 49),Z6857,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z1041,Z4732,Z1041,Z1041⟩,⟨Z1858,Z5276,Z1858,Z1858⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7169 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3875,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1201,Z4862,Z1201,Z1201⟩,⟨Z2022,Z5486,Z2022,Z2022⟩,⟨(R u49 Z2902 49),(R Z7591 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4128 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5003,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u107 Z2238 107),Z5778,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1662 94),(R Z5165 u78 78),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2519 113),(R Z6916 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z192,Z3683,Z192,Z192⟩,⟨Z1099,(R Z4755 u78 78),Z1099,Z1099⟩,⟨Z1889,Z5316,Z1889,Z1889⟩,⟨(R u56 Z2736 56),(R (R Z7256 u28 28) u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z369,(R Z3980 u78 78),Z369,Z369⟩,⟨(R Z1253 u120 120),Z4893,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),Z5610,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 Z2962 60),(R Z7666 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4166 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1487 u30 30),Z5028,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2277 107),Z5852,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z4561,Z931,Z931⟩,⟨Z1756,Z5202,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z6981 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨(R u94 Z1132 94),Z4777,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1962,Z5375,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z7419,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4016,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1315,Z4924,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5708,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u107 Z3042 107),Z7718,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z609 80),Z4213,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u94 Z1546 94),(R Z5066 u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u109 Z2317 109),(R (R Z6565 u28 28) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,Z4616,Z1002,Z1002⟩,⟨(R u43 Z1792 43),Z5240,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),(R Z7026 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3831,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1183 87),Z4829,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1986,Z5457,Z1986,Z1986⟩,⟨(R u56 Z2841 56),(R Z7485 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z470,Z4078,Z470,Z470⟩,⟨(R u94 Z1344 94),Z4956,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨(R u45 Z3125 45),(R (R Z7768 u28 28) u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4248,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1572,(R Z5093 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R Z6783 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 (R u80 Z813 80) 112),Z4429,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1625,(R Z5147 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z6871,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z175,Z3653,Z175,Z175⟩,⟨(R Z1065 u23 23),Z4738,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1863,Z5283,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R Z7217 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3879,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1217 56),Z4869,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2043 u111 111),Z5497,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2934 113),(R Z7626 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4146 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1453,Z5010,Z1453,Z1453⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,(R u94 Z3191 94)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z896,Z4530,Z896,Z896⟩,⟨(R u94 (R u80 Z1667 80) 94),(R Z5172 u78 78),(R u94 (R u80 Z1667 80) 94),(R u94 (R u80 Z1667 80) 94)⟩,⟨(R u49 Z2524 49),Z6940,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3707,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1107,(R Z4760 u78 78),Z1107,Z1107⟩,⟨(R u45 Z1899 45),Z5320,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2749 56),Z7278,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z377 u16 16),Z3992,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1266 27),(R Z4906 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2076,Z5617,Z2076,Z2076⟩,⟨Z2979,Z7674,Z2979,Z2979⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4182 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u94 Z1493 94),Z5036,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2300 45),Z6006,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),Z4565,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1771,Z5211,Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z6991 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z3765,Z263,Z263⟩,⟨(R u94 Z1139 94),Z4784,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1967,Z5382,Z1967,Z1967⟩,⟨Z2787,Z7430,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1328 u28 28) u30 30),Z4929,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5715,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7747 u28 28) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4217,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1552 94),(R Z5073 u78 78),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2326 109),Z6677,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1020,Z4627,Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z5258,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7033 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1187 87),Z4836,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1990,Z5464,Z1990,Z1990⟩,⟨(R u56 Z2847 56),Z7507,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,⟨Z1348,Z4960,Z1348,Z1348⟩,⟨(R u43 Z2212 43),Z5754,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3141 109),Z7818,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4326,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1578 27),(R Z5100 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6800,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 (R Z824 u78 78) 80),Z4444,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5151 u78 78),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6877 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z3671,Z181,Z181⟩,⟨(R u87 Z1072 87),Z4743,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1876,Z5291,Z1876,Z1876⟩,⟨(R u113 Z2713 113),(R Z7238 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R u56 Z1221 56),Z4876,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2048 u111 111),Z5599,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 Z2947 60),(R Z7644 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4152 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5014,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5816,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u94 Z3199 94)⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z907,Z4549,Z907,Z907⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),Z6959,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1119 u30 30),(R Z4767 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 Z1930 109),Z5341,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2768,Z7288,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z381 80),Z4008,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1287,(R Z4912 u78 78),Z1287,Z1287⟩,⟨Z2082,Z5626,Z2082,Z2082⟩,⟨Z2991,(R Z7684 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z592 80),(R Z4186 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u94 Z1497 94),Z5056,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2307 45),Z6089,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3248⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z4581,Z989,Z989⟩,⟨Z1775,Z5215,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R Z6999 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z272,Z3774,Z272,Z272⟩,⟨(R u87 Z1175 87),Z4802,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,Z5434,Z1972,Z1972⟩,⟨(R u56 Z2795 56),(R Z7448 u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z4936,Z1335,Z1335⟩,⟨Z2176,Z5723,Z2176,Z2176⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7755 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4222,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1560 94),(R Z5079 u78 78),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2335 45),(R Z6721 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z1026,Z4652,Z1026,Z1026⟩,⟨(R u107 Z1828 107),Z5262,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7125,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z307,Z3861,Z307,Z307⟩,⟨(R u87 Z1191 87),Z4851,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1994,Z5471,Z1994,Z1994⟩,⟨(R u56 Z2856 56),(R Z7526 u28 28),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z484,Z4096,Z484,Z484⟩,⟨(R u94 Z1352 94),Z4981,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R (R u43 Z2225 43) u59 59),Z5761,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u109 Z3150 109),Z7835,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z750,Z4331,Z750,Z750⟩,⟨(R u27 Z1585 27),(R Z5118 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u112 (R u80 Z2477 80) 112),Z6823,(R u112 (R u80 Z2477 80) 112),(R u112 (R u80 Z2477 80) 112)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4464,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 (R u80 Z1654 80) 94),(R Z5158 u78 78),(R u94 (R u80 Z1654 80) 94),(R u94 (R u80 Z1654 80) 94)⟩,⟨(R u113 Z2515 113),Z6905,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z186,Z3677,Z186,Z186⟩,⟨Z1093,Z4750,Z1093,Z1093⟩,⟨Z1885,Z5301,Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7251 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3974,Z360,Z360⟩,⟨(R u87 Z1230 87),Z4883,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2053,Z5606,Z2053,Z2053⟩,⟨(R u60 Z2958 60),(R Z7650 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4158 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,Z5021,Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z5827,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z4555,Z924,Z924⟩,⟨Z1731,Z5197,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z6972 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z4773,Z1127,Z1127⟩,⟨Z1949,Z5363,Z1949,Z1949⟩,⟨Z2779,(R Z7401 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z390 80),Z4012,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1304 u91 91),(R Z4919 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u112 Z2090 112),Z5636,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R Z2995 u124 124),(R Z7692 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z602 80),Z4196,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u94 Z1501 94),(R Z5062 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2311 45),(R Z6454 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,Z4585,Z995,Z995⟩,⟨Z1781,Z5236,Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R Z7021 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨(R u87 Z1179 87),Z4811,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1979,Z5442,Z1979,Z1979⟩,⟨Z2830,(R Z7467 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,⟨(R u94 Z1339 94),Z4942,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2199,Z5731,Z2199,Z2199⟩,⟨(R u45 Z3113 45),(R (R Z7762 u28 28) u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4232,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z5087 u78 78),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u45 Z2339 45),(R Z6754 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3327⟩⟩,⟨⟨⟨Z156,Z3619,Z156,Z156⟩,⟨Z1036,Z4686,Z1036,Z1036⟩,⟨Z1841,Z5269,Z1841,Z1841⟩,⟨Z2670,Z7158,Z2670,Z2670⟩⟩,⟨⟨(R Z321 u23 23),Z3866,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1195 87),Z4858,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2017,Z5479,Z2017,Z2017⟩,⟨(R (R u56 Z2864 56) u64 64),Z7572,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨(R u27 Z1372 27),Z4985,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2230 107),Z5768,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3179 u64 64),(R Z7845 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4339,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1602,(R Z5125 u78 78),Z1602,Z1602⟩,⟨(R u112 (R Z2482 u111 111) 112),(R Z6842 u28 28),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u80 Z810 80) 112),Z4364,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1614,(R Z5141 u78 78),Z1614,Z1614⟩,⟨(R u49 Z2500 49),Z6863,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z164,Z3641,Z164,Z164⟩,⟨Z1042,(R Z4733 u78 78),Z1042,Z1042⟩,⟨Z1859,Z5277,Z1859,Z1859⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7172 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3876,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1214 56),Z4866,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2028,Z5487,Z2028,Z2028⟩,⟨(R u113 Z2921 113),(R Z7593 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4130 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5004,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u107 Z2239 107),Z5788,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨(R u94 (R u80 Z1663 80) 94),(R Z5166 u78 78),(R u94 (R u80 Z1663 80) 94),(R u94 (R u80 Z1663 80) 94)⟩,⟨(R u113 Z2521 113),Z6933,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z193,Z3684,Z193,Z193⟩,⟨Z1101,(R Z4757 u78 78),Z1101,Z1101⟩,⟨Z1890,Z5317,Z1890,Z1890⟩,⟨(R u56 Z2737 56),Z7270,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z372,Z3982,Z372,Z372⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨Z2062,Z5611,Z2062,Z2062⟩,⟨Z2965,Z7667,Z2965,Z2965⟩⟩,⟨⟨Z565,(R Z4167 u78 78),Z565,Z565⟩,⟨(R Z1488 u30 30),Z5030,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2297 45),Z5862,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4562,Z932,Z932⟩,⟨Z1768,Z5206,Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z6982 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,Z3739,Z258,Z258⟩,⟨(R u94 Z1135 94),Z4778,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1964,Z5376,Z1964,Z1964⟩,⟨(R Z2784 u120 120),(R Z7424 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z399 80),Z4020,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5709,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7729 u64 64),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u80 Z610 80),Z4214,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u94 Z1547 94),(R Z5067 u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u109 Z2322 109),(R (R Z6566 u28 28) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z4620,Z1005,Z1005⟩,⟨(R u43 Z1793 43),Z5241,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2616 113),(R Z7030 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z3842,Z296,Z296⟩,⟨(R u87 Z1184 87),Z4830,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1987,Z5458,Z1987,Z1987⟩,⟨(R u56 Z2843 56),(R Z7491 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,⟨(R u94 Z1345 94),Z4957,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2205,Z5742,Z2205,Z2205⟩,⟨(R u109 Z3134 109),(R Z7807 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4252,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u27 Z1573 27),(R Z5094 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2361 109),Z6787,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3436,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 (R u80 Z821 80) 112),Z4430,(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5148 u78 78),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z176,Z3654,Z176,Z176⟩,⟨Z1067,Z4740,Z1067,Z1067⟩,⟨Z1866,Z5284,Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z7225,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3880,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1218,Z4870,Z1218,Z1218⟩,⟨(R Z2044 u111 111),Z5498,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2937 113),(R Z7633 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,(R Z4148 u78 78),Z512,Z512⟩,⟨Z1456,Z5011,Z1456,Z1456⟩,⟨(R u43 Z2244 43),Z5801,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4532,Z904,Z904⟩,⟨(R u80 Z1671 80),(R Z5176 u78 78),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2525 49),Z6942,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,(R Z4761 u78 78),Z1108,Z1108⟩,⟨(R u109 Z1918 109),Z5321,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2750 56),Z7280,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z378 u16 16),Z3997,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1267 27),(R Z4908 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u112 Z2077 112),Z5619,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2982,Z7676,Z2982,Z2982⟩⟩,⟨⟨(R Z589 u28 28),(R Z4183 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u94 Z1494 94),Z5040,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2301 45),Z6007,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z968 87),Z4566,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1772,Z5212,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z6993 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3767,Z267,Z267⟩,⟨Z1140,Z4786,Z1140,Z1140⟩,⟨Z1968,Z5391,Z1968,Z1968⟩,⟨(R u56 Z2789 56),(R Z7433 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1330 u28 28) u30 30),Z4930,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2155,Z5716,Z2155,Z2155⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7748 u28 28),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4218,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1554 94),(R Z5075 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2327 109),(R Z6685 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,Z4628,Z1022,Z1022⟩,⟨(R u107 Z1818 107),Z5259,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7035 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u87 Z1188 87),Z4837,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1991,Z5465,Z1991,Z1991⟩,⟨(R u56 Z2850 56),Z7508,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,⟨Z1349,Z4964,Z1349,Z1349⟩,⟨(R u43 Z2214 43),Z5755,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R Z7826 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4328,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1579 27),(R Z5101 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5155 u78 78),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6883 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z3672,Z182,Z182⟩,⟨Z1076,Z4744,Z1076,Z1076⟩,⟨Z1877,Z5292,Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨(R Z1222 u23 23),Z4877,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2049,Z5600,Z2049,Z2049⟩,⟨(R u60 Z2949 60),(R Z7646 u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4154 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5015,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u43 Z2251 43),Z5817,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4552,Z908,Z908⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6961 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1121 u30 30),Z4768,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z1931 109),Z5342,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2769,(R Z7291 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z384 80),Z4009,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1299,(R Z4913 u78 78),Z1299,Z1299⟩,⟨(R u112 Z2084 112),Z5630,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2992,(R Z7687 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z594,(R Z4187 u78 78),Z594,Z594⟩,⟨(R u94 Z1498 94),(R Z5057 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2308 45),(R Z6097 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3252⟩⟩,⟨⟨⟨Z87,Z3564,Z87,Z87⟩,⟨Z990,Z4582,Z990,Z990⟩,⟨Z1778,Z5216,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R (R Z7000 u28 28) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z273,Z3813,Z273,Z273⟩,⟨(R u87 Z1176 87),Z4803,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1973,Z5435,Z1973,Z1973⟩,⟨Z2827,(R Z7449 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1336,Z4937,Z1336,Z1336⟩,⟨Z2177,Z5724,Z2177,Z2177⟩,⟨Z3105,(R Z7757 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z660 109),Z4224,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1563 94),(R Z5080 u78 78),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 Z2336 45),Z6725,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1030,Z4666,Z1030,Z1030⟩,⟨Z1833,Z5266,Z1833,Z1833⟩,⟨(R u56 Z2647 56),(R Z7131 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨(R u87 Z1192 87),Z4852,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1995,Z5472,Z1995,Z1995⟩,⟨(R u56 Z2859 56),(R Z7529 u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z488,Z4098,Z488,Z488⟩,⟨Z1353,Z4982,Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z5762,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R Z7836 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u80 Z751 80),Z4332,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1588,(R Z5119 u78 78),Z1588,Z1588⟩,⟨(R u112 (R u80 Z2479 80) 112),Z6824,(R u112 (R u80 Z2479 80) 112),(R u112 (R u80 Z2479 80) 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4465,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1656,(R Z5159 u78 78),Z1656,Z1656⟩,⟨(R u113 Z2516 113),Z6911,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z187,Z3679,Z187,Z187⟩,⟨Z1095,(R Z4751 u78 78),Z1095,Z1095⟩,⟨Z1886,Z5302,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7252 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,Z3976,Z363,Z363⟩,⟨(R u87 Z1232 87),Z4887,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u56 Z2055 56),Z5607,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u60 Z2959 60),(R (R Z7651 u28 28) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4159 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1477,Z5022,Z1477,Z1477⟩,⟨(R u107 Z2272 107),Z5837,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z925,Z4556,Z925,Z925⟩,⟨Z1742,Z5198,Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6976,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨(R u94 Z1129 94),Z4774,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1950,Z5367,Z1950,Z1950⟩,⟨Z2780,Z7406,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z393 80),Z4013,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1305,(R Z4920 u78 78),Z1305,Z1305⟩,⟨(R u112 Z2093 112),Z5641,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z2996 u124 124),(R Z7693 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z603 80),Z4202,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1506,(R Z5063 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2312 45),Z6469,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z996,Z4587,Z996,Z996⟩,⟨Z1782,Z5237,Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z7022,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,⟨(R u87 Z1180 87),Z4812,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1981,Z5454,Z1981,Z1981⟩,⟨(R u87 Z2831 87),Z7474,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,⟨(R u94 Z1340 94),Z4950,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2201,Z5732,Z2201,Z2201⟩,⟨(R u45 Z3115 45),(R Z7764 u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4245,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z5089 u78 78),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6758,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3328⟩⟩,⟨⟨⟨Z158,Z3620,Z158,Z158⟩,⟨Z1037,Z4688,Z1037,Z1037⟩,⟨Z1844,Z5270,Z1844,Z1844⟩,⟨(R (R Z2675 u120 120) u124 124),Z7159,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z329 87),Z3868,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),Z4859,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2018,Z5480,Z2018,Z2018⟩,⟨(R (R u56 Z2865 56) u64 64),Z7574,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,⟨(R u27 Z1374 27),Z4989,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 Z2232 107),Z5772,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7847 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4340,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u87 Z1607 87),(R Z5126 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2490 49),(R Z6843 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z811 80),Z4426,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u87 Z1618 87),(R Z5142 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),Z6869,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3649,Z165,Z165⟩,⟨(R Z1063 u23 23),Z4734,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1861,Z5278,Z1861,Z1861⟩,⟨Z2681,(R Z7192 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z340 87),Z3877,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,Z4867,Z1215,Z1215⟩,⟨Z2035,Z5492,Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z7595 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4132 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u27 Z1386 27) u59 59),Z5005,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u107 Z2240 107),Z5789,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4524,Z894,Z894⟩,⟨(R u94 Z1664 94),(R Z5170 u78 78),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2522,Z6934,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3686,Z194,Z194⟩,⟨Z1102,(R Z4758 u78 78),Z1102,Z1102⟩,⟨(R u45 Z1892 45),Z5318,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2745 56),(R Z7271 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z374 u16 16),Z3984,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u27 Z1255 27),(R Z4904 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u56 Z2065 56),Z5615,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2971,(R Z7672 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4168 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1489 u30 30),Z5034,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2298 45),Z5957,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,Z4563,Z933,Z933⟩,⟨Z1769,Z5207,Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z6986,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R u94 Z1136 94),Z4782,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1965,Z5380,Z1965,Z1965⟩,⟨Z2785,Z7428,Z2785,Z2785⟩⟩,⟨⟨Z402,Z4022,Z402,Z402⟩,⟨Z1317,Z4927,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5710,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z3066 60),(R Z7742 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z615,Z4215,Z615,Z615⟩,⟨(R u94 Z1549 94),(R Z5071 u78 78),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2323 109),Z6657,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,Z4625,Z1008,Z1008⟩,⟨(R u43 Z1802 43),Z5245,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),Z7031,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3847,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1185 87),Z4831,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1988,Z5462,Z1988,Z1988⟩,⟨(R u56 Z2844 56),(R Z7502 u28 28),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z472,Z4081,Z472,Z472⟩,⟨(R u94 Z1346 94),Z4958,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2206,Z5752,Z2206,Z2206⟩,⟨(R u109 Z3137 109),(R Z7814 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4276,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1575,(R Z5095 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2363 109),Z6788,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u80 Z822 80) 112),Z4431,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5149 u78 78),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6873 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z177,Z3656,Z177,Z177⟩,⟨(R Z1068 u23 23),Z4741,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1867,Z5286,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z7228 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3881,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u56 Z1219 56),Z4874,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2046 u111 111),Z5508,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2942,Z7637,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z516 43),(R Z4150 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1460 u91 91),Z5012,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5805,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4545,Z905,Z905⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6945 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z4762 u78 78),Z1111,Z1111⟩,⟨(R u109 Z1924 109),Z5325,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2754,Z7281,Z2754,Z2754⟩⟩,⟨⟨(R Z379 u16 16),Z3999,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1279,(R Z4910 u78 78),Z1279,Z1279⟩,⟨Z2079,Z5623,Z2079,Z2079⟩,⟨Z2989,(R Z7677 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4184 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u94 Z1495 94),Z5045,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2303 45),Z6078,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z969 87),Z4567,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1773,Z5213,Z1773,Z1773⟩,⟨Z2575,(R Z6995 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z270,Z3769,Z270,Z270⟩,⟨(R u94 Z1141 94),Z4789,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1969,Z5432,Z1969,Z1969⟩,⟨(R u56 Z2790 56),(R Z7434 u28 28),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z4931,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2173,Z5718,Z2173,Z2173⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R (R Z7753 u28 28) u64 64),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4219,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1556 94),(R Z5077 u78 78),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6686 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z4644,Z1023,Z1023⟩,⟨(R u107 Z1819 107),Z5260,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2640 56),(R Z7036 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z304,Z3859,Z304,Z304⟩,⟨(R u87 Z1189 87),Z4849,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1992,Z5466,Z1992,Z1992⟩,⟨(R u56 Z2852 56),(R Z7512 u28 28),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,⟨(R u94 Z1350 94),Z4965,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2216 43),Z5759,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),Z7833,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4329,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,(R Z5116 u78 78),Z1582,Z1582⟩,⟨(R u112 (R u80 Z2474 80) 112),Z6812,(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1652 94),(R Z5156 u78 78),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2513 113),(R Z6900 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,Z3674,Z183,Z183⟩,⟨(R u87 Z1082 87),Z4745,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1879,Z5296,Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z7249 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨(R u87 Z1228 87),Z4881,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2050,Z5601,Z2050,Z2050⟩,⟨(R u60 Z2950 60),(R Z7647 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4156 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5019,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5821,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4553,Z920,Z920⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5193,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z6967,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1123 94),Z4769,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1939,Z5343,Z1939,Z1939⟩,⟨Z2770,(R Z7292 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z387 80),Z4010,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1301 u91 91),(R Z4914 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u112 Z2086 112),Z5631,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R Z2993 u124 124),(R Z7689 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4188 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u94 Z1499 94),(R Z5058 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2309 45),(R Z6194 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z992,Z4583,Z992,Z992⟩,⟨Z1779,Z5220,Z1779,Z1779⟩,⟨(R u49 Z2591 49),(R Z7015 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,Z3823,Z277,Z277⟩,⟨(R u87 Z1177 87),Z4805,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1975,Z5436,Z1975,Z1975⟩,⟨(R u87 Z2828 87),(R Z7451 u28 28),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z455,(R Z4050 u78 78),Z455,Z455⟩,⟨Z1337,Z4939,Z1337,Z1337⟩,⟨Z2178,Z5726,Z2178,Z2178⟩,⟨(R u45 Z3108 45),(R (R Z7758 u28 28) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z663 109),Z4228,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z5081 u78 78),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u45 Z2337 45),(R Z6730 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩⟩,⟨⟨⟨Z146,Z3617,Z146,Z146⟩,⟨Z1032,Z4668,Z1032,Z1032⟩,⟨Z1837,Z5267,Z1837,Z1837⟩,⟨(R u60 Z2648 60),(R Z7132 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,⟨(R u87 Z1193 87),Z4853,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,Z5473,Z1996,Z1996⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7530 u28 28) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨Z1357,Z4983,Z1357,Z1357⟩,⟨(R u107 Z2228 107),Z5766,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3153,(R Z7839 u64 64),Z3153,Z3153⟩⟩,⟨⟨(R u80 Z752 80),Z4337,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1591 27),(R Z5120 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u112 (R u80 Z2480 80) 112),(R Z6828 u64 64),(R u112 (R u80 Z2480 80) 112),(R u112 (R u80 Z2480 80) 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4468,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1658,(R Z5163 u78 78),Z1658,Z1658⟩,⟨(R u113 Z2517 113),Z6913,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z3680,Z189,Z189⟩,⟨Z1096,(R Z4752 u78 78),Z1096,Z1096⟩,⟨Z1887,Z5312,Z1887,Z1887⟩,⟨Z2731,(R Z7253 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z365,(R Z3977 u78 78),Z365,Z365⟩,⟨(R u87 Z1233 87),Z4888,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2056,Z5608,Z2056,Z2056⟩,⟨(R u60 Z2960 60),Z7661,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4160 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1478,Z5023,Z1478,Z1478⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5841,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z4558,Z929,Z929⟩,⟨Z1754,Z5199,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6977,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨(R u94 Z1130 94),Z4775,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1955,Z5373,Z1955,Z1955⟩,⟨(R Z2781 u120 120),Z7411,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4014,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1306 u91 91),Z4921,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R Z2098 u120 120),Z5642,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2998 u124 124),(R Z7695 u28 28),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z607,Z4204,Z607,Z607⟩,⟨Z1507,(R Z5064 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z6486,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,Z4588,Z999,Z999⟩,⟨Z1784,Z5238,Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z7023,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨(R u87 Z1181 87),Z4827,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,Z5455,Z1982,Z1982⟩,⟨(R u87 Z2833 87),(R Z7478 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,⟨Z1342,Z4953,Z1342,Z1342⟩,⟨Z2202,Z5736,Z2202,Z2202⟩,⟨(R u45 Z3119 45),(R (R Z7765 u28 28) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4246,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z5091 u78 78),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6779,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3335⟩⟩,⟨⟨⟨Z159,Z3632,Z159,Z159⟩,⟨Z1039,Z4692,Z1039,Z1039⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨(R (R Z2676 u120 120) u124 124),Z7161,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨(R u87 Z1198 87),Z4860,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2020,Z5481,Z2020,Z2020⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7577 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z501,(R Z4122 u78 78),Z501,Z501⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z4990,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u107 Z2233 107),Z5773,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7848 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4342,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1608,(R Z5138 u78 78),Z1608,Z1608⟩,⟨(R u49 Z2491 49),(R Z6846 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 (R u80 Z812 80) 112),Z4428,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R Z1621 u91 91),(R Z5146 u78 78),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2506 113),Z6870,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z174,Z3652,Z174,Z174⟩,⟨(R Z1064 u23 23),Z4736,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1862,Z5279,Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R Z7205 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3878,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u56 Z1216 56),Z4868,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2038,Z5493,Z2038,Z2038⟩,⟨(R u113 Z2930 113),(R (R Z7596 u28 28) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4140 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1450,Z5006,Z1450,Z1450⟩,⟨(R (R u107 Z2241 107) u111 111),Z5790,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u94 Z3188 94)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,Z4528,Z895,Z895⟩,⟨(R u94 (R u80 Z1665 80) 94),(R Z5171 u78 78),(R u94 (R u80 Z1665 80) 94),(R u94 (R u80 Z1665 80) 94)⟩,⟨(R u49 Z2523 49),(R Z6936 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R Z4759 u78 78),Z1105,Z1105⟩,⟨(R u45 Z1898 45),Z5319,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2748 56),Z7276,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z375 u16 16),Z3990,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1258 27),(R Z4905 u78 78),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u56 Z2068 56),Z5616,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2978,Z7673,Z2978,Z2978⟩⟩,⟨⟨(R Z587 u16 16),(R Z4181 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1490 u30 30),Z5035,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2299 45),Z6005,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z4564,Z934,Z934⟩,⟨Z1770,Z5209,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6988,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u94 Z1138 94),Z4783,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1966,Z5381,Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z7429,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z406,Z4025,Z406,Z406⟩,⟨Z1327,Z4928,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5711,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7744 u28 28),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z618,Z4216,Z618,Z618⟩,⟨(R u94 Z1550 94),(R Z5072 u78 78),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2325 109),Z6666,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,Z4626,Z1017,Z1017⟩,⟨Z1807,Z5246,Z1807,Z1807⟩,⟨Z2628,Z7032,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),Z3848,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1186 87),Z4832,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1989,Z5463,Z1989,Z1989⟩,⟨(R u56 Z2846 56),Z7506,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,⟨Z1347,Z4959,Z1347,Z1347⟩,⟨(R u43 Z2211 43),Z5753,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3139 109),(R Z7817 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z724,Z4291,Z724,Z724⟩,⟨Z1576,(R Z5096 u78 78),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6794,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3439,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 (R u80 Z823 80) 112),Z4432,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5150 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),Z6875,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3660,Z179,Z179⟩,⟨(R u87 Z1070 87),Z4742,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1875,Z5290,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7234,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R u56 Z1220 56),Z4875,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2047 u111 111),Z5598,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2946,Z7639,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z519 43),(R Z4151 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5013,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u43 Z2246 43),Z5806,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z4548,Z906,Z906⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6958 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R Z4766 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1925 109),Z5326,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2759,(R Z7286 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z380,Z4006,Z380,Z380⟩,⟨Z1286,(R Z4911 u78 78),Z1286,Z1286⟩,⟨(R u112 Z2080 112),Z5624,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2990,(R Z7681 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4185 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u94 Z1496 94),Z5046,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u91 91),Z4568,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1774,Z5214,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z6997 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z271,Z3773,Z271,Z271⟩,⟨Z1144,Z4800,Z1144,Z1144⟩,⟨Z1970,Z5433,Z1970,Z1970⟩,⟨(R u56 Z2793 56),(R Z7447 u28 28),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1334 94),Z4935,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2175,Z5719,Z2175,Z2175⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7754 u28 28),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4220,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1558 94),(R Z5078 u78 78),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2334 45),(R Z6687 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,Z4648,Z1024,Z1024⟩,⟨(R u107 Z1827 107),Z5261,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7052 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,⟨(R u87 Z1190 87),Z4850,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1993,Z5467,Z1993,Z1993⟩,⟨(R u56 Z2853 56),(R Z7525 u28 28),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z483,Z4092,Z483,Z483⟩,⟨(R u94 Z1351 94),Z4980,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2223 43),Z5760,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),Z7834,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4330,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1584 27),(R Z5117 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R Z6819 u28 28),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4448,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 Z1653 94),(R Z5157 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2514 113),Z6904,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3675,Z185,Z185⟩,⟨(R u87 Z1083 87),Z4749,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1884,Z5297,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z7250 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3886,Z359,Z359⟩,⟨(R u87 Z1229 87),Z4882,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2052 56),Z5602,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 Z2957 60),(R Z7648 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4157 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1465 u124 124),Z5020,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5826,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z4554,Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5195,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6970 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1126 94),Z4771,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1943,Z5345,Z1943,Z1943⟩,⟨Z2777,Z7399,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z388 80),Z4011,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1302 u91 91),(R Z4915 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2088,Z5632,Z2088,Z2088⟩,⟨(R Z2994 u124 124),(R Z7691 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z597 80),Z4194,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u94 Z1500 94),(R Z5060 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2310 45),Z6319,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨Z1780,Z5221,Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z7016,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3826,Z283,Z283⟩,⟨(R u87 Z1178 87),Z4807,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1976,Z5437,Z1976,Z1976⟩,⟨(R u87 Z2829 87),(R (R Z7452 u28 28) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),Z459,Z459⟩,⟨(R u94 Z1338 94),Z4941,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2179,Z5730,Z2179,Z2179⟩,⟨(R u45 Z3111 45),(R Z7759 u28 28),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4230,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1567 94),(R Z5086 u78 78),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u45 Z2338 45),Z6742,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3326⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z1033,Z4672,Z1033,Z1033⟩,⟨Z1840,Z5268,Z1840,Z1840⟩,⟨Z2664,(R (R Z7136 u28 28) u64 64),Z2664,Z2664⟩⟩,⟨⟨Z318,Z3864,Z318,Z318⟩,⟨(R u87 Z1194 87),Z4857,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2015,Z5475,Z2015,Z2015⟩,⟨(R u56 Z2863 56),(R Z7568 u28 28),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,⟨(R u27 Z1371 27),Z4984,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2229 107),Z5767,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3158,(R Z7842 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z753 80),Z4338,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u87 Z1600 87),(R Z5121 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u112 (R u80 Z2481 80) 112),Z6833,(R u112 (R u80 Z2481 80) 112),(R u112 (R u80 Z2481 80) 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1661 80),(R Z5164 u78 78),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2518 113),Z6914,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z191,Z3682,Z191,Z191⟩,⟨Z1098,(R Z4753 u78 78),Z1098,Z1098⟩,⟨Z1888,Z5314,Z1888,Z1888⟩,⟨Z2734,(R Z7255 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z366,(R Z3978 u78 78),Z366,Z366⟩,⟨Z1239,Z4892,Z1239,Z1239⟩,⟨(R u56 Z2059 56),Z5609,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 Z2961 60),Z7663,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4164 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1479,Z5027,Z1479,Z1479⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5842,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,Z4560,Z930,Z930⟩,⟨Z1755,Z5201,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6978,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z249,Z3733,Z249,Z249⟩,⟨Z1131,Z4776,Z1131,Z1131⟩,⟨Z1956,Z5374,Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R Z7413 u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z396 80),Z4015,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5652,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3037 107),(R (R Z7696 u28 28) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z608 80),Z4212,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1518,(R Z5065 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2316 109),(R Z6549 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,Z4600,Z1001,Z1001⟩,⟨(R u43 Z1789 43),Z5239,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7024,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1182 87),Z4828,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1985,Z5456,Z1985,Z1985⟩,⟨(R Z2834 u120 120),(R Z7482 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z466,Z4070,Z466,Z466⟩,⟨Z1343,Z4955,Z1343,Z1343⟩,⟨Z2203,Z5737,Z2203,Z2203⟩,⟨(R u45 Z3121 45),(R (R Z7767 u28 28) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4247,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R Z5092 u78 78),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6781,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3337⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z1040,Z4729,Z1040,Z1040⟩,⟨Z1853,Z5275,Z1853,Z1853⟩,⟨(R Z2678 u124 124),(R Z7166 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨(R u87 Z1199 87),Z4861,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2021,Z5482,Z2021,Z2021⟩,⟨Z2893,(R Z7578 u28 28),Z2893,Z2893⟩⟩,⟨⟨Z505,(R Z4124 u78 78),Z505,Z505⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5002,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u107 Z2234 107),Z5777,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7851 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z776 u111 111),Z4344,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u87 Z1612 87),(R Z5139 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2495 49),(R (R Z6847 u28 28) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42783 ok42783)
