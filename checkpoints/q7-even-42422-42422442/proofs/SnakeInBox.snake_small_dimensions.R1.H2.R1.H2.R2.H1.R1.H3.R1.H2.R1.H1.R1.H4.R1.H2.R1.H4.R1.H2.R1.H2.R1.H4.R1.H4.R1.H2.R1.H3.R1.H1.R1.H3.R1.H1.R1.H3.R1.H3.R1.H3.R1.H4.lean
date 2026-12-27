import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 999903581552459918) (lf 9371900831738748370960) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217785703672605851654) (lf 954873085050912840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181))) (node (node (lf 1188989885118226438) (lf 105564056190992) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055131661) (lf 1144030863786229844) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 129757338894444) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 846774598292095024) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891648401540) (lf 954870333990141982) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390276241) (lf 98967322083358) (lf 97318390276241) (lf 97318390276241)) (node (lf 679955) (lf 7010501415318493364236) (lf 679955) (lf 679955)) (lf 8523833451)) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 12685107381) (lf 927851485676027976) (lf 12685107381) (lf 12685107381)) (node (lf 1810587) (lf 846773496901402644) (lf 1810587) (lf 1810587)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 900806797093830686) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 8265069196502723313736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 17181868148) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 12886237336) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 109962437656604) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 93467615510536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718443) (lf 8707908134668730171440) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671497359) (lf 1008900885470511148) (lf 10671497359) (lf 10671497359)) (node (lf 1089973376418857106) (lf 9371720695450234617886) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 846774595876175884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846332141)) (node (node (lf 954846693886673028) (lf 1143997877900525584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114341567) (lf 927847087897952300) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 134151425392676) (lf 6241820701) (lf 6241820701)) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 105564660236332) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302231115) (lf 1071933684510777356) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1098981674178215972) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 12885188636) (lf 11476770955) (lf 11476770955)) (node (lf 12819243175) (lf 112162266251292) (lf 12819243175) (lf 12819243175)) (node (lf 53331750412361) (lf 1044938476770623496) (lf 53331750412361) (lf 53331750412361)) (node (lf 7047094321) (lf 1044942878306795588) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898505) (lf 105565599064122) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 900825489194156062) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827015) (lf 1153055654421626892) (lf 1827015) (lf 1827015)) (lf 1126034063100707004)) (node (node (lf 972861642219094152) (lf 9371657637358869921808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441906352) (lf 112163072409676) (lf 140750441906352) (lf 140750441906352)) (node (lf 1843297) (lf 129753781469226) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915957384) (lf 954865385785163834) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939109294114947140) (lf 15839518828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261412394) (lf 1153025969352065062) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 24740957888517) (lf 107213659291678) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780697633505422) (lf 139650862661660) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858317001) (lf 90169349013516) (lf 114912858317001) (lf 114912858317001)) (node (lf 1675403390463279188) (lf 8707800059272789360708) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114910844559503) (lf 116561118781524) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015911276699) (lf 1008900885806055468) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 7674638246268285353998) (lf 14564368537) (lf 14564368537)) (lf 17249067201)) (node (node (lf 12550627467) (lf 7822257235954015617040) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 900825491073204282) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 129754318340146) (lf 1925349) (lf 1925349)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 12080840732) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 954875284074168396) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 129756331606096) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 954852740864573456) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 98966649946140) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 5239505895649074839560) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1062952877964492848) (lf 15906676941) (lf 15906676941))) (node (node (lf 17043571204103) (lf 94569275613228) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466419) (lf 918826693564137502) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 846767998806310924) (lf 1728659) (lf 1728659)) (lf 2089211)) (node (node (lf 46731190509587) (lf 83572547616784) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559213) (lf 1008919577503727694) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 7674701299961603538964) (lf 1728715) (lf 1728715)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 1008893188150919198) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 8265096220299510841420) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 7010528450110397169700) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 113262785134670) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577741) (lf 139649252048924) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 114358336749576) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 1153051258790969392) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124955787) (lf 12886376483) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517816152213) (lf 918833290633904158) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 1044938477039058956) (lf 729159) (lf 729159)) (lf 17248985277)) (node (node (lf 1237015) (lf 105562780172304) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 8265069181109560524844) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843421) (lf 12617826342) (lf 1843421) (lf 1843421)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 1144008873553674284) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 14161313828) (lf 5302214667) (lf 5302214667)) (node (lf 860261) (lf 7674728330355460833316) (lf 860261) (lf 860261))) (node (node (lf 13624270987) (lf 109962102112284) (lf 13624270987) (lf 13624270987)) (node (lf 16040583345) (lf 139650057355292) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412305) (lf 1153052355618258952) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657385142991847472) (lf 1071971073140834384) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 44533509398541) (lf 927848738104918074) (lf 44533509398541) (lf 44533509398541)) (node (lf 516135) (lf 1008911880251244574) (lf 516135) (lf 516135)) (node (lf 1630359) (lf 12617629710) (lf 1630359) (lf 1630359)) (lf 1720444884831944766)) (node (node (lf 118757524668552) (lf 900812294115098640) (lf 118757524668552) (lf 118757524668552)) (node (lf 1630403) (lf 139650863104126) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 12617908272) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 10994736873683535806474) (lf 112163072180300) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114897932) (lf 116011094556710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 846774597889441834) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 98966986539038) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176731336846) (lf 1008916274136809500) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 97865930522636) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547861) (lf 8781695128555888640080) (lf 16443547861) (lf 16443547861))) (node (node (lf 114910844559497) (lf 123158187999299) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816351084699) (lf 109963243749448) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 1062952875682791438) (lf 761931) (lf 761931)) (lf 3162371)) (node (node (lf 1279072873654468628) (lf 918839886764146704) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747289221) (lf 1008911882130292794) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 13154877508) (lf 1925351) (lf 1925351)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 116558433779740) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 1008919579114340430) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 129757942218856) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 1144021517400522768) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 918821190502694940) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 7010393326728413020168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 8560145030894435418160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961593089371192508422) (lf 123156577935456) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 102816485367955) (lf 810742501530239006) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762089264516544363790356) (lf 8707628891700623392780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 99516071190675) (lf 98966248226832) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341791) (lf 105565197271084) (lf 4228341791) (lf 4228341791)) (node (lf 1663131) (lf 97867541135396) (lf 1663131) (lf 1663131)) (lf 3293455))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 102265856917562) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035209) (lf 9371954909019137376334) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 8707655926492527198244) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 139648916717694) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 900814488306286620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 17180983304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976913) (lf 1044938479589195826) (lf 7449976913) (lf 7449976913))) (node (node (lf 13892706439) (lf 113261778591822) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460773) (lf 1144013272002838558) (lf 134702859460773) (lf 134702859460773)) (node (lf 12617996333166321254422) (lf 140750105968652) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 16443613405)) (node (node (lf 253975) (lf 1143993478645252112) (lf 253975) (lf 253975)) (node (lf 141300197744829) (lf 9371954890327439704108) (lf 141300197744829) (lf 141300197744829)) (node (lf 794719) (lf 129753513033766) (lf 794719) (lf 794719)) (lf 3440927))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 112162266873932) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 14966718512) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 846774597621006374) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 116559171977244) (lf 1155085) (lf 1155085)) (node (lf 16040419495) (lf 954865381221548060) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 846754804666581004) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 1099005865044639848) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429028706310520840) (lf 1144016568389754938) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 34638576115755) (lf 9371864810638310735902) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 129751902421006) (lf 6510288981) (lf 6510288981)) (lf 141304358887615)) (node (node (lf 1946378251) (lf 8264916043329066860560) (lf 1946378251) (lf 1946378251)) (node (lf 46734143692805) (lf 1008916279774150728) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005191888) (lf 127555160834096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 139650862874750) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 116011228954686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 1044938479052324906) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787525) (lf 837756396606275614) (lf 112709673787525) (lf 112709673787525)) (node (lf 167129056116752) (lf 1144026463994478620) (lf 167129056116752) (lf 167129056116752)) (node (lf 123709085556881) (lf 114358605185036) (lf 123709085556881) (lf 123709085556881)) (node (lf 1103514964915290292) (lf 8781713156148537688168) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936845489248256140) (lf 918844288233209928) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9224227824150620029082) (lf 1008908582387449914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007699) (lf 96766955749396) (lf 1007699) (lf 1007699)) (lf 3285391)) (node (node (lf 1302559) (lf 1144019868133081104) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 8265060181606887161914) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 15973449838) (lf 1990891) (lf 1990891)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 1315075282931302404) (lf 774706007527227422) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99135754527527676485877828) (lf 1144037463540351072) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 130857722298476) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 12080930968) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 94569274638364) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465414) (lf 7010402333927667777544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 8560226095687728234544) (lf 8523735143) (lf 8523735143))) (node (node (lf 113809185431691) (lf 105564659351587) (lf 113809185431691) (lf 113809185431691)) (node (lf 837768498751226002) (lf 7527046288075924013086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206597) (lf 7674638245168773726220) (lf 134705007206597) (lf 134705007206597)) (lf 16846250171)) (node (node (lf 117108257235077) (lf 918817896531591184) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575611) (lf 8264979109117012951084) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 114360215797796) (lf 6510321749) (lf 6510321749)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 123156577845344) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 14161117196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 936852087592583204) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 94568939094044) (lf 5033287691) (lf 5033287691)) (node (lf 11879669927) (lf 1144008871808172060) (lf 11879669927) (lf 11879669927)) (node (lf 44535523156041) (lf 846773496096096264) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449747505) (lf 1044939579771912254) (lf 7449747505) (lf 7449747505))) (node (node (lf 9346855575561) (lf 139650057658494) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 7600896314765679738910) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 1153029266142167052) (lf 2023641) (lf 2023641)) (lf 1153058959936815324)) (node (node (lf 10671546515) (lf 864777999537651728) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231151792) (lf 954865387664212026) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843423) (lf 12617859114) (lf 1843423) (lf 1843423)) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 792726454291169416) (lf 139650057568382) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8634004080183119200394) (lf 14966833214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108407095464) (lf 1044938478783889446) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 15944059559941) (lf 139651063988252) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819161231) (lf 112163071557660) (lf 12819161231) (lf 12819161231)) (node (lf 6510223433) (lf 6051198665889813790732) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 140753327587436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316511015053) (lf 109964048269379) (lf 97316511015053) (lf 97316511015053)) (node (lf 105016045559963) (lf 9371954882630858309662) (lf 105016045559963) (lf 105016045559963)) (node (lf 794713) (lf 846767998940528654) (lf 794713) (lf 794713)) (lf 9445881521099197104318)) (node (node (lf 10671579283) (lf 954862086713409552) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 1144027567130394702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 17181311024) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3277107))) (node (node (node (lf 1188959098322862084) (lf 734173610343907344) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772115115) (lf 1008918476918358092) (lf 15772115115) (lf 15772115115)) (node (lf 130306960662733) (lf 122609506680912) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742797) (lf 140750106214442) (lf 7315742797) (lf 7315742797))) (node (node (lf 918813498284261508) (lf 900827138461597726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460905) (lf 1008922871206674460) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322190992) (lf 17181016076) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958569)) (node (node (lf 82814444134824463330082835) (lf 954876383787122766) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115557187765) (lf 113262583939150) (lf 106115557187765) (lf 106115557187765)) (node (lf 1007643) (lf 17181081620) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 10551960982613777367054) (lf 9371864802941729341456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 9371900854828492554298) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 134153170223166) (lf 1597603) (lf 1597603)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 999903581552427150) (lf 9371954874934276915216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893181639) (lf 1008916280579457096) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 134153572876356) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188989885118226436) (lf 107215269789712) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 59926672416811) (lf 1144037460855996512) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 130856045215854) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 882808892869345328) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 837761900271321118) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 7231862344203410636812) (lf 1745107) (lf 1745107)) (lf 8523833403)) (node (node (lf 12013756563) (lf 1144037459110920227) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 1008916278968844360) (lf 12685107373) (lf 12685107373)) (node (lf 1827019) (lf 855787293226024980) (lf 1827019) (lf 1827019)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 918821195603345438) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 9371900862525073948744) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 846768000416923684) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 12886147139) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 112161460944924) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 96766150443016) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 8781695110963702595632) (lf 16040943823) (lf 16040943823))) (node (node (lf 113810124972175) (lf 1008913530458210348) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995749) (lf 837768497341087774) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 855787292689154060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332093)) (node (node (lf 954862087250813074) (lf 711647907975233552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 140200686117023) (lf 954868685662224428) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 17181212708) (lf 6241755165) (lf 6241755165)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 927836091439497260) (lf 15503515783) (lf 15503515783)) (node (lf 7181279307) (lf 140746884276236) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 140750106165284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 12886237212) (lf 13624254603) (lf 13624254603)) (node (lf 11879637135) (lf 113261777895452) (lf 11879637135) (lf 11879637135)) (node (lf 5436465225) (lf 1062952875280138248) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479568) (lf 1071964476071067716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44533509398543) (lf 107215270133818) (lf 44533509398543) (lf 44533509398543)) (node (lf 516147) (lf 918839887703670814) (lf 516147) (lf 516147)) (node (lf 2023647) (lf 90169483231246) (lf 2023647) (lf 2023647)) (lf 1153055660864929980)) (node (node (lf 118757524684948) (lf 774711504548495376) (lf 118757524684948) (lf 118757524684948)) (node (lf 565315) (lf 113262584037454) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 134151828045866) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915941000) (lf 1008908581313708090) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344237589254090412032012) (lf 16376291444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 846773498377797674) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 774706000279396382) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176731369638) (lf 918844280247222300) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573325) (lf 91268860657676) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662549) (lf 1153049061109858372) (lf 16443662549) (lf 16443662549))) (node (node (lf 97316510998665) (lf 116561320345684) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001528610995) (lf 1144008874627416108) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272265) (lf 882808890587643918) (lf 15101272265) (lf 15101272265)) (lf 141304358772929)) (node (node (lf 837756402512576650) (lf 8264979093723850162192) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 918839889582719034) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 134152364916786) (lf 1990885) (lf 1990885)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 102264782405660) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 1008918479602712652) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 130855843250256) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325703) (lf 954870333050617872) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 837756396002066460) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 76974940848136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 1071960077219250224) (lf 15906676909) (lf 15906676909))) (node (node (lf 43432789811215) (lf 102265857007674) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959840787) (lf 954855490583167006) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 6494019602851450667020) (lf 1744981) (lf 1744981)) (lf 2056435)) (node (node (lf 46731190509573) (lf 711652313672171536) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685058221) (lf 1008922876038611028) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 91270471270436) (lf 2056403) (lf 2056403)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 1144001176972279838) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 9371900864724097204300) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 8707628904894762926116) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 116559172534356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 98967589584924) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 127552476479496) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 1153052358302613552) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 12886376611) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 927840489888661534) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 1062952875548573708) (lf 729111) (lf 729111)) (lf 17248919773)) (node (node (lf 2080563219) (lf 900799095143366672) (lf 2080563219) (lf 2080563219)) (node (lf 17114325151) (lf 9371873825534146887724) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 104464745218086) (lf 14832804045) (lf 14832804045)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 102266662223930) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 14966620196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860233) (lf 8707800041680603316260) (lf 860233) (lf 860233))) (node (node (lf 11476885643) (lf 109964249595932) (lf 11476885643) (lf 11476885643)) (node (lf 16040468623) (lf 105565598990364) (lf 16040468623) (lf 16040468623)) (node (lf 5436465169) (lf 1153055654153191432) (lf 5436465169) (lf 5436465169)) (node (lf 1657384043480219696) (lf 140751448539216) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 44533509398537) (lf 1008908582051905594) (lf 44533509398537) (lf 44533509398537)) (node (lf 516119) (lf 1144019869072605214) (lf 516119) (lf 516119)) (node (lf 2023575) (lf 104463134605326) (lf 2023575) (lf 2023575)) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 1144006673993547792) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 918844287226576968) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 104465416306736) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 113262583808078) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 122608164356138) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 855787294702420010) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 107214464598046) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176328683662) (lf 1144024264971190300) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573265) (lf 12617613324) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547829) (lf 8781713142954398154832) (lf 16443547829) (lf 16443547829))) (node (node (lf 792713258540826760) (lf 123158390112352) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 138001260109995) (lf 123157383282784) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 1071960074937548814) (lf 1007709) (lf 1007709)) (lf 3195139)) (node (node (lf 1279072873654468620) (lf 927847086018904080) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172896167502018) (lf 1144019870951653434) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 13960183888) (lf 1990887) (lf 1990887)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 123155503644700) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1144027567935701070) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 130857453863016) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 13087473692) (lf 92918464454789) (lf 92918464454789)) (node (lf 90673421184014633310388236) (lf 954849988058529820) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 43435743043599) (lf 78074452492296) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 8707718983484380266544) (lf 1957999) (lf 1957999))) (node (node (lf 9961593097067773902854) (lf 123158389915744) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 133603213615283) (lf 6862963501421172195358) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632852) (lf 846773496364531724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 117108257235091) (lf 837753103238774800) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341883) (lf 1008905284121002028) (lf 8523341883) (lf 8523341883)) (node (lf 2056347) (lf 12617809956) (lf 2056347) (lf 2056347)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 12886278296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 9371954912317672259668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 846774597486788644) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 139651064201342) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 918828887084204060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 846766899026231304) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976881) (lf 7674701316454277955634) (lf 7449976881) (lf 7449976881))) (node (node (lf 13892837519) (lf 113262785364046) (lf 13892837519) (lf 13892837519)) (node (lf 134702859460757) (lf 864793393640194078) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777875) (lf 8707718963693170966540) (lf 1777875) (lf 1777875)) (lf 16443613373)) (node (node (lf 10268893331) (lf 756691608480759824) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744817) (lf 105565599989818) (lf 141300197744817) (lf 141300197744817)) (node (lf 778319) (lf 134151559610406) (lf 778319) (lf 778319)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 113261778501710) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 1728700) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542568) (lf 855787294433984550) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944059559947) (lf 116561319460892) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819193999) (lf 1008908577555300380) (lf 12819193999) (lf 12819193999)) (node (lf 6510223437) (lf 7010402336126691033100) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 140753059151976) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750796) (lf 1144021520219095098) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104751532957909018) (lf 9371873817837565493278) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385289) (lf 130851414065166) (lf 5973385289) (lf 5973385289)) (lf 140204310388927)) (node (node (lf 3959660571) (lf 9371720687753653223440) (lf 3959660571) (lf 3959660571)) (node (lf 46734412128261) (lf 1008918478797406284) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 129754184122416) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391789))) (node (node (node (lf 1122313) (lf 89620399390736) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 927851484602286152) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886871693) (lf 116011631607876) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1062952877561839658) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 878304192522305566) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 954876376337989660) (lf 11879686313) (lf 11879686313)) (node (lf 123709085524113) (lf 127552744914956) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 1153052362060709992) (lf 17114783987) (lf 17114783987))) (node (node (lf 936845489248256136) (lf 1008916280780783688) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9224227824150619963546) (lf 1144016571208810554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 679963) (lf 12617678868) (lf 679963) (lf 679963)) (lf 3293443)) (node (node (lf 10551960965571011592206) (lf 7822320286348798918672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 7822347331036307374138) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 16376103028) (lf 1925315) (lf 1925315)) (lf 3375433)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 1315106069726666786) (lf 98966650945566) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 99135164195684672269221896) (lf 7600977402648716738632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 134156257230956) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 13087703192) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460059301) (lf 12080971804) (lf 103915460059301) (lf 103915460059301)) (node (lf 100948774286038799349235726) (lf 1153002877594271752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735119) (lf 8707800048277673082928) (lf 8523735119) (lf 8523735119))) (node (node (lf 87420906365063) (lf 105564660326444) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376486105250) (lf 7600833264370896437278) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 121510330671253) (lf 8707655913298387664908) (lf 121510330671253) (lf 121510330671253)) (lf 17249034485)) (node (node (lf 117110136316053) (lf 927825095786348560) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691405471) (lf 9371783753541599313964) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 127554355527716) (lf 6510321741) (lf 6510321741)) (lf 3391763))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368157466630) (lf 139649252262014) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262142083443769480) (lf 14966423564) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1044938478649671716) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 107213926793244) (lf 5033517067) (lf 5033517067)) (node (lf 12819243179) (lf 102266661453852) (lf 12819243179) (lf 12819243179)) (node (lf 53331750412365) (lf 7010555456314998652936) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 1098982775300456510) (lf 7315726417) (lf 7315726417))) (node (node (lf 26939175854093) (lf 139651064430718) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675319574676) (lf 7822257243650597011486) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777815) (lf 8707800028486463782924) (lf 1777815) (lf 1777815)) (lf 1153058959936815292)) (node (node (lf 10671546503) (lf 7600770206279531741200) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922748) (lf 1008908583192756282) (lf 140750441922748) (lf 140750441922748)) (node (lf 1827023) (lf 107763548586026) (lf 1827023) (lf 1827023)) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915957412) (lf 105565599760442) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 14161576004) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1062952877293404198) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 92369580220446) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583335) (lf 113262583201820) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 6493920523659648335884) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 8707908142365311565886) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 109964250579016) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399648923) (lf 837764099965665324) (lf 103916399648923) (lf 103916399648923)) (node (lf 729161) (lf 846770197963816974) (lf 729161) (lf 729161)) (lf 9445881518900173848766)) (node (node (lf 10671579275) (lf 1008905282241953808) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 1008922876843917396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 12617924658) (lf 942147) (lf 942147)) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 878288798419763216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 1144026465739718732) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 127557510332520) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742765) (lf 8560145027595900534826) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046280383705464964) (lf 918821190502735902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879653521) (lf 1144030862041055260) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229322158224) (lf 6272631652368769122316) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 206715971502168)) (node (node (lf 10134659219) (lf 1008919579315667022) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187757) (lf 116561118822484) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 846766899831537684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 7822347307946563190800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4899528711) (lf 9371954898024021098554) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 17181425726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 86871619387420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 1144024269400817736) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 17181474884) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432583) (lf 918841536031588368) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 92369580179484) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 130856850522222) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726061) (lf 936852088397889584) (lf 15906726061) (lf 15906726061))) (node (node (lf 17043571204107) (lf 1144003926154002462) (lf 17043571204107) (lf 17043571204107)) (node (lf 106114751733905) (lf 105564391850014) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 7674584201973245181964) (lf 1728707) (lf 1728707)) (lf 8255332411)) (node (node (lf 7748434236364146507923) (lf 1144037459110920259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557138605) (lf 1008918477992099916) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056415) (lf 882808890990297108) (lf 2056415) (lf 2056415)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 927828394858102814) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 9371954905720602493000) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 6494019616045590200356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6198790635083801870468) (lf 13087801496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 113260972589084) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 12617580552) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 1153049059767681072) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892722831) (lf 1144021519279570988) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 105565197156382) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 882808890453426188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248985325)) (node (node (lf 954862087049461892) (lf 774698303697944592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 1008911881190768684) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 93469628776486) (lf 15101305045) (lf 15101305045)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 954857689203769388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 116011094360078) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 8707718976887310499876) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 12885450780) (lf 10403045515) (lf 10403045515)) (node (lf 16040468647) (lf 116560312827932) (lf 16040468647) (lf 16040468647)) (node (lf 44535523123217) (lf 1071960074534895624) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577299093589848621104) (lf 1044949475376562256) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 26939175837705) (lf 900827140340645946) (lf 26939175837705) (lf 26939175837705)) (node (lf 417831) (lf 927847086958428190) (lf 417831) (lf 417831)) (node (lf 1826967) (lf 93468018163726) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 972861642219094152) (lf 98967321968656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 116561118920788) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 17181261866) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1144016570135068730) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 116011094540324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 7010555475006696325162) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000833945388945089052676) (lf 774706001822973982) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071953479747289230) (lf 927851479636181020) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858316945) (lf 93467883945996) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662517) (lf 1153052359644790852) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697043081) (lf 123158187999267) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911211163) (lf 102266662355002) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 936852086116188174) (lf 15101272217) (lf 15101272217)) (lf 17248821441)) (node (node (lf 1279038238836817932) (lf 9371783738148436525072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 927847088837476410) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 17181327410) (lf 1876163) (lf 1876163)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 12886147100) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 1144026468424073292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 134154378182736) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 1008913528579162128) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 105563719712796) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 6493884492663606050824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1098981674983522352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794827) (lf 12886278307) (lf 43432789794827) (lf 43432789794827)) (node (lf 7718002739) (lf 1008898686111711262) (lf 7718002739) (lf 7718002739)) (node (lf 64327135043605) (lf 846770197829599244) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 1243039678052057092) (lf 92369178460176) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 864795044787683500) (lf 1144030864859971668) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1728667) (lf 93469494558756) (lf 1728667) (lf 1728667)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 94569275523116) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 9371954907919625748556) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 846773497975144484) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 116561320018004) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 837764092583575580) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 129751499767816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 1153055656837546032) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671480967) (lf 12886376515) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573461) (lf 954862087652933662) (lf 134702322573461) (lf 134702322573461)) (node (lf 680007) (lf 1071960074803331084) (lf 680007) (lf 680007)) (lf 17248919741)) (node (node (lf 188435) (lf 954842291477118992) (lf 188435) (lf 188435)) (node (lf 1144019871287689374) (lf 8265096202707324796972) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810645) (lf 114360350015526) (lf 1810645) (lf 1810645)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 12886376600) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 14161362986) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 846770199574429734) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 112163272884252) (lf 13624500363) (lf 13624500363)) (node (lf 12819194023) (lf 900822184887795740) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 78074720927756) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 1062977068025610344) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244958226898321416) (lf 1008913531397734458) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1396149972701069334) (lf 9371846796239801221150) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9076798002143725928598) (lf 114358739402766) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544365527102)) (node (node (lf 2080612379) (lf 810742500590714896) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 927851486481334344) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 107763951239216) (lf 141302345474257) (lf 141302345474257)) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 12550774955) (lf 116561118691412) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 116011094638640) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 882808892466692138) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 837756396002107422) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 954875276826345500) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 104463000387596) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443416757) (lf 1153051260938453072) (lf 16443416757) (lf 16443416757))) (node (node (lf 936828446616682632) (lf 139650862964862) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010609527555859234970) (lf 139650057699454) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 90169885884436) (lf 761883) (lf 761883)) (lf 3227907)) (node (node (lf 10478164980977407000588) (lf 954868683783176208) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 8265042167208377647162) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 15570796648) (lf 1892547) (lf 1892547)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 139648178307100) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1008922877649223764) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 134155988795496) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 107212988153886) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532859376786243596) (lf 1008893184392282140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 61028197556239) (lf 6493893499862860808200) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523735147) (lf 9002866888664269963312) (lf 8523735147) (lf 8523735147))) (node (node (lf 87420906365067) (lf 107214464712748) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602810945683) (lf 864785697058684958) (lf 133602810945683) (lf 133602810945683)) (node (lf 134704738771141) (lf 7010555458514021908492) (lf 134704738771141) (lf 134704738771141)) (lf 17114816699)) (node (node (lf 117110136283283) (lf 105563317993488) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 1144013272942362668) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 104464611000356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408145))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 109962438312008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7969930299079227113608) (lf 116011094310920) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 855787294299766820) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 107212987154460) (lf 2885787659) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 927836086473162780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 846767998537875464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449944145) (lf 882809993186279486) (lf 7449944145) (lf 7449944145))) (node (node (lf 7600770206283894702214) (lf 123157383241824) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 7379535385880762466334) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 9002866868873060663308) (lf 1827033) (lf 1827033)) (lf 16443482301)) (node (node (lf 10671562903) (lf 810734804009205776) (lf 10671562903) (lf 10671562903)) (node (lf 141300197728433) (lf 900822192135667770) (lf 141300197728433) (lf 141300197728433)) (node (lf 1040479) (lf 96768432144426) (lf 1040479) (lf 1040479)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 116560313385044) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 1827004) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 882808892198256678) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740152582155) (lf 123158389325852) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040583339) (lf 1144016568389681180) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 7674485122781442850828) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1071986466303623276) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605734408) (lf 109964048269347) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957843482) (lf 8265096195010743402526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729173) (lf 17181032462) (lf 729173) (lf 729173)) (lf 9445881521099734106334)) (node (node (lf 3959676955) (lf 837768496401563664) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943860034904130) (lf 1144026467618766924) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942040) (lf 130853695766576) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211569))) (node (node (node (lf 40133315338247) (lf 107212585435152) (lf 40133315338247) (lf 40133315338247)) (node (lf 129205167038635) (lf 954873082366558280) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 122608701374532) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1071960076816597034) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 105564056305694) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 1008919572671741980) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322191048) (lf 129751768203276) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114783975) (lf 1153052362329145452) (lf 17114783975) (lf 17114783975))) (node (node (lf 936845489248239752) (lf 1144024269602144328) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9224218816401005428890) (lf 109964049055816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 127553281785876) (lf 1007691) (lf 1007691)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 7600977371862391160848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 8265069188806141919290) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 2097340) (lf 1925283) (lf 1925283)) (lf 3408201)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 837756402310529054) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877768) (lf 8265060189303468556360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 17181802604) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 107214867202106) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 102265856147484) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538450182222) (lf 8781587024572645507120) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956871) (lf 105564659540012) (lf 9731956871) (lf 9731956871)) (node (lf 1089970077883973778) (lf 7822194193255813709854) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 9002803818478277361676) (lf 134704470204565) (lf 134704470204565)) (lf 17249034477)) (node (node (lf 117110136283269) (lf 954846693550620688) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200686117051) (lf 900825490133680172) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321693) (lf 129753378816036) (lf 6510321693) (lf 6510321693)) (lf 3424531))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 98967590469676) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443753096) (lf 116011094343692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1062952877159186468) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 12080930844) (lf 9597722763) (lf 9597722763)) (node (lf 11879669903) (lf 12886376476) (lf 11879669903) (lf 11879669903)) (node (lf 5436465229) (lf 882808890184990728) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 140750240579646) (lf 7315726385) (lf 7315726385))) (node (node (lf 44531361898509) (lf 105565598990371) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098977826827436180) (lf 8264979101420431556638) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 1153035863212032012) (lf 1728711) (lf 1728711)) (lf 1153058959936684220)) (node (node (lf 84122774184073) (lf 7822131135164449013776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151792) (lf 1144016572014116922) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2089183) (lf 114360618450986) (lf 2089183) (lf 2089183)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 8560081976655523119240) (lf 918836588766134330) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 15571083368) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1071960076548161574) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143965709) (lf 92369916772382) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040386703) (lf 116561118134300) (lf 16040386703) (lf 16040386703)) (node (lf 5436416017) (lf 846758103201513484) (lf 5436416017) (lf 5436416017)) (node (lf 7852679253) (lf 9003074061943710777406) (lf 7852679253) (lf 7852679253))) (node (node (lf 97316511015049) (lf 112163273834572) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001394393267) (lf 105564660367404) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 846773496498749454) (lf 15101272277) (lf 15101272277)) (lf 9408965512754617893054)) (node (node (lf 12550660251) (lf 1144013271063314448) (lf 12550660251) (lf 12550660251)) (node (lf 117111747322053) (lf 1144030865665278036) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 114361155321906) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506487))) (node (node (node (lf 9740205138888510980100) (lf 98966986424336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 954876380901441614) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 127558315638888) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 8707718980185845383210) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401546) (lf 927848736225869854) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460881) (lf 1144037459110920220) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229187940496) (lf 6493992581253686394892) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2056315)) (node (node (lf 10403094675) (lf 1144027568137027662) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 123158188589152) (lf 12953559227) (lf 12953559227)) (node (lf 1810635) (lf 7231862348601457147924) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 999886538786652302) (lf 8265069165716397735952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 6912860231) (lf 918844288031883336) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069)) (lf 3375437))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 94568200896540) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 927853686309896268) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 127557308317776) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454791) (lf 927831143100301328) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 774706000279355420) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 1044951124778221630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1044938479454978096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43431850270731) (lf 1144021518340046878) (lf 43431850270731) (lf 43431850270731)) (node (lf 864788446778294416) (lf 900812295054622750) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 8707601870102859120652) (lf 1990867) (lf 1990867)) (lf 8255266875)) (node (node (lf 1220629) (lf 1144037463741677664) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 954876381975183438) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 1044938477575929876) (lf 1826971) (lf 1826971)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 954849992622374942) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035269) (lf 8265069198701746569292) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 846770199440212004) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 109964250251336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 123156577386524) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 104462731952136) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 8781713125362212110384) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 102266662314042) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460787) (lf 900818892124389406) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 936852085981970444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248985309)) (node (node (lf 954862087250813060) (lf 98965710405648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114325179) (lf 1144019870012129324) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 96768163708966) (lf 15101305037) (lf 15101305037)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 1008900884732313644) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295691) (lf 14161182740) (lf 7181295691) (lf 7181295691)) (node (lf 860263) (lf 1153025969217847332) (lf 860263) (lf 860263))) (node (node (lf 11476787339) (lf 13087801372) (lf 11476787339) (lf 11476787339)) (node (lf 12819243151) (lf 123157382692892) (lf 12819243151) (lf 12819243151)) (node (lf 6510223439) (lf 1153029265873731592) (lf 6510223439) (lf 6510223439)) (node (lf 1657385143260282928) (lf 1062963873886077008) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 44531361882121) (lf 918841538850160698) (lf 44531361882121) (lf 44531361882121)) (node (lf 417815) (lf 954868684722700318) (lf 417815) (lf 417815)) (node (lf 2023623) (lf 96766553096206) (lf 2023623) (lf 2023623)) (lf 1720444884832075870)) (node (node (lf 118757524684936) (lf 105564391735312) (lf 118757524684936) (lf 118757524684936)) (node (lf 1614019) (lf 123158188687456) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 97868346441776) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 58827831877675) (lf 109964048924744) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 122608164306980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 8707655929791062081578) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 878296495940796446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731369614) (lf 954873077803057180) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 96766418878476) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706483601589) (lf 8707908152260916215888) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114910844559501) (lf 123158188548192) (lf 114910844559501) (lf 114910844559501)) (node (lf 138001528610987) (lf 12886376616) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 1044938477173276686) (lf 14564270233) (lf 14564270233)) (lf 141304291655872)) (node (node (lf 10478164980977407000588) (lf 900825488254631952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 954868686601748538) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 12752224318) (lf 1876131) (lf 1876131)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 112160387203100) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 954876383585796174) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 17181573200) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 1144003925214478352) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416781) (lf 900806791724777500) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 846753704886501384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 140750106263600) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961376916589078724614) (lf 13087801512) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289920815357025861650) (lf 1144006674933071902) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726248130400632900) (lf 7010528436916257636364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056379)) (node (node (lf 1243039678521843716) (lf 774702708455473168) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1564735) (lf 1144037461929738336) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 96768029491236) (lf 2056395) (lf 2056395)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 12080971928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 9371900865823608832078) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 7010555471708161441828) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399556) (lf 123158389784672) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6936768500368374268044) (lf 105564659351580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 134149546344456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976937) (lf 882808893003563058) (lf 7449976937) (lf 7449976937))) (node (node (lf 113810124955783) (lf 13087801524) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996881045) (lf 1008905283181477918) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 1098981672567603212) (lf 581655) (lf 581655)) (lf 17248788669)) (node (node (lf 2080563207) (lf 1008885487810871312) (lf 2080563207) (lf 2080563207)) (node (lf 106115691421873) (lf 9371900847131911159852) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810637) (lf 127554489745446) (lf 1810637) (lf 1810637)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 109963243618376) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 14966669354) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 846773498109362214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 113262784528412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11476983951) (lf 918836583665713180) (lf 11476983951) (lf 11476983951)) (node (lf 5436448841) (lf 6493893502061884063756) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1071984267280367720) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389073414974177288) (lf 1144016568389681187) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1531963) (lf 7822338308443889827870) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (lf 141304358953199)) (node (node (lf 1946378259) (lf 864785696119160848) (lf 1946378259) (lf 1946378259)) (node (lf 46734412161093) (lf 954873084245606472) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 114361021104176) (lf 141302345441489) (lf 141302345441489)) (lf 3260715))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 123158188458080) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 122608164405296) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 936852087995236394) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 837759151492251678) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 1008918473160097820) (lf 3288702993) (lf 3288702993)) (node (lf 114912724066449) (lf 107761535320076) (lf 114912724066449) (lf 114912724066449)) (node (lf 134705544077493) (lf 1153052360450097232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7674638247921714299016) (lf 139651064529022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9224227824150620029098) (lf 105565599891514) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 93468420816916) (lf 680011) (lf 680011)) (lf 3252619)) (node (node (lf 1279072873654419468) (lf 1008911879311720464) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 7822338323837052616762) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 15839232108) (lf 1892515) (lf 1892515)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 92369581178910) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1144030866470584404) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 17181769832) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 13087604888) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292621) (lf 1144001175226662940) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197523471) (lf 846754804398145544) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960527) (lf 1153025970023153712) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 878304193461829676) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 7379472335485979164702) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311307415701) (lf 7231916387398939181068) (lf 119311307415701) (lf 119311307415701)) (lf 16846315707)) (node (node (lf 99516071190661) (lf 900803498022076432) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523341855) (lf 864793394579718188) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 107763145932836) (lf 1810525) (lf 1810525)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 116559508078676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 122608164077576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 882808892064038948) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 11275624476) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 1008900880973791260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 846770197561163784) (lf 1712209) (lf 1712209)) (node (lf 7449944113) (lf 936853188714823742) (lf 7449944113) (lf 7449944113))) (node (node (lf 1187857) (lf 123158390014048) (lf 1187857) (lf 1187857)) (node (lf 846776247694688404) (lf 7527109338470707314718) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 8707745985290935238668) (lf 1777863) (lf 1777863)) (lf 15906611389)) (node (node (lf 10268893319) (lf 6862900443329807499280) (lf 10268893319) (lf 10268893319)) (node (lf 106115624304816) (lf 918836590645182522) (lf 106115624304816) (lf 106115624304816)) (node (lf 778271) (lf 97867943788586) (lf 778271) (lf 778271)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289417) (lf 123157383151712) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772246155) (lf 14161526846) (lf 15772246155) (lf 15772246155)) (node (lf 128108541313192) (lf 936852087726800934) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 24740957888523) (lf 139648916504604) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040419471) (lf 109964048269340) (lf 16040419471) (lf 16040419471)) (node (lf 5436448785) (lf 81373255860236) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 1099008064067895404) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 109964049014856) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124557991190806554) (lf 9371900839435329765406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 846766899428884494) (lf 6510288969) (lf 6510288969)) (lf 9445881521099733975230)) (node (node (lf 3959644179) (lf 105565197041680) (lf 3959644179) (lf 3959644179)) (node (lf 97926681079912863791333380) (lf 1008919578309034062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 134152230699056) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227955))) (node (node (node (lf 40133315338245) (lf 107212047613968) (lf 40133315338245) (lf 40133315338245)) (node (lf 12550758539) (lf 954875281389813836) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 116012436914256) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1098981674580869162) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 107215269904414) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 1144027563506122780) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 134149814779916) (lf 941365585509941392) (lf 941365585509941392)) (lf 139654554599654)) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 112163072311372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 129752305074196) (lf 614427) (lf 614427)) (lf 3326211)) (node (node (lf 10551960982613777399822) (lf 8265060158517142978576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 8265096210403906191418) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 130854635290686) (lf 1990851) (lf 1990851)) (lf 3424585)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 1315106069256880132) (lf 105563720712222) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527527676485861384) (lf 7822347338732888768584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 17181818990) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 12886147107) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 12886278172) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 91268592222216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 1153035865627951152) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113809185431687) (lf 107215270019116) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061900174174208146) (lf 8264916051025648255006) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 1153018271025725452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249034429)) (node (node (lf 810731505810817156) (lf 1008889889079164944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575583) (lf 918839888643194924) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 130852890460196) (lf 6241820749) (lf 6241820749)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 837764098891923500) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 122608164110348) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1071960076413943844) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 107214866432028) (lf 10403029131) (lf 10403029131)) (node (lf 16040468651) (lf 109963242962972) (lf 16040468651) (lf 16040468651)) (node (lf 44535523155985) (lf 936852085713534984) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315529777) (lf 936856487249707076) (lf 7315529777) (lf 7315529777))) (node (node (lf 26939175854089) (lf 105565599850554) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 9371783745845017919518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 1153049057351761932) (lf 1728663) (lf 1728663)) (lf 1153058959399813308)) (node (node (lf 84122707067016) (lf 8264852992934283558928) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922736) (lf 109964049154120) (lf 140750441922736) (lf 140750441922736)) (node (lf 1826975) (lf 127554758180906) (lf 1826975) (lf 1826975)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 927843788020891706) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 15839420524) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 1098981674312433702) (lf 7181262891) (lf 7181262891))) (node (node (lf 42334217707533) (lf 92369580482590) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 123158187999260) (lf 16040583311) (lf 16040583311)) (node (lf 6510223377) (lf 7231790286609372577804) (lf 6510223377) (lf 6510223377)) (node (lf 7852564565) (lf 8560226106682844512324) (lf 7852564565) (lf 7852564565))) (node (node (lf 114908697059465) (lf 113262785462350) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276715) (lf 927836092513239084) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 7010555459613533536270) (lf 14564368585) (lf 14564368585)) (lf 17249067233)) (node (node (lf 12550627475) (lf 864793392700669968) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 1144037462735044704) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 127555295051826) (lf 1892581) (lf 1892581)) (lf 3359035))) (node (node (node (lf 1188989884648439812) (lf 878304191582781456) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 1008922874964869204) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 129756533588076) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 1153025969620500522) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 954852741804097566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766697) (lf 774711505488019486) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 846766899294666764) (lf 696403) (lf 696403)) (lf 8523833459)) (node (node (lf 12013707411) (lf 1008922875703066708) (lf 12013707411) (lf 12013707411)) (node (lf 103916399665325) (lf 139650863005822) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056413) (lf 846770198366470164) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 999903581552459926) (lf 8265096187314162008080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302181895) (lf 927851487286640712) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 127556503011396) (lf 7315726437) (lf 7315726437)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p32376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x401628185ad200940ce0da85bf03fa071c0e1811503222d82818c503200940be1ca836f8b6a0dba816d02b06761b9c37785faa05706740ca8024a05316b43a0502781ba079a812c44d0b29408e1e683f70c961062810c7a303d5407e34d8df086df0dbc0fa501d8cae37b280dc561038528b62de87611459406608e8172a02f061c0f4500d813e3ce25b0c091010a00923f0c8630fc11a863508b5a96bb0fdc40cc867103214c25adc6f30dea17ea57fc5791f71148e2b08522953321b4405c84f101528b6384875693871bb42d6873c92132a644848aff16b628b45ae854f036207342db89c296b72d745ad8b6116c716e48064b5b95322d740d881cd0b6e15644e1c59d0b8e20ac43387ad1e0207cc1c7839707222d8c4e18b5a96bf037467a49c38b7a1d848098f1905fa1aac4e1810b16bd40561c383c0a0270e741be83bca02315642ce85c6a01f1a6c3614909953224248078a2d96c215945164ffd8b6a3ff2807c54f0a7614e42ce8b5d1ff62d6c7e28b630ec23fb27e2c5b10e060e4c7e2490995322d748088b63074616fc484901316b61d8480a8593201e07fa80acdfb0b7e1d5c3ac854b0de61a840ff8f9f04f607646e2832106a23792809c3a30b7e404a808c5bf16ba40448068b60a02316d42df85590b3a171c415886710ca40441c7839316b6404e7d08a2ca02316d43a4870316b63fec807c1b5145940363b29006a01716fc1d48f08a0131d7c803c5a90ba940160cd85228b87155c26c85c2a007048c79146558c6e1952800ceff00493ffe385873c9ffb0e4c3a44fc18c2e08c27d1c1e91f463f027fdc5bf07363c227fcc1251e453e362818f8c8f6f1f943db4ff78b4e13c42e947db90ba1f6a7fac8671f813fce2df83a51e113fc62df8fef874a3e827f6c5bd074607fc2c987569f8f3f1c3d64feb8e261c442fd4fe98a0e1c4436c4fe78b7a1c541d4875c9fcb048c2574fe38a0616ac2914fe18a06148a7efc3dd0a3d3f76272844d09113f6e21f848e9fb303440f54fd78a06147a419c83510653f563318f9a9fa705fc18c40af83a607a2056c0ad001202ba7e8c5bd07561d5a7e7c6930d913f3635086a70bf53f2e2d88f031056219c3d68f009f9316d47e24fc790ce20aa7e0c5b51f813f162e38fc39056219c7e0c8650e913efe0ed811503f93ef64158fbb90ce21927dcc5b5072e1d227dbc40308753ed64168f029f67107c409c8131f63218c3fa481590ba20527d7c4ff0aa2144c7d6cf371e053eae31887548f6b20d43da4fa99e5207a27d3c8630f493e963d68fa390ce1e8a7d0c1b51e11115e0f084570b293d6e2dc8f5a9f3f076c0ff421d807608723e0c5ab07ba1482320c07d0f82217c3be463f8c8218fc2a6406f842219040374f9d808a03fa7cdc6110d213e660ac80f69f2f19a406082a104f50406065859481fb03f400581009f2b184431b824f0ca53e4e32e8f8e9f23019c2a64f8f816e09a27c6c5a50a453e2e31a84349f130f0c22f83da9f0f165477f847101fd1fb641487ec9f0b3da43dc4f838bc617c43484f8181fe3dfe23984850b293df6022819e9ef712042ca46818cb61a027bcc40500490f661e1850d07b13bee10a8efa9eef157c2a64f758c22194a037c06f048919b6026866c9ee707840ef80249ee30e641b6478790c21e1a3b7c7cd0ede3d623b4c769000d3dbe0ef83708ed71dac00343f3878e120c1f948538786182c28683da8eeb083c025832f046d11fe2af852288df11fc23785948e871dd4429473b8e7615fc3a14f6d878e0fca7b5c06f0a991dc60bb87eb0ee21e7c0c64f5d841e011c155822e9087083c7ae47798ef2210a7b4c85f0f811f16107804f0c4608d23b7c76f0f8912ae1e4806b095618ec20646658cca199c2ca4f67841e1b4c3108237001a0c723e5c8610f951f663b887d89ecb0f1c027862307dd1f263a887668f430f1c027862307e11dd63ba87a08923217c3e4448b892215f42454f638da60c7a7b0c20f009e188c1194f5f8ce6033413d4f5d8c421b4c18f800d046d20f63b7883d0bb93d6e2d2855d0ba53d66105805b04753d5e43387ac9eab18c47874f538c6219427a8c6150ca13d3e29887b110ba20727a6c6d306561bc27a5c4cf0c963b9a7a4c0570c5208ea7a3c26104b2185c3284f45819a16527a1c64b160d3d062dc856309e6174a32cc64b164d195e32c85df0cad3c762dd8f1c9e7f030414b80f6884710ac211854c8e2f1c6438b85fa9e7b3c44102843d83b6009221bc43d0a6e10da336c3c70a3a187c1f9466b8cda19ac2ca4f3b8ace071279cc567038d3cde4168f3590c6204a799c1db019d3cc62d085111e5f079c796c81510ba1e9a795c59d03ce1714794c7a510c620b2793c44108c53c9622a84b4901b083c108825e8ef71dec4064f238b76100c22684e1095d3c8613682f305cd3c7e387826d07060dca78ec40309653c6e20185b909ce12ba78cc7150eb13c5e2dc84ed0b4e174278ac70f0e813c4e2db81d50e0607dc1b7c74903931ed441a886e837f072429d81be86db0dbc2c9836c9e2306e40ec82049e1f184c3284f0d8d061a242fd4f0b8d0a1a2c2fd4f0983ba07fa783c5470a72028c21c4f058d6a1ac47664f038b6215442cc85c69e0306c40fa4eff817e030c2ca4efd8bea178402582369df705fc18e4ef9840e087277bc04501f1) (ReplayFast.packedGroup 6 0x12a422c50db880612ba86cc7090ecd435e2288488a1ab010c1f6508f87560e948478ba6a1a70eac10250d1889e1652867c0bd01fd433609281729e6f3cdc28750cb8b3a171c0e6882b1eae07ca864c1e71f4a07ca863c3cf0a221184862c803102d430e2888f35105a1712843c59f079e421c288481b903621ba860c4990d861dee3bd88509f6310647d88460a17f06e401250bd8b2212d285dc10301a20bec0b550b98fe221ac3a650b78c3e0fba85ac10302d942ce22684aca16315dc24d50af85f605ca856c5c51e6e144a855c1b9030942a62938f650681429e33b873aa14b1c243ac50a38ee6207a5cbc0af172d428630a83eea12f157c7f05021818203fa809c64b083d4046337827a9fb7013c31182369f5f1c243ab4f8f8e121d527c4c44109313cf602683ee9e6310fc06884628f131e240734f2b889a12ba789c46b0b29219e34d849890c718541f548618452089c7b647898eda1e2242fc76b0efd217601f80430a410196032854c90b716942e8485588c2126440387fc909f16cc7ed48478b66425a420c56120410f8e28183e2907f16fc79e483b89fe3cc241cc5b11e5520d62cc8fae905315647e24827872a3c4a412c76120250876307821c904716c4808482184123e3a2e5c6071f1107de2db81f6861f16c42e5420d841a0c3a11dc209047509a6105826884d7082c13543d787860f5a1eac3c307a90f6e1e183da8437081c10d449b8b66126a289c4ff0a25143e27f850e8b9316c42e447498b6a1d220fdc5b703f507ce2db81f283f316dc0fc47478b6a1d1a3a6c5b50e9912862d984a0893f16cc24f44998b66126224ec5b30939087e103821e8433081c10c481b906a206a3b6c8550ed91e0642a8780903b218440e476b90c21daa3f4c8610fd11eee43087ba9007213c4014797909e1e5a3f8c85d0fe105e642e81788fff217442d466190c619823fcc8630ff11dde43187768ff7218c3ff47d390c61f4a3f1c8670ff51f7e43387de8f371f8c3cd47ef8fc61fba3c8c8290f211e0e41487828f3f211c3cf45dd90be1772200c85f08011da642f87688f17217c3c54661908219822eec8390bb9207e41f85dc903b20ec2ee457b904a15ea40dc8270af51fee410857a8ff3208c2bd4531903e14c23f8c81d0a611e7640d853088971fe4225479b8ff6112a200c7f1080105e63ce81788eef1e6c0bc40078eee001a3b6c76d000d40be38181d5205d170e2d885c2a13f06c40fac5b703e917162d885c49fbf157c2d58fdea13b06d40ff474b8b6a1d2a81bc5ad206d3eae2de8faa9fef16e47fb506d8ace41b27cfc5bf1f3d3f4e10a8fd2a01316f480448538072214a7c9c20b1f253d363108f4c9ec708547b148438656210a7b3c32b1ecd3c662de8f189e4b16ec7924237841e08da11ac20f04690fae1e383ea87e30f1c1f846d98a0e1b620c2c509030908c610782308467083c119422f841e08ba122c2110489175e2dc85d68bab16e42ea45d38b72174a2e8c5b90ba1149e28185268a43140c29045258a06149222cc3cb08b10fb61e383eca13702fc77b43ef878e0fba257c5bb095d17662dc85d8881b0f24206427b842609ea258c5bb096112b62dd84ac896716ec25944b58b7612d23aec5bd0eb91d562de87548eb316f43ac431f842a0c7a190c21506410c7610a831c8633085418c431b842a0c6a101c5bf040507f62df81fc83ff16fc0ff42018b7e08023abc5bd0ead1d6e2de875aa103158c8404fe98de63fa27cbc2131f2d3d7e1098f5e9e2f158c78b4f118b7e3c4284cc1b3038108162df8204a12f07cc2bb849aa12b1134246509389de10d2848c5eb0ca540de28186e9206d3eae37a8faaa043070c0e3819316c13efe2df8fbe8f5b1eb44339020a10316e4840508f9ffa2e5a402c835100942361fb8f2708363ec67d887fea1172c540c39089839a07a2843c8130831421608a908382360092840c5a709da174a83fc437086a184c31a86528b8f16c42e3507d8a9210ea83dc44d20f3169c271848690b3216437d50778982417283ac4d90d913f061078fc0a0e71c3438585faa0e31394243506f8b02164c3a047f790ba1fda3f2c837015e1eae3f287aaa0db06d404f81c0a0d7073478050078b72401a3ebc8550fad219643388651ffb1c0c7fe4fc98b3a1c0c0e983951f9214ac1b74fc38b6a3f0c2e14fdb8d86126433b8fda8a3f16e428f50698ab21c0c1ca8fc89fcb16fc20184e91fc940162b09004a0cf03442335065900e1fca831c0f1004941862ac905f8b3a3f12288c4ff0a21410e2df851f8b52410a1f1c51f1fbe0f8c3484ee3879e3b8a82ec3f70839409e2d19026a0b7083c19c5059879e106282bc04b0341415680b81c4a0a716bc2d68b9f079e2e8a826c339209a0cea3b9c00710521dca802c6ed2009148e28185ad0a4541460f084510b293c062db83971e01413e27f81870a251e9641688630f4a07aa826c04b0465412e06881e6a09315240e050479f4e1e5281dc5a3207541162dc90438aca17523ccc7e50f31201e4338806a08318c4356503f807a03da7f7c5b91fdd3f7e2818fdea07b037425f81528f83140c3e0484d909e213281dc0dd03dd40e62d787389e1316f438783a903ba0dcc784854b1fce0b5c100503787c6147a23fc5030b5a1bb423f4fa1875216f47d05035839607a2784c5bf1e11)) (q (ReplayFast.packedGroup 6 0x4841014feda202175429c853b1fd946e62b184f3087544062c0857f074644041d18756a36f0e7c1014b5d8b662d728dac64b1c2d46361bd918ca36713c42eb51b181ba168c0f551af82660802862c59f079e43128d6c53b0ba9469e8d391af235a398a8d7c27f051634328d6c2851a25469e71691a71c4d46ae13f828d1ce546a61438e88a34f0a0467f51a58096468e3108236a33f15648cf51a1809a3db285cc3f72171467e2aa8a7e8c6718d4319854ca33b1ab4172519b8b32144a8ccc7fb08cd45ce3099172a32f3ed42e251938c3a464a8cac64504b9464e1568236a3230f3c288518f8ada15ac1b7518d8732462e1368372a3130bfc15b518784ea17ea8c2c5630ba9460e6668c93028a351a8c0c4df0b9145fe2ac8838a2fb1674844c55922813fd62ce90889f6b3fd441541a79f4e3ed20d1c1a7001a068a8bdc4d501ba20e28bcc1331e4545de37c8d3ea14f1b6c85350c78aa6431a8b1d1630f45001e3f78006a2eb011c07b4a3f94923ff451f4699818e009234ac08f0049112e34c8695107a112a8b9c6110e7545c618985faa2df4394415516d879616528b5d15d0b8d45a62cc85c4a2cf3f1c781516583921d2a8b1cf57222d45862a58204a2bf3c0c8aec39103aa456e4158f57213d1f763ee87db0f6a2bfe4358afea2af18748a9c047046d453e326864f0bf5451e11e8258a267198c2fd5111903e1fb41eb43df8c9e0f7c21950c98e2a0dc27d9c10b222212725d3c10b029d2e8e08581f297430be41dc46a58fde1efa34fc6a50d3e17ea5cfc61b07dd2e763aa87570d260e3c8a7849e97230094520c1db025207f2073ca412266039a58ac64b0ab616d422083f70d361264404880b123e21b42b88746955f040c1c78202939f07340fa491b881a1532073ca4101ce15948a98b9f0b5240245d38aaf22ae2e440c389091746155452080e70aca174c25b859f12362c548648b9d079e192c8438fb307ee2e8427589cf072e451a864c1cd1482039c2b285d301463d0427381c7139e2e840d480dd021643228abd15322ad42360d8902e9237242452081b51746167c07385651236071c7df81db00e6028c4e781fd173a037426881290aa60f3c8468ba0a18b143c8628468a2b32014437485990b2143a8abcb9f174629045578909037e02740518097139e03f45ce83ed22ab03741e78ceea2a72e8c27f8a4101ce15942d390810ba62e7425b84e30aa62e842d983f720122e9c89cc64b0d36247c404886b21d9247e3fb87f1083a06a489c491b9482039c2b2891b123e06440cb80251212022c0e3412783b6049c0fe51518a26216679a8858a29f203c3db81f6a29b1e8c8a5cf57100e447688e81f2a2933bfc07b503da07a1acc23351478b420734288883b102204e47ab81f6a28b06c40f95143a112450679485c6a27f02f407b513d8e2a1d7289dc547087544e603981c6a26f13a489ac4030959039e0738a41226740145c851318db61bea897c57508cd449e41985c8a22b11043f150c38a72152c0e0508b87ee3e22829c5990aa213341e790c2a06b047c0124fa187e2186c2464d79824e04b40124ba5a1fe1d02222c4450886428a5cbc70f07021d023eac82f0ffe1bea073ca41174a2e8c2a8859921162e7432580e7139e35e40c384d9155e170c4168f350a220f3482983cf173e40d458a81b51f4e20ac7dd8b970ece383c3ea84fa972f29047d08b96a06b170c418884d105e1fdc4168fa71056201c7ab84d9039a44540f38ba101a2113424786770d96051409d841d0a5e432a6bccba51746422c5ce85990b8620bc3fb87ff105a3e9c32584d90aa229040df8073083e10741e7905307ee2e7c37d8ba10a1a16ec2268aaf1af2311c3b38709206a1652073cba51746422c5ce8a411236247c8938187155e2e444848191032e02740738b15036a3efc0e380250a6e046c896c23d00e144ae0b5848f05da246633b86ca81cf15442cc85c3105a3cd428883cf173e414c1e681371f4e07340f380e71231449e52081bf013a2422847cfc70b89412604e81be923b02740e34919974203447ee47d5830e423c099903504090f4624f813f0d91043629b904881cf192c0e684d90aa216642e2882f0fee20ac4038f57123a24641fb8419083a449c1e88055021a01e43be877f0ed21e1c0c480e710711e6e3cd800685e31f54178511587ee042c88a4fcf820604fc7e784b4a2531aac25a512787ee4452892c6231ed9448e2a581c6a243202c418511f836a071a88ec52f0935446e25d8f88a11729042b38ba5174616642a88aaf1212028c2e3882d1f4e071c0df81b521154466168827704b2089c01251178722075484f51158362211a889c69b093e127429791118aee07ca887c40309f144363318690a217151c25a5109901621b43a54fb3879e167c7d98510a20f1a4c3a3510580920fba881c49915321d1a880c54b03fd43fe2c7848ea1fb200c3d44fd18e123f4287dc80b0f6543e68398594a09f1b6c82750f78d361d1a87ac3cd090d43ce2d18fa70ff6079c2bb8462a1e3011407b50ef9e1a113c24350ed893243ae2ba8746a1d309dc1b950e79dfe03ea872cf571f762bfe57f8f0090b7157442d50e386d616523cec4ff087610dc1fa83cd0f3a3cd428750e183ba0812409c8130a1d437e3d88809108d437600980a68cd71c0c3a444a98cd6) (ReplayFast.packedGroup 6 0x4c7e1e583c909d60494257531d878e0f242f685e50ac613cc21984350142194a98dc303070a0f0298cc4ef26053ba6051930e9dcf3b9c74c86b31dd14c5e1288232a62b164c39f48a78c96229a989c725056148a61e383cb0a0a16b49148fd6a6230e640f1530f878e0f242b38438a61b478c79c525da4ba39ba985c38906060f02984c3650b29431626890c4a60f1c3c39f53058e1e16528ccc59b097611048cc9168a6070f1c1e4809f0ace10d2980c5990f4a45a297fc25325894bf614c8690a5f7088417f8262a5f325741e78962a5ef088419c52f58232115425752f386fe09b4158832b06d94bc62d28520a5df036c06e8b18a5db14741f852eb8aca4022974c5450a6a02840e352e782164512972c82b1eae4512971c40f09f54b868b785c8a5bf0fc42434c6798de319c63552dd87323e5a96dc009002603ea96cd18f16fd0fce024861b07e54b5e0228340a5ab08fc12c52d3810e451a968c96f12d6463c47b52cf982e30548c78b46a59b0e444f252518b7616e4928491d8a8a14d448e4f49842a084c1ba420984123d22965c21304f617cc0124c6784fe319a964c00f01fd32066408c6f051a319a66fc04719bd4b1e6258c5104fe313a962c6172587011c1194c61989631841468c50a5830b4c1ba52bf8d9a083212ac61704aa4af60208232a57701f43c187bca57317a434845858b0e16148c549b195a20e4c57d49af934626c48c789ae848717b41218024a56f09c415852a78ece1cf2951d2a725462d2a95ac06304894ace3fb905ca56307243a652af881e13d27c2cf8500b5496610a823d24b217dc01252ad847e096a955c55718014aa61c58c54a54f0e5c1c98b32a54b015c31652a387222faa950c5bd0b721d9a94fc13701f1016e02d862ca53b016c11d529b8c6216ec2de86630d5918b6316823aa53318a411d5297839a16740f351698aa245a27dacfb50b914a563d285c88fbb06c41cb87dd06994a4e19c851d066d4a467b283ef0086098a947c4291ec94a3603e87ef0f09470e1cf91c29fef15947fb528b87ee130424d5289898e1272943c2fd076d4876369831c9e6700f40ab921c9837134c60d4c1d897a130c60e4c1b898e136460d412982523cca87cc5af21f14a16217861500860fc25d3c4bf174d43162a990c4a50705f40628024a503155c187527f94ce3f7c534527d8a5214bc2e28fc703e949ee263869b24ef49dc3a35279a242126293bc86d10de202c41984990a52171293acd131c5a0a4474452738086185421783eea4e319a430e829f0d2149be70c926d9baa1af4709526b853a011c07f52698c96232a516ca2d0ec20eea933c5ad0b5e3db2932c40f0ca1498e007801d01ed498630d861f0e752da63258b68a4bf3a3c721828b1a6139a671d8d2905163a1a719c5af0d121cfa690ce331cd20a146905245a48a390a92ece39050a349a92dc34124b305fc1905241a4b24904686828719fd49061449240a4b334ac71e82851ce5495e1448ec6a4ab002400a81a0a4a7007c00880fe92e7192c4b9525188fa13e2927c1e30b29337e30e8232806700dc01d803319bd493617a83bca15b15448564eb99d720d44738524b8f3220da924c0dd02a9491e27185d0a48b34c41428e78a487188411852418522389a91ec047045d481e1a88d229d2f04ec0a48e7fa11e07ca730ceff21e1391e70e82891b8936ae1a88dc4945b1d8491e8dab240e28b41c483870ec21c243ac86f506860d1473082c5048a0b4474b80091cfe08bc13f8e46a47f025c0458024a47b0be41df523b850e35da6d5c389145a1d841c392070a9614e41df8343068a36ac4848a3d049a071a91cc251045d48de77f91f701ed481e3b0837d070e481c6f252358c3a08c2919c045034917562d180e303d907be2d2855d0ba907960f2856d03dd48c626f84d3133148be2ac85c6a45b15a42e2522b8b361712914c71b0b29489e1d19084a44b166c26985c4a44716b42935221825e04a4012521f8092487605e80f8a437030407c52198422083c12e52178096149a90ac04b009e14828c7c1b10ab20e5c8c79213a2de171a8ccd199105948461c7909ea41f1ecc40587b10b6e042c1fb87f10ade126a906c6ab1e31482e2ae8b62a2b3110434d846722b21d1a904c2ef19cd481e18d86d70daa1d5a75ec3931d7948162bf858106e545961cb916520d5480e5ef908d1775480622a8024a3ff12cc258854923fb164410247c18abe1f028fdc66708b147e62f48650a3ef01140248520a3eb021c08e816aa10b477c84251f3847a0b82842d085087b477c1018201037610f28f8cb5b0eb547be08b811d004947b604980870049464e02391928d431d5c3508758a3d7170c26984df098e293c52889912006294a8b3c1b1039a0e5c8b381f4a3d31c0c8cb51e78b1e121a8f2c1dd0401478e29d85490871047e204811f095d47861468e28a3bf07640dc81fea3bb20bc2e351db8d4a0f5a855c1d92155476613682b2a3af16bc8eac68f0e7d474e2a885a109aa03742e28839105a15dc3fd8f3508ce429c28951d183b216528e7c03d01f14736220849ca39709b41b651c98e1e0dc28e3c69b0e9547160ef831ca17f06ec85f4867899e11041fb8866a387048410051b38b4e46ca8e0cffd15013fb627585d68ec71d8c7f651bf9ff614ec5b151bd8ac62d8a8ddc39f2203))) (q (q (ReplayFast.packedGroup 6 0x2dbaa34c1871fe9519e9768a70a8cb01140d0480f901e1edc0f9546384de40aaa30c22106020adaa2fc22104da0dfc1584f2b89ca3caaa2ed365055d516e180816aa8b3195c8da5457a3de05aa7c8c4ef07ba1222049c09302d501ae0358f90a67f1a4c99f5455805a087a68ec1df1a393e867d08488a8a7025c0cb81bea8a313c47ad544f8b46038c0f5544d81d605b2a25c3e70a4d512622684e5091951161d39444a88f036c0f544599dfe1162a22c37f23950f968fb80f880a30f9442e91f7242a0142845c4b92115510e079848aa8830f742af8f79011210d2a1fc0f302e94cfe2d384e3267e42caa1ec4e30ba550ee2798f5aa87315942e95279889e09e433a4a7387ee130493c4997932e132c26e8a72932f265c261899aa86f15642cd916aa86b10fc233514d821611048a681eaa867192c70a5431814205b2a17c64b16e950b61e79426a857167c1e7864b10b150a611082b6a84f15542cf850ea2331c541d3913d06e60afc88c4f77836e3dda9f1c811102e3eec40193e30e915096619900517bd439e13e90e6a8473b7ca10c61b07d521662ad8858a83f100c2749356a83b1bac37285faa837191437d86cb0db619dc5cb54198ab6167c1e7850f0df21062413c5b703aa0e5438188270e92040c4348f1b087e1fe2a0bc55510b150563229130a0b3133c82c486390c629b2a09c56309ce1742833c2b1055e19dc83354118ce61162793c4bf1e4d218e1e788629f1b15747c64f7987923de2a07c64b177d1e1e3c3877ea723100c9c8540d89ae037ca05c67f08cd218e6fe88631c0d502629687f8a80f3edc5df540589d63d6aa01c27f1c8550063088650a7ff110446846418412015c32053fd8dd61b947e653fb8dd23f829fcc6e90d161d029fbc4e91e394fd622088070fc614b47c453f397d20e5460c53f18c7e09129f7c5ed0bee1bdc9b5519d842246729f6c5e70bde19429f5c5e50bda19429f4c6330ca14f9e2f385ef0ca54f962f385ef0422083c328825aa7c715d423153e1871e19aa9efc2ff07814f76214842704c64f6e02791249dc7192c77153d98c964f5e1e78dfea7ab0fb41f58f6500861854131457b8fe215ea9e9d26107d54f462f085e90ca508d60258234a79f18648d453cd8cfe1b2a9e5c4e921994f26025939aa78f08841a0525ba4b60ce29e2c5e70bea1a429e1c55d1f1a42dc97853c1885221741f753bf8cfe4ef617780df1a353dde2028f76a77719a413d53b5841e084c157446984c6453c9da446588ca15a423453b987220e5c5fd53b784420aba854c6ed21514ed613182590c6e3c3a9d9c2212311428621390a0a7630be41e053af85f20eda9d6c61d04694eae202808f08714ea6085849aa59b0e5c96653a78c420a9496153a580923db29d1c5350b294e8630c861b0a4d4e7e17a83b6a73b12ec915539b8c3a08da08cc11920694e6636d833884e709cc1b953978c4208d257fc7b115fd4e5620484b4a7271c2439f5391a69e12cc9c7c13100494e3611582b6a7170e543355389871e28b2887c439221e10da5cec10b17394dfe2cd84cd26fd468630d91a0a70f100c97a4f37899a0f3c79b85c4a70b12c425a840309f942a67f0855f21514e0e26a922aa703083c19b43e38e82157c1f1537f882a11a29bec22906814dee3108740a6f30e548f4535f810e4d7a9bbc67726eb1b6c3a0537390ba0702897c64b13913ede2b184e71f6d2eae424884b1f761fec3a488518ad644ba34ac56309ce100c219843b00861a5233ec67d0cf22072402c80510a1274e5908bab0216274a9b8c75f1f5d4dbe220936d87ee4d0a8cec5ef042617d48ce536b879214142a653698cfe1b1a9b3c5bd0a0616b43848efea6cb03a40778024a13315840c9909890c3478c4308262a6c73dd430892b8a6c30b14160875ca6bf047417d823d02e601c420484f49a3b0c449ae4cdb9a3a143466d535d836606129adc1b700e144b6202912c9d7748d411886210e7136067418e8d0a1a36026c1cd831d6a143475d5359813e4c8c9875357887610d49aac6151ed927f62b381c291a7135c26984bd13f9234627f859f0ff1204e46888d300491dee3bd86c88107204c20c408183364122000c0810002020a9a9c69b0e962a648e6535186820cdc3698320a69f04ac792534d836e02340e0534b814606fa9a4c3a523c94d1e8038fd18a723f428d6c201040616048d65345824a436e27490daa6871c0c34d9102a683158c27385d2a67f14dc2e9533d824a1aac259533b8d3612f436352fd89d6174c29b853b095e16440fe51918b3e46428fac2fb23e94bb62ce9212a10f154c84351a98cd24bf2121c211048530762638c1ca15b16648564777837207f2280c27f235105e62808178880314043bb43c5878a1002923c61f25d911562d3924682531154094526b818249aa91cc04124710876103821c8b9700d42e54ffb836a3fea978c55d25e14ce62b28b62a34b0cd48d250378abe40da99bc70f0702270a99ac3131fd1480625984b108124802999c5c309b220c442686ca9eef140c7bb449989820fdc24c44a98b2a0324254485588822152998c1dd0b7e1c3c2d78594a65f07740fe532d836a071c7df8b60a65711049455329874228b2993c17502d6049427a532587320eda991c5ed0bca194a8acc4bd22b141e61e383cb20f14c862ae85a51fad) (ReplayFast.packedGroup 6 0xf3c2d1855b081e2df482481872322421c40b83f507ee200c60881250a2519f629c91228a270bec35593271e6212d2178c0b10ab6103c20f900505e207342ce85c710563d5c0d881f30206144c048809d07da2ddc5bd865727b1144e2ce855b0b8e20b47d3841f200a228c5bb8b7b28f6414a178c0b1083e40141788401a0922a7a178c18715b2414c56e40b1883e401417881cd0162231404f85670cfa0e042008c0b182a30642d18555072e06c43b3889f102221245be904928a640340c3941f0a26144460886db079a12f434d873b23c619dc825c6450d85227e7ab8fbb03f61d2c08186930d364fdc6084401883e401417880b1118a19f41c0870f039a15642ce85c710563d5c976909f12da25bc1c784008cfb07342db867d18164fcc60a8c1917d21c0c7fe81b110d221bc46887b528dd19f62ac859d0b8e20ac7ab92ed222e2faa24bc55925d902c6178841f118a027c2b390af01620e0424b896b12ce19f45be44978162107c04f8709039a15642ce85c7105620b47ab8fa70362427c0f9838f0206228c1c0841f26b22434200c09f0ace42bc80681bf036e065c1e9cf7321d20092058c41f013e159c85781cd200a16dc44f896b12ce25944b48c0b182a2fa42d184ff0aaa0e440d8849703f61ebc3d887b31e6a1fc440583f516fa4124a29900d030e507c9ab81b70a26144460884b7004a1b7436f83d307fe0ff48e680b10d2e428c1858400892f107c04f889f1816168c0e68103092e1e8c5be9049030e0bec430d04b02d5125e081841f013e159c0d89005182a155427f8c0b12ce25ac85785b710320fd45be9453201a507c9ab81b7182212dc012849727ea0bec0b5886101a203a432280e70cfe214440286c2a15f06cc0c881c0913f107c2ac859d0b8e20ac4168f571f4e227ca3548c585e2073420f900518063004781882b105a3d5c7d381b103e62dd4081809d1147412417d947e913f51a482442f1883e401444f855505e22b6456f8ad709a6027c2b3922b10563eec4518a9f15c2514c1cb874b283e230634d8ada9147107c04f88c711860e0468e8a9f0cfb514c806854b036e4462178c41f113e155427f85b715ae027c2b38ad915be2b2c2cf84d303aa06c41c8922b105620b441788311eae206479a87ff109a07ec1fa82f10c8a2a7c21c9049079a061c28842f1883e027c2b38ad9118223142aa9005026e1bec54f86dd28a6507c56d849707fa1b0c364867f0cfa0bc244fd00515b9107e526841f0b5e283444f8a6d09fe15544518a71215e3d045338397036216dc8358aff0fe21edc1fb887114d64cfc3a550af9146283444f8a6d0aaa519c53748a3883e5274506889f14da16842aa84ff083e07342db8a6f0b8e20ac7ab88a314ce06c440c83f507ee4cf453548a389de28cc0d890ae913f107c506945114de227c53894b11f92296a44fc45b0dda49fc32587090ab6227c45188a1114a16bc537859d0b8e20ac4188f57109a136493e838f222e296c5cb86770d061a249ba86c2a4fb156c2ce85c7105e1fdc3ff882d1f4e20ac7ab850b039a07d40fb927d035e06ac20e84190df60f34017860b0a4e0f6c0c387e7252e02cc3b453758d262d6c3ae48638d1e03cc1c59460883f107c2d48f4114d2299c267864b295629c49ba8a6b09d63d6c43153758ab6192c267844107ee1a6c433936f2182440c4048a5b0cee19fc37e87ff01ce1bec1c19374a95716a47a08a670c96133c384875f201207bc2eb853914da13ac3aa942b14d61a4c36d844107ee1ce433b90c0a1532dfca558b78883f2834537855928ce2834537855914d2168c2e3882f0fee20b479a882b1eae07342db90a914da13fc52694b7070228cc0d8909f03e620641c7810305f652e453384cd23220f3c79b83f70c96061c20f86db14d601cc1a086ab264e49ac17354b985f629b4050816b2796034453591990cee19fca2f80e6a96f28345378559296e29a29e3c38b278d42a65068a6f0ab229a42d185c7105a3e9c2d694b9149a0e04a3490a8a9731564a5bc5a30b8e20ac7ab911714b552d61c580e6a9674bb45e454b18ece4cdaa57ceff01fd52b620794598ece5162857c1f3020642ba877c5af09de02847ef83dd0dc610dc32690ef229d52ae26788670d3611041fb8809220615c43f854a99fc2149c2af8f64a7db13642698bfc901b4fb440654a78c363db2a52c2871b71528e0168609043d086e304821a9f573eaca008f0f0e71524e1d391cb8706472a9afc2fb013a42642b085ad25d64c9c8fb9493036e4d7a81ad035095d491e0269246a943102c038549f8522374aa4ec75f2365526e31183f0a0eb192c83a54998a4242dc7f05419899a5062a4bc3f7250220ac403911aa89316bc079868f289152567868740a67b139499e4d1d83223472a49c5ad0a0616f43878f73004a16549b380c902d552460c38838a2333dcc88c40518ace0664028548f9f8e208aa46c6ed1f194dc61d390090a724dc2a45c18b214552263b38df4a15f0284857548782063c8aa42c4032679520e10a821306d950fe277943ea0531bb48145481858e1d72a3fc16b030e034494b547d80e651ee0c381bea8f351645ba54778ffe156c37d5475823e3dcaa39c82d1f4e3fd2a38c11702e5106e1fb84b9083545160819144a8df07ec21f84410206436c608546d8c3618647eb546ba22e)) (q (ReplayFast.packedGroup 6 0x1c2439c52fd82fa067a7dbc0a31f6d1276875849ca07b048c97e857d0b0212bc2a481fc8a5f14bc3a4886b10de1fc43da857303f514be2bc85711e9e07ea250c1f903ee14bc2bb857909422a643a6480f888212fc08585a301ba07340f9880f0f5e1ecc3fd8797207951ae01485ff08be51a620a83d6a8cf04dc8ee84dd180540ce819932d83b24cb2a30c59d0b8d2d7e07e8b5ea8b704c49af544d97ca0e5460950b1900e3d5c48e4529899242c44158528a897023c89653478ebe4d1a8cdc551233543a62a890e8a323154c8c8534d8ace4d323bbc1d90eed247e2ad891e962b12f458a43d189960f427e7c1411f9d48de2819236a4b305fc92c520f898a483a362c6930d89509e22786748d3b0fe433d869ca20f0fd488384b4a7eb3eec9c553a983620dba294c10b09924fd4187856d0ad214a40fb90fb27514b069608370901f042c407849ca83f1aac89e53f789b64a029fac4c90b9242c441553e78d5212d289ec3a722794f8e3499122a7b30acc9d682aea79b101c9a74cff851e33fa7e3cfc70b914e5630b804b046d4e3e8d293c90e814e1e8d1944b046d35861e583c7091d335666a81451ac14e063559122a6eb1b6c41a40cf84ee033a9b4cf2305961eaa9afc44d27293cc626c8f30a5a70bec9695127a24e21ba858c8071eae042c0fc81f70a5e42c29abc0a323c54cfe2749484a67b509c9bb8460a667134c428532789d24e1a809c3cf2025478e2b391e3038949f63499144922f1a3c48b516d8a0a45b2916c4df061d477626c84df13cd451632586c2a287123c245844d09f53b5e76b8e7705063a328a0c215270144e680289eca247049488ec4e52233113425851138d1e1d02884c79f0fd543a62cc850ea17714242838320a15308f49ad50a381463cea812c5bb2049421e1f48520a0ff042c889503582564e3a48ec10b1239405e17793cc9f670bbc9b4491d9f6614bc24f46cb85de1b2a462c6ab0f57113427091348a631ecc7ab880b105648b424d451388820bc6085911c8163107c0588ff70a622f1c20f87ab013a14c4289807305e2156c20780b10cae192c26c8bc51e06247441784e50fee41745e14513883e1eac04e82f1118a061c2898a9e918b107c05882f10ab61eac04e85611fc61b6c3258a9f28ee16748ee47ab8a62107c0588ff70f562f1a44fc59d28e617123d5c53105e2107c0df81870a262af2298c41f01623fdc298809d16fa107c298809d00e602c4178855b081e231432b864b0b3a171c41787f709b2381c82e84e516f114c620f80b1200a0bc42ad85af1fee16dc80b896b12ce305456f81b109fe16840e68b7d2092514c0c38191113e139460883f70a621eac430c2fb23de218244fcff712ce25ac207889f20330bec80c5017883e0bc42ad88c5039a16742e3882d1f4e405c0df4f8985f6515a48ec4d91c0d231620f80b1200a0bc42ad85b7118e2b7446181b109fe16642e1882b10320fd41fb8a9f15b64124a2984e5089a4bd40c890348a27156c28944018c964cca1efc59d22824a5a178c3df01623e24277841f05e223121efc0b11f1213bc20f93190ace027c7fb90af0802259c48e819707be2df248ec41f01623fdc04f856712ce42bc2779319269a043421a83e1004a03ac08b816c880310040e6841f1f12027c05884ef0ab216742e3882b105a3d5c7d3891d030e4a5c068914502d9247604f8567215e13bc98c9049269a070408681a9087610d40f993e707c2040ca2680248803107c7c4809f0ace42bc05884ef2632230c2008197153e0f7e48e900d0a7e15240db843b07be0094326845101d643e4062816c9f1306c420f80b11fee300c1788c0115ae2dd40e68f03013a4124415882d030e3d5c7d381f321764a5a798c4c717fd23162b3809f037e40342a481b3086a0f840d2489f804a11440758fa085e3107c05890050ac20bc404f931909de3f7c1ee907f125643ba178c41f200a2efa058c41f0b6e227c46282f10ab602c46058c090b52159497585d309fe303425b84eb180e0fdc89c40b1883e02c42b282f125d616a42e984b709d63cc42d181cd0ab623143258f89013a421c58a8c0f20920f3c0d88397030e464440893e31eae034407181fb01ce040ca2d5087982e304c84390488163227c0588bc6a10f0fdc0c3908685e3231420f85b705e216e42d4856525d63d042e98c0517fa256c4ab8c01096e13ac5ff8ad70d3611040e6839726a61d2c081886911a21bf43818bbf17c22dd468e809d28a60bec0e3816b200314fc0db9000918b227c462841e9f13156c2db81b121513cc620f8ae1162a2b6a462c5610b5a40145e38bc125d63d047ad8bc9177e12dc2758b151785228e0e6909e913f227c2e082f10162107c5e08bc520a6061c8248b66913f17040588bc10ab2166c2e082f1099a171420f85c101620bc45b3882b1eae103c2ac892b125e2af488b8bb326be52ca40bc69b22123e220e4c1c903f50bc60588bc70162107c178809f177d0bc605882f11781144e2ce914285e30bc42cd85590a26061c40b81cd0b8e20ac4168f571f4e4a5c06880e301ce0c048a2816a902f02c455e4513a092107a178c41f037e061c2cd855922862a7a058c0b105e2302c20f9005182a0f3c289840f0ece52b4a2983ed1c09144e20f82f10a2602745be4513883e40141788c150162302c267864b15be) (q (ReplayFast.packedGroup 6 0x21740b554f786060eda871c36921c52e9e06e85130f262e9a9cfc385273d53d617683b6a9e707348d854f187364382a77c7650bad3c9e2d180dd1e4d1f963f285c4a9db074c8d854eb8b5a1652a74c097038953961b694e506e5539e02081bea9cb077c90e54e3830e409a0afc1b51f7e057c5b054e1a49617228a6c1cd01ba12fc8a654418a261e8a97ec12126910b7e3d582df1e453e461d98e788f8353842c8858109de1f047c8805102fa4bf40759441205553862c8858109de0f840788488974b16bc3478ba4a9bf11dc90f42358c4208d2a34c60128d13b960ee871507520dca664ccc91de6105477254dd8b560f7424354db875604cc3ae858f0b2612d42a48204a8ef028c79c54559af20b4c8ef543d9ebe19a4080827aa6b7098c1308227047a0f4a997c4f91fbe13ea8d5c0bf01f1118623086af083142c632b8257037d40060da81fc83f7483c0fd4f0581ce0bbc4e34ee199ce04e4651445988b21652712c2891c49183630694549dab06cc8004e3d9c7a3c1476286af1d8d38f67648ecf0d763b52713c15903f9140671391ab0a02398a713ce2d1c7a0a0c71347ada0d6036c3d64e4b814651da724c1db03f9280607e85af1dfd27fe006832093f7094c7e04273804a3dcc13949ed899642c2151c2a3247127664ec8e4b0c0e39224ecc60f0c123b824cec1b5265d0e761ce8a2c8983276426089ed073227b44ce84c106f20eea4f9c37907322e824dec08b047a4d6c174863b1e8d26764f6899d0eca27fa4d6c5a7287926764f684c1133a3fec4de8559135a4bb43b08a0093c30af41db488b90420dd2444c38f0e91130626089ff13da1d944ec83871be913064f684c1140228b42608a01074227b2260c9e107261c0c4f6888b111226b47e4859d137a26741cf81b5213a080ca5e81330a9e159c4fd9197098227caa6cc2f5078145ae2ce916aa9af0774a6b50d1a1a217eaa6bc3a51e3d53562719118a9a7340c415408d836e023479c54d196b63e3a8b0d1610eb9533e38783830e7d533607680f5004944461e1911090430e6413d476f8ede20829d0d3a10a4e3f84241855f2209532e30a83f0a983117420983d6a97f09f43484c5982ce03f262bcc5918ae15329d2cde706a236e2037c615274901b6037824500da15327c2cf85043d51ee70e8dd90d66387a7c9c2871f2550fe66b86cd19d150ee07b80bf03f94e66009800b01514d4e09e8ce6a63737646aa813b19f14c4e009800b01493e4e3048ef90f72124432d88208fa31f4401b803b1b091f466bd80391c6d1e463068037043d044605b8f9302221e443e85311a43e3ccc21a51ff9bea37ec1d78dd8a35f164c10250d787561aac09991fe83f306c40fc45d18ac6174281ec5671ef2009404684349bcb0e7c8d7415f82be07640fe4513900e3d5c0e685129b5713ac81e4051813e159c2d583dd0f8213bc028843503263de407590d68e8706fc9e08f5a8dc337ec6d58de485570aac9624681850e1a02366c1770a1a1b340c687430dc1016602c807ea21f443c27e52e9865a3bea972c67f07ad49d622984b4902f12f440b5229897a4d4a44fc17d03c5179e2f3809f06063ce40df81b3036e227c9ac936502d647bc0cb9229071249d2914c389250d45461cc947aa13315548a8489f913e426404f81bf060650fc44f81871e7206dc0d988250bce03bc0749365034a4c7498788d512ee0e1411089810c8a168c1db82590aaa0e6492c939922a1209644f809f0606209479c81bf036648a407780e9034a0e1498d8221076e09641cc9259059a4c4c19c5229904a227c84cc303013e05ac79c81b3037e0e241db830305b209641108223034939fe34d8d02904b156404f8303287e227c2f39359201a06dc0d99365213205d427484b702d6040c0da81a90b8a20ac7ab88251cfe48a45804825950a040c4125229a3de065ca5d4825a96652fc4128a9ca13316642cd859d15d924462ce81cd25ca172246ec1cd1f95179e44f809f060650fc2f385ef001e22dc7b6809f0ca64c3244fc09f0606426445b943b113e244245bc20f0422096244fd4b72132027c181820f042217bc2f385671e7206fc12c8549030e194c21d84b711ba227c45b5099813e4264181856729824d649749477003e0e241db83c1262248a2a60c09f213253049b281b72019532625b91ef02e5531e23390fd03d953162ce92971f4e20b42e44e7f839a15642ce8e7e913f156444f54c38ab2432aa60c09f060605ac84c85ad00a247baa5fc559036252fc8658aa8a97f15641cb92ed154a4d4c55154bb813e06fa925d24b02a52db65b68b6b15361674a5d43a3874628b23eac5590c961f542e154bd838e070c02f803f250552ee4148b64a973412404e877504b13ab6284850303493a9675286f91d5946de0da91b6a6e715840cc9372a96f06d48dd54b383aa06c41c881fa846b0cd411a54b180aa00a409c807ca95b180410493ad87ae1fa43e15275a4ea0b4c157527580964eb416982b299ff49d467f50318ac240c2a55c67104f535f62ac830e9a07201c7dd849c99b300cc6be8cd90072340a6bec031006a35f293ad4ab24ea0a2c69554ab85220a346894cff9c7a33fc93a549d9b4235b42868d96a90b18fc48d547f8e1216a43af873ca8f70bd41bd83b6a8ef06d479c42f1900e3d5c17854738b3613542e4546f8b5a) (ReplayFast.packedGroup 6 0x2b69cc824d2a49014e14682871b6a0a446728a2f1942058c01e860904fa03dc0298dbf04ae4e64a91843080a719dc4cc831f050e014c6b783330df2386a029c287145e32841488ce5051a36d4304867704fa061c10f87b90f7a3da43f680ad1962014c2078287145e328430486770cfe1aec1eb8dbd08525292029c053049a36943148163007a03dc05e929d1a89014e0b1803d0152014c03192991b4902b63048287051a36d41488ce5145e328410b821f0f7a1fb40b1867704ae02b48588431850e28bc6508609042e19dc207842f086236c46de845d07ad02b601e827d015a4c4c207842f01f636c422d83d686bb1c8c39a9148863f19dc143828d1b6a0a446728a2f1942147418f8163007a313c62f899904fa03f407b835d09023bfc38f8dc486bb0a1c1488ce504fa0a346da8a2f1942058c07e803d01ee114433b85af090d0c7e91d803702c600f46278c5f1332085c13e8e011c3603f407b845b08ee11ec00d8eff1b62143442987711b6e0d7418f4e0182c600f46278c5f133209f407e80f708f61c8c77f451d851a0a1c6da829119ca28bc6508163007a313c33b8c5f133209f407e80f7003606940cf85ab0ac23bfc28e84770e463f5a28ec287052233945178ca1007a09f41468db502c619dc07b80fd0b56114424394dd0a3a4e6470d82571ecd28be143829119ca0a346da86090cee085c13e802d1c0236c4a888a2f1ade549c6de95232981549e022816701fa03dc22d801b034a142c1ed95238fda1ef410f5511842e19dc7008db1005a0a1c1488ce5051a36d4304899929461ef43f694c11b7a059ca8883d728d2103c6df95231ade0c946db8657049e54961a28da4aa47214c6e18613064e36dc1a28da50cab093c32a551184fa4a3622d80fc9f334a34a604e01850e0a44672828d1b6a1824024802d04fa087c3de87831c0201e409b804901fa44fc23b8d45028236f2700c0551a8a378605e8f98945f528c3de87830fda061c03981bf006e0a1c1488ce5051a36d4304867704fa378470d8e01294a012451794cb80fe000402a8137227e3512517c2870522339433b827d0c120a346da803729461ef43f68e1b1c0252940248a2f0f06061c207951108ee36f420b8dbf049e532c6d28f8d00ae295c26d8078aa230a1c1488ce5009219dc1f786151ecf1be46584e01a982214c6de8c5988b631626f0c2870cee26643948dc49b6352946cb4cad9b261ca46d140b584fa490c8d286212346454c013804f00825444a868cad13f6091ca918dc11aee3804a548db1041602d41e1805700fe1df43b481771ece3782a91c2891b7636fc6d2841528d6015ca8ac7ef0f0a01faa88c27d2a1633d46778c8b13f6091c3038cf319c6105402b807f0efe4b963f492e4a24b44946754e1b9b860a1c70d4c5f989a0a1c62f54a59c020a1c6dd523ba47635ba91cc2c91f1d32c66df82871c212666a528dee806b00d42e5ce472a460a14a8a4035933200c413e8cb1224a32b4020825504a248e4a878f61065e0c8ca8882891b8636ec6b78db70a1a00d43b885ca995b32b41448ca099632664018827d0c3a4c5c652872d19614c5e0209316aa47391c6c682892a45546e0218b9e93332664723951b05120a14a91cd9d0e5a368aa8dc9991c8e3634a8ac2912a2a3702723cdb9050a364a710c6f91bfd266613e80311c4218744cc804b0eea4f241198329048e376c507c3451b51266603981bf1332037c07189889333266406d8a0e9c4338849ed8073224a391ca8d832f037e548c1448e1b1c0235dc28684c101be29daa91c073037e37046b78dc31b76117c2868a76aa3700c4723827d13f6546a710ce212a42391e89287291c8d548639987251be952a670884151c01388601894a904fa012c7109521224a187411982531bda1be46f955218eea185c30e95109c4309f41448e211b86547e3ba951d8c2e425aa54c5ad2951546ea8882892a33425c6e155119c361be470851259bde38861448db88e6f388437c8e16806309f4a8891090062545ca8d861d224a1dd402780412a320a046b78dbb194205143998dc30a1a130439b9216aa33442401895172a2254643998cf6aa334424018951b2a2e449402795110db65462a8dd51b19ca09fc670551b85160a046c6551799d60a046dc512584fa544430e939b00624424a8787752a2e54647b2847f2249546630e827d0eea33dc6778cd70a1a546439b8526aa330bbc260551780620a04a8895158e5a371284bc6f91b7d00c688495111b6a372439b8ce7050a363c6e4873304fa18743ba8d712a2e4e6c1918dc700623db484b8f648063375c6b880311b9a149ca8a55179bae485c0278dcd0a1a130406d80df15d9545628687710982037c429510984fa03f20c7d109031d544e20780a6aa2309f4a8680fd2a150c7e36b831eaa1f0cc48d1550daa1a0a3c1448db4aa1b37041408dd2aa17339c67a828319c954266bc883eaa0f16b49b94b91836a514ca3b81c7038613dc04581911721541617982aeaa0716740e9929581b64a5224ec7b710e21ecc405810b0d361272a6ad4d50d261d2a352c6a50439485e0279216aa03372c1da8de6a9ff42fc2a654fd860a02740b541fb83620e5c0fd449f87ee131424f54d3a9a645a2a7dc5590aea15a48cb50eba1d61262a7cc5af0d1e533a057c59d015d2176090908523ee))))) (q (q (q (ReplayFast.packedGroup 6 0x36642099515298101ee6258c4904fa059c1a28d9100f6527418f8a5480f703f4236847b0e460d742ca800d06b63d8a002cd6d051233841418d8f005e181c1e1827d000a0c9c3098d9102ee01ec3f394c11b32059c07e845b07ae103c32a860480f70b046a182c30c0900161448ce10506363c1e6827d293a0cc41e6949d1ada0a2467082831b1e00bc13e87eb0fde1e7c3c2818d000a147403d831e8a3b0e1c53643d980a60a8c0de8039055609f41418d8f051233840228de11a8601546258c4907b203f407b851d08f617fe2ff8efe8c0b0d146c545ff8e3e368a28ec055005e181c6cc845f882605047cc43d9805e181c09b81671b32104c7cc407b826e059c03d84131b310cc6017860729820f6c62c8d988583082c05b80550ed10a8e01c80b5055606f4144828304fa0a8c6e88cf305821dd419785e31eba091c6d78efb068a377a160c27d008e543c70a802f00e60f346ba81bf0a1a0b046ef832324462952160c6070d990a8e01c802f0556181c0de8289050619dc13e86170eea0a8ca8589fb06620c8ca1f8cf6854709f430b8775005e181c02392c522a6543c12983231ae2375c3668dc6807302d415581bd05120a0c13e82c10072328c64592ff195500e613e825500823744679950f0546058c70a832f064635d401c8dde8583014c64e8053016a366c13e81bd05560a0c6c7828919c2095c0b1824d87aa0c1a0c7c5611fad02d602980b5031e014c656418f8df2368205ac24d082a0aac0de82830cee063c05a86f905810c7e29385ab01f90b066eb82a3195d063e1268415081e0aac0de8289050609f419886f91bae32bc67b82510082063a01cc50d0072181c13e8771251a0f6a126c2ab037a0a24141805304fa1ef412682ab04fa0c7c1ec80471eba4e9c11983230bbe0b0495a86050df20d146f142c1863e09341ec93a70bfe0c7c12683d9274e0b0421686048583093418f83d9274e0aac7ae832305821be46fc83431bc50f660de82ab049a0c7c30382890cee09f422f80b5045e0a8c1188cf70012012c64585df19ae0f643f38f6904120914671445f86621be467b431f80a60c7c6c582c50d5e367a1eac3b51b450c7e029831f085a327218fc31f00a606f41448ce102c60a24670803d0c5209f422f8f59227e350a18fc62900a606f41448ce10556181c13e8027005e00e41ea424d8556181c0de828900a609f418f8027005e00e428e824d0c52189c67083d5993a35b40b180fd01ee44fc22d801b1a863d643e187e907aa142c37c81a506663682313c51d04fa0944a8785ff8df232ba28ec28304fa1cd46c7431f855606f4144828300a609f43de831f0c520aac0de828904fa14742ff46058df236ca2ffc053063e18a431385fe863f0aac0de82890506014c13e87bd0c0a0c7c15581bd051209f428e80530c0a0c7c6a182c31b15181622f82ab037a0a2414180531eb209f435786050f7b363c67380470e6b543c37c8dd68c0b14742ffcd8b058a367a28ec24719c61be4023950f1b6509361268c9f048e3272126c24d04a2362a22fc60725ca1f0a18fc42d037a0a24141805304fa117c18f825119c2350c01e8163227d0c7e13e8d8f19ce351c020831e88bf09f464e8ca31916324c0238de0855706f414180531b263724155825104a6091c6528ded1b5210b620a802f0cfe52b2155c67700a6364c89281bd050637249d38df304fa4b1437c8dec837b36e41558dbb0c0e06f420780531b1a19dc13e842d08be02d44fd951888bf014c6c682ab1b76181c0de840f085a19dc13e950d2a16011ca878dc32a3a454a1ecc03907b110b6216832f007235ba155c0531b1a013c13e82ab1b86543c6dc42ab80a6363413e8f610a3a014c6c6804f04fa188c11b83451b6e0c8c6dc41bd80a63634155845f04a6091c6df8da5037a36ec027827d0c4608dc302832b068a36da0dec2ab00a6363422f82531b7e06f42ff86771b72328420a802f085a02d4302c6f91b8510b619783311ade370c21683d888bf0aac0de8ca100a6363433b827d1ec236ec01786051b7e185c4fd92c504664494672804b0662117c6b78dc3085a214a302c0531b1a09f4302804b045e0cbc6dc4605837a32840298d8d04fa3d846dd8415005e0aac33b8d6f0c0a4494672845f28d61cd421692431b8614345e78bcb0b56485a216c33108591cd67b08dbb045e543c216cdc30a1a10b2302cf611b76181c02393a7045e370c28683d91b7210b619187711b6d0aae0de8ca100a6363433b827d2a1a542c0238db9085a0aac7b0822f1b7e36ec1978415037e28d2216c27d00a6363433b950d2a16011c6dc950f1b86547c13e80531b1a19dca86950b008e36e4a878dc3037a32846b7842d1b763d94a4d8481270e0c8c6db83450a3b36941259096885b00ac13e80531b1a19dca86950b008e36e4a878dc30a1a10b43f787850ee2532c6db8415064636fc30b915288631af46df442d805609f40298d8d0cee5434a8580471b72543c6e1860507b210546df8617046e0c8c3668db6837b014c6c681bd1b710c7e0ab913e837b09f4020950f1b86095484b418f82c64e6407b40ad90a600e4286818e80a70a341438db5052233945178ca102c600f4627867718be266413e831f00a600ec01b94a51ade0ccc19280fd01ee36dc009801b015a3f7c21681a1037a028c1a293f11b49) (ReplayFast.packedGroup 6 0x1d8e2d485b90ec63162674d339061d247603981be922722bc1879329122626048028936922723542d084ff115e074c2f9830f115216cc2f686ad130e1c0c34d90f710d221b443787f910161ed4220893712ee0e1c48993eb12e63b3a489d319111a132c48e89031c96244a1eac5b30e060f52672c3a318b132be2d683c70022008c657852099c7192c7034cc98ece1e2a655c1b5195532c60da900c995f32747eb4cada44a44848454cab87564402650c69b1de511862639169105e1fdc41687fb0b32155c1fb8441079e1184a4b4c9f878e004401192f126423276376819e988316e46204c598e1200aa627c28119f1312673c8e8f05063b62620c1b50aca4fba187c90f1152310444188a518b225ac2ac84c7061e32744548c41110622946278c590be625ac2ac809d078e17b44b786ad18921a6c9f58cc912b532764548c41110622946278c5912d6131c04e8fd11939313e62c896b098e313c2ac809d069e0f1c1e592a10ece1c2464e85610ace258c4ad859922d20fdc416882f10623e9c3fb884d08324be42d7916d039600ac4639049030e07b40688121225532762ac911f061f23dc8ae830e98b316e42b280b111ee06d462c93ee98bf4bc48d29320989322a498e896b098e17cc2f6896f0d5a1d9c381869b0e8e3bbc43784ef106648ac4ae4c41988231244528c59869e16f42d487090ebe410c0154c499152132c4b588c7114a3124627c6450c963ba44ad4c498ab216742e2882f0ffe540c073834f0bee1bec49786db04420e2c92d4c419152132c4b787030d361d1c4378833188235f44b54c41915225bc34d87030e8e21ac3fb886d101621341e8895b10d217cc2f686ad026e16cc008801f118e074c624895d01f2110406e85a318821fe2624c3c700220f2c00f85a709da1224243868f01ed0f46265855b0c960fdc1e84bcf8aa23cda5e5d117116925f68938ffc92f7423c4e74979873e42724afc891260625d24a4c7030d361d32499c70f119d22a6454895e91fb158429048cf8b7e07748b648a99152233c1ce897d1ff64ce447e918f12f5233e467897b267222a2467c949126625f4414859d119d24ce499838712920e8c51687090ec223f41c789c303aa3f2c4bc4ba7870a4eca5afc0db19d526664cc8d9294ab21943d14a3d9f4e53ca51ac55720ed0256078809502e928be92585c490a7160498a47ef8b5a3f5a3f6c0e326011fae025832f045d1f6679c856720f91f5e21f869327091f3e26f950287a30f4482e47bd8276322a20dc3f7079e110420d906509351e7e0cd901a8f1f1c0c3a48fbd245d1e2e34d8e1e8f0b416c826463d873e01b62df812125fa470c8dd82fd0f0a16340ed853b0a9601b42f4863d04f60b9a3c2c12125fa470c17e82e105d2076c808478185fa084c1088121073e0b823b8c305076d1cd62d790248e47131c34d94d28d9b039c3b29339121228f41c393b08cab1c247d54627887610dc1f08f788c0b0fdc261869b21d917fe36d86771e29176e2c8848685470a8ca39451d81ba51cc79481e489433eec8e3449d897e2e9a22fc56507b316a42e943d78b523d021eac69b06b21d1a1aec1b506b704840fe4359a686502443443458d36127408584a0867b2d8c29d91ba83f7042c0fd4333a41e1fc42b98ba286630734a209026864f06c43f84323a42a468a18fcf6b2909020e2a983cf09720fdc04142c1826e2d7a0fac1cd1fea3e940fa42ab8a124742151cf29236109360e680b7a0d602dc3d7420d8da64ba2105c57f0ce906f62a58f07014619b479d418d805e51a20bbc6ed28dd043e277848c816f3e9c8d840b5809a0fb2029c5610b7e06d48db937327de35e2015c01f0046078c8b640058b464532001c053037a02d41418d8f1b260f540018053037a0a2405a8ce1000a365c6c9827d189631241c6870f005601e43978da280f301247c3402b86b60d640c6400380a606f414480b519c200146cb82831b1e364c13e80391b32093400186bb1b35000e01c8d99026e058c64e81591a8601240018c4b18921854933802b0bfe03fa015c0490c2a499c0b18c9d02b2350c09b847101d61ac46cf834f016e312c6248da30e3e1ca42ca8079005635b41928d9106a20b246ca407980aa05dc6b6889f03e2043c3c7878100f105de02a8187067a01e40c1877d03c61e2c0f8810e800702dc02a865b02ee368410580030efa1244135400380f2000c0158d6d064a4afc6c8420b816e196c3ec87cf04d505de05b805504160c9c1998d911ada05dc015820d0f9a09aa106c7d70eda176c106424d80a606f414480b519c200146cb80491b26312c624827d01fa03dc24085fe831b36441a18d94816b00140de8289050602d40c68dcd19de09f4023950f1c064bfc710418d816a06f4141827d0c46013c7b082372a1e0c8c0c68dd71b8e1be46e8824b068a369a0c6c04f04fa188c11b83231ec20a24123818d049a00e4674834519c509366ee83451b59063613e8f61048e094c311804f046e0c8c35d8ddf068a36ba05ac005037a0a0c33b827d224a37a46e48f6104a637b401c86bb1bd501ee015807e8073059c23b80fc800b00e403980b5055606f4144828300a609f41518d8f19c2366c1ec81bf000a362c12782c31a8601ec6cc8167049901ee02a802f0c0e117a002c005051233841418d8f005e181c1e6805700f6)) (q (ReplayFast.packedGroup 6 0x7243a6478d889a41c2089c1130ed61e32714d23f037d209641291689b6b51f46da4d3399f638c473382851a35343e35886b91ba5068e0d18de1067134066998d0f1c520a246804d0f85220a1c6874d339a6639141428e7c9e5b3bfc7ce44a989520812794c689091d3c1e2d693fa9df74c8479e8f8c9df33cb48c84ddf8752377a649cef90286052c6494ef9994605046a34ef39b9e32a40a28cf09dd30a146324ed98bbe4ae2320c0290c813ae62d493408ca7185c12986528e2716bc24446ef8dde3f82388c7110e263f348f84eb1a74a376a744c21104260b8a725d1810981184e30a86131fad12965b081c0881b12942064e2b9d723ac2710c09d05f6098a70fc3cf1f61386e39283409c2b10a486a4e1395720e5c5434e119bae0092701c5030a1214fc29981a503893806281853d0a6610e421d847727b537e602194a69bef18c46fb4ddd882a37726fbc5070a0a18448994d118a664e8a683ce891a260a247314cfb99f60a2c14782811c5533ee67d8d0704fe344267dc283051a33ea253c4ad0b7614f425385949bc7450c27e436786ce4c226f0c17f0341377e0ee90c882a70bbc0a94ddd805e52b26dac4cf1b69087601d821c993f0e7464f409589de0252041c59f0105375e04590a89ba3181ca6046818c121a025e7c59b179d0f6e30783da9b9b056ca6f4dc7a63e0c3a6e1c2a525fd337e1568cde9b7f0334a084dbba0f20c3a6dbc59f26790f8e2d683e29b6b15548094db3899641fa6d8c4bd26dd36be26b8fb29b4f135c80b4da5a7ba4f526d0c59f218d2a66043901887b700ec1ed449f8e8e2a6424f497b8b3a25ea6cdc38715920df46d08d9b17bd07d60c381b103e9368699c8a589b370e3c5de81d30ab216748ad85c69b2f00f489f421d8c1e476c10e4d958c123be26c8ce1f1c3a1abc70b4ce1851a0a3c6704d8d8b56421a6c5d231133e135c53c4d758426002c00f80c7087935c6118822f0bc2002c13d4d6f8eca0efa6b6c4c92a05352e9378d459a8a1acc35b8e109a8b374c3578dd099e70d246a54ce5869237da671c40f081933262f1909098830e6c09191e492a70bcca2f49178d56536a488c6ab036a0eac09994db040a151c85e48a9834a00940db884081b3168406c818b03cd21fe11082588f1716a42eb430f861e245c1ce878b10fe22a4058896b118e244444149178be617b4356878b1152245c664896e922f22a418785f30bda1ab41be901f061e1e2c1be8917128f0bf49924917930e1564454887f128e51844158f57039a245a4a3c89711a91e2e2f985ed128e1ab443f81f11152007c00c878b267225bc34d80b1026a220c0858d528f1722943b2878b1165251e9b8830e928b14e47c7415381b6054a48bd2e71121225e8c788d8861f0c3c4a28917112e21fc4a9918f0eca25324a2c8970ec2245e1878942912f0c3c44b89429223042c2648910912f0c3c2f988a90bda4ca44a986ad0f1521fe44b830f113a21fc44b88af19ca0774671489799ca3fc4672887f061e25342b2900918812026404886b0c0921fe67285bf061e17dc2f68cf3112e3fec0da887f128a159c9b583a30ded21fe44b8ffb0ab20c3c45494b7236e0e7c43f8103213a22fc2c081cb0b3a171c415882d100e3e9c995894703d6034406d89171ac1226e7eb83350a41149e194832b0a4d225e6a2889b06f20e6c9d788969a8b0c3c44e4cf399ca0c3c67989429a8706d48804d3b836a15849f749338b5a24ca679ccf30a763fca679ccf30b7e34ec9f74cf387961414998895d075233cc8708d3b836a2292679c8a90ab24e7441588070976040c8e6869319d33f9c2a5900a99cb225467988a919ca240c263830f11e634ec67489070d36156445a859d0b8a20bc41887ff109a1bec36186db0cee23dc1be873a99e733cc45a4d3b8c9634ec47c4cf3912a22a46728903098e15642ce85c5106221344158fbb100e0c3c4798cf3120e1d9c34d87630e960df447c838f1a7653d43644d3b8c8a3ba44704cf3861e23cc674c39d11ed339647b93391129338e2dc83cb0a0a16a4982434589960d120fbc1cd03ed32b61cb92b120d5328606f8d3a9797155c6564a358b36110493b497587064762412c8370f32053a3b1c69b21d50c3e18788a90ec620942638975105635f24bacf571f76316446c83a317952096454830f0ec615642ce84c70b8a20ac7dd8c59104a4ca44594825861e4ca441288a9061e1d8c2ce8559098e17144158fbb18b217044489503124a0e2451a93eb09f625d43258ec4946b22a43b1859d0ab2131c2e2882b1f76316441288912a0624944168fa703a617044af84f90b5e1a3c7ec8d6092bf159c1e383c9086610d40519322904b22a418787630b3a156426385c510563eec62c895f0ace4c6404f882526b2494ca3b94fd223e06a408194c32652241a4afc95f11520d3c18787630b3a156426385c510563eec62c85c109ea16bc64f8a3512e9327e2de8ce4946b1d8c454859d069e0c3c2ac84c70b8a20bc3fb864b146a257c2e084f50b5e4fac1e385f30bda1ab417e94b71c2e384c62e8dd100561acc38e94a892bf0c3c45487630b3a156426385c510563eec62c930327d6338c09b895f0ec2383a62cc70321ed244e2ac916a8ec71d8c48948a7a672327a3b1cce9061e0d3c45485f30bda1d943b186ad237a4fac45988a71941) (q (ReplayFast.packedGroup 6 0x20c442688370f3220b47d3810b02060e641ce8f71185e2ebc26f844d1e46036c1778c23252e0554325818700e604347e74fd1a6522f727d8c44d0d56442c89e4fa387320df49434f79892e3fec2ac890111fe16bc387837d104620bc41b883116161ffc3cc884d07323dc417c9287163a130426f80db05de05540398b2d1a3a506c9ad4d03898e340a7b8c37d0d1e3d9c8e582f504da30ae7a682b0985303ac8314095812a4212604c477056d2fbe13c82e693c327845364b4f8d364a224f0ca6115da2d3c1be870f073607741b989e104012d3e8c78a2695db2a041ce8a6094ef47f49c246f79ef230ac7b88c2915da1bdc8308bee8def302437b8b4f1ff629da37bcf7118521bdc7bcd32918110cce19990de8adf15c42b74f7194ee4ce460446f7a31e30aa31fc5a929dd0c7e18f863f0ded15be2b7910292930e544a443598b6a1c0c2d18c5908820d62352c565036a07021edc6a507b53dbe10982151ee13b760b9803d02e13a4e08f844d1cf53a4652792329d1f140c8fb94ae9d1b1b3c37b4e7da736468c39d4e7b8012004c07f4e798e1e0dd2739c4150c8130fe7478c3f1cf139166c98e319b7209fc6e44e2f9cf2500c74744ad87920f2c256830e9adf0e1c6b74e1fa0d62d526e9c3111edd37060608f9729561cfa6cdd3b9167a0e4c5ac4d8fa11a2ec26b7c319172535b68c78a04976b03045da4d35818209ea5dbc387176e2aaa683c37d260d33f601d8cfb8c1e3e12673c01d259133862d993fe98d73a3469782811ced30fe1408d3097b331bc6358281187d2ee66838bb917b20a046954bd99ce62ee614782831a19293e00d800d01fd275628194ea8dc3003c01081a486331b8418c89d507620e1c5278bd92672286c5dc899097b30e1c18c8bb7149e1b844ea8bd9070e0c644ea86e107622cbc4ed8bb9872a0bbc8ff4a4f93aa2edc0e986e10e060c641d8837d070e293c99c8bb905fa1ebc7d38ce1165e513c5e98cad0d261a6c8918bd697730bf41c3837d0762275418c86e1176e293c6709339063227541c38bb899c327545db81d30dc21c0c18c83b1070e16747e48b0120920efc0c3838f1f452ee688b8b2e949f286c7e48a570b523a547f68a4e976f1b844ea8319070e39f2370d3290dc127e600a800903491b8618c89d507620e1c5988d9b1592296499c83bf17be167459881d5104620b47d382fd03d6036c4ee43b186fa0e241c3872f0eca1d8439683b507622edc5648bdf14b245f42ce81cd1fea07aca27818701a2036ca8686e11ebe3f6c6b8848f209227e25dbc3b10ec20e1c18c8b3087630ed41c389d506320ec40ea81d315111fae6bc843c8127083c8db8133061e3de46bc406d80da048404947758ac238921d8c72d07621ca41c4838713aa0c6438187eb15124e2c1ca88690fc20d545048265176e34d437c8bb904aa1dd40df47eb863227541d883870fd61d945ec89db165e0bbc1ca950097b33f243e789b48fd727543818319070e1fac7e48823105620b47dd8fa721ee1d1ca278b2b0d26448c59447eb8eca0e1c52b89d506320e1c59783950e060e2439483b10e5a19ac43487e106aa09945db87eb1c623ec45dc86f91a692ee673d8e90976f391471747eb845e1fac7ac4a53899e0f3c2324a4fa4164ce45b191850bae2944529854f149e12dc33f93291c3d24c60018b6d1262374a5dac03d01fd2db60018dc0926309fc6ce46e18dc233846ce828b19e91b866c7949f19cd0c661cf83191ade24c41d189d5070e282452c8a570e0616742ac83931ffa465c437883323d50c664ea83b523be0df41c3831916da46b415e86e096db0df41c382f907462db25b2c03d1b2e50ea4d3ccfb19f924c61cf81b5267227541c3820316ca269c45e8935237604cc43e8d6d12612d96099830e934f06d40ff81cb0b023e7c8ef9339074627541be8387134e2b1c5ef91bb00a63ff44ed8bdb10d2036c2d08fa703da061c7148b6c934f06d410183a313aa0e1c5b28ffd10de20cc5da91bb026641844d384c915852ed68b481b503fe16048ef91bb00a61304a818ac496cb2b248dd813313ba35b45ec49d586fa0e1c5da8b23176e2eec1d18bbd1576292c2ce922f105620b47dd8fa713aa22260e58579111242724eac1e903d6061c06d81bf13aa02745b24bb7a672292a5dac38706fa2aec0e68bb913aa3a4c3d78f571f4e20aca278bb71d2a2eec2ce8ff5030e170c5da94bb14953a563b291b29773073406d8edd1772482c5dd859d1d293b760e685a11d2b07ac3d18f571d270734835909f27122ef2732c393072e2c8a712c5ad06473f6c1914d359d2a0a0474a8d350506464c76e432386463f5a699c0db0b3a3a4a685c18303c533f66998cfd0522389267eccfd050e342a717ce651c5d3e0600681831f013f0687287a29f7b006c00680f69db74fd43d14e93a11207aa732ce93050e399273ed08d15111dd630b87749c8b3b6c722827f1cf93b6e14191e09cf73b6c1418e7a9f6718848a94fb184963f0270fc44107ee192c7d8859f1c3d3ec65dc934317b93eae33f91589f4b0bb40a5813f19a93e7635386f5227925164a290069f33138c2eb4f878b4e50e27bcc04b29cd3dae2c9858123a93d9e3878f638b5e444a7acc091037d3cde387838107a5399e277868f091538c604e83052972096430b8260839312b425786930206) (ReplayFast.packedGroup 6 0x2f9a4dec093259d22b648092eb0126305408b8559244a20b43fd8fa70b3a240445689111956303c2608441281a039ca6b94ed17cd22b60498c15022e1564912882d1f4e24045a381cd1d2a2d1c60a8559244a20b43fd84d30b3a1c244568be7074e06c45bd94c3020626f4355875d1e42151c07384b50cfe038ca1a49bd968e30544568be70362530c0818b7b0ab2489441787ff08b6258c4b08bc505f602747ce83a70e120e0468e935b0c8a1bec36d9335137a193c8a78fcd17dd26f668e838105f6027427a8f47137a05bc12592d71e6d26c62b59446900b36bc402940c9203024c53648ff9b563d046078db118010e1625e91cc867b0f848f7409381260cf447f8a931ff62b441c286f726720e8c57c8afb0b36156426987031362465a47fc09312020e7457d833d267223fa480c09315a2024c19e933915f20e1437b859b20d227823ebcdaf281a040c3eb48ffa31e2be2049ca27067a024c7fd8901070a23fc5964901870a289c5308a3d0ded23fe7fd86f71a3a29fc269837909820374a39883710621e644268b0b0732130448088ff06fa1c3c37b82f913e62a0458e8f1f04da0884576909b055d2a0633f82ef0d960554322807326b529fe37b83790982037426a9473298a20ac0c3851315021bdca39882b07320e741be8a7f05ea0ee457690e517192bb69e3872512a52a0637b84c128e620c442688370f3220b43fd84d501ba17042d1867f05de054ca0686cb1b5e11940aa8103087e191434983cd00e64dfc8f19385183d29fe8c78bae947b1304a398a3d105929f670d82b0944f0cf40498ffb070a1bdc99c839d16aa30cc0e68a2714c33e8c0494a3798563c524c0c221174e25fe90d82b086f30bf41bc9324911306dc0e347a5832e3d62049ca37070a0cf40499339074629845fb8bf9098229d44168fa710563eec37b80dd0b4622240f54093867a28dc1c286f714fa13043d2933920c225fc4c08bdb070e024a3d2c3a3267203740e985a318661e9453a4a7d946e2986a5b833c948b3e9c5c54a37867a4ce451b83850dee168c5228b3b17ee134c9704a45867a4ce451b83850dee168c5228b5509a64ce44be8b54948b423451bc33d26520e145fc9339265230cc37b84d30b463f1c5224a11813e4f2a19ec33d1421289e05b84c0867b289c19e837d0eca0e645d08a36867b29845138765070a1bdc19e84c101ba33e407e838927be28da530ca6126522f7454043d588820f52522d11716ad289e5088d6f069e2bb453f83850dee168c2698a2725fa130453a882d106e20c43fd8799109a535c52282ef0cfe36bca06815326761a4c21f8103270a29f2513ca7f070a1bdc2698d6f069e2bb42d192e1144d40669c284f8a02f163c2c88370a0270884969945ca02315f42c7873c9adf35bc530500b81c6502a74ad1b1098135be53f919f070a1bdc912882b1f764ca48e04b8b83a6513a0e4c1d50e060e540e4438597160e142d393390e1e0df43b28e950c7e1cfca7c84c108fa1b3467c80db14210e165c59339070a29825c5c45b022e0e145fb8bdb06f20e641db82f917152eb635a8e8694ab29540f04385975a4ce41c28d6f071229127f3d2b3101135be18c8384975b0e1422d81171ade0e245d64d6f88b6045c1c2827d1add3ed60f28979a08e05521c2c9790709387e70f8de692f31d946fa449f8d36127a1c2c45b022e2be453f838518660e8c4bc8b549c3f37d41d98dc892f30e441d08de6870b26044bf834f1ffa21bc5ed87b51c3e024e0da8979073e0e140ec819701264d427d8c69b07a1392e17a8bf3873e0eda5eed08d144d2bce2ac8b4e822f045c04a8af315b92d3e8ae922c95e74ca456e8bdd142252dc57d8ffd10da202c1a789b114222f7426084df236e040c0998af329f62d3a295d3f5105648b4295902e97bb2a4c8468afa93c34ca457d48ab84e2509a1c2d1df1af2080a04ac9e1070a025408b86f717ba039c3e784c117e632ac2ce88ab182e308e3818fb497bb045c1c289e1012a1bdc5ee84c114ea20b47d381d30b3a1a3c5bd82f303d603445e2838b28512f766558bdc97e713642638c012006303a5eec96312c206d42ce88ab182e1c0c7fe8bc510de3f0c4198c0114ea13040798fbf20da027c27781970322420c0b64a758b3a46024f0c117070a22b64898b4691570e4c60b4385a6521bdc08b8095115606d4a5b84c120c21f3c5d7859d069e2e34a3b8c230faa1b6c5ee83850442496c3858f62915741844898b568d1b137c4be409594da1bdc08b932915023f24513859d0e0622b44558ffd072621bc7e1883314ea392c1cf82fd012907860e99446822f278408b8ad115ba3fec549918f073a2bea08bc9e10dee1a345f3811726522fe208bc559022e463c2608b3b09be48b48db882b020604cc73f8bf2822f52dc59d91650d261a6c8918bf2819f03ac22881e1022e033a346c9e10d1a3ec47f88b469f9f089c7e74fd985de53827e8c0f527193f3e04b82589ecf0e0c7b34fb193c21a3437b81b11f9e530c0818fb1181e042c2608823105e1ffc1d38f9d0e2a15644b189610b5e2dec17d809d178a34741c0935b0c8a1bec36d8b97266a3c327e7d18f182d1a364f0868d0ded3de625a830e985f137c94a468d9ff63de4617839d16ad1a1e7ce8953288a1a343439170985f06c41cc8fd106f24a1c26094c31046)))) (q (q (ReplayFast.packedGroup 6 0x210671f8d2d050a39d21accb251fde0d6241ec9eb0ade279a3f7cb450ade2d023cad081135a299c8418a6a8b0b03ac42081b3036e30a2160c67f05810bc60e6810b02a61e4c3ca82f11f4e15a4a23449f81b6038c4f88ff718190bfe5ef8a5926722f2205bc585016e2e4a05dcdb5232102de05b8585240602ea05bc7ef093e024c2c280bb016e0dec4a340b78b4207345ef89db016e43945e987a30d1e07ac5b580d105fe25d224fc5850176480c3f7849f1079032606489d4893f1c3c1bd839904da3dbc24f85f7203d127e38785ad0ac20dec24f483d8b0a295a3f7cbc70b0b02ec366858526721fbc52c908d149520ee1cb93a88fdf1d9499c81cd29f2296452880b7261626422c2c5850d991f3605889d68cbf140c8384585979216a40e683970162275c05b90e527522f043d1856b0d1e07ac1a280d115f22f0a20ec0d1079a20ea1c2c69b07090f5625e83d4861b0e7ca7b40bb81760c3420e8b2e893f09b41cc91cb1e3e161480f85e30daa1b8c7b38fe10fde06647bb8f3c883b2e4c1c48e4a861b2f1c05dc6cd21924ce405d8b2484d3192c2ad84dd093e20241fb86c90fee04fc20e40bb8d9a535c1ac81170d9a535c99c8bc90b6a168427f85650b52174c25b9339176624b449481d30e060e4c7fe886910d61f843fc835506a6197c05d830d04d21f3441e8bbf1d7242045e183d5178120f63ff855509fe192c48f86fb07f21b7c41e43598b524ce45e48a3506b22f0c75c8bbe86b315942e984b717662efc0e9908106b22f0251ac1b526e615942e984b70ade28d46d58bc2946b103c5d98bc313ae3ff40e989ad10d228d45e0456f8d3643441fb856ea1a316d4325880907ee247a864ca4d0eca0e2417a8a1b073e0ef2863c0dd16ed12a62df84a8a17b0e0c74a8f1ea10f1b948434c33913e165260fc38b05f6027443f8c1f18564f1c92c819104de30ca858c38b0e4a4adca0e4719963a3e742d78f0d172e4ff438c941ca1530374428509b997204e46ae4f018d260f42708c35d03b204840da8fbf1e02514c29b8e10915722aca0e509784fa09fc1408d9322ae33aa84ac6f91d0d42466cb80bd22ea0962719c0db1c653f8e7f18f649a071a6c681508fa32a1b0a845c3cd244542262d085a30ded0f861f083d2a10f0c4c60f508389861b2632586c8816b435405a86a496772cec835507f8706533ca418f0aa0fb043421a4b9fa1462d32424c75f0f151b2634d86c91092201c7dd8604946b3e9ca7193c2897f512ca84417782ee2e7a25dc4bb14690cc625f8330a0f312b490047198e3249e2794c5af1e51399e0798e668a2712fc28943778e2a0dda5dbc389176d25163af89449b2f055c6cb4dd1805e374256ec09315b936362b08d8c97233c045c84469916e11a2160c45b05810f4ea4183d29dab151476a5077895a4e42770c21328a91ef68c18ee1027e1ef21f2c5a50aba0adc15880c107c93dde7bb8f72a0e33bfc1f2506d83be3dcc8f7823d05d141ae1d586a082ef1d7c42d86ed02ee11d4990485d82423e3c42e48678e4a3f5a3bdc69b0ef6219a834c18729192e7e3769321291a06742d4875f02ee46145cf5065836a3efc42044a5836a3efc25250639fd61d7282dc3c907963de2388c1b503851a8638886a0a09f1bb49e3504d87163c2c814504789820a8c04a502f96c2515a6c6c1991b19407e1b691c506e53f767f48a269f9b1c5c8684fc7832606646bc4fb1895e0c3a7c7c21104260b82370cdc70dc127864f085d28837154c25c841a9df313740aa46e1836a159477c86e103853d1e1368d1d18653cae18791ee9e03027488f4ef98aca06d4090932d03f916ce2d991149d2b16042c992a697f32fe419c4861830e06444304db181ba36c2719c0e313ed37ce1488cea9b633be40f24daf81e62e926b9c97903c1044e2bb857903a2073c93d81129adf1a3c53d4c2b832e30aa619c2f7013a22dc8094c2b871608ac1a04c1f87164bda60bc5af1fb92fe6827833697df138c8594bdd85e64eda1bfc37f044209b4a824bdb8b4e0ad4247848d09da1e825e2c1dd074a462a5d7c4f128852e362da906b03623d3a5abc38b23ad2cee375868920712cb62d787091c661cfc39e868327fa534258ec6e526692c2e26a80dd26012bee0cb94e895f3138c84a4a938c3610da540cf0b12a529fe1d5891723be0c3c3f549178756245c099854b040529de6b98de90a1a37ca530c7090eb91d6e7c7868516b50ea63ad87590a9646ba1bbc3a903ba0dda51ec53f1dfd28de236847b0b29246e00a81b31235289e355830f1f9927ce0c3937493c316040fe49618246447247fc1231e5522b62b2911e90e34d947c447b7823601c2297d41504c5045e08b85a91202159404988ad182e258c4b0852f168e3fbc2e98be71ffa21ac4368bc50fee202c42687b7098221c45c88b7a90e342042718c011f62303a3dbcff711fe1bda297c117012622b460b81cd0162130429780b70ded14be0e685b51e0245940d883970f6e1a4c34d8871181e535427187ab020642cc60083f50ab614ba4ded1cb0d1e0e0c51b41178126305408b88ad182e156491288370f3220ac7dd84d3120226f40da89e1098227cc5f381dd074a535c10280e70206054a4f9cc150ab248944158fbb08b6134c2ce81d30cd60f54381838f181e1d1c099869314ed27867f88d4327c2) (ReplayFast.packedGroup 6 0xb0606d8d72829b0534073849f13e20b04606449f81ce247c8028117093e44044f489df137219ac33f892910d227ac3fd8eb914a6279a24fc0fd01ce247c80281170b4201cc9048307014625e20a6d005022e168407380731a3627c45f58b4b093e0bbc0f087a90f2e05340aa8103021613746098c05089a3c6a68dc0e7200a045c2d08d1b13be3b6e84689b89a37036c68d8b33039a3f041974d1b8e0607843d18fbb25461d224bcc0db05de346c5998be1039a13744bc832e9a37036c17781e10f461ea49fa87971df22d02650cf051a35265e56c80e7194226a2377c5650b4a066c37787429253075449446c989ae13745fe4395932a29c45338a6b132e1b22080c1010eca0e5488a8a0c82031d941ca85c1020236ac4568a6b0e5a1cbc3af8f4100a629c4533838107162024325855b09860fdc52d80e70fee4d0c4d88419087e13c487a41018ebe040238fc0b1160904063b283950b82014c396871f0e5e0e041c581010d990cbe76d81ea820316e452a85651fee42bc0df81c725460cbc0cb853f036e52bc1d6810094ab02c450f439594aa1d941ca88ad141929562e0911d072a1d944568381132a1d7c1ca88ad0eca295276dc1e50b4241a252ac38b01ce036c5388a55022e52340c381e50f463eec680cffd14b5295607385a114aa296a1cac3950eca2af489083958eca0e5450687650e5a1c7c397875f07020e2c6804455839a2cca1cac7650b721cb438f872f0ebe0e041c580e71a0229c44ca8a5b072a3b6c2d085a3022e29a42ae923708a9340607385b90aca42bc0df81c7032e0cbc29f81b7075a4a8c7308101820234026e5c41907ee29aa1cac395225533b62f091f8994f372c6768145194d44ae50f834514d5449e1c98a5aa20327c488089b8872b296c1ca8a1ea243170488ec75f00a5445645680b11519444e5388a5594aa2652885c2d723c93b6e4ca8a1f1db60782080cf5f02024b2a3f5d1df0fd541a683481169a370c1c68d4e7f899639fa650c4d70cfe3282882c12102d944061ca89de9913050c0a48c88999f051c6674c1b822e2b72154c47d0551105e20b8c1a9ab7065423f4cb79ab60a146ab4c8f996e323a73ac6ab061e084c73a50ff9f7a078a65fce6d1afe143473b4c1b9d8a32fc20a8ebe97bf306c5ef4cb7996e0a146594fb187920f2c7d850ed98ca31b41458c3ca1d73374692850d1a5d3ba66268ee9187943869318f0d01f939ae71d8d29050a39c2691ce351cd60a146914e479c8e33aa3adc68b0eb525d64ba850e80cb01946524e3f8012004c07b4d759aea38fa86fc0c1053a45d2698cd311b91437673792571a4d434638491d6a193103c27e406599d604e46a4406180c2019284dc27d01ed176e2c085daa10729dc0495071994a33ac0a38dea9ef715fc87f4f7988e23dea3c3c5f70796289c3c3431ba4b60c6a20bcf791d82105c65e4f798822104c6604cc3a0e23b32143ccb319860a1c65b4f779ef23b1a72dcf771cb541c671d82871ce1407e6ab82871ab50a467638e390522349a7f7ce37050e39b27bcce6f050e38e27bbce23050e393279ec0111b8e03e273ac2d50d4138fe84d8d128157004c00580aa9c6751345a24df38b7e53fa6dad0bf040934c66988d489b4f05246544d759aea323c09d8c969aeb04fc0a28cd09a6304fc6524d2b881e13da3c3c3c91ef118b620783ee81cb183c01d805708264eb431640b3805202cca58878701c90aa60b382a901f933de30e82a7262d33be30d9104847718bc02e823a99af09f407d48c191822b82610c27d060d3076565839315c12f7e60e8c21099e309a547c64b151d2f4e57883cf15d52e4e1428d3096d7423457e4b2f89fa3b2a511ca232716297257cccd719de143467b4a51a64211d47ad4a459aea4eea4edc0b1166526c653485a314d2296c071867f0e0645645358dab143e4e2c522886892932f845f286c985de1b22496d1e70916121c2c48e608f9b110434d87cc92531c0c670886912911c462b287108f9b16d43fc88690e8d1d0e978855d0b4a1d0a3cac67f1a551b8613e8f150e8252ac28045d5800637ba2c2c44f1ebe208480b43599b9233ac1458d9285ff37bc6f98d92816f00f486e80f680a702dc370879506b22eec0e9805314ae24d449b82ff1ffa21a44378fa70f6a52dc59794b302062dac82494fd030e03442ea81ed17a616842c280928f2b014c37089470dc20c6405b405380a607341ac82ff016e1e544ed405386b2014c5978359016e38cc13e80fd0f9a1b8417f8ffb06322eec1c9839f1a45014e1ac89db0b5e1f34370835905fe02dc13e80db165e0c6449a81b51ff62eec1c9839f23be348c0298b65246606fa3e6c35914ad1eb6272844d28ea4092370cbc706b302dc1ac8765063237d21acc2ff016e0d6437080b1039a247c3e68bc105de19fc00291b109ae2f0c3d487971006213492484651b4e01cc3228415280d1b8637081cd022e16843d687cc8dc31b847fb8a4c8dc315743708929210226b47ad84b7107911562d484550e5a2be2494c1cd0f2b439441d87a313611b864ca82ef0f290d6659280b705fe293449683590dc2045c2d089291d723fbc5e08bc3176628d60e983d4925309f407e891f125202d4692897597820f3c5df492d8aca26b42d485d3096e42045e1856f177d24a613e8fef0719247e06d80e313d1)) (q (ReplayFast.packedGroup 6 0x1a5c383844704ce1982015c3a90b3a0e1c1c580e7070200ac04a8b3313be0734617409587520e1c015838b01ce1f3c4dc809522be44e204ac38700560e2c65080e6805700ac1d483870702276a015c3870716039c1d481d3093e4014015809522be045a04acb43168e134c3f6402b893e401422d80951e0620ac7ab91170f1e127c1d4838700564e045a2402b87520e1c47a85af070216f4384802b03a61674802845b012a3c0c4168fa703d2061c0f580d1105e1fdc582809d05f6043452a8b410ace13bc851843502de06cc19e4a55898e154432583f714a91e3e24f900508b60254781882b1f763d5c1d483870702445c3c74a55883214343ea478f8b3a2d2c381878f21ee1d1c9f18e3292db154482f449f87520e1c52a43a9875240141c08387093e2f9c2a881b50b3a0e2c073896d13be036c26f82ef2602171451781cb0af220ac0818fbb040a0e3c3a483ab17d525b61c3838112862eda396c5511f89127e24f81d3075240142ce83870716039c82385511e0620b44178fa70fee07845c581eb03d2220444189e901a2061c4b6870916760e1c2d781b5016a1cb448889eb098e271c85189e72046450a4b6c3870aa23f144f8449f870e0ea48028cb11292074c2ce838b01ce171c4168fa7171607ac65580d1070e401465889490b8e20ac7dd849f016a0e1c3b39005196216bc5578e0f09ca0c3c4b64aaf896e3cc4091844d02da02447d043a9870e0e0452d83870716039c6508aaf070e0e2c1d480e6909f0bec8f943a98242074c2ce8a710e120eac2ac8823105620b44178831100e3e9c3fb884d171607ac53480d10b5e4e0441e8a6b1a36299c32583f708320f34427869322c20ea42c8872d091d346e09084ef286228ca557c38707022abc52d4ca18f9e2652621c5571f892abe1c3859d155e1e3a4b6cd43071e0e1c8028cb112920e042e2882b1f7625b43358bb7927e2e767088b6e92db25b47088b7e925348944944b91a2c62e2a24ac55309292d969f98b48892b06c427f85b5092a42e203cc48100f12abe1a7912682f30c2c0bc457ba246304224ac1b109fe07542a983f70fe215ec3d88495296524a6534892914cd27860da879e92df1aac9c249498aa24aaa1bbc21504260ddc49f485d8b0214ec42e483d89b2131c41e8a66925329d42e28995098e20f68018a6a900308fc12e47f5839a34ca32ac12311fe1524101451f839a0e447e541018006387205ac7f512522934080894912de040428f85550a16252405a8395020220f42d4838b230a1b3432a8a6901c619fc53384cf079e192c52989e1100213ac3fb8dca907b25242d08395020216a41c0838b230a1b3448f8a69107a26524bcc44112f121561e7859f10a9278632584cf28463d2a4d8c3a72419265e1d586ab214925e62d180e30cfe531a41eca6714b619fc0f08729a1fa294a05ac9490202170402983870b5202d48228a70816b17044a4805307161b341c083870e520e5408080b50b5241144d840b587161b341c08387072a04044f489df01fa247c2d1870312f2279c41e84c1079e34e44ca80b51db520f61ca8101107925e62d494131f5627aa4b7c1ef022d21561fb885492932edc080851f14191fd61c483190d991ca63fa85c10e522edc3fac7f51253159408090068feb28343fa8a5b14e217040298a0d03a60e5453480dd0b461c0c09b810123621e8c3d4884d0b520e2c07380fd188616cc535941314ce134433f864b0d9520f642d948d0dda06749908d41214245da3fac5c1141a0e0402947ef87ee1cbe2db81b11e9e445a388c1d515950cce1fb855b0b6e06c419943958b4e0404822810123661c441ca93290b821ca61c380528e232edc1cac5a702023e640808f170b822834388878b096e401c29c899514ce29ac50f839507ee07343848b9c8e2328340808f170b820e54526870911420c3c59d439580a60e54a5a449f9ffa30321aac4410d362012183c70306a9057e09989e0829b15ac41d4101829a1d9450685c1223a057c0a683070eca04040398a1f0e5e1d7c6d58f4114e229ac533855b065f192c2618fe6860f05343b2810100e61ca43af83810716039c1978117291a061c4ca80db05de0c1c7da85a309ba49fa197c0e70b420c1e8898a5a82bf05343b28a0d0ebe1d9405887650b82014c1c580e7070205342e08053039a26545388a5b01b64fd43d1832e829b05343b285c10ebe05460298abc829b1d940a680b10202027c04e85650eca1cb4397875f071624242e98dc7096e05a40b284eb02a2057c1078213134d05463f78b4a829b1d94080814d13521cb43af8381071640140738add02a22b6407e80df0cfe265c9de8e15060e34dc05183cf15ad05465658ae10e0626a42b289ad02a243dc56d415190da2134405886b0fee26b484088c115b60f4456b414d8ebe15943b2810100e61cb439783810716401407381170aaa16840a681b516ca174c25b849f123e05444f48883110219fc5c88ca082a3039c2aa85a1096e127c48f81b50aca0bbc3888187107a05444b6896f0fea303241ec0e7127e250c5f187f5972219fc18393bc82a3074c0f687a30f523eec3cb866b155e054224fc565135a420424f883d13e1127e8408565135a036c4948beb182630140e9864b20ba127c3fa492981b642042b289ad1292074c7fe8869093f3e9c0f681870e21) (q (ReplayFast.packedGroup 6 0x1dcc349908e8e9b414c3b88bce82f306240bc44cd91a2338421f8fe514d5111604a859d105229c21fdc5c312510fe62ce9053079e13345e783f907f6062423186dd0dbe111216ec02b0f1e0e943a682dc8f1f025407382dd0b3a296c0e98ca10ab2208c416882f1f4e1fdc5c581e903d629a40c380d11a364e0441e8a6714d6192c3ea83f714aa1b6c20c908b14d90b762e080950ece00ac6fa40fd81fa3c8c3d582dd21211e1611383408ef7072c1514775873e46ec42e91c2812b0e8c04a4773847e0b4483147718db6061c1a0474d99d2442c77241138b3a044a394c0bf21fd161600f8f3c88a311442c240b3827202ca362c55320b11a5e015925a8cf700ac9a84661a78238520ebc02b0f0905e60eb8178897312e442a463d8056014a2d9c02b17b915ee7498e3e8af300ac3b8449f80564a4a24ac093168d111e8028774875300ac81443958056270a19fc02b067d0cee015833a868300ac1a0433980560ce219bc02b066d0e36015838c8717120c6774387816a51fa1c0c02b22810dc60158f5c86a700ac62a434785e6404a0cfc8a9033d0cf6744906c861700ac4c04307805640b2036c39f00d90bc600d8f8084cf12f43bd420580562fe20ddc39517b506e6284891a81c300ac70d40b982660c3c6bc4095873e00ac13384df14ea20b441b8fa70f3202e4a6b80e1116222cc53281d314762e8404a8777020606e406880dd1ade2e9a0dcc22105ea053c8bf8073030e4bec12c93c70c6e42c2070c2f529ae29d44168fa710563eec1cf859d005603847888f8f037208849a881870376072c2bb857903a6081493d8747113a14ec29f85490a96297c349934f1be600fc0228d74837716740f3902701a22e9c347906114b906e6a6b90611461038653a882b020604cc73f906114bd02e61338a75106e1e644168fa709be03844588a490ab21f3c17780b9147629940dd81b905e10386133839f00564ebc07042f1805607741cf870f06e20c4c1b9827904ee0be45d0813705de036c0aa8073060e3cdc178822725a90c1e3878011078e233c49980f71a2e1c9c0498de119b5038653a88370f3220ac26f890901ae0382133c39f0b3a00ac13394d7060e53dc4d04307873e00ac18387711052264a183c30d13190b067d88edd2109099e1cf802b04ce26843b8863c84cf0e7c2ce802b04ce0be43b8887510e6263c41188291056264c0ee870f06e60dc413b827906260b046da822705e208fc174863104b50bc6113802b0bf650749be803f21e2098c3088cfe8583040c0998d031335099e31e898c81c31f3c51840d783ba0e7c8f28de50206054c73f8a42817316740f0807714ca040ca784095844200ac1a781d326a2061c813917f14f60344347918880ef167406d84df145d01d6a8083491b5100ae03a80b500560e1c56f4075870e00ac05a8447200a30542d0838117d20e2c0738075012a27bc0f087a90f2e200c03b8c0b09ae50340a9843f0882040c4b78c1080ef0e1c1c580e7005602d4223809513de01dc03a896712d6231460884cb05e22d241d584bf16f902562238077016a0e1c015838117d20e2c0738cb116920ea40158387016a111c03b8cb11692027c2b39005182a01d42aa85a109fe0e045f481d30716039c4b2896909de4e0460891170e5e1ebc1fa83ff07fa3e9c79a843503d607a41e680e101ae062428787730dbe1b7404a881e80ef00ac1c380b5088e01d48028c150b420e045f4838b01ce259c4b58c030172302c03b89ef28ce07843d187a70f523d5c40387f70f2e21345be81530206445c5a489110756304478886611e02298205cc0e3171619fc394407780560e1c05a844700ea32ac5a48c03200a30542aa84ff07022fa49c087ef182101d605a83870056111c8028c150b4213fc1c08be903a60e2c0738c190b6a1c0c03a8c0b01c62e2c33f87a30f5216cc3f1879710062134608843f14a6300c2b38403268a27bc17784d72492054c232807302060f3421c84b50c8a1b1203ac0b500560e1c60c8447200a30542d0838117d20e2c073807500ee27bc0f087a31eae201c05c8b4916ca36cc0fb9487182102e61c3838b01ce00ac05a8447200a30542d0838117d207841a387a280ef111c03a80b500560e1c1c08be918321c0c6588ff91692304434d8cac80eb116c05a802b070e0e045f48c190e0616d42239005182a168427f81d30716039c4b2896918060cf44f782ef28ce078416087a30f5201dc03a87df1f761f8c3cb815301721c0c1c98353060e1d3418582670d361e6a19ec387016a00ac601838117d230643818447200a30542d0849f16922d9465684950679127e1c380b50056300c223896712d63844a2c4447816a00ac1c38a6e87532e4460543479f7645e462c8c10867b1a4c2bd432589a635f2015c02b067a401456e85990aa20e1c24f89a907022b2c26f85c510563d5c1d4802b067a401456e85990aa20e1c24f89a909be171441787f7105613fc46188c7016a111c48883ab15b62a7c25f8ad709f62d7452a834b068e36241928eb2897f06d48518191032e35e425f4661836a14e42a38afb1af2375ca84434b8aa213fc1a58b5c893f00ac19e900515ba16642a88381070e2b2c2e3882b1eae0ea419e8cab088f0e1c015833d200a2b742cc855107022b2c7e28ae08753445c546433d870e00ac50640958cf6) (ReplayFast.packedGroup 6 0x28ac06b898b03a6167438185b1012613fc781882b0fc610fc41787f7105a3cd47dd80d70e0631643a38a250d264d1489181251442288c883941889f7459c04944bf81ae26d2230c96d012510662e285c3098e2cd49938b3887a3134c8f44377871e4a1a1a5c4df1fb1035e2858094815f065c3c24095812a0d2c05780d70e090d2e2558095122202bc06b84ab1766250c1bb809506960eac25f434b815e035c5f284ab0d1a277c53a8be7176620c4426882f0fee20ac40384df0ab2250c1bb85bf0b3a17045f084fb0c9611841e883f717c61a4c20c85af07560f34530834b0dea1bcc3ba8a551b123c34496468d995602522eec7d5214e1002255c0d7095602bc2858bea8957142c05780d70e0e2f942ce84ab245e20b43468fa70e9a2f8c81d81870bb91d368bc868c8e0f02bc06b859d245e2ecc346882b012a24fc4a184a1071e12fe25f8b6e8e0b40145d9468d895602bc06b8be10b3a48bc418884d10563eec4038bb30056136c09b87450b821d9c32587d50ec61b6c5f2873b202204cc33b86cb228a039c349868f270912ae05780d7127e12aa324c4091bad177604a81b5015e035c8518b6e895712ac28580af01ae2eca255c4ab0a173fc404a44ab815e035c04a89df12862e72222c18929150efe3a681be834f00ac7e8416d881215343a984b4815f02bc04a83bf01ae05b44eb8a7516ce028c4168fa70b3a159c0e981b520a905b60578cb1012902be2ac80d70b3a05b48ee85c5105a3e9c0d38187015d069e04a81a7022e06d480d43f987f21b120d3c16d088a16741df80d70ab247742e2850b095620bc3fb81d3012a069c52a89111785111606b83bf177d05b61df8095088a02740b681170ac2447a0b6c095077e035c2ac859d0a1605b42e2882b1f763ff46558bc882db035c04a84b71e624fb426c8123089a12c447f895b12ae14dc0b6444581ae2d9a1dfc5dd012a074c8028445012a06d41df90a3200a045c2ee80d71e764d341c080730132271c3e784df01ce243c8308b7f0c922ddc06e868d10491926384890f00563d8c1d5877527fa29822eec09519620efe1df81870bba16742ac80d723ba1f922eec095195600ac06b85c129110efe04a9005022e13fc1df87090f1e16742ac80d70f0247742e2882f0ffe20b479a87fb105600ac0e9834f0b7e17042d8879b0db6466c874818b0f3e540c0738221066e19ec85d801b001a07642ee87e3087e165439385af165d17761e187050e0e1bec323864b0c9225542ee91110f72116c06e88511b2a13f407c8d048f3f16743ea89e68f37025480281170f1e16742ac80d70f0247742e2882b077e00ac9e3834101ce1e843e789e7075624446c1834b13d51e3e2ce855901ae1e048ee85c51062213441787ff077e00ac2e08657285e1c24898878f09fa3b123c7c5af1ec61d0478289188f0300ac06b8095209250bc80e46558f9219521dfc09501ae17043b387810b3a15648ee85c510563eec015878f077e540c07393c70db61f544148c048f1f1d9c32b942f1da51e0682494788eeb1bd43798f0b0e1200ac5ab8f630e9e22aa346c103075620fa255c59d12923f145e44445830e069a206c215041e0ce20f4c97f056d069e2ce81e9034e411a1dfcffd13e105b60da8fbf0c7612ac0fe81d916c2129491989f9081a05b206bc3a301ad04b61cf87ea81af0e7c22282f9012a06d47cf91df088a51dc06b83bf076e00ac096818727ca38a41c483b1122904b604a909d039604b2266ce071c161adc6e74445873e02540da8203088a0bb408180d70b3a1332222c3bf076e0ec422244cd85ea242406d84df29c111161c48908825b16747d48a7481af0e7c26680d7025a0be422244cd825a035c4e24445877e0edc1d88389139904b606b8095036a1e7c049812d28a60e7c8ef8444825b1a3406b8095036a1e7c0498ffb036a0e7c8db812d23be13343a6c1c30ace02a400680410cf51a3604a81b50f3e024c06b81bf032213360cb8445a36e04cc08180b9111e1c8c44343fb8d5e3a7206bd4b7012b025406b8a4c86f738bc6e0925e843b0dec92640d78746025452c83fb0736077478f821d14ea137c41588370f32035a10ec21d012a26421fdc3a3043a02544c88a4b14b21674346421d812a087452642dd8b5a3f8210ec3a304390b062d788ff0a7a409210ec21d012a293210ec39f25fa04843c091bb05fa0b0429d84b7043a32bc3ba421d812645a41df83b710560e241d88fbb147d025616e94d7012a296c22281d305ba025401585c10ab21c241fd8995043a1bb42d683a91ec6362c534874d22f60374678818708fe13f210ec117012a0fec4ca81d30b3a0b742228823105a3cd441787ff099a2c2c10e475190be01fa10ec7090ab209f40158a6921a23d8c51986db09be08843ea90ad0a1e1bec0c3821d0cf636748ef86af0ea2367a266c117012a0fec4ca844505ba19dc3478a6901ba466448b8a6a87f7111438480950ab2229445081d305ba00ac2ce83fb10622134519822110c60c0453484d3099a29b437685ad07521d3415783ab04de477c8f6878e8e9b0344a4893a0899b025416e85590b3a0fec519886314d2134c18082211062213441687fb114a228422281d3005616c43a68a67014213342ba906704de0eac09091df0f1e0adc0779365217e44b23c7c2710e1219dc3458b5b0eba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8447386771212286417c852f1e6e192411e808b1636098434d904a800f137c387802b01ae167406d82ef0696079c0aa81cb0aee07440e7805506e6503413280070cee2e5c2d78b5111f6044a003c02f05de0f0c3658293031a081c003411389be0f0c2ce8112821b016438783990e9a00ac7b7810d0126062c0c3859d01ae15441bb85c7105a20bc3fb87fb01fa0c2c1dc826d05ea0874576878f1612237c46d88e1045603740f08f37269a2c1a1dcc70f07321d340158f6f012615442ce83770b8e20bc3fb87ff105a1fec06b92ef1632239c47188e51212078417c8b170a5e4d3479b430b81ae024c2a883770b3a171c02c839901fa137c0c388370f321d42086c059073204347b3868f05ea4bca086c10d00b1062617c852e821b1c3c1cc874d00563dbc04981870aa216742e3882f0ffe20ac7dd8807073a035c07e810d1642239c48482f90a5e3cdc9a68649162e1d8c58d410d86ee036c04985510b3a171c41b879909be0bbc0aa80730696040c06b882f0ffe0e6407e870f0e9a16bc0c38831109a00ac08681a70c8a192c0c4934d23c64c3c1f041a78df64ddc365418987321d340158b0711f20be46eb852f07a503f63a98a1680b3024c2a8859d0b8e20b47d380fd1fea4ca40d3809303120ddc2a8859d0b8e20b47d380fd039a0364418884d106e1e644158f57105e00ac27f85b1061625444a78b7305f206c48658ba30fe20424082876d0ed221143dc877d00b22e6c10c822103d63a5c716405989be167406d82ef02aa016483a869d08010c2e27d80fc834f12fc07ec59d012615441bb85c70056035c07e81a70616474c41a86db0e761a3c59b932908950c2e0d380fd012615442ce83770b8e20bc3ff882d0ff620ac7dd879b005604dc06b83f909be4ca417a8b3f07720e3c3a48b030dfa14bc8eb830b166e19dc85443f9830e03f404985510b3a171c4158fbb0f36035c9948ffd161e4f1c11086db0cf61f540d98b9e834f03f42ce80930aa21e6c1bb85c7105a3cd4382802b01ae1d841fc88350a221b6c1e6844b034e147459b41a78ec22cfc4798c2b0b8e20ac7dd802b034e3d8c5d281910dfa03b4012874721ee1a4ca2d8b38889716744168f350aa2144430583cd07861b6c7d3882b1f7613fc06b85b103a6079c8bd80d101a62e945a888fb0dba1c0c62c87e308961d1a1fcc0fd0b3a024c2a8879b06ee171c4168f350e0a20bc3ff813701ae061c1fc82f5034e177458141a785ea23cc2d7868f034e2c0c9e38ba70db61c6c76a87d521462cd21fcc1870ec203f404985510b3a0ddc2e3882f0ffe1e6c09b80d705ea0fe42308b0f0bbb4f1c297872506150fe617a87610aa2171c4168f350e0a16bc34781a70e5a241c58793c7174e1b6c38d8ed50faa2e7a0f0c64b07f103f69948377012615442ce85c7105a3e9c26f88370f323cd406b87cf06ee024c2a8859d0b8e20ac3d584df106e1e64015813701ae062c0c481e111e223b459f8b1301b60bbc1a581550bba2cd4581860505f22ce407e8d1e8f570ddc04985510b3a171c4168fa709be20dc3cc8f3501ae1d843d587cf8a220f0c0f088ed167e2c4c089c0db05de0d2c0aa81e700aa044a3d5c093030e0ddc2a8859d0b8e1d8441b87990f36035c26f81e116261d4606d82ef123a0552302c0551f76201c30281070ea107862a8859d0b8e20b47d3882b1f76035c0f08ffd16411e6e3e787ab0056035c3cd93df142d1e6e3cd87cf812615441bb932908151e6e3cd83768f57024c2a883770ec216742e3882b1f76035c3d5840ba5da102a3d5ca1d1ffa28aa3cfd2ed14c91e6e06b8a1d0f9e28623c2cb231f8a2cc228fd2131729142e32483d2897f147c049440b969e29921bbc3770816142c1ce84bf231e2772383c5af2929142e7d18376822700bc089440b8e0e0ddc049840b0f0a0e7428547878bca1e1a3c7c02b14f9142e1cc859d0aa2142c781882d1e6a1c1441787ff1056347427f85b11122272c0d882f91032432c29783f50206375c79b478586ee1c1c20580d7073a27023c0c0a30fb1142e28581cd1f960e3c4c6875380564eba205c70706ee024c2a892ed0aa2035c2ce887b10f2142c68e89b30b8e20bc3ff839905f214bc79b823d0116451c3a982610452101420586508a5f089c04b852f015d1d4e3248dd71376040c3914649826219223a6c02b1ba500fe020803f06811c1e1bc83768e0b085410782048a17035c4c5441989de195a1bbd3290126142c1bb841922ce2ef220cc377039a142c049841913ca2dcc7e5838f0af11066049916706ef142c06b8b3f136e2c8c06b88f311de024c2a8859d00561c143d28707297602340c8802508324c9c4158b391f761a6c1bb874a8e0f1e9447988ef166a170c415882d105e201c7dd8f350fee1d8c05d8b39166e16bc272844d023e3e84614819120922c0a382c0d71439142e049850b22be035c598870501ae1c1c4da855101ae167417e8a111656399426391e88e0f1c0c06b859d164e0e4c7e147058d1a3f2452c468d81ae286a285c09322be142c06b859d08c22704483868d1642179c5a687d50db6307c587468d81ae1e94483890503a60bf43468b4d0ace027ca5d808d142242bc0c3802516a651c426384ef12f22d42346c7a501ae241c482859d0b8620b47d38b0f013a2184824450b8a16457c049450b81ae) (ReplayFast.packedGroup 6 0x1fdc05d430d930e3094616942b0db6307c5c74207833e0164985876100a607d602e819f142601740cf915115a607d41c4805906064c2c80285e7076e1d840498ae9071e2bf4335886910d63cd43fb80bb154e218c57741f5833e017456341ad8ec206b20cfc059071245440cf820703ea0c3400383b90b3a48bc4158fbb01ae17047fe81d08773035c411882b1eae28ac1a3911716e50d1e376840d0442413c9698697052617dca318346861b07d4103838900b20c346b68a1483eb081c0cf87090ec20e54003809307463c0c4158f5703e9081e1c48e4b033e40140498599000e01641c48303076e0e3c3d285e70ab24544103833507722a2c1e88a90866b03cc2d7868f1ac20cd21dcc5990ab20ee4415882d105e3eec79a87f727162b3405d8ace8773170c9128ae2866b401407985af0d1e4ed415b82b30f4209bc6d7848f205e0cac19a859126b9081e0cf90050b82024c2cc800700b24c2c3b085e722a2041457587d50db6307c554419f8ab245440cf82070772035c2ce878525da29621dcc19f1411081e0cf83a3145a0e3c504882310563d5c4518a1a833f0f842d6855922a20e2402c83032616179c2b083b70ec20e3c20080d70b3a0ee41e181990326067c9768b2307a22ca20cfc05926161d841c4893b1272067c8f7820688032aec5648abf0e0613647e1856f0b362b0ca248ac087c30f841fcc00714110f86003915107120164181930b0bce0edc3b08abb01262b2455f838f0e0616647e143c591d223ac01243c38ac201647ac9498877301641c483030b5a03cc3478d8d1ac24ed415b80d3209202741dc419f830e035c06880e9033e15641ef419f920a241c0cf41f5873a07d21dcc1931f110df62d5818e86df134c55141f583ea282a103c05906060edca7e820702d50bd60928f2a840f4ed49ec826f05a60b5482d8b6083eb445c50241898faa2b320a7c5a90c7e461427b410591b2001c4c340d38ac21f1490a9397031d02567ff869680b30e2472580d300b20e2404a82f507821d945144095812a1d14069805907124ce454a91511b362cf40e9870300a63ff4954900510d22d543f08f350aaa168458682f529b20884102830921760d5c13285b305621c74395868f1dfe081a04ac0d300b20e2404a805d16b1034e069805907124ca417a9151076e0e7c1db838f020a137c2e08559029e001c2ce91e90f0a40140e8414f8ab2137c54591e90b32024c50290051511041654b80071662401451540d380b20e2406982f5076e0f041cf8765137d034e02c838905ea0edc1cf89a3000e26d4802898a812b1d84a6c405d8712017202cc38900b201763b294d880b345440c4932907720bd48a88389076e0e3c0fa81cd0b6e06c484f87af0f623cd402c9165211a0d141b78693129a252c5fa856b0ae21bf404a8bbb14c60884a2990050c92024c2aa87f1040a0fd485d934f004a06cc0c1829328ee1cd436d837c80b3073484f87b30f2e1ec43ed87af1e6a3e9c0d885b7130a260c5fd80531506509427f85550b42016406c87f1171e08841028309069a08e402e823b10fe1f0c03980a30ed63094069810509ba053a0fac4df0ab2001c4bd840b0ac206a40fa81c2877307c40bc8af316d50626994838905ea45441e08765259a07c44d78189039a423484f948f14050e16317876e86fb2fc45f6942d17ed0d560858384869750b43b89052864f35ec71b850d1c810c2e35d8e868547022c4444293868205fc19c412b825604c481542738c7a0eda10ec7151ee60dca103cef7239e06fa0f2c5370a92071a0f0c58b20e618ec6f941d194c628742ac879e839f19dc6a241ad8e120e520d3d32900a502565b880951606463c9948b728317035c029418993c627948c789b682f32b54569918f151505562e080528227332c663850d1935043623a8c088027007c009800b0036520c139410986523f8c29240fd8dce4cd203bc28f1d09001e1bb80fd039a4ca4003807702120a8c5ea4109812615442ce85c722de03f203bc37709be024c2a8859d0b8e20b47d380fd039a0364418884d106e1e6441787ff2652001c27f85b10b5e0434387837d0226147c06d82ef00ee069c0aa810b0212191c325807f0efa0f14193411387323dc2086c0fd012615442ce83770b8e20ac994800721ca2d3c5de40fd812615441bb9329000e035c59881130e1e03f4594810d16221dec8c6410d81ae2ca42ce810d06aa2caa07ec113073216bc07e811306fa1c3c00380930aa216741bb85c701ae137c418884d106e1e6441787ff1622036c17781a702aa191432c807316020be4131868d1fb64e3c9ab4113800e024c2a8859d01ae4ca43c2410d8b3a171c418884d105a1fec09b85c105de1f5c03b40fd84da0bd44de4059835a05e2003c0930aa20ddc2ce85c7000e035c09b8059073a20bc3ff810d0732484c0d890cb01fa4e7c1ce89251212274c38783990e9a00ac7b781890c923cda086c37709be024c2a8859d0b8e001c02c839d106e1e6406d82ef07be05540c380730732484c0df80fd8ea628ea003c3770126043441a859d0aa2171c4168f350a221b6c06b813700b20e74418884d106e1e6441787ff0ff61f4c7d3870f09be0e64003811301fa062c8c68c2b039646ac8bd837f1611062e4168fa701ae4bbc0f241138e1e0e643a6802b1ede0e742d78f630e82)) (q (ReplayFast.packedGroup 6 0x1762d493390aca4bac2e98f41096e13ac1c4402384c24e5412c401f8d2e075c4ff82328033007c0da801928ee2a6a00fc011004604b44f08093070227cc20640198022006404989e1020222f40964019803e3fec2cc805d02a6006454e415380221c0c1c98fc31846232426f84d3098e26ac5718ae511fe14dc8194101803e06d47fd80232a0e024c07bc59900bb2aec6218abe803f007c1d18ac9004700240da8ffb28a6065c3d283be803f0e8c00888d702590066008945300320e0409640198022061ca2981f100321b6c206812c803340140498599233642644088f350c8a3eec4168ffd22d212dc00c8ffb0f022a3a00cd0050126166454581b528ee0622008c30f0b7601742d68101193e004400c88b51a76224a00cc011020203dc46a805d0b5a327c44b401180ba16b40808c9f073a401400882df1275004602e839d200a054c06b80110046007c00c83c4873b017408085ad193e0e7416f88b2873b054c06b889485bf125c0a9c05d020203dc0a99005115d054e02e85ad0202327c0294105a00a014a080c05d114a401449740fb88fa391a07bc8a700bb03dc02e839d25a203ec07b805d073a0414003890300b202048b2908d21ca24dc349894d0f2612b482d84b702060de40a9888c81f703dc02e839d11b222d48c788d481ef0c3c1e380110046007c2f685e5003203dc27184e70ca203ec40988cd119649a49eb40fb82020c3c07b84e31b8e220c07d888482030c3c07b84e709c604044ad897101f71d9407d41018bca17b418780f709ce19442718585078e192c6ff92f900b202043b280db1a7d03de6e384ad1f620b5c16580f70202229207bc0b50022007c02c80810eca03dc61f41019b8e3ec425682cb078e17b42f2933912be220c328895b0c96137474c8edf05be4be4040868f1b7501761ce830f078e00441e5801f0bda179423080590102024c0808105079203dc02e80d70c7a223406d840b0e2613844b986511a51102e02c808101b6035c2f985e512ee1a443ca405d80b2004400f80f701020f2c2f985050bca235443b840b22d220ac7dd8ffd117e0c64998870f07360774348837300ba110a205c3c7079612dc26a871311990f2602c830f002217cc01183c9003e179400c88ff1882494c34882fd2596102a080c46100b2020418780110be6008c00f85e5003216a43b291bf0bae4b2c271869102011186463846112d6258c452830f1b56220c1e38011003e15944d68eb901f225748aa895a88c3035c463439d873a4ca4463439da6520c3c4b1839d12ba16bc23084e30ebe175a230c5550bf211821cec9630aaa17e41ce875f08c325ac06b88f70362432c0818786873b258c2d08555061e0e74230896b09a6035c2e288f710563d5c25d9117128512ee4d8830e88c316a4a09439d878e17b42f286511dc6256a07dc30f0b5202d422d80110be6007c2f280591fda1a4407d873f1a0e0e74a55823305f2102a17bc2f70101110e43b93bf1199102e02c80810022179415989a7005608da1cec081035a017467f42b397720acc04042df85de220a15ac2a12041000e0018def1b72425c6e441ad856a490404040e78d522fba040c0e72652020416f81ad00a50b7e0d6808101ae2c4407381ad231e4ca45ca41ad8d9a0b7c52382df0102035c50c80e7000e06b42ac92ed14910b7e366890905be0204073839d12462484a29812c85bf1b3416f808101ce0e7458f84bb1b1d0e76802800685bf2424366808101ce40140038b99073a2ec438780e7000e3fec16f8b1f072e3474491840b0aaa00ac1cc837913a22bfc1a287ff175214bc28542df85f2039a040c4431212118425d8a070ab22aac16f809d01ce41241828ab9150e22ec45c85790f4a02040c8840b0b3212fc1cc8aac897f53249bc44bb81ce0e8451680e688c3281c07394b705bd110e3668ab685bf118416f8ab9088612ec4cb8a8689770b7c55c8461088612ec4d88aac897726943668af3156d0b7e3668ab705be463c54342df88c21b3455b8559088626940999349155a3ff41c9886f10664e0c6fd93f715660b7c55844618d9a2adc07387611572463c543839f12121d4c555444b8b4e3e62221c6cd156a269455b80e708862a1c29493291c25110e073844326522ae2221c9a5156a2adc07388bb117204b42218aad1ff6281a221c69b09921c0c1c984bb09422acc4159169140e3634205c09301cd0c36176830d066910061418e710df239da1fdc67f18150f9e2d686e90c260f9c31243e18b5a4fe21c4cbbf179215bc5e143858426461a1a3c3471d323a843588ea2868f0d1c35d86b51d4d0d1e1fd8e9a866b3b9c35c86bf1de10c3635b86c11dd50c0e6278dc4840f16b428191a70a02319c07587250e3a11cc61993a083eb3d7c0608f9703c652ac64089d483a3368c8ff827f1b8904261958108833f185c7a9405d857e0af482d40598606454410381f500ba067c1c4805904fa4ca47258a3910c608841a39089233e024c54185b509fe366c51481d114f207349fa81b10e063ff4408886910d621bc10287e111a21f6c3f887b50612110c0fb834d070a0d5a181c38900b20c0c103900501264c2c3b085e70f4a454402e819f066a0f841e8830c87c301642f382070f4a0c0c1109049013a4f949698e2103224fac43843d196e22e0c5c283c39ffa0ee6434886b1e6a) (q (ReplayFast.packedGroup 6 0x33418f872500b2188496181a701020bb41d99125057201d218fc1a71be908be1af83b6819b01647b080cd0c3a08cc025868c819b083c0d380590e7641bc06692c30bbe17842f1822f07660c7c387862524d60dca18fc059010234d42ea422f834e016404080cd258617842ef85e3045e34d496282318cfa3b5c20086f91d9908be107805901021c3c312926b0ba903360d3822f05661cec3b280591ec20edc118804b0466178441080c7019a19ac79482d5063908be0d3873b0eca41bc11780591ec20ecc118804b065208cc8e481a700b202048928f61057e0af47af82fd1e520c769c29019063e37aa118d223210508be0d38059010248d491e822f1ae24492117c059045e003400582310bc617840d3923520de0c74387805911164722346d223034e420a343cc6b1b0243ac1408d7f0a1a39b233ed0951dad19ae00d800702d6068481b80aa878b3d8491a923d078910f6078843c8cb33b1c71c828d1d09194602c863b0101191e95d821e8c7737bc6c9828d1b910e1633781c8802300441c24639802240d2095c0110255078600881e08c5f0044a66462580221c1a305c011244104b6008812c8c0b00443ba45fb80221dca2fcc0110fd517de00890e08be700443d645ed802236d22f3c0110e311796008907e8bbb004485845c78022307a2e1c0111f99167e008906a8b330044826433d80220cf2252c0110949162e00890648b0b00447e3457980223d1a297c011165914ae008875a8a5300445404525802230a2290c0110d0d147e00886a08a3b00448f6411980220462288c0110f81142e008941c8a0b004485f450180223b8227dc0111da90f4e00883d289c3004491344d5802252f2264c011207912fe00893fc8977004487744ad80223e22234c01108d1125e0088694892700449b24461802243e2223c0112505110e0088f72887b0044842440b802210f21e8c011229d0f2e008869e873300448394379802240aa183c011060d0dde0088b5a86df00447f5427380221c5a0fbc0111e1907b60088f0a839300442fd402580220092011c2fd016a1d941e04007802207241828059010207dc18c83b7071e0f0404e81e52092061c45b933900461d843d290050322024ca5b82f51f1205cc6eb80d1185212dc00381ed0b3215448b4882d1e6a14448b4882d0ff616641398acf15aa19fca7d846684e745a441687fb10563eec7ab85510b3216c427f8ffd17a62a5c57893cb036252cc33f846715ee124c40c41ed95fa2b4c54a8aef0cd607542cf83d50cfe21a457a87fb1422294c57440078022072404e80230f4a41240c88305116e3e240f282f51bae0094061900502e630a46d280d100b2020404981f706320f043b09339076e0e3c0c3800702e612dc0f281ed17f62fc433f8bab04e613d45f6927d096909ce98693cb0c8a403c5fa41ed8aaa16840e981ed0f461e9c3d48fbb102a200c3358511185a0f3c33f8467088230949e58c3083ef0de401141c986ee024c99c836f154e168427f82fd296e4ca41398b0d171e0e3c1cc85b7039a06c45b8866b0e061554434886b10de1fe43f887b5087e0fd40fb849317124d140e484e507a10dbe1bb800700322a141e5876115520e5c02c80810632024c2cc8137128e2a74611836f098e13645528ff915410f2e01182fd20290dde802802283a30e3c0e8436f86ee0dba1e4c5330a7e071a10ec01104390f1e30a80f6878b3dec75d43bf85a605ca1d8c5490a76424a136c26d01010ebe0d682bf19fd0e8e7988c0309863042181c3031bb10e86152824725850e761c7805903a202021c4c3b3075e016404083891726390a1c4c3af1f210df6167816a86f701644988080863f234c18f84c7099627da18fc8d313ea137c613430f9b8a368c1428cf885e7524c0404189831224aa16fcf6b01010ac60ee8e7884b30bcc04041f58426083c9da91a70101075e1588501010106e602c83b1010106260c481a780b20c6404041898312008c44c418990fa3dbc49381a711d206241d089390a5624d499c889883133dbc493887d00b20204109820f042a06220d3cf6f124e21f402c80810426083c10a839f031322f4931818901b6481c690418990fa01640408213117a498c06d8d0c82a73d9c04041018022198c31c90730bf61b3c39e40f78afe479a03cc01104261a62028c0b11649008e02c808106320bf407b80512092027494382cd0045014603c80f70cd2084c02c808106320bf402e8101246a16b42b0946d0d22014432b8b691cd24b742418867077903de03c805d00b2020418c82fd01ee040491a85030b5a15847178c67234e1c7439291f7295e120c1be40f780220bf402c8081209202744a383c127923f4c33e88b700461cac38e872518ce469c11f86d9008a380c3838f2c80f34ca417e805d00b2020418c8079209202744a3928700460b3416c8501056605cc2238e9109de001c56280f7159101e602c808106320bf402e810100f21584712850080f34ca4a5b82fd00ba01640408319020216b42b08e2519fe01e4683837a80f3004464085610b5a140c10980c123ee1b8407f86e30e361ba40288ed502a60c7c0c482790bf601e45b091ef2942009203cc5610a06064c0ef80790a410626060856104f607d42f48e8d0371054e00882130f5a448c351827a8203001c54d405d80ba2b1c02e81a7178d) (ReplayFast.packedGroup 6 0x27bc06b89a885630ac435c86bf1de90ac677686b31ddd0aae1b7875c8537050c09e8c8c819f0504067428b99aa052c667422788f23c4a0f0cdcf19e204ec6a641dd89a6135c4f7412986ee44f2091c1231822132c4f7412389be131c4f5411f89a6131c6034113989631441458c3a8213064c0124101820202d401581a7178d040601581a70212069c0158abd0056069c08089d7022616740e68823105a3e9c0f580db0705040608f80d70202069c058411f8056069c55e4113834e044c0158bb312262af2089c02b0213040406b8abc820300ac59283190056016459240cf9f4a335409c8d18816714143db802480db0cd48d980b300da0cd456f863d1be902ce067806d066a116c06b8ae1020204242b585750dfa1c0c56581dd0ed20b043b68adb098e047c09187050e0e0034020812924460d6c1a387230226103c27780b31a7904a60ee8733243a39e2091c0d70b5e122c39c84ef0db61f5456b411f8f36464c81c4109820216bc0368335041e04243b683c5023e03ac078875b232614143e785df0bc2185c3c686ad10b9047e06b8c1705350426080806d01ae2b842d783350d1e03cc3ca876915b62b2c26381090f8a1e4c2478ad7087e4db2084c06d01ae1e54107829a820301b406b8ae1019e16bc19a810100561bf4381873d15960cac158410180da035c06785af066a083c54f822704520a6c27281232232113447f811f0a6e151c080812903c1040647f8537089a3f94272811f0056083c07581010a4a04243d0429b8ab22b844608adb0e8e131c436886f101620cc8b485c515ba15a425d849915ad04062d7820f09ca048c88c844d11fe047c3c681010a6e07860f082aa821f305c66f878c819f01b42d78121021e0a6c19a802b078a0bec1c680b503ba0e940ff853f266210fc067820f0bda14ec90a91df10c212dc3b6851d07621c3c160818b068d0a6e19a8df4821f16bc03683350d1e03cc14d873b0fbe214c2c78f7b06ba043c3d086ed149901b6107806c866b083c19a806d80b20e7c09682fd087a01b219ac335008e01043b384f122090d1e1ad8adf15b62b5c4608a7322d10cd62d783351e821d9a19ac335068e1d9a42ec38d03ba389c186815b03f912ae28281fc86b72b742558c14868f16bc27885d30a763efc1a3885d0c3a1c74119835b15320aaa1adc53b0b220d6a42ec34709e216bc2e9853b016a083c245848701ee10042c8879b0d9a0cac0fe90ab023614921a3c68f10b90cd63d094510ecd0c361a3830d0d7a0cd2227c5e9089e11821b8c5af0d9608cc1b880f726f52186023804102dd217e32181c889131db424342ab8b7e0aac10780250a4a013c2444109841e0de408490aa8d233eb487442eb85d20bac3c0829884fb09f4348462184fa18821a1c27d06850c7e13e831e87c309f469a43c584fa0f1200fc27d003d02061f0808080230044040432384fa0c8a42ecbaf010118be317808083d307a4040410d821a0202009c01301011816302808080b3016404040b784fa02da42ac27d207d211613e8bb4908709f4931483f84fa4b6a2fbc27d0bed20f613e92bc906f09f4961472984fa1ca2414d0d10101114613e8450904b09f47ea482184fa43c240fc27d14891fbe13e8e8e8bcb179404045dd8bba02023f6d0bd01011fae84380808b8f171c040437f86fe02022ccc59901010f961f280808b6716cc04041bb837602023f2cc2b01011f8e5e280808af315e4040452b8a560202294c52901011f7e8eb80808fb309f4a5747d784fa433a3e7c27d1cf91f0613e8a4e8f7309f4673457b84fa15ea3dac27d1cf501b613e806c8f6709f46e045218a4202023d6c27d1db11eae13e8a008f4f09f479647a584fa39823cfc27d18bd1e6e13e8fb28f3309f48ba479784fa365a3cad44901011e4e73380808f1f09f4712478784fa3ef2178c27d05e11e169e380808f0309f4a1e477b84fa4eea3bac87f01011dce13e8f9a8ee309f4886403984fa00e23b6c27d1fb51dae83380808ed353e4040476384fa27ea3adc27d22a51d4e13e88208ea309f4a55472d84fa468a1f1c27d07c51c668e580808e2f254c040470784fa4e6a382c27d27911b9e13e8f828dc309f49e244938926020236ec27d26c5095613e82548d9f09f489f46cd84fa4692365c27d1ec11aee13e8f5e8d4709f442146a19e3e020234fcf21010107b60f680808d0b1a14040469d84fa3bf2156c2ad01010a9e15380808447088c040422b8456020211bc27d046d0e0e1c18080853b0a7404042a5854a0202150c2a1010103d607a8080853f0a7c040429b8536020214cc29901010a5e14b808084e309c4040427584ea0202137c26f010103b6076808084430884040423384fa08ca07fc27d01fd09ee13e827a856f0adc040468b8d160202112c225010108b61168080855f0abc040438d84fa0e32180c301010103a6074808081df03bc04046999ec60202347c68f01010bd617a82e481e703cc040469586560ca434346918b1a161c2c980bf1cc240fc0df468da9ae020205cc1b515f6070c1518191017219f672480248cd7045c3258ae68c4b3134636827f18c918860b1903e880316a43a043439f7a13bc527431f91360c8a066c1a700b2020406692430dda3d3418f8725080218841a1828f1bdd0d0e70f83431d01188606680590c424b0c0d38cea8803)))) (q (q (ReplayFast.packedGroup 6 0x1a6c13487ff0aea1c0c37d90c10bfe2eca0c9c5a5208905b6a0289d7157a15744d68bc103de05b459281cd0ebe2f247e09027030e3c1c3a1416d831215742d285030b7217040da9341135a4dcc52094990816064c3058025200216440b6815082332af42e0805d13ae03742d1811903de1d7c5e4845b1eb612dc5e184f708821a6c81b88050352061c1988b25044a1ff4233867716ce09641f242259f7639fc62c8103133a2eca0d4c441157a03742d1845b096e15742d292f1079a198423186a50ffa144c59241198b8201744eb8abd08b63d6c2ae85a50f1e034c90a8119178613dc0518259044a1a944fe8b250352203a112c9d7157a116c0c4818706622c942c2900123561ef208cc55d0f1e16940698225242a17040c4805d03de16e40808eb929323bec0c987250e36197c3248259023111763af9392873b247c1ce43c19ad211746b143bd8c7241e21ddc70f0ea104f66aa813d19f10e764d480df15b109e60da81fd058e4272094c21304f204a2105c57d04150e269518de686e3011c1b8437b801608ca1adc35b16f9097e051825e86c7395c6b28e391f0a3b2218ec16722110c167418cb91d0e377472742fd8982042c5c3428193922c1c0858b80846b265411a9329134108d611a898b132a0a043b2918f133d0a064ca81012762263211ac2351326262406b8995237e267a11ac101046a267c4ca8765073e3af211ac0d71311017e02f802483ab463c4dc41a783aa1c0c40d938a8117022c012414f84b208d208cc02504de0aca05bd2a318e102ae6268c3d050231b2018c10118a500ae0158695055d008e01880b7034e02ac02c927102320ef401182bd0ea60afc17e831c80470af40d380590ea6401c011814f0a6e0afc25a411980b20aec92f40b780b200c493881a7015601d41ac406986b20162018c03100b21d940558023040d00c605b80590f5a1b9c37081a701560c141578c3f0c3a0334395871d0e4a07243b8866706f600c41c4804b00d20d8a025c2af00b2485c027804b0d0e024a034c0590062069c157823700d2046418fc18302fa0cea08cc1a7055e016408c809303421a1a08cc119063d01a694790a102d609840348382823314dc2af84f5023212d21c4c0590156069c5ec86e70dc21eb4157861d0392199c33289d50a12024c9ed90570d0d0d8e37386e10f5a0abc30e81c90cce1dc40b8817500be0104050823707060d8c2538bde8707110c06284470706078a1bdc059060a001c018436398f231dc332430580b2069c0558075060a491205bc0b700ea069c05583bb071202dc03a805901560c160668305040f00d467c40b7834e2fca055c0590f72081c01e812d00b244241038165108a058c0d38deb0156028466f837a81570164103803d01fe442400380ab02ca18fc0b187b9034e1f045ef80b70b7614f43f683c0840f0164884820719be0c14011804701fe1f5c30e926b034e1dc46fa817306c613d4172824b1c021fb46428c510d6e31721b1c0bf0b763c9429e8326840f016488481a7040e4b74943420780b2442400381a70f820d8c6338625073a1cac38e87250f4e081a1cec05906c6069c7174363834e01d41b1437b800638ba1b1c39d077506e63838488816f12dc05b851d25ea03ac5ef41a38e523dfa001c37b0e4a01d402c81b906f60abc39581a30c4a319c001871d0f490c9e39586650fe252fa001c3410005081e9d082af28ca0c9a0d1c07503720dec3e287cf103e0ce403a81b9055e011402c862518ce0dec3f681a306c60d847bf41a3800e06e403a82af008a068c02c837b18ce189410387ec903f01d40dc83b68fe31c747bf47ed8e561c743ec47cf80ea06e400180588f8b1cac15793a1064f0abc02c809307e6360465f827f064d0dee03a837a8a1b10d412b84328817477c305840a876b316c623850d18c50ece1d984c309b22f5a1d9cbd1098e2f32122c2bd23ca207a052c061014901d612283b3076a0bb403a47b78ea2165219ac53f0a7a142419a40718a6e14ec0384795a102442217cd01f1ad1091612282b9076a175402c4245848a0ae417c83b500b203347234793996e3342122c2c5076a37c4122847d1bd61ad47ca8dec848b0be417e80590f5a20fc122478da212426c242871d1dfd1d6e30e804b04651d4e33390110c3252fa39cce470f020bfa399c6570e4716a47a0856316c63082382c6690ad51ab623e91088c7b00f402281be8bdb030442a45c79b7e47ec0eb45c58cd252fa2bcc6190b3d0f160d883c4889f17842274573823a213a00cc0d700310f9e34483e688a3114402c4571800e02c218cc2130631100605a84008ad71d4c02c42afa34e0aba206c40d03110e061c081888ad3085436981c88a5f15544ba44bb80b21fb21f2c0b507c9126602c8e948917122c2e3433d85f60cf2178c50905e1122e0158578887b00ac29743c5878a15cc2b8883a878b16d43f88afe856f33fc15b43a5989a31b41418c7e871b068419f4385822e2b42199c10b098a0cca19ac07100490ca6194870485370f8435d85e125bd07866328c7f051a31b20a4c05f00f1050e0f08143199a05246a3414382864d4a145cc931b9e353409f8ca8819f033c654829b066a3252067c0cf05150e0e0c1833a86df1dec14f435d8d1e122a1adc0d7153d0d1e67c8e1d051e376219acfa519110c6631883848583) (ReplayFast.packedGroup 6 0x13860808e5a890b04042d4845c88cb1c6c77f885488a304046f7444f82024dc422787150b7a114488488430b5e00c43d587a50f322154861913d283e179c09189d705de119415f89990d5a37aa232c3650d5a373a228c10108a20e74675445188a2179c0808b5f13ad1146080820f0426391a227d37102023c2450f82350fea29ba20bc10124bd0fe6080841686b304041ac42f58202030405f8c670c4a3dfa121c5ef008a208412182f4864704042d689d51a220d4c1918c6687d304046328c73188a320c67e8c68877f040463b43b782023b2a1cfc1011bd90e6e08085d487270404722436b8202312217fc10105fd0d96080863a86bf04046fa43438ac247dc27d430b86ee018216dc46f294d09fe6e28da304fe376202fc03d017a017a147c5eb0bc60e6434c427d9d0a2eb4745424b8a7244ea117c101005a35947c28e568383070495141ff95c20e5c54641c1983a035c60c839317d1065623284670882303c1e78bfe82370d9c3db40cd8dc61ba40e44075a02e1aea015c0bd0d9e046c012402380461afc18540239d8a1af47424007808e1e32001c0cd000601d408080230382033400180c1042601d402c81010c76314c023926b0f32001c0158c55045e0edc2b581ff0ce219cc0ca946502fa28dc1df41958b5606541b3924e845f040402c8c55019a000c06080750c761e64935804718a607041db856b0bc217c43388237045e0cec1af82d302e60c840c18a36845f01640668075020218ec00180c1076e15ac2f088370bd23154109926b008e1e640158c530382113c1b282cd05a6078c130817306863c3a0ffc0590e0a15ac34e863a838301640668003020201d40e080230c75070600180cd00ea040402c80c1076e15ac12a80230cde352a011d2dd076d000e066807500b204042ea8023000611f47188d931bb6337c1db81011bd6283c080824b1bda1ad416d8df0819b01d402c81010126040402c807518a6315403683590382008c001810108a21cac0668367275d070602c8075020201b4011800308a231541ac836f0e3a1cac096c0cb00621652049d5171b9101b66f78dc9051e33aa025d3db21021e82015c4e100d9000e01580590006008c3928329090a4e8404980230906040453b402b903e000c02c832900560164001810100ea1c94395804b0e0e1c741af90bb06a61e02025c00b0e0a012a015c72b00b2000c011872500ea04040258707038204b4015809283830164001807500461c94080872b00961c1c0558bd90e3a033423a846f03060d840ff839f03c603140e041ffa0624d2c3d041c182e2050c11a412d8b56149a001c0030e4a01d4080865080d33e5c1b58f7e800708bc01180690b56140c03a8059020204b400181c11fae14d41db827d06be1b5c3c041c189060d62096c0230b5601640968369073e08040ff85010a760fa47eb412d804616ac10a82af27420114096406983821d941178075020201a41db92dd00060e6c1fc831528ca0d021fcc3f914ad0e6e1cd831a84fb0edc1af831a838308bc01181c1090a01a603a810100d1070608081c100ea01a20e0c22f04fa008c23986951f2e03041b58d110d6e3dfc2a281c08d6f14fc0e0c00700b2215441081c08d2b008c13e807500b2040463386250fe109f6003807500b204042c0836904fa0aba1b4c5930b0e16342c083690f0108be080807503ae08bc03a810103ae0adc02c83e10be20c6a343c1090ac20a8a333c0410e0d131e2638b788adb14f4283885e86fb353c6a986af1aa105e615c837c80332b2c994866715a600640bc414da5c215b40a64667a672282a00cc0191415198e50680d714dd115633181d308a9198e3888a8c82130664084463f9fba04a231cc1b5075917fe5a484d31685161684086571bda161402c942e8b0b16146e490810cae37b417786c11bd613c4897458580ea17fc31c85850d961e7c3ad87330e4a1c8c6f68a770cd518e6610860b9fee28ca2ffc075184217542ff84f12102195c15f8e3c8bff16143658def0baa37a415c8da900ea30843058ca502d217fa305c733085a37b22c2c075184216142ea82ff1bde059c2ffc2bf1bd61ac46f8458580ea308462a8c530dce16a439987250e3a1c8c6f6851302424d243bb83210e721e9c19f8b688a2702c47a144f5a18e271a260c1010f360aca0a7c1ad05661b340a744a79cea1d52244c0cb1e89102e30c87250a3e0ddc91c43e59be237b435b8dc8871b0b4c16b8a6085630ac47548eab0d623a7a160c6db0f09008610a800f00420e320eace77050a34ba0d4c20f0426075a0c9cad9097a2b6a05acf190eae198c1bb40af815e27bc4f8816d03a902be05781a9098102be27f816d137226a44f8855522ca2e3434983f5015e279c1fb89eb17de02d44f440af9352275c4f8816d137206c48b282350aca16842da869b015e27ac4e386db09ce064a057c9f11102459484686930d36277c4f58d1d09ce41dc05789c6835308d42e08105135102d626780b5135205b44dc81cd079e16a441d90e50aea1bf43fe88111b6d05b64d48881058206a44f8816d046a271c112c565017106a6160875f208608d20c9c55501461e743229099282e061c1e6907c82db1d140c541198e4a0ada02ec16d00ba420408c8bc080bb064c0b68bc3177e0fdc26185a50b82040402e875f281e275c5e4855b1012)) (q (ReplayFast.packedGroup 6 0x39c205bc1011ced02ce0808e628153040464b407782023522028c1011ab900fe0808ed28043114408080771a4d000e0808003002f02a43448051002e00fc1af87250e3a02cc07d847d090603c407580b701c23f7c21b809f0112008401240e18202005c02880a90d120d7c392871d01f602dc070803f08fa07646f581e30a4a15ec1d140b786a6142405b832683c7259c05884d91681076623e81fb074619544b041a58a12076419341a382023b12070c0fb015211cc23e835f0e3a1c9402880170b5e174c68880b70baa03820d0cc0301ae2b5a07dc10101f602cc00b8e6b055e0d7c01f82fb03423fdc3b38cab0a25068608082af007e0bec51940fb82020abc01f82fb0c16040401f8ff9055e0bec00b84ef24ba131c5be40b3816602a401f80fb05f63dd207dc10101660d7c01f80a900a2005c2f781a10cae391c2778f950d120d4c07880eb02c6056407d8335064d068605982fb007d04be080879281670404054835f0e3a1c9401f805106a6005c157862502a20bd40788f7f081a02dc29280fb0cae500428e82410c6218d405981e304860cfc1b0857281f71c94078840d0e3a02dc2418fdf01f6519407040b786a605f405b40fb86a613240c880b785e20cfa01fc017014e00fc1af876701521c740288353002e11f405b88430062179c0d140b782021d9c86b81231bd500fe2d7803f0bae040401f80a90432005a01fc1010152005c07d85af01521c9402882fd016e00fc19c82df0ba502de17e828f015202dc392812f0b220764389804d115a29440d0412f820202dc00b828f055e497409782c7034a05b2097c1010152005c147812f0e3a16bc81280b724ba42740b684cb14d50bf6054872506820142147c0170b5e02a439280510f0e17541a040b7820202dc05487250d1201441a9801705fa120c14783270a0e18946108341008a1b3c2fb823f07d10a3e05482fd0e3a1c940288353002e16bc2c6828e85fb029c00b42df8aca15746f040b78202005c72381010ebe02a438e801705be163431282c906e602da16fc01700a20d4c054871d0e4a16bc147c7a50681086e513802c843311f492241fb820237aa0e8d3210ecd06960808c8f02821e4a0cdc10108a213846ee8fee82a30404157847d03ad04be0808ee880a303b4097835f00a21d9a097c0ed00a217040a84003800637d2076c00306bd02a60808999002d01460288a2d002e1d840e8405180a20e4c00b4051815217840288101002e308452680a90e1206242d789991c8e1a0c344847d0c7a0ddc6f584fb01da51dc1d940ed8d5644641638a608153062424283870d06102a053c1011c8d023606b801880bf2a7c8b28b7e80b300840c440378202161200bc0170d1e116c0808d93006e04043df877908a21a046dc40378432086c01b8d76805b0ddc53040178202005c0c4868f035a03d42938f7d005a01640eb805f020229fc13c876710a5017e07a8f7d034a016402e4017820200b4293868f035a023400b80f500be04042808153051d017e080868f00b218bc0c38565115a066c151908100be400483786db285e2a7c08b85a12131005e080868f011a00b429381ad01ea03cc0eb8017081a1404456908101510236080802d0a4e061c34781d7035a03d407680f301a2016417e86db0dda1bac372832d011a377c053862f025e048c0fd8be9182a2b7c0e985a10aaa3cbc10241fb81ae42b456e412f825e0f2c9af40a7802e259c06b88351025023608080590ece0b7c07a82790a0100b60808059005a1a640a98709071100b6080868f035a149c016862f01ea14040db808d034a3ab42b083e70dc6029c2de8709144e509c18581c6814f01640fd856a811b040434781ad01ea149c28086db005a18bc37586e5065a023492380a705030404347825903ad029e08083530d1e06b4293802d0c5e016407981fb030e03b40eb845b0cae15ac38482f3144e18149b0889f284e516c2b68a3707b500b6080868f035a07ec29380a7005a12dc02c89670312005c0c380f501da0c6c0cd82fd0db642b414042fd82021a3c02c82fc8637040407a868f00b2140417ec73b21b21a62053c10103f601644b380170d1e06b4079852701ea03b417e850103423f7c05342fd8312005c0c3819b081a1b6c41a8281822e204a016c68f03f6040410a8059035a03cc0eb802d058e0964a418eb1121500b64b3802d09b2048c26f8f2313cd00b61088e091b7a36646a68ca9005a36b20fdc1010a4e1a3c0d680f50b5e0c6c0a9850103f611dca1c41fb82021a3c83d81ad01ea149c18d81530a02075c02c90810bd648cc1968e7906da07ec3178281101a2432140c1010d1e06b407a80f303ae02a612c80a883f716340e581530dd642042b280590d1e12142dc80f3002e06dc15193e909aa0b241be8b0505020bf42a980af16fe07ec5bc45eb82021a3c0d6852701ea0c6c0a9850100b2401402e428f851e0ce218dc68f090a01641c4428f851e0c6a2eacf5b28725192016c02d1f25149e080868f0baa12140be817f1cf2075c02c852707111756080817d0a121a3c0d680f303ae16bc22d85d50b7a1c2434c8735146e165423886db030e09641edc05916fa048c41a8d9907b637f22f0cabd01ae2f1a2eac0590ad50e2608083ad071115ae08094888a4f1ddc16391de8a0332740d0406986d201a2045cd1d0115) (q (ReplayFast.packedGroup 6 0x43942ba83f50d261ff406c826d068a00fc5ba8bef04b208845fe86c90ed503660768ad7032a279c0d08b41039a05548028c0102be301487287a301b220443fe885722ca15541e2862b10761c0437f85750b4225644aa80db03ce061c11586fb0a1e1804a069110845715541e286db0dbe0cec40e83090f8608ec3ee41f381da06845a0815f211a30120d0c0ed0106255c0d081550aca02e45ba41a181da057c04185c100a62b5a0afc0830ebe057a0cac15501da2b5c041819516824bf45f081d3268e30146d5803f12ae3fdc2c58bfd21120f520cac57102a9057e07680830b522b5c4ab80b5070e1f7c5f086190b3e2d0488b87af177e3e9c21e84bf17fa038e5c5852a810703b45df80ed01062b5c0d08b41231e30142ce8b75104620ac7ab911717c206c4a61810302aa3e7441687fb0ab216c44ab9005163a179c600852917fa204c27f867f01c6402c40c8195087e0fd489440b5874e1d7c24283870c3202d20aac0ed14cd041636d8710810703b4601405f8442096415b403f81da2ffa01bc0ed146600dc5bd900516cd00de076803f00be2dbc1d38a9f006e0d6c5be8823105a1fec4158f570ab22c140e6859d0b62243427f8b670bce2ddc0d884d303e6206408183f501062de435584b5087e164480586a0810703b401b803f00be2dbc48685e716ee0d6c58281b1153e203c38f89c680bf03b454f803706b62df4411882b1eae445c582403f81da00dc1ad8b0525b22df201bc0ed146600fc84080ed16ee0e542b2810516f200dc58281b502bd00de076883302aa2ddc0828b790b4600dc02f8b6f200a2dec27f882680bf03b441981cd0106271c0aa8b77020a2de420184d70b4613d41ca80370e8a15944868d1d00be439441d86930ffa15d44288f1d077a503433b9311045609b40d6410581da00dc3a28104872b03b401b874509ce13b45bc8b77020b1a6c08280ed106600dc2d181b51fe628d45b74155806e1d140aa8832807f03b404189c716ea137401f8657285e068a01fc0ed007e28ca082c05f160900fe0768083138e2dd426e8565006e00fc5bb84e30ade2de201fc0ed0cae50bc01f8833006e1d142e085cd020a03b432b942f006e2dd45bd942b16ce1b6c1ca8b9707862dba1cac3cf08b650846ff408381da00dc2d4808316ee28cc2b28f410ba62dd42758b1516f1020e076860a806f03b401b883716fe50bc32b883f072a03b45ba8b77099e2dec1e7875f070e1d5436d8edf010613ac5bc483f81da20cc41b8b75006e2ddc5bf84f5138e20fc5bd8387090a1b6c33b90c4907f03b45bf83958ebe1c241ca8b66906f03b42b1900916fd00de84080ed285e195c01b803e906703b454f482987660bc4209869c903f00f402082b6834303b40d040e7880e039a40dc0ed15b2035c605481381da4fb22b5c0ed0ad520361af872500d920166eb8024802f03b41078213002d152e390859485c315242a58642820308fc17040b58e2a02d203ac10100e909f6080827c8047040401140938202024a036c10100d90f0608083c0829f04040a740ab820202aa1f2c10107c91fd60808840835304040d441e1820207823f8c10121b90d8e0808362860b040418247ed820238aa3f1c101254d0466080811883ab04040ea445d820211723efc10127251f5e0808e6a874b04041d2428782020a1a2e3c1010b8d1f460808c8e8f9f040466147c582023dda3dfc1010fbd189608086248f6704043d943e382020f8a118c1010461196608086588f6f04043f143af82020eba10ec10104390a46080829083eb04040fa40818202020204ac101012907a608081e8821b040408647ab82025392009c10100251e9e08090108f4b0404691479f820243b23cec10120e11e660808d3080cb04040324793820220a23c7c10120dd1266080849885670404159476b82021daa3c6c1010fa10f4e08083d28ef3040471e476582023c5215bc101056d1d8608092c08eb70404a41475782023d223aac10127a50be608082f88ea704049304751820239a23a1c10124091d060809172855f0404157473f8202342239ec1011c451cee0808d288e73040463e4733820231ea394c1011cb11c8e0808e3a8e27040472f471182021cf2383c1011ca51c160808c748dd3040469246e78202358a371c1011d691ade0808cbc8d6b0404736469d82023a0a34cc1011d5d1a560808de88d070404760468182023952339c1011d7d19c60808c728cdf04043a0465582021cea328c1010e7d18f60808d648c77040476146358202320a302c1011d9117de0808e8a8bdf040466245eb82023b3a2ebc1011a5917560808d6a8b1b04046f84585820239722bdc101190915b60808e368ac3040471a41ad820206b22a9c1011b25149e0808cb283af04040eb451382023372280c1011b0913860808c6c89b3040463744d5820231e2265c1011d6d13260808c34898f040462a440b820230da1b9c10106e50fa60808cc087cf040474343db82023b421e5c1011c9d0ece0808e848747040472b43898202349a1bec10119d50dd60808e3886db04046c343618202356219ac1011ca10cb60808da88637040465a430b8202372217ec10119490bd60808d1285e3040465c42df8202359a147c1011aad090e0808cd0848304041ba421982020db20f1c1011cdd07660808db881f7040472640e18202) (ReplayFast.packedGroup 6 0x114011828d0003011409b8451035204a41af8037033e03c42fb80230c62193c44281cf0b5e0e640f08f4109f618ac3a7800105061afc32c81e30f361b9418c4001881e0ecc27082f10846000434e877f0fd237420f0c1e1083e08ee11d857883c342040cf41cf87320b5a0cfc04502520d7c1eb845107f618ac0ad933f023d056e22883b30cb20a0c93581e2808b011422881cf02520984168839a808b0114228867f107e13bc0cf8364808b04a40ad84510352078427785670f6a1f0433f80b110e219f402284a483c304a4228803f03c20984182847705ea073c1688430860b078401f845102520e0c9358f6508620bd20f0c129006e067c0f08c6103ae030418280f108f611b41dd859519da0b5c1f08f5506ce0cf21c1c1d708a204a40e782d104c10c160ad84510cfe33b41f093490dbd067e18584510d66067c2c6428d807e1144414828d0d7e32a2146c451007e20a414683050ada1962182c451033e17da16bc5af0cdd08de22882d70bed04a60368129012505e61c1823682db1cac1af412981f219a4094816d07f205bc30d82cf018e0474a5f877b077600c40bc850f06a61db20bcc1f508de143c027844282db04a407c81f506be05b40bc847908ea13bc406803f06b2187438e830507960f9c11383690c7e18aa1f3c7390e0a105420543cb8c3a19a413d878100160d4c11b4305899219c420a873282f303e4094927102f2143a0b6c66909e217342e794bf24e251b438e875f02d9087e9388416825305ac094817501f104a607c80c70ef6184416b81290cd252fc278856a833716bc1dd866e81f3004c177830a816705141be40398a1e059c18e845b0552114401c80f9057e3cfc01380b307d21ca42f58723254a18243e187bb043d03e63e7819b050d0146028826100620a9402380f921be0e6a07cc47d0e56494438e90e681671abc2f78585085a18ea028c26110d6143c023829d055a114435e83e7079602cc314865b0ede014405e8dcd060a03e235ec26110d6143c15686bd08a121ae00982ef10d50c1622d830490d7442422d8477060909860b38261006d219e31588638e1219ba218c28308611af635e839e839f073c936452185fa0e7c20a869485eb0bc429083e68227044c2ca4147828e0bd2430c2df082a1b9a3deccbb1a2a04e46af471f82e2050c009416b82d61c7a3a8c179059e1c7e3de80128b8b18442e245f78d621afc2fb46b187661acc30245f78d6217da36fc0b110e119f60da84008b8f02c424a456d882615b2290c4150d39113e2f7863b082a17aa21ec31b0d02105439444018eee19f2133d081048b00fc325839e82db3d0401f864b016216e43d6942128021f5c3a882ed048a4bf40b6424590e212542d884cf079e099c76f84eb109d05b63c082bb048a222c64340e38d2e1c2c20040b583ae171c38e8594815f100c01f4013802602bc44080b50dbe004c057871f02da2184440886b222e0e1c242875f0f5e10f47d384bf01c6218a12fc6450c96097c01f415f8df619dc0af42358c8a192c7db803e802702bc11a88670e3e05b4411882b1eae21840e68881213e445c36f8037071e21aca29844f0e2a004c1bf852101f117462b1803e89bf174401f41dd83ba21bc26f886291430b5c16582ae883721dc20d88528867158c219489d83ae058c0d6489b8d4a42bc0cb802483a3505c1e7883e81db03b40e841c181da0702227c0ed089d178607685e08bff03b42ff405d81da017222ac0ed08a918e6076863883ff03b40ff489981da2d9a0c9c0ed03251f8e07687e2873b03b41ce416d81da05b2057c0ed015d225e0768abc912b03b4519489381da2fa2448c0ed1691077607681dc823f03b408f488f81da2eca091c0ed02450fee07683fa911b03b4460441f81da107a445c0ed254522260768d008a5f03b4297488781da30723e4c0ed0f91221607692a0910703b4461488181da220243fc0ed11e921f6076896690f703b4610487981da228243bc0ed181921d60768c0690e703b45e0487181da2d0a437c0ed181521ae07689de90cf03b44f7486381da27a2430c0ed1371217e0768ada90bb03b45e1485381da304a428c0ed14d5213e0768b44908703b4608484181da305241fc0ed14d120de0768a6e906703b4538482781da250240ec0ed127920660768be28fbb03b452d479381da24fa3b3c0ed15bd1d560768ad88e3f03b44d4471981da2832380c0ed15c11b7e07689d68d9303b45e3466381da2932315c0ed0ecd182e0768a8c8c0303b459945b181da2d2a2c5c0ed164915e60768a1e875b03b41d6457381da2f222b8c0ed1831147e0768bea8a1f097401b43c3878600fa27ac17d28c9124e0d4848303e90ace13782b287f30fe421b803e88bb03b45f244118afa163c32843c39c2e383c2088e04872f028c01f4395a10200fa1b9c50b0ca90d6e1c384850ebe186428f42238dda4c8210ecdd91c1e059c67c418384da1c541d387190ae60dcc0c1821d0926088a058c0ed01610d161108262847703b4331422384460aba0f9c6db03e508ae325803e83e7088434b41a184b200da0cac387097e25120afc6db080105561c385a90ebe15e422e40d98442075a041c75f0f2500fe07680830b822b5c0af805301da2b5c0ca89e703422d040aa81cd02be30140419005180216842aa81f317c20e5c41d83c522ca))))) (q (q (q (ReplayFast.packedGroup 6 0x20b443885770ff6402a05bc3fb0cfe206c43887550dee073498040b18b5e1cac10f8302815b13e415e82bf270902a643d809784a20002045c5a90b5e15fc2be84f9221e18ac35593850a72520203fccf50e56087203ec187058101ee78d803e80e3139c01f405b84e2016a034c567007d01961b7837b053d016e2f885f50bd2075c1c981ec80af075c1b2827080a3098c01b403b8d62382201cc25b006d00be05885fe804f025c045401f859a17ea000c03b00720004017801f004e370c1fc816710f6091c0288d908077007c0008027005e370c1fc81670d5900e60138001003e00bc6e183f90072187423e87708073000415f839a805f000401782c5000200bc15f80390736184402b4039803e009c01c402f8076000415c802e8077007c013803b007300e41fc403b805e009c00081b910f6093c02d86b70a4e17bc18d803b0c1e0af47c280a880b700040dc887b049e00bc00f80270576016c672858480b721ec12782bb00b61cf41a4856080b721ec12782bd00b60aa4228832d254a1f0c3dd94a280b7004c060882100ca11443348611297e116c0348141051e016c2ea40698f1a19cc1ba83a30c0a33ec31e40658cee01941ba89d9045e1812032c141051e17541e0805b8dce03941b0402f803e06e40019108803f00dc07c801f005e0df417e8001002604e415c82bb19e60d8200fc37d003e172a017c02f05fa007c00082bd0586228416387f50f4a016c03492a50f861eec30681e303a9016e1a4873c80af000c3b8402f85fe007e0138001003e016c1fc8253006d007e000801f05fa019439f8057004e1ba4017887b04a61cec10484150f8e1e0c03f405b896e00041768217016e19dc00f82950fa6212c17e80650e7e015c01386e9005e04dc0b0824303c21cec20a807d0efa3da402d86c6803f02dca908001004e0bf403280b702da01ec3b1825310f61874107812919920d7c038862b074e007a03dc02700020fe403d843d015a058443040ad804e000400980d501b6037c07d868302560b7c07082cb058e113c32e92a50f861f2c135834f0fda0ca4351836d015a0f6a07dc0270002105437382c706921b8a03dc24b0026037c06a807b0d020d8439482cb057a0b1c0c6858501f61c1c3f3865d092209ac1a783510df20cd4351871280f7004c06a8057025e04ac16f80e105960b1c2f5865d254a1f0c3e387cb0f0609ac03d87ed06520db2097c0570026037c06a82091bba1f0c3e3812f0dce1f2c3c186b505960b1c03d863b0dc6140432e832904d60d4434c424b826e058437382df1ce60d820b6c2fd00ca05b4125832d027219041cf424b804e14820b6c2fd0272004c05b816d03c3000412984190db905b617e8139216a004a05bc2fd00ca009c05b800108a20e6c290816d0dd21a04341812f026e19020b6c16d026e07841cf8e730659078639d842d0e7d05b615f816d0bae1abc39d416d857a004c0958139085a0d82097c01302720af4373412b802604e415e82de816f0004129887b004e02dc094c2530cae194c27985631f1502de1cd800104a60aec30b820f06be01c6664862b27a2086a032c001048e00da013c07106fa009c03880010372004c15e8064804f009c228828916d901c60388001037204a423b8049004e3cfc00982870f8a050436782f880e306e4095879502560d7c0948477009212040cf862300020e843b68dc30062083c0dc80b704960004315871b0dca289c3c38eff14c20b1c038412b807e04a423b862300020e840dc8dc30026009c26e877907460b241a484ca825306e488440b7804e00d632a804f0c46499c433402b8c961f5a013c02b016e029c000802705f61b2a013c001016e009c015816d006a1c2409782cb058e1d643ae87250a723f84094870900020b2c16387590ebe004c053820f025504be009802b00c900d605b8027005604a4376856b06fa294401a412b8f3a04ac99741298eda029a05bc0270056186c00082bd235211d41ee803f037202dc00940278056186c0008027007e1e841f5847500060af405b81a5002502de26e8ca90252137431e406981f60a1439f40278056186c0f08475084e529c8d093db004e154c00091a90fa21f5c2078603016e144c034813702c204bc02a864680d300048d487d70fa201a4161873f04121f0c18787bb0e4a1e440ea40b78fae0a1437c80b703c71c9418741e1805606e43ce8012837300040d2c2fb006d04a60a08139071103e617d800080e30094038862680d30194009402b8c36120c1c583f30abe1eb4370816d07320d7c44287ee800304a4000802b0092120c30d83f30f7203fc15a80bf01861eb41cc8322808f10e401f402b800204a4034919306a61874023820f06be1cac07c803700560bf434a8031064e164c05f87d908fa0fe40fd8413007e19341d88511201a13d40dc402b8e560694015817308fa1ed407f871d147a1002034c393025201a41fc803905a20f92034c35f00021c9438e81290e5603e401b83930426171423e81e100d24a6c26c84d50d7215ea0f0c4e1077e37dc35c863480d311cc07886691f2e084c30880691efe0d9c2f9863f20820cf208fc11f10de12f442141b98e4a07dc19d83131a1500060dc812906ca011c00086ce837300043cc8012833f160c1a981b8808b0bbc26e83b28003114402280010bee008c3188f5108a2) (ReplayFast.packedGroup 6 0xcc333861d008208cc387802b000e002c009803d007e023c0498035028500f6015800b008a004a019c033000f000400585ed000200f4005801300560084031800308fa11cc12a819f0062426c00380bf0a960bbc75240659946051c77940638016442201cc27700fe009201ac669018e01e4169874d04f5006e167850e8017006c1cd801b001600d4015926b06c900d6000801b005600d41b2800b01e203ac0d4816504aa0dc428e80a104920e6c284802b06ca0dc41148353035200841dd819b075203ec37286cd01c20a6c2ed874d0b86061416a82e0806b002c01580f1003603ac01c8035033500e6005801b005600840eb84c10eda19bc06a80f6806b1cb41b2401b8016008400d8001006a03ac032877b077601d401c850903be131c7bf403981d6006c28e85250112018c0158657007101fe1a9850903be046c3a6407581d61dec239803d02ca337c8c9819f010e14743a684430a12046a032c03500161a240758001007a059400d80210006337c8c9819f0a3a0d7c2848725063e0c9a01ac00b0002059401e80ff056a019430e8cdf014200ac12a929123260d4c01a80bf01861ed43e08797003600841e1871d0e4a3bfc191853f28ca10041da85c680cb00ac01092c70c4a3bfc38e827e8037005c3dc400b805601b4019802b003600c40058092806b027441e401b86a6199c000400b801600cc015870f000209dc30e81f5008220f433391f50a3a110c188876102e2089c938400b8066187401581f500421e043bd80650e3a1c84005801b015a12b2019c359005701fc0158033006a02a4001831d0f8900d6019802b012d00ce0198cf7000100ce03f8033055207ea019c0a7005700cc03a80db279e1cdc04580b7006a00ac06d84f70ac600cc8d4861b1b7e0aa410982bb0b7201d443d82bd05720afc010871d073a4eac000809b187203e206dc08b00ea099a05bc08b00ea00cc05b8267235102de10982bb011616e403a803510f600cc33482bd05720afc015807f00421a2430d8dbf0346192c01f80b70ac64eac06f809b0bb21c7407c408b80fe07ec01a82bb006619a415f8213005613e4344802d0ad501d603a803580fe07ec0b48000806702a417f80c10c420002015c1a5005621ec03f80350066022c04d8000811713f40fd403390f600ac006800f001600cc1cf807590f6095c00040338c8a125c115402b806a01fc01981a52212022c01a803300ea0694884803f0f5a02a4a00802a81530694054409780fe022e3f880db035901d6019803500fe01d409284e9264e022c07f87f080eb00cc01a9109014e00d403a86e12212100c01985bb004200c430e8771297e199493a8133026205e4392820680eb00d4884887b0066025c0d64033806a16ec15d80e50b12163c03a803300421f6433782ff01f70cac396403381ca163c01a8589057601d422982bd057e0ae493893cf235217142fe861b01f612cc01085bb0fb200040b4887b048a00041f180a30aa6378419680770b1a00cc7c240fb806a46a430d85fd01ca49c401085bb0b1e16243ec82bb00ea1aec15e82bf057201fc20484a307a605fc66c836281cb0af415d82b9057e084c01a85bb004212d429e8409080600fc07291a90c2203e438e91b481f304ac2ca40e5806a039418e82ff01b6039201ac5bb004211349b480f909c6139407d82bf05720aec15e945b096a151c29e840702523cfc087812f1bc6038401a412f802e1a241cc84610257110c175410f802e0bfc3448399021e1182094c4e30042002c1dd87350eba043c3158650821f005c0fb83692a421b6207dc0f901b6000a07cc44d0042039400180f905f61b2c08740f9889a0394054800280ff01fc01f81a509ba004a072c2bf057a12c2070c7a10dda1db203fc1a500fe4da4840812281bf14cc29e850c816f52fc3b98a928117100c0108f1d095e1dc441286ab0b1e186c30c84330fc501fe03f81dd096e00842b185d280ff01fc0108f4080ff047c25b807f21b63c742c882c9040200ba03fc125023d00862be85af0b520084045811f268a01fa045c0b70b5a16bc04580210b52004c06f803f221212dc9ed806d10f60944129843681bf136c268886e816f16bc04585a90afa008430e84b70ee2047c89a807e8117022c1b2808b004212dc2d485af0e56105c13f9109108a433408f408b804212dc2d485af0afa022c39580b7023e01fc89a90db0ee220940ae8753086d02de0099109061e0af409e408b804216a42d7857d0116442417f408b896e047c03f913521b605641d7407f807e204c267886e804301fc068808b05fe008405b80db800205a4128887a816f01fc04580d100d9022e010807f01a216a42d7857d0e561cc4000808b015b095439b408b882e0c3c0b480ac8043022c03f80d100421fc4148800104aa02c615f877880ff16bc03f9109016e02c206ac165000102de2d7807f22121cac000816302ca056a058c00102ca0eda045c72b076d01fe2d685af016201fc43d8cf919e21cac17f93db04a2094c045407f81620bb42d485ad0b5e165c2be807f15ba1d543b391690cfe20b441887fb109a119c52986c7088200fc349913710bd01fe05882ed00fe16a42d685af07f619fc37b80b105da16b42d785970aa2087406a872b0e4e061c57c93db05fd02c605885af0b5a16a405b845081ab035c8b483df1072)) (q (ReplayFast.packedGroup 6 0x11743ee8029112602362b280ac810300a4449874509c6206400c8081006e00a444987dd0f2608940c540818fba0064000824d0c0101de021804d0d4900a63ee8029011a18048c7851e8053023430081b10032208c415882d105e3d5c79a87ff0052273a02ac14121410116090816a80830484077816a805315642ce8041008a223a000c165112600040468600800300040b2889300aa134c0a6851e800302040b2889305fa00040a18827103a2064079816b027e004c1be810308ba12dc06980292502155c1fb882b0a62201c423928b035606bc224878880ab116c04082fd0002050c185816708ba1aac092858d02d601dc35980ef00aa114408882b503b1059e0b2889309a6166c2e4882d1f4e20ac040844103e2006422a914b03d6040c068816a82cb117c0478565201216a428f85d3015a04f422e4091a5d6147a040c081006d02160428091036a048420041638c3e03aa05bc0b70a9902be05784b2827f04fc092803481c300fc9aa80e082c302bc2574137826e544a0afc1371a55057609b90c882b704dc9714159826e335a0abc13709f104d609b813482a704dc43d401382ea004a0a3c171002505160b9801281a7034c00940a18142004a044c089002503ce079801282870bdc009414189e2004a09fc4e5002504f62758012824b049400941218242004a09dc3010025021e04380128273055c009411d823a004a08ac115002503a6074801281df03bc0094085810a004a048c091002500be01781dc826316dc0d3412f81ee073a096c007050104ae00384988253001c3f54123800e1f9208dc0070f09027606b809c8227001c1ae410f800e0bca084c0070d41040600381ec81ff1aa49e640fd800e1a3207dc0070ed103e6003868481ef001c34740f1800e1a2a076c40f07d503ae20783f081cb103c1f6403f887600fa070c435007d037e213803e81b710a401f40d587ba00fa069c4ef007d033e215803e8197108401f40a1814200fa064c64d007d031e327803e818b10bc01f4089811200fa04cc099007d02de202803e8163001c2ee40ad898615ba055c007097502a60038528803f084400f40a7880e4f9a052c4bf0147001c29587de813f09b4120409d813a162c2e0809d013e21fc38a8f9d01fa029204ec09d01461c541d38f9d01fa1d6c052c0070b31028e04e85c1013f18ac99b409d8ab2167404b809ba42615ca04bc5c1104620c442681b1298600dc08183a70e2a0624003826d0d421a7c12c87ab0f1e1a4c355818302a619dc09184f90d861be47064095807e3d040094093903621c2047c03f09e6004a045c3f70c96156c404910321821ffc37e815e8107001c0414081813a004a03fc235006d01d6149802480db1b6c031c0070b5e1a3c431405d830e1e12027c4ed007d011680281170ebe1c2444980d70c021154781882b1eae011402792110eb9013e80281170ebe224c06b8f03105618040038693009e00dc355848b08ba27b4009404f8f2612fa022c793000e1bd43798037044209642ee869680830e3c0038faf214a1bd43798041008a1e4c0f684bf0ca90116003875b0bca1d0c0f6827506e5010637986f50e12001c3df818903da194432a85ad0db61bc437d8741113206f4297866a807b1ef401e813f028a334a01ecc9102763262018c007073207b4337402380461142005c031001500e6067803582de004a019c221006d00c601081bf27b64014027862324ce034c7b2855f0546083c9ed81090cda4014027862324ce034c7b2855f0042001c79c8545006200cc33782a702d6031406440339e72447c0f2820f000e1c34384870f0e160f4431c888b006646e431587368067004c12c8ca680634f6c7b280211e72083c0849005009e188c93380d30cda001c15282ad053a03a490f834326ce1d941cc86390201008602180210062188c9ed8f6524ce401405180d2806300840218031006642da018c021008600c4802803307d900c601080312a3600ce0518036806300849398043000e00cc0188035013e07a48e780b1035900d601980310312008486a85230d0e00da019c0210086001c2148e1507de16b404087650e12225c02e85e1111e1b242b98fc90b1500c600380310086001c0f4803304b24e62019c425000e010c0f4802100261e3c039800704de06b479980c3095e225c439885d093a09e42c540218042198a018c26f11390086005804300423db4375802b867237841a040218042002c1d486ed0e1e1c2c34b40219bf2546c3318043000e1a2c933800b093e0084015871d0abe356c1a9865f00620c84003837f112900c61a9855f0cbe1bb4206847f0a06001c36a8061014a0de424485b280571bb499b80948043028401b400b800e198c1108894800f00ac003806d00420304000800b10a9008601888850002001c01581d704aa0e94018800b0042119411840318056001c01086510e1e00c43d9836a8063001c0158346800f002c009802b000e00c401e866904f6031c98d803d006219a413d80cb0d7600ac003800100421c74019866706a604b2019c79f022500c601580070002008438780330cce18741a9803104ee02ac8288457297d00c6019803d24e200ac00080330cce0104387800703ea18741198027007a00c401a8353004211d4235880d0bce00e48718711067603b492a403d8056001c04940358002) (q (ReplayFast.packedGroup 6 0x40038143027a0504804919d013a20fc41981d307aa214204ec01f010a22b204dc0ad10ed01062ae85a528da088c0a1808f028218b433080408133003c090407b801e001c00f8f5b0b521e2ca1c87250242050c0a380ef00570ab401540778242051a007c00700ee003c41f809b003e41a404c80a909ae007c03d83cd0446026c08b407b81ba43cc43485a3003e03f400081d3204e1ea44018f2708c601ec04e40a98136007c0bb8116813701dc007809b107d02767fe885281370264007809b106603f42da85a109fe007c000888903a61c0c43487cd0ff2214403dc43f026601ea04dc00f10f2055400f409981321b6c04d8077001e045c41f8db1006e061c08d409b81321b6c03b801f0aba16947f09321033a024e00f855d0b4a18b40d08092813301dc04c800f00ee422432581d1022d026600f855d0b4a1bb4a469321033a18b43099432812f007c2d38487083a123203bc01f0b4e003c04c80070106005c07b883301fa00043818269112a214412c82210896039c05880e2801f007c0078f8700ee025c107821302a101de00f800f0b4e159413c8591002e02e40a9809b00ee03d407b848e8137007c13c80170b2217e415d868f200a000c15281ba801f06d40938097001e084c072929f0b6600da04bc01f0aca02e401b4093a8da188c1b281d7056e01d6137929e803b0074007929f03e901b61368000804f174c0fd84dd0ba1007e03686c900da21f4013800702e202742d0855502de0004049867701ee21bc00f80751122445c1c881b10f5e1ec43fd8f350fb600dc12c82210b660814068830914a60d341cb82390ee901d6036887d012603e401380f106ee03dc437867702e21c242de809d036a0eac48b859f0436298442187250e56141c7f483150d2612a425c81db00d202dc0918024803f01b443e809301f2009c0788377013a05c40b780010aaa1c2400384ff053209bc1b784a7071a1c9400f8891036a0eac101401f8e5e0fd401b801f1f9e375c03a4093813a009c036887d02e205bc0008555000e13fc049826f012e178c37286f31fd20c543c7838d0136224439783f5006e096400f8fcf1009026e0da90d2812f001c0498271013a009c036887d02de155427f80970a1607241168696812f09c400085df0d4e1bd410d83ab059a224488b872f0f620fd43ff86430c8a00dc0f986fa8127001c01b825901b1017602e803680db009c384800700da043c1d38f9d04da0854084859101262c74080878f097e19d4285409380da009c06b80970b1501b604e8f03000220ac7ab80d702ce0274781882b1eae20b479a80010136035c22a8551004e001c0b885a1015600dc12c822100b6081403680a9012501b600382590442016c031806d0a161f5406492ac81570274781882b1eae05b2054c34b00d20e5c3ba8263215e031c33d8377003e061c0cb92590b6645ec074409b81ae445c43f40278136001c0b4809d004e3c0c41787ff0aa205c405586db0dca20d437d8187006e0e0411080a9047e097a055c0270136001c0b4862b01f605cc387809d1e0620b43fd882b1f76035c09586550f4e02ac3ab809f0cee03e4078838f062607240ba85b10e921d2c34d9333109e037409280a682eb237404e4169804e00040bc816909a605d20bcc0010b5e03dc013809d0c56195420886db0d220f3424384b702eb0274781882b1eae035c0ba91170b6105d604e85a112f904a62be858f0cdd009e2b8802700021c0c04d817103823ff4846886911223e9c3f087fb1e6a06d40e9809d0aaa001c0b885a1006e0964110820506120d5c13285b30006075c068886f0cee079c529818700d20e5c0e24027813a15542b8887d0136001c0b880fd1a3a22448b283c50d260fd434d8843006e19249a782590442009c012812900b611a4091409b80a602742aa85a101ae026c2c54173813a15442d08093242621da0a7c725029d05c604e8837047615440b892ed106505c6331823b013a20dc781882b1eae05b443c816f9f3a2c74054803682db445c00041658e2e000204ec165106e08ec480809d122600020b2c1651082401436440b7836e02da0b4c0931f9221da0b2c16902ca00020b4c117104620ac7ab9005222e035c2c54167a22e162a0b2c09d022d047e08f81fa8297136c421411180920f4a059c30b01660bf2032c1fb022201940a5801282b3050c0928146827f075c24182ae807700ec6878dd50d7e3862088cc8b1946369c009406580ca004a060c0c1253d042e0c881b30385041e145814481cb0074007820f04261b840ac81ac81a7042c1aa90fb03f1028e02784de8133174402785d28123001c079811281033bfc94f402980b608849e8401986ee007a004c5a90ebe1aac05140018fba00a444980910fba00a444980810002169c0279438800300643ee80291126206404080d303f601c422e80e50c0206d43a287930aca049c000838f0bf2002404c889b031500063ee8029112620642d1800101ba020406981fb00e211740728601036a1104413881d102e48a4250852d07fe0ff408181070f461ff40fe8f2708ce072c1e686070cf21f3481386ff030e1114978838481cb1f7400081b1101e0062069c7dd09ae0002040c7dd0052224c000808101a63d6c7c3838510320f3c2688dfd00ee0392069c0810fba1d1400083ad1116137426540818102) (ReplayFast.packedGroup 6 0x1843178137036618cc015403d8086006400e862d1e66028403a82e480370064043803d00360b3409f8021010e006401e801b05b20064083403d8092010c15782cf0071006e00d80550422006400e808700b600dc11f823d0392141c03d8077011e09bc012803d02f605f404b8f790a6a150c2a08c56812f3db4049c379001d023e052813f05ce020605e929f024a3d6c08f4077810e016c108823f0392141c11e82b7055e09bc136803d113e49640078353060e0b6a01ec0910ad200d619b800e8037015400c801d010e016c01b8035059a0abc09f803d01d201dc16c82cd055e012400e813f0c5a02bc0528211047e072428385bf0036020203bc211047e0e6201ec0490c5a084400c929f00ed00d600c8087011e012402182af059e00f401a408f842217e203dc0870dae1b4419c800e80ab084400c801d010e016c1c7808f006e08fc02a807b04e61eda047c08f047e00da047c38f0422006400e808700b6072402a8037047a222c136821904e60c5c08882ae80ab0ddc155401d8c3618541864019806e006402a808f00e2013c2dc80df01b6021c12c880100b6143c00e80930c3607242d483990a0e025c040c049253e02fc22c401b8a32146c048401980aa037c06d80870102068400d808703420204138809b00aa037c06d803704ba027400c861b012500661098018813b020402a80db01be021c0d0803704ba0b34136809b01260704150803c8103026c02a80df01b6021c04e809f02ae16ec354803704b248640eb82af014a186c024850324ce0202052c1d707e60aba04fc1a1010e027404d805501960abc024809f253e3c940ab409f810e027a040c3990101027e6e682ae813b11d423b81ac813700dc02a80df01b6021c09d8262812f1d4415740918682003a02ac64b00aa0244850839e80ab0684021804900aa021c086816b02ba04949574093810e043404b4055810e068408680210136025c15b81d701de0154049409b810e0684086861b0c5a03b4026948d001d02660b186ed001d025e15b81d700920302049c50f05a2352a048c037010e0964086408d899a09f436086b90bd5022e14580f2811318cc93240878066003a03bc077024203a43bb814501120092002c00503fd020e002819280fb0014446407b800a221a039c0051105018e002885e80bb00143b34059800a1d52029c0050e310146002870080970014305404583f613140a54003800e000a020c27106ee0e32015cce30a99009e002870104d2217a00fc0630c561952007c005112d002e106809e800b003c00f85c1000a020c02940098e4a053c0d6800b25e1001600f800f03121704029835b10e6009c00483ab10ba00142c54009801e0624004801e804f003c00f85a9004e159480485d3012a15cc09e80ad10b9009e331800f800e007c0138395001d004e1cb8344801f00dc00780130342007400f8027072e088402880c7072e1dd431b85d1215e16e437794530546079405983c9004a038405f802900e2072438585a908b1003e0d080270026003c00f8579107e00ac428803706621274110818700e6016c1a083370da611a2001c297054a000a013c03704b2007c0138223003e009c00980411eb6067401b8221021a024a020c027291a007a013c00f004e00dc24a8013008221c4a15807d1b6101060078027003e21fc0ca85b1006e125400980f70e2e000422a8703008209a442740418b42007c325855b09c6113483d8097079a061c1608858804f009c01b801f0aca042c2d49439208a004c2dc94530546096402080170039010612c8221004a09bc09685b303ae057c06180bf0e3a03fc2ca85070201009e00f85a910f224040ca85a1002600dc12c82211066007c26e8027039a007c199883b211a4394428857500021ff4271826d0ed620fa015c07109ae07ea009c01f002604f40078041109e00ac2d1808f0b52001c25b885125d64014429811728561b6c022857507723ee2022c4ff026200043b2867700ba3682020c01f0b520104975875f070e21e40524041803e004c04783f700561104325855b096e003c02085b11066401408b84ff0d8a1fcc0d88b5c80831a6c045402b803e004c0478141027a21d441f801f0aca4bac04d40138082007c7ad80070b5221240a19439012a174c08b854f005605640a38013020601cc20d832f10a100ae00f85a90ba6153c29b80950c963d6c08b88492872001c020908901de20cc0e886db008a01cc09c832f005604a42578850808b010400f85a9012a50e43c5864b1eb6045c844800f0ba6074436d800701de03a429981430b720514092811d008a03e438e82ad08b2016422184471a160cfa022c01f1eb6045c0038033003e16a4a1c878b0c963d6c84481d10db61e3c2e985330b7208dc05a4041803e3d6c00380f7012203cc0a1804b056d003e0078041008a01ec003808d01de02160a1812103521ddc0a28025010a021c44a408d801e01140038077828601da03dc007022a03a40a18146808b010400780070286011407482b2808b007c0078041000e0504047813d028606a40228a7f024212ac03d887510ee023441f407b8b26160400780410242168c1d4809d022d01160a180ef103e0112020c01f001e01ec0a080070132010484481170b52027600f808f0c96050404e853b0aca173c0fe8593020a074204ec01f2692)))) (q (q (ReplayFast.packedGroup 5 0x44c0038087035a0afc006401381ee002c0118017001e001c0098631002a00a4285401581ee16bc00b800b0cde0f1c0974013801603dc01d400b806e004c00f800f003611f4003804f090a002a009c01f000e003c110801b0006005c23e801502b6015c00e80c90026014a00fc007001e088400d800302a2005c23e846d09c6015c00e85df014e007c020862a8017059400a80510e06009a000c00b000100e61a781c0806b507c000401180220002019cff1000100b689e800080574cd400040258e860002010c70f0001007e354947a803b003c00d847d0a16007a00dc0f7006e001c02f800e802b001c00780f701e6050c01982b6801b068400c801d010e016c0108e89005a006c043801900420b8c17480610072003401a801905420192006c019003a0084744803700c2021c0068015004a012415b868f01da033c1ec40259eda03ac064812e802b021c2b580151eda03ac2d380c9014602c400740158032021c02482b701ee03b406787250bb1003601b808700b6006400e80211d12018400a8025001a00f4316802a807b026406a402b81920332012c0610036021c02d8019003a00841718e8905d200e400a851504de00f42dc885b005600940248118807b0ba474482e300aa01e41de803d0086047200ac01b010e006401082e31d120ba4030803904de00540268f8d05ba033c022805580920192022c079077a011408e404d809a01e41de811d1eb600f4021c04501a900f603c811d253e02ca00ac0870032007400d802105c63a241748061007209bc006803d002a18b406792671fc1005600a85ab1fc214dc8ef90b300ca04d4079403d802a024a01cc043018a052404c8293001d00d631582b08057140c033806b0c660ddc74640218056006c00c8087004200e401a813f01e60b4c1454035804200e40248019006a0b9409080bd253d00d61378035253e0212010c03d0042140c02185bf00320074043813f09260354137850500c2015404440618032023201ec043003200749428f6d01ee0c32015c01b00320074043802b014a0b4c01e8043250a3db418684830e3d00f604380a505a600642878039011601ba01cc019010e0adc01a82ae8057006c00c8087006e00ac01e813f05a6022c01c403d810e00ac00c803d006a00ea01ec2af05ca0124040403585420b4c01c402b8042021c01582af04da09bc0fa82b70032007402d808d006a227c1d685030b7a1c24237403580aa16ac02185031fc20eb42de837700c2009401a81810c6615a2015c019003a021c02d803d027e120c238826d05a60c34258802b00ab145428b80908057035424980430a060eb407985bd06ee) (ReplayFast.packedGroup 4 0x2402e80050a8e012c00080510016018c0018034801701741fa8547009600340008051064a000c41588070036446a002c005001300040288073032a003a002c00500ba00040288073006e001c004800b0027014c008c069072e0072005c00d09a6166c2e4882f0ffe001c2ac8645018e032437d86db001e00ac01881c90022040410580250f921952004c00d00ba134c2cd85c9105a3cd4003803700a6003c80282210696306a002c05d0096000ea1b800c80030034000800300ba134c2cd87450072308a001c00d0b52007c029856500e600043818745000601f4031874710da00dc4058355009602e40074003801a000c40887f310ae001c02985650b52174c00c807f00e2156c37d80bb0db6063c60d400390ca000602980330e8a004c00580530066004c00285ad000e07ec00c818f004223f400085870332140c036801f03de0024001401380260052002c00d0e8a014c60d8033009607ec01185a9003e001457f80d30fee205403180bb00e1008e019800a803f014c2b280950ba602b409e8062803b00fc00c80468027003426b84cf0026174409280710ba615f40b0401b8d2600b200bc91700a1002677f80168007000c004401780064a7a00ac003005d004e0018082801b000c02c400b80a2012c0a6805c800703dc00580130006)) (q (ReplayFast.packedGroup 2 0x61c8298069072e071a002c003000201441d5800d00ba134c2cd85c9006e19dc002806310622134039800100a203e407883770e12001c005875d0d262f2c36186450025002e00683f50a8e152402e84d30006000402883251056201c00280630882126c88d81030d260eac8d7875c800b000c00080168007) (q (ReplayFast.packedGroup 1 0x134c2cd80070ab2172441787ff006e014c00086db0df61f543228010800300340018053036a017400280370002014438480070cde16b460d800f0f0a) (ReplayFast.packedGroup 0 0x24006800b00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32376 : (runProg 6 (evenMask 217) (s32376,get4 s32376 0) p32376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u60 (R u28 (R u27 Z1417 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1420 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1422 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1423 27) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4893,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1807,(R Z5755 u32 32),Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R (R Z7379 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4010 u32 32),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1098,(R Z5046 u12 12),Z1098,Z1098⟩,⟨Z1987,(R Z6588 u30 30),Z1987,Z1987⟩,⟨(R Z2759 u62 62),(R Z7634 u30 30),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z299 u78 78),Z4232,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1239,(R (R Z5195 u20 20) u26 26),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6938,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u126 Z1552 126),(R Z5383 u20 20),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u109 Z2317 109),(R Z7229 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,(R Z4928 u12 12),Z920,Z920⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,(R (R Z4082 u12 12) u32 32),Z186,Z186⟩,⟨Z1131,(R (R Z5079 u20 20) u78 78),Z1131,Z1131⟩,⟨Z2022,(R (R Z6766 u16 16) u80 80),Z2022,Z2022⟩,⟨(R u87 Z2828 87),Z7678,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4350,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1306 u91 91),Z5221,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2203,(R Z6983 u30 30),Z2203,Z2203⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z507 u78 78),(R Z4750 u12 12),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1607 87),(R Z5466 u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2336 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R (R Z4956 u12 12) u32 32),Z972,Z972⟩,⟨(R u45 Z1892 45),Z6089,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R Z7459 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4149 u32 32) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1179 87),(R (R Z5119 u26 26) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2054,(R Z6851 u30 30),Z2054,Z2054⟩,⟨(R u56 Z2859 56),(R Z7777 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,(R Z4515 u32 32),Z360,Z360⟩,⟨(R Z1359 u92 92),(R Z5268 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2235 107),(R Z7036 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z613 u80 80),Z4783,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1677 u80 80) u92 92),(R (R Z5609 u26 26) u32 32),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨Z2435,(R (R Z7328 u16 16) u80 80),Z2435,Z2435⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u92 92),(R Z5006 u12 12),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1964,(R (R Z6280 u16 16) u80 80),Z1964,Z1964⟩,⟨Z2705,(R Z7545 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z264,(R Z4192 u20 20),Z264,Z264⟩,⟨(R u87 Z1195 87),(R (R Z5156 u32 32) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2076,(R (R Z6917 u16 16) u80 80),Z2076,Z2076⟩,⟨(R (R Z2971 u26 26) u62 62),Z7819,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z389,(R Z4566 u32 32),Z389,Z389⟩,⟨Z1504,(R Z5322 u20 20),Z1504,Z1504⟩,⟨(R u107 Z2272 107),Z7112,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u109 Z664 109),Z4853,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R Z5708 u32 32),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4908 u12 12) u26 26) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5762 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R (R Z7384 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z174,Z4026,Z174,Z174⟩,⟨Z1105,(R (R Z5060 u26 26) u78 78),Z1105,Z1105⟩,⟨Z1991,Z6713,Z1991,Z1991⟩,⟨(R u126 Z2777 126),(R Z7656 u30 30),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z305,(R Z4254 u20 20),Z305,Z305⟩,⟨Z1254,(R Z5200 u20 20),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6950 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z466,(R (R Z4733 u12 12) u78 78),Z466,Z466⟩,⟨(R u126 Z1560 126),(R Z5398 u20 20),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2322 109),Z7266,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z4932 u12 12),Z924,Z924⟩,⟨Z1876,Z5823,Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z7415,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,(R Z4096 u12 12),Z190,Z190⟩,⟨Z1137,(R (R Z5087 u20 20) u78 78),Z1137,Z1137⟩,⟨Z2038,(R (R Z6773 u16 16) u80 80),Z2038,Z2038⟩,⟨(R u87 Z2832 87),(R Z7684 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z341,(R (R Z4429 u26 26) u32 32),Z341,Z341⟩,⟨Z1341,(R Z5239 u26 26),Z1341,Z1341⟩,⟨(R u43 Z2212 43),(R Z7004 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 Z3197 126)⟩,⟨⟨Z512,(R (R Z4758 u32 32) u78 78),Z512,Z512⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R Z4965 u12 12),Z1018,Z1018⟩,⟨(R u45 Z1905 45),(R (R Z6234 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7468,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4154 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1183 87),(R (R Z5126 u26 26) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2058,(R Z6882 u64 64),Z2058,Z2058⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7784 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z369,Z4528,Z369,Z369⟩,⟨(R u28 (R u27 Z1365 27) 28),(R Z5272 u32 32),(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,⟨(R u107 Z2239 107),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4790 u20 20),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5616 u26 26) u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7334 u16 16) u30 30) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1065 u23 23),(R (R Z5013 u12 12) u32 32),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1969,(R Z6366 u30 30),Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7579 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,(R Z4202 u26 26),Z276,Z276⟩,⟨(R u87 Z1199 87),(R Z5160 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,(R (R Z6921 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u126 Z2989 126),Z7834,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z398,(R Z4571 u32 32),Z398,Z398⟩,⟨Z1509,(R (R Z5343 u20 20) u26 26),Z1509,Z1509⟩,⟨(R u45 Z2299 45),(R Z7141 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3317⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4860 u32 32),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1775,(R Z5712 u32 32),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4915 u12 12) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R Z5769 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z4048,Z178,Z178⟩,⟨Z1114,(R Z5065 u78 78),Z1114,Z1114⟩,⟨Z1995,Z6723,Z1995,Z1995⟩,⟨(R Z2783 u120 120),Z7662,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4294 u20 20),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1286,(R Z5209 u26 26),Z1286,Z1286⟩,⟨Z2177,Z6967,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨Z488,(R (R Z4738 u12 12) u26 26),Z488,Z488⟩,⟨(R u27 Z1584 27),(R (R Z5433 u26 26) u32 32),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2326 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R (R Z4941 u12 12) u20 20),Z931,Z931⟩,⟨Z1882,Z5846,Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z7430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,(R Z4118 u12 12),Z194,Z194⟩,⟨Z1143,(R Z5093 u78 78),Z1143,Z1143⟩,⟨Z2046,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2046,Z2046⟩,⟨(R u56 Z2843 56),(R Z7700 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4442 u26 26),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1351,(R Z5246 u26 26),Z1351,Z1351⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7008 u30 30) u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4767 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1655,Z5502,Z1655,Z1655⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7316 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨Z1027,(R (R Z4983 u12 12) u26 26),Z1027,Z1027⟩,⟨(R u109 Z1925 109),(R (R Z6248 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7513 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨(R u87 Z1187 87),(R Z5142 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R Z6892 u30 30),Z2062,Z2062⟩,⟨(R u113 Z2924 113),(R Z7789 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z376,Z4551,Z376,Z376⟩,⟨Z1477,Z5291,Z1477,Z1477⟩,⟨(R u43 Z2243 43),(R (R Z7064 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3246⟩,⟨⟨(R u45 Z627 45),Z4808,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1746,(R Z5620 u26 26),Z1746,Z1746⟩,⟨Z2482,(R (R Z7338 u16 16) u80 80),Z2482,Z2482⟩,Z3524⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R u87 Z1072 87),(R (R Z5020 u12 12) u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1976,(R Z6570 u30 30),Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R Z7600 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z286,Z4211,Z286,Z286⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R Z5171 u78 78),(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,⟨Z2090,(R (R Z6926 u16 16) u80 80),Z2090,Z2090⟩,⟨(R Z2996 u124 124),Z7843,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4592,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1515,(R Z5368 u20 20),Z1515,Z1515⟩,⟨(R u45 Z2307 45),(R (R Z7176 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3324⟩,⟨⟨Z724,(R Z4867 u32 32),Z724,Z724⟩,⟨Z1781,Z5727,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z4922 u12 12),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1858,(R Z5782 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,(R (R Z4070 u12 12) u26 26),Z182,Z182⟩,⟨Z1125,(R (R Z5073 u20 20) u78 78),Z1125,Z1125⟩,⟨Z2017,Z6740,Z2017,Z2017⟩,⟨(R u56 Z2792 56),Z7673,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z330,(R Z4329 u32 32),Z330,Z330⟩,⟨(R Z1301 u91 91),Z5214,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2198,Z6976,Z2198,Z2198⟩,(R u109 Z3151 109)⟩,⟨⟨Z500,(R Z4743 u12 12),Z500,Z500⟩,⟨(R u87 Z1600 87),Z5459,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4947 u12 12) u20 20),Z936,Z936⟩,⟨Z1887,(R (R Z6038 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R Z7455 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4130 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1175 87),(R Z5101 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2050,(R Z6820 u30 30),Z2050,Z2050⟩,⟨(R u56 Z2850 56),(R Z7771 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z354,(R Z4466 u26 26),Z354,Z354⟩,⟨(R Z1355 u92 92),Z5261,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),(R Z7021 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u107 Z551 107),(R Z4774 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1673 u92 92),(R Z5602 u26 26),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u92 92),(R (R Z4990 u12 12) u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1939,(R (R Z6264 u16 16) u80 80),Z1939,Z1939⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7534 u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z258,(R Z4188 u78 78),Z258,Z258⟩,⟨(R u87 Z1191 87),(R (R Z5149 u32 32) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2066 56),Z6902,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(R (R Z7793 u30 30) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z382,(R Z4555 u32 32),Z382,Z382⟩,⟨Z1495,Z5306,Z1495,Z1495⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7086 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3261⟩,⟨⟨(R u109 Z657 109),(R Z4832 u26 26),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,(R Z5637 u26 26),Z1755,Z1755⟩,⟨(R Z2486 u80 80),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3982,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u87 Z1083 87),(R Z5031 u12 12),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1983,(R Z6580 u30 30),Z1983,Z1983⟩,⟨(R u56 Z2737 56),(R (R Z7604 u30 30) u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4220,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1232 87),(R Z5178 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2099 u120 120),(R (R (R Z6931 u16 16) u64 64) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z429,Z4652,Z429,Z429⟩,⟨Z1546,(R (R Z5375 u20 20) u32 32),Z1546,Z1546⟩,⟨(R u45 Z2311 45),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3328⟩,⟨⟨(R Z749 u16 16),Z4882,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),Z5742,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z775 u80 80),Z4897,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1815 107),(R Z5756 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R (R Z7381 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4012 u32 32),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1099,(R Z5050 u12 12),Z1099,Z1099⟩,⟨Z1988,(R Z6590 u30 30),Z1988,Z1988⟩,⟨(R u126 Z2768 126),(R Z7653 u30 30),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1241,(R Z5197 u20 20),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6939,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z449 65),Z4705,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u126 Z1554 126),(R Z5385 u20 20),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 Z2319 109),(R Z7257 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z4929 u12 12),Z921,Z921⟩,⟨Z1866,Z5806,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R Z7402 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,(R (R Z4083 u12 12) u32 32),Z187,Z187⟩,⟨Z1132,(R (R Z5080 u20 20) u78 78),Z1132,Z1132⟩,⟨Z2023,(R (R Z6767 u16 16) u80 80),Z2023,Z2023⟩,⟨(R u87 Z2829 87),Z7679,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z335,Z4352,Z335,Z335⟩,⟨Z1338,(R Z5236 u26 26),Z1338,Z1338⟩,⟨Z2204,(R Z7001 u30 30),Z2204,Z2204⟩,(R u126 Z3191 126)⟩,⟨⟨(R Z508 u78 78),(R Z4751 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1608,(R Z5467 u32 32),Z1608,Z1608⟩,⟨(R u45 Z2338 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z981 87),(R Z4959 u12 12),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1898 45),(R Z6097 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,(R (R Z7460 u30 30) u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4150 u32 32) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1180 87),(R (R Z5120 u26 26) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2055 56),(R Z6852 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7779 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z363,(R Z4516 u32 32),Z363,Z363⟩,⟨(R u28 (R u27 Z1361 27) 28),(R Z5269 u32 32),(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,⟨(R u107 Z2236 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3210 126)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4784 u20 20),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5610 u26 26) u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z7330 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u92 92),(R Z5007 u12 12),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1965,(R (R Z6286 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z7569 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z4193,Z267,Z267⟩,⟨(R u87 Z1196 87),(R Z5157 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2077,(R (R Z6918 u16 16) u80 80),Z2077,Z2077⟩,⟨(R u126 Z2978 126),(R Z7826 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z391,(R Z4568 u32 32),Z391,Z391⟩,⟨Z1505,(R Z5326 u20 20),Z1505,Z1505⟩,⟨(R u107 Z2273 107),(R Z7138 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3300⟩,⟨⟨(R Z665 u78 78),Z4854,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R Z5709 u32 32),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4910 u12 12) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5763 u32 32),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R (R Z7385 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z175,Z4028,Z175,Z175⟩,⟨Z1107,(R Z5062 u78 78),Z1107,Z1107⟩,⟨Z1992,(R (R Z6715 u16 16) u80 80),Z1992,Z1992⟩,⟨(R u126 Z2778 126),(R Z7657 u30 30),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z309,(R Z4270 u20 20),Z309,Z309⟩,⟨(R u27 Z1266 27),(R Z5202 u20 20),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2155,Z6959,Z2155,Z2155⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z477,(R Z4734 u12 12),Z477,Z477⟩,⟨(R u126 Z1563 126),(R Z5403 u20 20),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u109 Z2323 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z4936 u12 12),Z926,Z926⟩,⟨Z1877,Z5827,Z1877,Z1877⟩,⟨(R u49 Z2587 49),Z7419,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,(R Z4098 u12 12),Z191,Z191⟩,⟨Z1138,(R (R Z5089 u26 26) u78 78),Z1138,Z1138⟩,⟨Z2041,(R (R Z6774 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u87 Z2833 87),(R Z7686 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4430 u26 26) u32 32),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1342,(R Z5240 u26 26),Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R Z7005 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u43 Z525 43),(R Z4759 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1618 87),Z5493,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),(R (R Z7312 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R (R Z4980 u12 12) u26 26),Z1019,Z1019⟩,⟨Z1913,(R (R Z6236 u16 16) u80 80),Z1913,Z1913⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7475,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4156 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1184 87),(R (R Z5138 u32 32) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2059 56),(R Z6883 u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7786 u30 30) u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z372,Z4534,Z372,Z372⟩,⟨(R u28 (R u27 Z1366 27) 28),(R Z5276 u32 32),(R u28 (R u27 Z1366 27) 28),(R u28 (R u27 Z1366 27) 28)⟩,⟨(R u107 Z2240 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z618,(R Z4798 u20 20),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5617 u26 26),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7335 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1068 u23 23),(R (R Z5014 u12 12) u32 32),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1972,(R Z6416 u30 30),Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z7597 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,(R Z4204 u26 26),Z277,Z277⟩,⟨(R u87 Z1200 87),(R Z5164 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2084,(R (R (R Z6923 u16 16) u30 30) u80 80),Z2084,Z2084⟩,⟨(R u126 Z2990 126),Z7837,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4572 u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1510,(R (R Z5347 u20 20) u26 26),Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R Z7142 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3319⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4861 u32 32),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1778,(R Z5716 u32 32),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4916 u12 12) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R Z5773 u32 32),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,(R (R Z4052 u12 12) u78 78),Z179,Z179⟩,⟨Z1118,(R Z5067 u78 78),Z1118,Z1118⟩,⟨Z2009,(R (R Z6732 u16 16) u80 80),Z2009,Z2009⟩,⟨Z2787,Z7663,Z2787,Z2787⟩⟩,⟨⟨(R Z326 u23 23),(R Z4296 u20 20),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1287,Z5211,Z1287,Z1287⟩,⟨Z2178,(R Z6973 u30 30),Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z489,(R Z4740 u12 12),Z489,Z489⟩,⟨(R u27 Z1585 27),(R Z5438 u26 26),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2327 109),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R (R (R Z4942 u12 12) u20 20) u32 32),Z932,Z932⟩,⟨Z1884,Z5856,Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z7435 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4120 u12 12),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,(R Z5094 u78 78),Z1145,Z1145⟩,⟨Z2047,(R Z6784 u30 30),Z2047,Z2047⟩,⟨(R u56 Z2844 56),Z7706,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4444 u26 26),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1352,(R Z5258 u32 32),Z1352,Z1352⟩,⟨(R u107 Z2226 107),Z7012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u107 Z542 107),(R Z4768 u20 20),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1660,(R (R Z5598 u26 26) u32 32),Z1660,Z1660⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7318 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨Z1028,(R (R Z4984 u12 12) u26 26),Z1028,Z1028⟩,⟨(R u109 Z1930 109),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7531 u30 30),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z249,(R Z4168 u78 78),Z249,Z249⟩,⟨(R u87 Z1188 87),(R Z5143 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2063 56),Z6893,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4552,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1489 u30 30),Z5297,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2244 43),(R (R Z7065 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3255⟩,⟨⟨(R u45 Z628 45),Z4812,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1749,(R Z5627 u26 26),Z1749,Z1749⟩,⟨(R Z2483 u80 80),(R (R Z7339 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3528⟩⟩,⟨⟨⟨Z141,(R Z3974 u12 12),Z141,Z141⟩,⟨Z1076,(R Z5022 u12 12),Z1076,Z1076⟩,⟨Z1979,(R Z6574 u30 30),Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R Z7601 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨(R u87 Z1228 87),(R Z5172 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2093,(R (R Z6927 u16 16) u80 80),Z2093,Z2093⟩,⟨(R u107 Z3037 107),(R Z7847 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z404 u80 80),Z4604,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1516,(R Z5372 u20 20),Z1516,Z1516⟩,⟨(R u45 Z2308 45),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3325⟩,⟨⟨(R Z746 u16 16),Z4870,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,Z5732,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z905 u20 20) u26 26),(R (R Z4924 u12 12) u26 26),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1859,Z5789,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z183,(R (R Z4072 u12 12) u26 26),Z183,Z183⟩,⟨Z1126,(R (R (R Z5075 u20 20) u26 26) u78 78),Z1126,Z1126⟩,⟨Z2018,(R Z6763 u64 64),Z2018,Z2018⟩,⟨(R u56 Z2795 56),Z7674,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z331,(R Z4330 u32 32),Z331,Z331⟩,⟨(R Z1302 u91 91),Z5215,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2199,Z6978,Z2199,Z2199⟩,(R u126 Z3185 126)⟩,⟨⟨Z501,(R Z4744 u12 12),Z501,Z501⟩,⟨Z1601,Z5463,Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4951 u12 12) u20 20),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1888,(R (R Z6040 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z7456 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4132 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1176 87),(R (R Z5116 u26 26) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2051,Z6821,Z2051,Z2051⟩,⟨(R u56 Z2852 56),(R Z7774 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z356,(R Z4468 u26 26),Z356,Z356⟩,⟨(R Z1356 u92 92),Z5262,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2230 107),Z7023,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u107 Z556 107),Z4777,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5603 u26 26),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7325 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u92 92),(R (R Z5002 u12 12) u32 32),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1943,(R (R Z6266 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7535 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z261,(R Z4189 u20 20),Z261,Z261⟩,⟨(R u87 Z1192 87),(R (R Z5150 u32 32) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,Z6905,Z2067,Z2067⟩,⟨Z2946,Z7808,Z2946,Z2946⟩⟩,⟨⟨Z383,(R Z4556 u32 32),Z383,Z383⟩,⟨Z1498,(R Z5316 u20 20),Z1498,Z1498⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7098 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3262⟩,⟨⟨(R u109 Z659 109),(R Z4833 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R Z5638 u26 26),Z1756,Z1756⟩,⟨(R u49 Z2502 49),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3575⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3984,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1093,(R Z5035 u12 12),Z1093,Z1093⟩,⟨Z1984,(R Z6582 u30 30),Z1984,Z1984⟩,⟨(R u56 Z2738 56),Z7607,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z296,Z4221,Z296,Z296⟩,⟨(R u87 Z1233 87),(R Z5182 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2100 u120 120),Z6933,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4656,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1547,(R (R Z5376 u20 20) u32 32),Z1547,Z1547⟩,⟨(R u45 Z2312 45),(R Z7193 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3337⟩,⟨⟨Z750,Z4883,Z750,Z750⟩,⟨(R u43 Z1793 43),Z5746,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,(R (R Z4904 u12 12) u78 78),Z776,Z776⟩,⟨(R u107 Z1819 107),(R Z5760 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z172,Z4020,Z172,Z172⟩,⟨Z1101,(R (R Z5057 u20 20) u78 78),Z1101,Z1101⟩,⟨Z1989,(R Z6592 u30 30),Z1989,Z1989⟩,⟨(R u126 Z2769 126),(R Z7654 u30 30),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z302,Z4250,Z302,Z302⟩,⟨Z1244,(R (R Z5198 u20 20) u32 32),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6940,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z455,Z4707,Z455,Z455⟩,⟨Z1556,(R Z5392 u20 20),Z1556,Z1556⟩,⟨(R u109 Z2320 109),(R Z7258 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R Z4930 u12 12),Z922,Z922⟩,⟨Z1867,Z5810,Z1867,Z1867⟩,⟨Z2574,Z7411,Z2574,Z2574⟩⟩,⟨⟨Z188,(R (R Z4084 u12 12) u32 32),Z188,Z188⟩,⟨Z1133,(R (R Z5081 u20 20) u78 78),Z1133,Z1133⟩,⟨Z2028,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2028,Z2028⟩,⟨Z2830,(R Z7681 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z336 87),Z4368,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1339,(R (R Z5237 u26 26) u32 32),Z1339,Z1339⟩,⟨Z2205,(R Z7002 u30 30),Z2205,Z2205⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z510 u78 78),(R Z4753 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1612 87),(R Z5468 u32 32),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R (R Z7307 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z986 u91 91),(R Z4960 u12 12),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1899 45),(R Z6134 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,Z7464,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4151 u32 32) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1181 87),(R (R Z5121 u26 26) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,(R Z6853 u30 30),Z2056,Z2056⟩,⟨(R u56 Z2863 56),(R Z7782 u30 30),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z365,Z4520,Z365,Z365⟩,⟨(R u28 (R u27 Z1362 27) 28),(R Z5270 u32 32),(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,⟨(R u107 Z2237 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨(R Z615 u92 92),(R (R Z4786 u20 20) u26 26),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5611 u26 26) u32 32),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R Z5011 u12 12),Z1042,Z1042⟩,⟨Z1966,(R Z6314 u30 30),Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z7570,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z269,Z4195,Z269,Z269⟩,⟨(R u87 Z1197 87),(R Z5158 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2079,(R (R Z6919 u16 16) u80 80),Z2079,Z2079⟩,⟨(R u126 Z2979 126),(R Z7831 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z392,(R Z4569 u32 32),Z392,Z392⟩,⟨Z1506,(R (R Z5341 u20 20) u26 26),Z1506,Z1506⟩,⟨(R u107 Z2275 107),(R Z7139 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4858,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1772,(R Z5710 u32 32),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4911 u12 12) u32 32) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z5767 u32 32),Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R (R Z7386 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z4032,Z176,Z176⟩,⟨Z1108,(R (R Z5063 u32 32) u78 78),Z1108,Z1108⟩,⟨Z1993,Z6719,Z1993,Z1993⟩,⟨Z2779,(R Z7658 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z315,(R (R Z4274 u20 20) u32 32),Z315,Z315⟩,⟨(R u27 Z1267 27),(R Z5203 u20 20),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2175,(R Z6962 u30 30),Z2175,Z2175⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4735 u12 12) u20 20),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1566 u78 78),(R Z5407 u20 20),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2324 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z4937 u12 12) u20 20),Z927,Z927⟩,⟨Z1878,Z5831,Z1878,Z1878⟩,⟨(R u49 Z2588 49),(R Z7425 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,(R Z4100 u12 12),Z192,Z192⟩,⟨Z1140,(R Z5091 u78 78),Z1140,Z1140⟩,⟨Z2043,(R (R Z6775 u16 16) u80 80),Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R Z7687 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4431 u26 26) u32 32),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1343,(R Z5241 u26 26),Z1343,Z1343⟩,⟨(R u43 Z2216 43),(R Z7006 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4762 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1621 u91 91),Z5494,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7314 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1021,(R (R (R Z4981 u12 12) u26 26) u32 32),Z1021,Z1021⟩,⟨(R u109 Z1918 109),(R (R Z6242 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,(R Z7492 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),(R Z4160 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1185 87),(R Z5139 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,(R (R Z6885 u16 16) u80 80),Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R Z7787 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4536,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R u27 Z1386 27) u59 59),Z5284,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u107 Z2241 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u45 Z622 45),(R Z4800 u26 26),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,(R Z5618 u26 26),Z1731,Z1731⟩,⟨Z2475,(R (R Z7336 u16 16) u80 80),Z2475,Z2475⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1070 87),(R (R Z5015 u12 12) u32 32),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1973,(R Z6458 u30 30),Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R Z7598 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z4209,Z283,Z283⟩,⟨Z1201,(R Z5166 u78 78),Z1201,Z1201⟩,⟨Z2086,(R (R Z6924 u16 16) u80 80),Z2086,Z2086⟩,⟨(R u126 Z2991 126),(R Z7839 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4586 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1513,(R (R Z5351 u20 20) u26 26),Z1513,Z1513⟩,⟨(R u45 Z2301 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3321⟩,⟨⟨(R Z696 u30 30),(R Z4862 u32 32),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1779,Z5720,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4920 u12 12) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R Z5774 u32 32),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,(R Z4056 u12 12),Z180,Z180⟩,⟨(R Z1121 u30 30),(R Z5068 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2012,Z6736,Z2012,Z2012⟩,⟨(R u56 Z2789 56),Z7665,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z328,(R Z4320 u26 26),Z328,Z328⟩,⟨Z1290,(R Z5212 u32 32),Z1290,Z1290⟩,⟨Z2195,Z6974,Z2195,Z2195⟩,(R u109 Z3147 109)⟩,⟨⟨Z495,(R (R Z4741 u12 12) u32 32),Z495,Z495⟩,⟨Z1588,(R Z5442 u26 26),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,(R (R Z4943 u12 12) u20 20),Z933,Z933⟩,⟨Z1885,(R Z5994 u30 30),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z7453 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4124 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1146,(R Z5095 u78 78),Z1146,Z1146⟩,⟨Z2048,(R Z6797 u30 30),Z2048,Z2048⟩,⟨(R u56 Z2846 56),(R Z7769 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z348,(R Z4450 u26 26),Z348,Z348⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨(R u107 Z2227 107),Z7014,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u107 Z545 107),(R Z4771 u26 26),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1666,(R Z5599 u26 26),Z1666,Z1666⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7320 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R (R Z4985 u12 12) u26 26),Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),(R Z7532 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z250,(R Z4172 u78 78),Z250,Z250⟩,⟨(R u87 Z1189 87),(R Z5147 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,Z6895,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z7791 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4553 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1490 u30 30),Z5298,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3258⟩,⟨⟨(R u45 Z634 45),(R Z4827 u26 26),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1752,(R Z5631 u26 26),Z1752,Z1752⟩,⟨(R Z2484 u80 80),(R (R Z7340 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3546⟩⟩,⟨⟨⟨Z148,(R Z3976 u12 12),Z148,Z148⟩,⟨Z1077,(R Z5023 u12 12),Z1077,Z1077⟩,⟨Z1981,(R Z6576 u30 30),Z1981,Z1981⟩,⟨Z2731,(R Z7602 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z292,(R Z4214 u32 32),Z292,Z292⟩,⟨(R u87 Z1229 87),(R Z5173 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2096 u120 120),(R (R Z6928 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3042 107),(R Z7850 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z405 u80 80),Z4620,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1517,(R (R Z5373 u20 20) u32 32),Z1517,Z1517⟩,⟨(R u45 Z2309 45),(R (R Z7183 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3326⟩,⟨⟨(R Z747 u16 16),Z4876,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z5733,Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R Z4926 u12 12),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1862,Z5791,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,(R Z4080 u12 12),Z184,Z184⟩,⟨Z1127,(R (R Z5077 u20 20) u78 78),Z1127,Z1127⟩,⟨Z2020,(R (R Z6764 u16 16) u80 80),Z2020,Z2020⟩,⟨(R Z2813 u23 23),Z7675,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4331 u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1304 u91 91),Z5216,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2201,Z6980,Z2201,Z2201⟩,(R u126 Z3186 126)⟩,⟨⟨Z505,(R Z4745 u12 12),Z505,Z505⟩,⟨Z1602,(R Z5464 u32 32),Z1602,Z1602⟩,⟨(R u45 Z2333 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z968 87),(R (R Z4953 u12 12) u26 26),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1889,(R Z6066 u30 30),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z7457 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4138 u26 26) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z5117 u26 26) u32 32) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u56 Z2052 56),(R Z6849 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),(R (R Z7775 u30 30) u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z357,(R Z4513 u32 32),Z357,Z357⟩,⟨(R Z1357 u92 92),Z5263,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2232 107),(R Z7026 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z593,Z4778,Z593,Z593⟩,⟨(R Z1675 u80 80),(R Z5607 u26 26),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7326 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R Z5004 u12 12),Z1038,Z1038⟩,⟨Z1955,(R (R Z6276 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z7536 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z262,(R Z4190 u20 20),Z262,Z262⟩,⟨(R u87 Z1193 87),(R (R Z5151 u32 32) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2068 56),(R Z6908 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2949 60),Z7813,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z385,(R Z4560 u32 32),Z385,Z385⟩,⟨Z1499,(R (R Z5317 u20 20) u32 32),Z1499,Z1499⟩,⟨(R u107 Z2269 107),(R Z7109 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3263⟩,⟨⟨(R u109 Z660 109),(R Z4837 u26 26),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1768,(R Z5642 u26 26),Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3578⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3998 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1095,(R Z5036 u12 12),Z1095,Z1095⟩,⟨Z1985,(R Z6584 u30 30),Z1985,Z1985⟩,⟨(R u56 Z2746 56),Z7608,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4228,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1235 87),(R Z5186 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2101 u120 120),Z6934,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3105⟩,⟨⟨(R u65 Z437 65),Z4672,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 Z1549 126),(R (R Z5377 u20 20) u32 32),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2315 109),Z7195,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨(R Z772 u80 80),Z4884,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1801 43),(R Z5753 u32 32),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R (R Z7377 u16 16) u80 80),Z2522,Z2522⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4906 u12 12) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5761 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z173,Z4022,Z173,Z173⟩,⟨Z1102,(R Z5058 u78 78),Z1102,Z1102⟩,⟨Z1990,Z6610,Z1990,Z1990⟩,⟨Z2770,(R Z7655 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z304,Z4252,Z304,Z304⟩,⟨(R Z1253 u120 120),(R Z5199 u20 20),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6942,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3125 45)⟩,⟨⟨Z459,Z4708,Z459,Z459⟩,⟨(R u126 Z1558 126),(R Z5397 u20 20),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u109 Z2321 109),(R Z7260 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z923,(R Z4931 u12 12),Z923,Z923⟩,⟨Z1875,Z5818,Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R Z7414 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R Z4088 u12 12),Z189,Z189⟩,⟨Z1134,(R (R Z5083 u20 20) u78 78),Z1134,Z1134⟩,⟨Z2035,(R (R Z6771 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u87 Z2831 87),Z7682,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4426 u26 26),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1340,(R Z5238 u26 26),Z1340,Z1340⟩,⟨Z2206,(R Z7003 u30 30),Z2206,Z2206⟩,(R u126 Z3196 126)⟩,⟨⟨(R Z511 u78 78),(R (R Z4755 u26 26) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1613 87),(R Z5472 u32 32),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R (R Z7308 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,(R Z4961 u12 12),Z1016,Z1016⟩,⟨(R u45 Z1904 45),(R (R Z6170 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7467 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4152 u32 32) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),(R (R Z5122 u26 26) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2057 56),(R Z6868 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7783 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z366,Z4524,Z366,Z366⟩,⟨(R u28 (R u27 Z1363 27) 28),(R Z5271 u32 32),(R u28 (R u27 Z1363 27) 28),(R u28 (R u27 Z1363 27) 28)⟩,⟨(R u107 Z2238 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4789 u20 20) u32 32),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5612 u26 26) u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7332 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1051,(R (R Z5012 u12 12) u32 32),Z1051,Z1051⟩,⟨Z1967,(R Z6316 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7574,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z4196,Z270,Z270⟩,⟨(R u87 Z1198 87),(R Z5159 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2080,(R (R Z6920 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2982,Z7833,Z2982,Z2982⟩⟩,⟨⟨Z395,(R Z4570 u32 32),Z395,Z395⟩,⟨Z1507,(R (R (R Z5342 u20 20) u26 26) u32 32),Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R Z7140 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z693 u16 16),(R Z4859 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R Z5711 u32 32),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4913 u12 12) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R Z5768 u32 32),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z4046,Z177,Z177⟩,⟨Z1111,(R Z5064 u78 78),Z1111,Z1111⟩,⟨Z1994,(R Z6722 u30 30),Z1994,Z1994⟩,⟨(R u126 Z2780 126),(R (R Z7659 u30 30) u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4276 u20 20) u32 32),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1279 u26 26),(R Z5207 u20 20),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2176,Z6963,Z2176,Z2176⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4736 u12 12),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1572,(R Z5411 u20 20),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,(R (R (R Z4939 u12 12) u20 20) u26 26),Z930,Z930⟩,⟨Z1879,Z5842,Z1879,Z1879⟩,⟨(R u49 Z2591 49),Z7426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z193,(R Z4104 u12 12),Z193,Z193⟩,⟨Z1142,(R (R Z5092 u32 32) u78 78),Z1142,Z1142⟩,⟨Z2044,(R (R Z6777 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u56 Z2841 56),(R Z7698 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z344,(R (R Z4432 u26 26) u32 32),Z344,Z344⟩,⟨Z1350,(R Z5242 u26 26),Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R Z7007 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u43 Z530 43),(R Z4763 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1653,Z5498,Z1653,Z1653⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7315 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,(R (R Z4982 u12 12) u26 26),Z1022,Z1022⟩,⟨(R u109 Z1924 109),(R (R Z6244 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,(R Z7503 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z244,(R Z4164 u78 78),Z244,Z244⟩,⟨(R u87 Z1186 87),(R Z5140 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2061 56),Z6889,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2921 113),(R Z7788 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4549,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1466,Z5286,Z1466,Z1466⟩,⟨Z2242,(R (R Z7063 u16 16) u80 80),Z2242,Z2242⟩,Z3242⟩,⟨⟨(R u45 Z625 45),(R Z4803 u32 32),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1742,(R Z5619 u26 26),Z1742,Z1742⟩,⟨Z2478,(R (R Z7337 u16 16) u80 80),Z2478,Z2478⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1071 87),(R (R Z5016 u12 12) u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1975,(R Z6460 u30 30),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7599 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z4210,Z285,Z285⟩,⟨(R u56 Z1217 56),(R Z5167 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2088,(R (R Z6925 u16 16) u80 80),Z2088,Z2088⟩,⟨Z2992,(R Z7841 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z402,(R Z4588 u32 32),Z402,Z402⟩,⟨Z1514,(R (R Z5363 u20 20) u32 32),Z1514,Z1514⟩,⟨(R u45 Z2306 45),(R (R Z7175 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3322⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4863 u32 32),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,Z5726,Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R (R Z4921 u12 12) u20 20),Z883,Z883⟩,⟨Z1856,(R Z5778 u32 32),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,(R (R Z4060 u12 12) u20 20),Z181,Z181⟩,⟨Z1124,(R Z5072 u78 78),Z1124,Z1124⟩,⟨Z2015,(R Z6739 u30 30),Z2015,Z2015⟩,⟨(R u56 Z2790 56),(R Z7666 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u87 Z329 87),Z4328,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1299,Z5213,Z1299,Z1299⟩,⟨Z2196,Z6975,Z2196,Z2196⟩,(R u109 Z3150 109)⟩,⟨⟨Z499,(R Z4742 u12 12),Z499,Z499⟩,⟨(R u27 Z1591 27),(R Z5454 u32 32),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2329,(R (R Z7300 u16 16) u80 80),Z2329,Z2329⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R (R Z4946 u12 12) u20 20),Z934,Z934⟩,⟨Z1886,(R Z5996 u30 30),Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R Z7454 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4126 u20 20) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1147,(R Z5097 u78 78),Z1147,Z1147⟩,⟨Z2049,(R Z6809 u30 30),Z2049,Z2049⟩,⟨(R u56 Z2847 56),(R Z7770 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z353,(R Z4452 u26 26),Z353,Z353⟩,⟨(R Z1354 u92 92),Z5260,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),Z7018,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u107 Z547 107),Z4773,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1672 u80 80) u92 92),(R Z5600 u26 26),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7321 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1034,(R (R Z4986 u12 12) u26 26),Z1034,Z1034⟩,⟨(R u109 Z1936 109),(R (R Z6262 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7533 u30 30),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z255,(R Z4186 u78 78),Z255,Z255⟩,⟨(R u87 Z1190 87),(R (R Z5148 u32 32) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2065 56),(R (R Z6901 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2937 113),(R Z7792 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,(R Z4554 u32 32),Z380,Z380⟩,⟨Z1492,Z5302,Z1492,Z1492⟩,⟨(R u43 Z2247 43),(R Z7073 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3260⟩,⟨⟨(R u45 Z637 45),(R (R Z4828 u26 26) u32 32),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1754,(R Z5633 u26 26),Z1754,Z1754⟩,⟨(R Z2485 u80 80),(R (R Z7341 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3557⟩⟩,⟨⟨⟨Z154,(R Z3980 u78 78),Z154,Z154⟩,⟨(R u87 Z1082 87),(R Z5030 u12 12),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1982,(R Z6578 u30 30),Z1982,Z1982⟩,⟨Z2734,(R Z7603 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),(R Z4216 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1230 87),(R Z5177 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2098 u120 120),(R (R Z6930 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R (R Z5374 u20 20) u32 32),Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R (R Z7184 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3327⟩,⟨⟨(R Z748 u16 16),Z4878,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z5738,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z907 u20 20) u26 26),(R (R Z4927 u12 12) u32 32),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1863,Z5796,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,(R (R Z4081 u12 12) u32 32),Z185,Z185⟩,⟨Z1128,(R (R (R Z5078 u20 20) u32 32) u78 78),Z1128,Z1128⟩,⟨Z2021,(R (R Z6765 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2827,(R Z7677 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z333,(R Z4332 u32 32),Z333,Z333⟩,⟨Z1305,Z5217,Z1305,Z1305⟩,⟨Z2202,(R Z6981 u64 64),Z2202,Z2202⟩,(R u126 Z3188 126)⟩,⟨⟨(R Z506 u78 78),(R Z4746 u12 12),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1606 87),(R Z5465 u32 32),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2334 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z969 87),(R Z4955 u12 12),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1890,(R Z6068 u30 30),Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R Z7458 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4148 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1178 87),(R (R Z5118 u26 26) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,(R Z6850 u30 30),Z2053,Z2053⟩,⟨(R u56 Z2856 56),(R Z7776 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z359,(R Z4514 u32 32),Z359,Z359⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨(R u107 Z2234 107),(R Z7030 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4779,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z5608 u26 26) u32 32),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7327 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),(R Z5005 u12 12),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1962,(R (R Z6278 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u49 Z2700 49),(R Z7537 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z263,(R Z4191 u20 20),Z263,Z263⟩,⟨(R u87 Z1194 87),(R (R Z5152 u32 32) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2069 56),Z6910,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 Z2960 60),Z7818,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z386,(R Z4564 u32 32),Z386,Z386⟩,⟨Z1503,(R Z5320 u20 20),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z7110,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u109 Z663 109),(R Z4849 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1769,(R Z5646 u26 26),Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4008,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1096,(R Z5042 u12 12),Z1096,Z1096⟩,⟨Z1986,(R Z6586 u30 30),Z1986,Z1986⟩,⟨(R u56 Z2750 56),(R Z7611 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4230,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1238,(R Z5193 u20 20),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6937 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z440 65),Z4674,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1550,(R (R Z5381 u20 20) u32 32),Z1550,Z1550⟩,⟨(R u109 Z2316 109),(R Z7218 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨(R Z773 u80 80),Z4889,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u43 Z1802 43),(R Z5754 u32 32),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2523 49),(R (R Z7378 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32376 ok32376)
