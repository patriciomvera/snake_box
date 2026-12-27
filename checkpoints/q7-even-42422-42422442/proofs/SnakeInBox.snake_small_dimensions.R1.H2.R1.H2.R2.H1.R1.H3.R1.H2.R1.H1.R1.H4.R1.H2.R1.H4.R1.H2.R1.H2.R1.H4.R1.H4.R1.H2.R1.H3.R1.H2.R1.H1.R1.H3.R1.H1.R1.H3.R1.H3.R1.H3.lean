import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s13911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6567779561946705330196) (lf 57349) (lf 57349)) (lf 91277957943850287122137102) (lf 8929278100447367282850) (lf 16644964547)) (node (node (lf 10671480971) (lf 1044925280483147812) (lf 10671480971) (lf 10671480971)) (lf 9224227824150620029082) (lf 1957999) (lf 1008898686111252510)) (node (node (lf 10478020865789331144716) (lf 1098976173398360114) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 57729796874309) (lf 3162383) (lf 16107962414)) (node (lf 57728185999369) (lf 2023641) (lf 3342697) (lf 846751500763267080))) (node (node (node (lf 872488965) (lf 846758097833099284) (lf 872488965) (lf 872488965)) (lf 3825623061) (lf 7449944167) (lf 1008908581313396760)) (node (node (lf 10134659219) (lf 9003074047650059616292) (lf 10134659219) (lf 10134659219)) (lf 4228341791) (lf 132506990739664) (lf 1117002669354450974)) (node (lf 123705863954585) (lf 1053955576127045770) (lf 3227941) (lf 136355549495354)) (node (lf 837764100167843978) (lf 14564368585) (lf 107212584878104) (lf 738678309214519308))) (node (node (node (lf 2617319431) (lf 90170691354660) (lf 2617319431) (lf 2617319431)) (lf 11363716799950966112276) (lf 1621353596925313064) (lf 123155905757212)) (node (node (lf 1237015) (lf 93462246850602) (lf 1237015) (lf 1237015)) (lf 12819316894) (lf 16577880247) (lf 1008906383363850280)) (node (lf 1026915284316102818) (lf 184723389907016) (lf 3424567) (lf 136355549708372)) (node (lf 33538393350181) (lf 2056395) (lf 774711505823563816) (lf 9002776796880513089548))) (node (node (node (lf 7379454317793297612932) (lf 134151156957240) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3825655833) (lf 15906726091) (lf 123157785034780)) (node (node (lf 10330573028832560988168) (lf 1062947375842476080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 55531042054213) (lf 16443482301) (lf 1080973873275011116)) (node (lf 57727112241189) (lf 1744981) (lf 3211601) (lf 122608163455024)) (node (lf 1062952877763674276) (lf 1013431976714698912) (lf 123158725681224) (lf 747675606690611214)))) (node (node (node (node (lf 1138821) (lf 9002749779680795328532) (lf 1138821) (lf 1138821)) (lf 1369121227842879528) (lf 7852564549) (lf 6715326495137909162008)) (node (node (lf 9597722761) (lf 8707664933691781955620) (lf 9597722761) (lf 9597722761)) (lf 499771) (lf 132507192058063) (lf 1116987276191432734)) (node (node (lf 10478164998020038557708) (lf 936852081955274808) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 99135754527527676485877828) (lf 3522841) (lf 123157516746806)) (node (lf 128104447385737) (lf 1827015) (lf 3482023) (lf 1044909887320424456))) (node (node (node (lf 4630814725) (lf 1098959680723943444) (lf 4630814725) (lf 4630814725)) (lf 7852154917) (lf 16040927463) (lf 123155503480856)) (node (node (lf 1220629) (lf 846767993437683750) (lf 1220629) (lf 1220629)) (lf 516151) (lf 2007157) (lf 1080977170870419486)) (node (lf 303139) (lf 59928820162629) (lf 3227943) (lf 123159530078284)) (node (lf 1053944578863022218) (lf 16711950553) (lf 131954482806808) (lf 6272631652368769122316))) (node (node (node (lf 11208351879) (lf 1098968479770247204) (lf 11208351879) (lf 11208351879)) (lf 93696104730989123407855654) (lf 136905372803301) (lf 123156576927772)) (node (node (lf 10268893331) (lf 1062942977795948586) (lf 10268893331) (lf 10268893331)) (lf 516145) (lf 136905708437720) (lf 1008922876038512680)) (node (lf 1368103) (lf 15101206735) (lf 3350935) (lf 950362884863918092)) (node (lf 59927477755949) (lf 6241820749) (lf 123156846370860) (lf 1098955282677366796))) (node (node (node (lf 11476770955) (lf 765702099828031524) (lf 11476770955) (lf 11476770955)) (lf 466969) (lf 16040943787) (lf 131954817695772)) (node (node (lf 972861642219094152) (lf 127550328602672) (lf 972861642219094152) (lf 972861642219094152)) (lf 1026937276696404162) (lf 137454792966332) (lf 1008919577772015660)) (node (lf 31338833174537) (lf 102762974726248130400632852) (lf 3490133) (lf 1062972120357503038)) (node (lf 26941189349415) (lf 106994141370981130044981282) (lf 16644595788) (lf 6936777490517815869454)))) (node (node (node (node (lf 1138823) (lf 801722100888240148) (lf 1138823) (lf 1138823)) (lf 133603213631667) (lf 15638241477) (lf 774702701878804504)) (node (node (lf 14026924169) (lf 1062939679261130788) (lf 14026924169) (lf 14026924169)) (lf 33539064438813) (lf 131407344877774) (lf 6863008537417445982238)) (node (node (lf 1288063580368977934) (lf 1098981670956531768) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 7969930299079227113608) (lf 3490077) (lf 131956429209654)) (node (lf 127554691580040) (lf 1630359) (lf 3219847) (lf 8707709954294892953608))) (node (node (node (lf 13221568645) (lf 8781496937186935144468) (lf 13221568645) (lf 13221568645)) (lf 7852236857) (lf 16040911015) (lf 1008922874964770840)) (node (node (lf 5704491029) (lf 1044926379994841126) (lf 5704491029) (lf 5704491029)) (lf 34638576148527) (lf 16712114389) (lf 131956429013022)) (node (lf 1351843) (lf 12322920481182758551622) (lf 3457327) (lf 16644833356)) (node (lf 26941055131661) (lf 16711884953) (lf 15033720860) (lf 6936714439023520940044))) (node (node (node (lf 9740205152082650513412) (lf 846770199171924010) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 105015642841255) (lf 132506789159081) (lf 123156845395996)) (node (node (lf 10671546515) (lf 1062942977796014122) (lf 10671546515) (lf 10671546515)) (lf 1441185969646010416) (lf 1007675) (lf 123156845412396)) (node (lf 127004935774343) (lf 16174948553) (lf 3506497) (lf 1071979316391034894)) (node (lf 59926403915789) (lf 1843421) (lf 15033983022) (lf 8707709956493916209164))) (node (node (node (lf 1155085) (lf 7674611236765148987428) (lf 1155085) (lf 1155085)) (lf 94905178124558541550600218) (lf 13429720636300764741676) (lf 16643620892)) (node (node (lf 1946378251) (lf 882808885621522480) (lf 1946378251) (lf 1946378251)) (lf 1026937276495052932) (lf 3252619) (lf 131956429127724)) (node (lf 26940786647049) (lf 9003002018649834406036) (lf 3391835) (lf 6936714436824497684488)) (node (lf 61026184060967) (lf 1876163) (lf 123159530725460) (lf 8560136005003482988558)))) (node (node (node (node (lf 1597579) (lf 1062930883168043028) (lf 1597579) (lf 1597579)) (lf 1089973376418857106) (lf 15906676901) (lf 123155503235096)) (node (node (lf 14027071629) (lf 8560136017098110894116) (lf 14027071629) (lf 14027071629)) (lf 12685107373) (lf 132507057856721) (lf 1008908581716049950)) (node (node (lf 8191210140627843104910) (lf 8707908141265799938108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8560262142083443753096) (lf 3440927) (lf 123157785182266)) (node (lf 90068884478223274941366282) (lf 5973385289) (lf 3473791) (lf 666609714423037964))) (node (node (node (lf 11074183301) (lf 7674728321559367811092) (lf 11074183301) (lf 11074183301)) (lf 4093943829) (lf 1908841) (lf 136354475474968)) (node (node (lf 954846693886673028) (lf 8560136018197622521894) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228309039) (lf 974903) (lf 1008900885805629480)) (node (lf 1351717) (lf 8781650092566125297806) (lf 3506485) (lf 136354475917390)) (node (lf 59926403964965) (lf 12765696388744587329562) (lf 123156242350110) (lf 765688905688498188))) (node (node (node (lf 11342651529) (lf 129753110380592) (lf 11342651529) (lf 11342651529)) (lf 1107986125593821334) (lf 7315742763) (lf 16106504220)) (node (node (lf 12282159239) (lf 8707709972986590625834) (lf 12282159239) (lf 12282159239)) (lf 1630403) (lf 16846315707) (lf 1008908582655574060)) (node (lf 1035927981061849222) (lf 1745107) (lf 3227973) (lf 1004406082002976804)) (node (lf 103915460059277) (lf 1826975) (lf 131953610481718) (lf 846764700405825550))) (node (node (node (lf 94567463469188) (lf 801730896981262372) (lf 94567463469188) (lf 94567463469188)) (lf 103916399583387) (lf 16175177957) (lf 16107962396)) (node (node (lf 10671579275) (lf 1071960072789655600) (lf 10671579275) (lf 10671579275)) (lf 15503794375) (lf 3547567) (lf 123157785034798)) (node (lf 57727112224777) (lf 12618104419557378146326) (lf 3309923) (lf 8560036922513145774088)) (node (lf 61026049810447) (lf 1990891) (lf 16107962531) (lf 87970862792724))))) (node (node (node (node (node (lf 90117) (lf 738671706507608084) (lf 90117) (lf 90117)) (lf 3288719405) (lf 7315726437) (lf 123155503087640)) (node (node (lf 10671480967) (lf 1062939679261065252) (lf 10671480967) (lf 10671480967)) (lf 9224227824150619963546) (lf 7449960527) (lf 774706000413687838)) (node (node (lf 10478164980977407000588) (lf 9003074055346641010738) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 44535120437257) (lf 3375385) (lf 16644833326)) (node (lf 92919941079177) (lf 1777815) (lf 3195245) (lf 855758700152225800))) (node (node (node (lf 2483101701) (lf 855765297222058004) (lf 2483101701) (lf 2483101701)) (lf 7852204083) (lf 7047274535) (lf 1008916277894905880)) (node (node (lf 10403094675) (lf 765703199339659302) (lf 10403094675) (lf 10403094675)) (lf 516155) (lf 7852679219) (lf 123155906134046)) (node (lf 15100813471) (lf 44535388921925) (lf 3326245) (lf 123158724706376)) (node (lf 1053944578930204834) (lf 16711885013) (lf 954870333587488792) (lf 765699906978791436))) (node (node (node (lf 2617368583) (lf 846766900637040676) (lf 2617368583) (lf 2617368583)) (lf 11363716799950965997588) (lf 136905372803303) (lf 131951998779420)) (node (node (lf 2080579607) (lf 846770192460939306) (lf 2080579607) (lf 2080579607)) (lf 12819284126) (lf 1117028513516142774) (lf 1008908582387138600)) (node (lf 8412490009117514285188) (lf 132505178595529) (lf 3359035) (lf 16644964576)) (node (lf 26941055082509) (lf 1663131) (lf 878296496611885096) (lf 76969572433932))) (node (node (node (lf 1006739467) (lf 1044938478381236284) (lf 1006739467) (lf 1006739467)) (lf 3825655849) (lf 15906726059) (lf 131953878056988)) (node (node (lf 10330573028832560971784) (lf 1098976173398310960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 46734412128261) (lf 137455329968348) (lf 1117002670293975084)) (node (lf 31339370061863) (lf 64327135043605) (lf 3375445) (lf 116011227922480)) (node (lf 1062944631225090188) (lf 1013431976446263456) (lf 136352865214536) (lf 6936723447322287325198)))) (node (node (node (node (lf 1204357) (lf 765693303735009300) (lf 1204357) (lf 1204357)) (lf 1466419) (lf 6778560549) (lf 1008893188150378520)) (node (node (lf 10805698701) (lf 9002812838871671652388) (lf 10805698701) (lf 10805698701)) (lf 4094124077) (lf 131957436268774) (lf 123155905888286)) (node (node (lf 1302559) (lf 1044938474622779448) (lf 1302559) (lf 1302559)) (lf 128107132035269) (lf 3375389) (lf 131953609769014)) (node (lf 92919873962120) (lf 2023647) (lf 3252619) (lf 7231970428395444469768))) (node (node (node (lf 9463472261) (lf 7010609506107596963860) (lf 9463472261) (lf 9463472261)) (lf 7852154901) (lf 16577798375) (lf 131951596503064)) (node (node (lf 1946361877) (lf 1044926379994775590) (lf 1946361877) (lf 1946361877)) (lf 4228243487) (lf 16712114419) (lf 1008922875367424030)) (node (lf 319523) (lf 44535388872717) (lf 3195179) (lf 131955623100492)) (node (lf 1417261) (lf 15101272217) (lf 136352529317912) (lf 738667307924226060))) (node (node (node (lf 13356032135) (lf 91270202916902) (lf 13356032135) (lf 13356032135)) (lf 93696104730989123407855638) (lf 136904835899561) (lf 131952669949980)) (node (node (lf 10671562903) (lf 1098971775351783466) (lf 10671562903) (lf 10671562903)) (lf 499769) (lf 1121531563521933528) (lf 131956429094952)) (node (lf 30239724216359) (lf 16174948559) (lf 3375425) (lf 1004406080392364044)) (node (lf 59926672416781) (lf 6241820701) (lf 123158389948460) (lf 846753699786588172))) (node (node (node (lf 11476787339) (lf 6567806592340562624548) (lf 11476787339) (lf 11476787339)) (lf 3825541145) (lf 16846250155) (lf 136352864206876)) (node (node (lf 972865490711134344) (lf 129749620293680) (lf 972865490711134344) (lf 972865490711134344)) (lf 954873085387358340) (lf 134156258083004) (lf 1008922876306948140)) (node (lf 57728185999399) (lf 134704470204565) (lf 3539285) (lf 6936606350433440595976)) (node (lf 26941189349391) (lf 1892581) (lf 123159128334414) (lf 846754799298215950)))) (node (node (node (node (lf 1204359) (lf 81367618945044) (lf 1204359) (lf 1204359)) (lf 837769598262853778) (lf 15638241445) (lf 1008900884731887640)) (node (node (lf 14027071631) (lf 1098968476816965668) (lf 14027071631) (lf 14027071631)) (lf 499757) (lf 132507192107241) (lf 1008906382692761630)) (node (node (lf 105014166282383) (lf 1098982770468175928) (lf 105014166282383) (lf 105014166282383)) (lf 8560226109437932765320) (lf 3522845) (lf 136354475720758)) (node (lf 127554691563656) (lf 2023575) (lf 3416479) (lf 8781496930589865377800))) (node (node (node (lf 10000375941) (lf 9002857866071852417044) (lf 10000375941) (lf 10000375941)) (lf 3825508373) (lf 16577781927) (lf 1080980469002698776)) (node (node (lf 117108257235091) (lf 1071947978161717286) (lf 117108257235091) (lf 117108257235091)) (lf 34638576148511) (lf 136905641205973) (lf 136354475524126)) (node (lf 1368227) (lf 131405532717199) (lf 3178801) (lf 16644964428)) (node (lf 59926672416811) (lf 1007709) (lf 15033983004) (lf 8707601870102859120652))) (node (node (node (lf 10268778631) (lf 1062942981286101034) (lf 10268778631) (lf 10268778631)) (lf 105015642742935) (lf 136904835670185) (lf 131952938418204)) (node (node (lf 12282159251) (lf 7231970447087142141994) (lf 12282159251) (lf 12282159251)) (lf 565315) (lf 2056435) (lf 131952938434604)) (node (lf 819747502366670982) (lf 16175079633) (lf 3522881) (lf 116008409235476)) (node (lf 59927477723149) (lf 1810645) (lf 16107724846) (lf 666610813397794830))) (node (node (node (lf 42334217805837) (lf 8560054952304818077732) (lf 42334217805837) (lf 42334217805837)) (lf 105016045559987) (lf 1639370194458083372) (lf 123159530078236)) (node (node (lf 3959660571) (lf 936852081955274800) (lf 3959660571) (lf 3959660571)) (lf 5302198343) (lf 3293443) (lf 136354475638828)) (node (lf 57727649128485) (lf 729111) (lf 3490139) (lf 747672308155727880)) (node (lf 34637904994319) (lf 1925351) (lf 123159530987604) (lf 8781496933888400261134)))) (node (node (node (node (lf 1335443) (lf 1071938082557001748) (lf 1335443) (lf 1335443)) (lf 8929061901273685835922) (lf 16443547845) (lf 131951596257304)) (node (node (lf 14027071625) (lf 8707709969688055742500) (lf 14027071625) (lf 14027071625)) (lf 12685099180) (lf 132507124990184) (lf 1116994972772941854)) (node (node (lf 8191210140627843072142) (lf 8781713131959281877052) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5302231115) (lf 3490079) (lf 1008922877246472250)) (node (lf 102815948431499) (lf 5973385241) (lf 107212584484888) (lf 6936642381429482881036))) (node (node (node (lf 13221666949) (lf 8781532965983954173972) (lf 13221666949) (lf 13221666949)) (lf 7852236837) (lf 1621353597059760168) (lf 136355549216792)) (node (node (lf 116558434312338) (lf 8707709970787567370278) (lf 116558434312338) (lf 116558434312338)) (lf 105015911309471) (lf 16712130803) (lf 1080958479843557416)) (node (lf 3020234789) (lf 8781650092566125265038) (lf 3522869) (lf 136355549659214)) (node (lf 33538124898317) (lf 1810635) (lf 123158389833758) (lf 765688906225369100))) (node (node (node (lf 13490135177) (lf 97867272749106) (lf 13490135177) (lf 13490135177)) (lf 1107989974220062870) (lf 7449960491) (lf 16643375132)) (node (node (lf 1253401) (lf 8781496949281563050026) (lf 1253401) (lf 1253401)) (lf 1663171) (lf 16846250171) (lf 1080966176693501996)) (node (lf 1384489) (lf 1728707) (lf 3342663) (lf 950363985986175012)) (node (lf 130303739125901) (lf 1013431976714764496) (lf 131954483052598) (lf 936836692953399310))) (node (node (node (lf 1171471) (lf 90163711967268) (lf 1171471) (lf 1171471)) (lf 105015911276715) (lf 16175177901) (lf 16644833308)) (node (node (lf 12550660251) (lf 1071961172301299760) (lf 12550660251) (lf 12550660251)) (lf 15503843527) (lf 3293449) (lf 15033008174)) (node (lf 31339370061833) (lf 1777875) (lf 3211625) (lf 765686706665242632)) (node (lf 61026049777679) (lf 1925315) (lf 16107962563) (lf 1062937482922655764))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6936714443421567451156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3288719401) (lf 7315693637) (lf 131951596109848)) (node (node (lf 13892837519) (lf 1098968476816900132) (lf 13892837519) (lf 13892837519)) (lf 9224227823600260169882) (lf 7449731119) (lf 1008900885134540830)) (node (node (lf 10478164998020038606868) (lf 855787287454646328) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 57729259970569) (lf 3408153) (lf 1008908583326662710)) (node (lf 128104447402149) (lf 2023635) (lf 3244397) (lf 1044909887320358920))) (node (node (node (lf 4630585349) (lf 882786895388934164) (lf 4630585349) (lf 4630585349)) (lf 4094058517) (lf 7449927719) (lf 1080973871932833816)) (node (node (lf 12013707411) (lf 6936741474914936373286) (lf 12013707411) (lf 12013707411)) (lf 4228309039) (lf 16443662515) (lf 131951999156254)) (node (lf 15100813465) (lf 59928551710789) (lf 3162407) (lf 1080980472223924296)) (node (lf 1053936882281627786) (lf 14564368537) (lf 123156242300952) (lf 87970325856268))) (node (node (node (lf 4765048839) (lf 882795697656070180) (lf 4765048839) (lf 4765048839)) (lf 1499191) (lf 132506789404841) (lf 136350045290524)) (node (node (lf 3691192343) (lf 936842186350526506) (lf 3691192343) (lf 3691192343)) (lf 516157) (lf 1121531563521933528) (lf 1008916278968647720)) (node (lf 1026913085091496068) (lf 14027448521) (lf 3391803) (lf 1004392886252634124)) (node (lf 59926672416805) (lf 2056347) (lf 819747502097350696) (lf 846753699786522636))) (node (node (node (lf 2885787659) (lf 1062952876890751036) (lf 2885787659) (lf 2885787659)) (lf 3825655833) (lf 16846282987) (lf 136351924568092)) (node (node (lf 7969714099905612644488) (lf 103358120001584) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97926681079912863791333380) (lf 137455329968316) (lf 123156845658156)) (node (lf 26940786663433) (lf 102762974726248130400632900) (lf 3391829) (lf 950363986925699122)) (node (lf 1062952877763674252) (lf 843877) (lf 15033983052) (lf 6936741461720796839950)))) (node (node (node (node (lf 1335429) (lf 765693304271880212) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 15906709733) (lf 1080950782188306456)) (node (node (lf 14026924173) (lf 846766893926121508) (lf 14026924173) (lf 14026924173)) (lf 4094124061) (lf 131957436268750) (lf 131951998910494)) (node (node (lf 1288063580369010710) (lf 1062952873400696888) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 128106595131529) (lf 3391773) (lf 1008919578443104310)) (node (lf 127554691580068) (lf 1826967) (lf 3449251) (lf 7674692286165279014920))) (node (node (node (lf 10000343173) (lf 7231970434992514236436) (lf 10000343173) (lf 10000343173)) (lf 4094107685) (lf 15638257831) (lf 136349643014168)) (node (node (lf 46731190542357) (lf 1071947978161651750) (lf 46731190542357) (lf 46731190542357)) (lf 516143) (lf 16443662549) (lf 1080980469405351966)) (node (lf 352291) (lf 59928551661581) (lf 3359023) (lf 136353669611596)) (node (lf 26941055131685) (lf 16711885001) (lf 13086605340) (lf 6567779557548658819084))) (node (node (node (lf 1122313) (lf 846768000148668454) (lf 1122313) (lf 1122313)) (lf 93696104703966975552176150) (lf 136905372803273) (lf 136350716461084)) (node (node (lf 10268893319) (lf 8707664936990316838954) (lf 10268893319) (lf 10268893319)) (lf 499761) (lf 136905708339416) (lf 136354475606056)) (node (lf 88859811084653856798556166) (lf 132506252353737) (lf 3408193) (lf 950363984375562252)) (node (lf 33538124849165) (lf 6241755165) (lf 116561319460910) (lf 1062926485121597452))) (node (node (node (lf 13624500363) (lf 765702100364902436) (lf 13624500363) (lf 13624500363)) (lf 1531963) (lf 15772246187) (lf 15033008156)) (node (node (lf 2080612379) (lf 134148203675696) (lf 2080612379) (lf 2080612379)) (lf 1026930679425286276) (lf 909375) (lf 1080980470344876076)) (node (lf 57727112241161) (lf 9003002018649834406084) (lf 3539287) (lf 6936615357632695353352)) (node (lf 61026184060971) (lf 1925349) (lf 131955221356622) (lf 7010609502809062080526)))) (node (node (node (node (lf 1597575) (lf 846758097833033748) (lf 1597575) (lf 1597575)) (lf 1089973376620322978) (lf 16443613413) (lf 1080958478769815576)) (node (node (lf 10805682313) (lf 7231970443788607258660) (lf 10805682313) (lf 10805682313)) (lf 499741) (lf 132507192107217) (lf 1080963976730689566)) (node (node (lf 8191075032088930599054) (lf 8781505966376422457404) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8560262138234951729288) (lf 3359007) (lf 136355549462582)) (node (lf 1400875) (lf 9076798002143725928598) (lf 3359103) (lf 6051198665889813790732))) (node (node (node (lf 11074117765) (lf 7231979442191768993812) (lf 11074117765) (lf 11074117765)) (lf 7852204069) (lf 15503777959) (lf 1117009266021662744)) (node (node (lf 117108257235077) (lf 7231970444888118886438) (lf 117108257235077) (lf 117108257235077)) (lf 4228341815) (lf 16443547861) (lf 136355549265950)) (node (lf 1400995) (lf 8781650092566125297862) (lf 3211569) (lf 1008922878588649550)) (node (lf 33538124898341) (lf 761883) (lf 16107724828) (lf 9002749775282748817420))) (node (node (node (lf 10268778629) (lf 10737877040) (lf 10268778629) (lf 10268778629)) (lf 135802505322663) (lf 9150666052579048063144) (lf 136350984929308)) (node (node (lf 10671546503) (lf 7674692304856976687146) (lf 10671546503) (lf 10671546503)) (lf 581699) (lf 2056427) (lf 136350984945708)) (node (lf 1035927981128999074) (lf 1080987069898670280) (lf 3547567) (lf 122606552743972)) (node (lf 95119232770189) (lf 1843423) (lf 16644595758) (lf 666610813934665742))) (node (node (node (lf 9887797112474035109892) (lf 8707628904894762926116) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 105016045559979) (lf 16175177963) (lf 131955623100444)) (node (node (lf 3959676955) (lf 1044938474622779440) (lf 3959676955) (lf 3959676955)) (lf 98531217785703672605851654) (lf 3326211) (lf 136355549380652)) (node (lf 31338833158153) (lf 679959) (lf 3318163) (lf 747672308692598792)) (node (lf 61026184060943) (lf 1990887) (lf 131955624009812) (lf 8781505941087655018510)))) (node (node (node (node (lf 1597587) (lf 801722101290909716) (lf 1597587) (lf 1597587)) (lf 4094107699) (lf 16443547813) (lf 1008906382290108440)) (node (node (lf 114358739894408) (lf 8781496945983028166692) (lf 114358739894408) (lf 114358739894408)) (lf 1564735) (lf 132507124990160) (lf 1008916278297559070)) (node (node (lf 8191210140077751713934) (lf 8707800059272789360708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15772278987) (lf 3178789) (lf 131956429242426)) (node (lf 129205167038635) (lf 5973286937) (lf 878288798956634136) (lf 7010429357724455305228))) (node (node (node (lf 13221798021) (lf 8707800032884510294036) (lf 13221798021) (lf 13221798021)) (lf 7852236821) (lf 13282128667113555558440) (lf 86864505847836)) (node (node (lf 116558232961156) (lf 8781496947082539794470) (lf 116558232961156) (lf 116558232961156)) (lf 12819316918) (lf 16712130791) (lf 1116987276862521384)) (node (lf 88255274378863047984037892) (lf 8781650092016033906830) (lf 3359031) (lf 131956429455444)) (node (lf 59927477723179) (lf 2056413) (lf 131954482855966) (lf 6936741460621285212172))) (node (node (node (lf 13490266249) (lf 103364830920760) (lf 13490266249) (lf 13490266249)) (lf 9076653868811560468630) (lf 16040960235) (lf 123157516566556)) (node (node (lf 10330428896601853558792) (lf 97860293378096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1613893) (lf 16443613405) (lf 1116994973712465964)) (node (lf 26940786663461) (lf 1990867) (lf 3408201) (lf 1004407181514620964)) (node (lf 130303739076749) (lf 8302034753247350751392) (lf 123158390063162) (lf 1071944681774759950))) (node (node (node (lf 43433863667727) (lf 846766893926055972) (lf 43433863667727) (lf 43433863667727)) (lf 105015911211163) (lf 15906676909) (lf 16644964380)) (node (node (lf 12550627475) (lf 855781789896474674) (lf 12550627475) (lf 12550627475)) (lf 8486430125394151096454) (lf 3244301) (lf 123159530078254)) (node (lf 57728186064937) (lf 1827033) (lf 3228009) (lf 6936741458422261956616)) (node (lf 91276186993368266130636814) (lf 1925283) (lf 16644833443) (lf 6272631656766815633428))))) (node (node (node (node (node (lf 1106053) (lf 8707601874500905631764) (lf 1106053) (lf 1106053)) (lf 3288703017) (lf 7315693605) (lf 136349642620952)) (node (node (lf 927828394254614662) (lf 801730897383931940) (lf 927828394254614662) (lf 927828394254614662)) (lf 1548349) (lf 132507192090831) (lf 1080958479172468766)) (node (node (lf 10478164998020038606860) (lf 882808885621522488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 57729796874249) (lf 3424537) (lf 1008916279908171830)) (node (lf 128104447402121) (lf 1728663) (lf 3342701) (lf 846751500763332616))) (node (node (node (lf 4630618117) (lf 1062930883168108564) (lf 4630618117) (lf 4630618117)) (lf 3422855189) (lf 6912794663) (lf 1117002668951797784)) (node (node (lf 7748434236364146507923) (lf 91263223595046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228309023) (lf 9224480056519836713138) (lf 136350045667358)) (node (lf 123156108132504) (lf 42336231399437) (lf 3211559) (lf 136354475868232)) (node (lf 8633913990596238000266) (lf 15101272265) (lf 123158389784600) (lf 1062937482385784844))) (node (node (node (lf 11208302727) (lf 1062939682751217700) (lf 11208302727) (lf 11208302727)) (lf 93694038668630720082395158) (lf 136904835915945) (lf 774711497837576220)) (node (node (lf 3691241495) (lf 1044928579018031146) (lf 3691241495) (lf 3691241495)) (lf 516153) (lf 136905708437736) (lf 123156577222696)) (node (lf 1026915284114751620) (lf 132506252353743) (lf 3506491) (lf 122604942131212)) (node (lf 33538393350157) (lf 9224371956932425629850) (lf 123158389915688) (lf 1062926485121531916))) (node (node (node (lf 2885804043) (lf 6936723459416915230756) (lf 2885804043) (lf 2885804043)) (lf 466985) (lf 16040943819) (lf 123158724673564)) (node (node (lf 972865490711134356) (lf 104457765847088) (lf 972865490711134356) (lf 972865490711134356)) (lf 125908377215173) (lf 137455329837244) (lf 131952938680364)) (node (lf 57727649128487) (lf 102762089264516544363790356) (lf 3424597) (lf 116011227922488)) (node (lf 1062952877763625100) (lf 876647) (lf 16107724876) (lf 846754799298150414)))) (node (node (node (node (lf 1597573) (lf 8707628896098669903892) (lf 1597573) (lf 1597573)) (lf 102816619585683) (lf 16443580645) (lf 1116979579207270424)) (node (node (lf 10805698697) (lf 855774093315080228) (lf 10805698697) (lf 10805698697)) (lf 4094124061) (lf 131957436235982) (lf 136350045421598)) (node (node (lf 1288063580369010702) (lf 1071960072789655608) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 8560262142083443769540) (lf 3440925) (lf 1008922876978036790)) (node (lf 1044928033423917192) (lf 2023623) (lf 3187075) (lf 8560136001704948105224))) (node (node (node (lf 11074084997) (lf 8707709960891962720276) (lf 11074084997) (lf 11074084997)) (lf 4094107669) (lf 16040911047) (lf 1008919576429838360)) (node (node (lf 5704458261) (lf 846767993437749286) (lf 5704458261) (lf 5704458261)) (lf 516127) (lf 16712114405) (lf 1117009266424315934)) (node (lf 417827) (lf 61028331806735) (lf 3440943) (lf 16107962444)) (node (lf 33538393350187) (lf 14564270233) (lf 13086851100) (lf 738667308461096972))) (node (node (node (lf 40134926082057) (lf 93469226172458) (lf 40134926082057) (lf 40134926082057)) (lf 93696104730989123407757334) (lf 136905372803241) (lf 94561087356956)) (node (node (lf 12282175639) (lf 846770192461004842) (lf 12282175639) (lf 12282175639)) (lf 466993) (lf 136905574121688) (lf 94563100639276)) (node (lf 127005875314855) (lf 15101206729) (lf 3440961) (lf 1004407179904008204)) (node (lf 59927477723173) (lf 15101305045) (lf 15033720878) (lf 1098955282677432332))) (node (node (node (lf 7453250302387237781643) (lf 6936741473815424745508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 94905178124558541550665754) (lf 1639370194860933164) (lf 16106749980)) (node (node (lf 1946378259) (lf 855787287454646320) (lf 1946378259) (lf 1946378259)) (lf 8412670170696942895236) (lf 1720442135784570942) (lf 1117009267363840044)) (node (lf 31339370061861) (lf 8117540287063797563540) (lf 3359067) (lf 846764700003172360)) (node (lf 26941189316623) (lf 1990885) (lf 136353267867726) (lf 7231970431693979353102)))) (node (node (node (node (lf 1204363) (lf 855765297221992468) (lf 1204363) (lf 1204363)) (lf 1089971177395601554) (lf 15906676933) (lf 1116987275788779544)) (node (node (lf 14026907785) (lf 7674692301558441803812) (lf 14026907785) (lf 14026907785)) (lf 4094009373) (lf 132507192074449) (lf 1116992773749653534)) (node (node (lf 8191210140627843104918) (lf 8707746011679214305340) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560262142083443769480) (lf 3408159) (lf 1008916280176607290)) (node (lf 32438747504683) (lf 1777753) (lf 3383707) (lf 666609713886167052))) (node (node (node (lf 13221601413) (lf 7674701299961603538964) (lf 13221601413) (lf 13221601413)) (lf 7852204053) (lf 9076870068535266164902) (lf 131956428963864)) (node (node (lf 83572884127876) (lf 7674692302657953431590) (lf 83572884127876) (lf 83572884127876)) (lf 34638576082975) (lf 1117027414004498644) (lf 7822194198753371848744)) (node (lf 1466531) (lf 8191291231262545068174) (lf 3244337) (lf 131956429406286)) (node (lf 24741897609229) (lf 1007643) (lf 16644595740) (lf 6936723446222775697420))) (node (node (node (lf 11342520453) (lf 103364830920752) (lf 11342520453) (lf 11342520453)) (lf 1107989974220161174) (lf 7449976939) (lf 15032762396)) (node (node (lf 12282224791) (lf 8560136020396645777450) (lf 12282224791) (lf 12282224791)) (lf 1614019) (lf 2056379) (lf 1008906383632285740)) (node (lf 1035920284480454790) (lf 696403) (lf 3195205) (lf 950362886474530852)) (node (lf 130303739125925) (lf 1827023) (lf 123158390030390) (lf 6936642382528994508814))) (node (node (node (lf 9887797121271134789636) (lf 9002776810074652622884) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 103916399648939) (lf 15906726061) (lf 136353669611548)) (node (node (lf 10671579283) (lf 1062952873400696880) (lf 10671579283) (lf 10671579283)) (lf 13893181639) (lf 3350935) (lf 123157516566574)) (node (lf 57728185999397) (lf 974871) (lf 3514795) (lf 6936723444023752441864)) (node (lf 25841409253391) (lf 1892547) (lf 136353670520916) (lf 738678309751390228)))) (node (node (node (node (lf 7158066364012550996100) (lf 9002812830075578630164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3825623077) (lf 15369543845) (lf 1080963976328036376)) (node (node (lf 114359947870344) (lf 9002857874867945439268) (lf 114359947870344) (lf 114359947870344)) (lf 4228341807) (lf 132507124957392) (lf 1080973872335487006)) (node (node (lf 10805829785) (lf 9003074071839315427408) (lf 10805829785) (lf 10805829785)) (lf 15772246155) (lf 3195173) (lf 136354475753530)) (node (lf 129205167022219) (lf 15101272277) (lf 878301993096364056) (lf 8707529812508821061644))) (node (node (node (lf 1006706695) (lf 90170691289124) (lf 1006706695) (lf 1006706695)) (lf 7852040213) (lf 1621353597059530792) (lf 819741997224149020)) (node (node (lf 116558434312324) (lf 801734195516145706) (lf 116558434312324) (lf 116558434312324)) (lf 105015844192414) (lf 16712130743) (lf 123156576976936)) (node (lf 95119098552453) (lf 44535523156041) (lf 3408183) (lf 136354475966548)) (node (lf 59926403964941) (lf 1810587) (lf 136352529367070) (lf 8707628891700623392780))) (node (node (node (lf 110512261243017) (lf 104464342564920) (lf 110512261243017) (lf 110512261243017)) (lf 466999) (lf 16846266603) (lf 131953609588764)) (node (node (lf 10330573028832560988180) (lf 846774590507466800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 46734412161093) (lf 16443613373) (lf 1008916279237083180)) (node (lf 22542605918217) (lf 1728659) (lf 3359055) (lf 116011093688368)) (node (lf 846771849111306380) (lf 1013431976714764448) (lf 136352529596474) (lf 6936714440123032567822))) (node (node (node (lf 9961593105863866925062) (lf 936838887815643172) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 138001528610987) (lf 1080994218402152620) (lf 6346436652957855711262)) (node (node (lf 12550627467) (lf 1062947375842525234) (lf 12550627467) (lf 12550627467)) (lf 1646665) (lf 3326221) (lf 136353669611566)) (node (lf 57727649128457) (lf 1777863) (lf 3309929) (lf 74770549178376)) (node (lf 91277957943850287122169894) (lf 1990851) (lf 16644833475) (lf 738671705970737172))))))
set_option maxRecDepth 524288 in
private def p13911 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3b426b85c10de6253c309826b0186258428a85970a06142c4b7839707361bac1ac84b10dca0f341b8496181da25824b7c96f01be1bac0548979874607fa4a7c1fd0de60ec40768295115a253c25887830dd60dcc1e581050a1a164c28b8961855e04324a7c3b1115a0a544a786bb0dad253e4be88fb879a1b923c1c4a909621bac1e589868ec70ec426444f3800a15d4279452f8186037a1b8c3d309ce0dc414380a9020907f60fe83d507a214bc3b183a907b60d4c343476383fa14bc34445698aee15a22ccc3d507560f7e09283de81c70f54071455f8b2e157a297c5c104ce048c1e883d50d7a17042978854853b04d44b040e38246262206ec0e306e60372141c3d107aa04844da41fd8d0a07f437980fb07b20a1c2e082670b961664309829d129e270c49580d7097e0214041808f0da21ba410282ad090a1e0c3b188fb009e123414183ad0dbd253e2e086130dae0aa43f0429d853a0aec36b87e18da212e4062814b054a093c4db854a8b330f643f0859887670edc1d98104915b02a405881ff0dd51f862e0826701f60a1c14e82bb0dae1b44102814b054a152c2cb852d01960f6408f811500f6021410084850dd107fe1ac81fe854b081415282d08da7047c495458d87060e4c2644589897a110c2624541872a131422682fc8a7b228c3f081f911590a0e1ca842f09220bf4233844d09c21312140c0ab132107f60fe868483ff12c44a741fd8a7a07f437984d701f60a0c14081371386083c0ff80d7097e096a297c2050da507fe035804912c625b41fb801e83fb135c07d853d05060654140820b0b821b5c13182a90972162430980c5049615042c6852f0da20aa41ec8205029607fc0fe8481090a01ec37886e9023a0e4419d453d8b820a7415d86d70da2098c25c82050296162430980c5049e14f42cb854b052a0b42455c39b12dd16262e086d1040a03ec06585c10dae1b440a585c9023e16223b9c8ab03021dca425c3d90b33047c4bc458987b20454425804902a514c610085990b1214c24e2c9a101bd270e1ec80d701f604724e0c0f3051e02ac08249bf895a10024dec15704b124ae1ec892a887f016c21f49bb87aa1af24dcc05500a6007a2a2c0f5049609be137853f8a7e164c2a249b78b2e14f24dac3ab07bd0d361ea834d074e0f6a2a9c5550aa525fe1c7831492df02b406f493987aa25fa35ec35307c117062e086bc8ac308342b0433b86960cea35dc4bf09911ae622484010c8f11d426a84e28b870d644b745c18c8e131c2e085c30d721aec1e883d50752112422183db0992126425d893909c526ce2c685408a0f163428349b1897a12ec20049af86a60f6a4cfc99f021926b60fc88f893570d641b849a986b20db24d3c0f3051a04124d2c0df134704144d0c9810a0925ee07680c312f604324cfc93701bd26760588986932702b44c3c357130d26361d880e6930b0ec44c246b78aee1444082467f81f2020408a46478c8e264c33f84b10d6e0a544c6499187360d5c4c845518aee15424cdc3ad089a13322cac5970b29264e4c983d913121ae2495c2bb01ae24aa4ccc3d51311265e17b83168acb0a8407a810c8abb15942c9855c932b02c408245678b1a159a4c6c2af1319264e09186b893230da406f898f8aca164c282498d87960d5c25480ed01620414286850f0b26163428b8567021a0dcc1b4498b8aca164c28b4989875225fa4c3c3690ace16342878104930b033c0734983895612bc20049818b2614324bfc3d107bd25f6076892f12f7041428a85970a1525e6065892a827b0e8c2644029805204f24a4c069129110d621a8433072925de234848a92eb00cc03c496b92d6147a27cc13709f12546218846912a205624b9c4630345259e09b89668427029409b821292e310a42454219826e08624b7c3cf06e1162e03581a48afb149428e45098856100210dc13707e60fe40ac8013043513e6008801702b20fd410d44cf88ae11ba1b5c03b06d5131e2638381099d13ae2c5857c81fb03fc07e801e89cb13e428443bd89ca0ef4275404b80960e52178c2d705e125b6024815692d7164429a4969883a0506098814092cf02944a6458787f2122a27bc4f70b0d14962c785248a5304c401e841f028913c6278852888bf117c23083c692cb14942c785328a5716442954963800e00240ab83f30349258623181a4828f04c4004814692bf10744adc13112b52576098814692b700d40a3495985ae00f420f82ec92af0b5c01e841f05e1255609884130281254e231847e92a300440d2494f87a60dc22acc4fd0b1615624a6c4a50431252e2c285218b1614824a4c4690349251e2cb8514928b105c2714943894a12da4a0c2690c4d24fe035846303511d3e218845d09211d363a6874f072924f626d84d908010c6607c801e86270c641bf831286d70b5c1b5841b05e1119e2338465078d11061d780e8887f0ebc07543e588820f9421f410387960d9c081893b8ace1634287493989aa10023b9c7730efe05ac3c2448f88d206a2246c48f07e6123249bc5150b2e140a49ac3b101d51586079828f04dd155e23683c686830c0c17283410aae16442b0493388b211ba498c9310cc20a2c3284931851a0a5c36c492f81da249a496c47708fa1002495c0fb022d24a61c7838100be0c52493c2a7124b031c0864923814a085a490c1290279) (ReplayFast.packedGroup 6 0x6b4444424d836606e443c412f919a22fc0e2886a825704ac097888b046e2002097c2350466207a095c901103a08fc443411b88320502084c0330179040608083b5021104661e98479096a138a06ac12b025e0932068c9a9135600ec05b408181a20204068811b0232035418c49e3806a278a4f9c3f9096d0c4e02e831281a303dc06881168b2f03dc2cb457f83e213ba27dc4fb0afd27164e289c08fbb12143ee42818796031414049f188f60ef2465c3f908fd15a61b4856904811f263e481b711950c4e2288351062527be23d81e693d327a44f889ef118607343dc49f1835a070c0e087bc93df06d40db87c493d327a443e87ab037621a24f4c9e90f52071c43749ed835a07140e088d893d706d40dc88f693d306c40d787b08f8306b40e187c093cf10744ae499f8186267a4f2c3c906d1275620789d493c710640ee895c93c3021408a40df818a037a4efc2df06e127760ed829c93b7093c0fd84ee93b3067420045698ad214e229fc0c5056b083415a84b90ac214fc125452b8a5614d2240c481093502fe2888546817702fc00580ba93af0eb4226830e93171524285410d821a262c1b449d5881a0ef24e9c4690349274603481a4939f0b6c1e342b781ea0adc08749cd882a117420049c98dd60e6c30949c3935626a427180b5137b105c17649b581da043217ec2fd0729268e20d82e8933b11e417649938cfe15ca4c8c39301cd25ce01b841b05dd0cc6179833092db0ec44b1c44f0999084610884a68897112c2004951819603aa4a6c2b301ea24924a4c03705d915ee22784c6862b160c18a455d931e03722adc55b0af50d962ae836481b3154427340d381b2034a41cc3a907b51b761cf89388db70b7c41c46b987520f8a2cbc0d1014d13ce1e680ad11560b7c2bc43e989e60fa22c9c3a707b5164620882ec883f0f3c1cf83da807b00f420f895c86630c6c198458f89620e8c26389a91356112c2c04583871e13322c0c03b05d915e64c7837085ef0bdc187457785ee0c42069c0d3003d15d622186b88ae70e9436d42e786b20b9a1a0c2d3068115c61e5899c88170f2c4c9410386ae040a11ec23d0db90cee1eb833a8053102c01444cf8806133a2b7c13512e5155609a8950833304d44b1414d82560532096c12d03310b9616982e486d30d5c1b4436586ae0d9229dc5550a750ee62bb83b88a2315dc288451f8b22147a2adc5910b0513d62c984f48a93165c2ad45438b2e150a296c5970a590bd62a482f48adb15242c044fb8aea13ea280c58f0a010fa62bc83e8877315cc1dc455b8ade0ee227ac57107710de62b6837885eb156c17a400589ea0012373c3b10dcd162e09a858a928704cc4b6493f826a252249bc135127d24c620e8942924704dc4a6448f826a123a0a2c13102890ba616b82e885df0b5c17744a786ba129a053c35f014d050e098814282b304cc0ac41a1826a06821f0c3d507c10f761ea83dc87b70f541ed41578266055a0aac13302a9054e099815286df0d641b7432185b60c82175c2d705d50bb616b82ec866f0f5c19b43e387aa0f8a17ec2d905f906a609a81a8834704d40d141a7826a069a0d2c13503490ce61eb8338866b0f5c19a433d87ae0cf210bc137042d085609b821491f704dc49148ad819e24d208dc3d9023504561ec8114822f0f6408b411987b204623f0c2bb13851e0e26484c70b1212ec35c411d87b20472370c3ad089a131236ec237047e223236dc0e701d602cc4dc467f87b219fa2e0c2bb01ae095a298c0cf01d102060408083003d0f7e4d180dc83fb048449540f9879602b44d340e181f207f42e083df0dea03841d183a90a6103862e0826707be17040fe80f90db61bc41e883d507b624e430a8123069e1a1c07086e087bf0f7c1d8893687bf03e41ef86f08aa31354269840081f31b7407c83b107460ea42e081fd0a630eb4298436786ae02b44d3893b06cd14c636f86d90dd6184c0ffc04f04d6273207cc6dd03fa17040ff844d069a03e413386130db224c407985310dae12fc26284b1115a1bac1cd87828a630a8c1a687e08a1b11e44e441ff81f214c436e85c1129e099c36f8613009e273437581ff0152037428285930a1a23ec4d3453183fa253c36c40f98b82099c0fe86dd136a0a3415180f91321146e28d855105a103e60fe86dd136a0a0c15184d1023e172c2e480f90dd2032c2e086d1040a121429884bf126a1334264898500a6110c4b389bc8a631b441ec82bd0dae046c25c814b00f614c427749b592c21b624c8c2c10536241236ec1fd0b821b744da46e3934e25bc16846dd8dba0e9c37945138aaa144a36ec9370dba1bcc1cf89910c2e1b8c377804f139b0f2c05680dd1342269a49bc3ab0de503861ce804f0186038449b856493970f4435e49c988ea10021a6c3d10699271e19f86e4936b253c37942a584c60a924c4c3a9129f0f444d746e7897e13322b0c4d1056a158207cc11f01960f64042811501ee03e44dc89348d7b0f5409186bc86e30d5c1b341fd83fa0dc41e8894f13120ea44d786e6934b0e744d246e7855e185437383cd052a0db6055897a85cf0db4173847e93131bd41b883d1131226be1ea89ae932309ac30b498986e20e7c4a781fd055e0a5430b86ef130f02ac1e5897a92df26042a6496187aa04944c4494f86e214561d583df87a20f541ef437183fa)) (q (ReplayFast.packedGroup 6 0x12c446384e3007626f22afc7150c3e197c055865f0e2a187c2af86950e160f344c5855c8abf1c4409186d08663158c2af8330933f0f2c4fb498b852a197a481c3cb06ae03cc07c84d113150f6e1e983c6816b0eac1e883db0962231c4bc80b50b22131a38ac71512c21c42437c947136921a6065811f08a90f8e09283e28dab081416846d193321c52367c41109890326064898c8d070eb418b464f88f6222a08ac26b015a013e02781148c23087c4814027860a009a215c1bf10d10bd6368842b0c22049417a442b8da2193c17a81230d0610ac1e686ce88570a54055855c85eb266436a423d847a27b417a88c2847b21f444d81b310dd04361cd80c301da02c41b6899f0462043211dc3a307a610aa11cc23b047a08e24cac3cb132922b625f8256805b2614456802d017926fe05e80e8924b004c491429181e60a440cb442b89ce131c264842b0aa1222e26b829909d1216e05582691389146e12f851b1249212620684c687c70eac1f1484583ae2512401c85702ba21322c9c8f1112a057445a455d855e25ea06fc26501bd0d3e1a78592813f02141a5809e87231fe4109885a822b157412840cd86920e42041c0cd023e020c08a47f7805e104e2098144896f0d7c1ac80bc813f032c33f8115013e03dc4dc443587a604644df84e2839b073421a422b897a12ec2008983096d073e401822b112507360e781cd0382070c3e841cd839e1f1c0e6888a839f073c0e881c50f8910d621a87f70f56074c44547f7839227ea21ac8830f66071c44d436390921fdc1b1884485fb10d417e424f8972093a235c46b03450f0e05180b6872302141e1812307760efc19b8391022920a60eb883c84772084414823b10051ade07986b68d730d4c35c446d88da0692466c0ad133d0f7606784bf07b913e612f82d08787048c1e1421189820842128c3991199086e128827b09f2086c0d445418b1215022c1c3d3138513ce1cd84f2868300941a0441b874612c435d430d86fe160a177c449099500c6186803105de106c26549fb83961ec24fcc27304b5273e22781928897112c0c944b78892131a1adc35b139d0ffe06789aa87e30fc41ff84b68677026425042fb85f60cea4fbc0ad06d127d6006801b016d041e148810693e70b7c2f249eb83a221623eec0cf057d18ae16f862a84bb021c248807d0fb9044606382a7022104de09b813304b926ee1e889ba93cb03b4055899e93bf12b4108404182ca01024eec0390bb5275e14b8107879a01cc08349ab8582095a198c33f066113f61a884a089e313c427e45c388da0c821cfc39f0b85264618d836492cb1c0410186f08d971c0410286ca92bb0aac15386f6922300d42ed4239922208e4449491f88620642261c3f707fe130c1ca48cb87ee0b641fd82db12c90bae17582e912b200c42088192903f207c1744219814a08621f7c3ef11950896472822511b916461858590923b0d241904459883611621bec37d078d20f620c895c8bb710740a245d98bb2176c00f43a187da27ca0cbc19704e10b9e1d082e68a73247c41e836312390e5616c835b072913d629c89e487030e044c843dd826e04cc12c436586ae0f2427a430986ca0c221e1c34907ba0dfc1c1833707860452466c3c913bd21ae0b388cc849308dc12442f5835a27aa16ac2d505e904a6034886a805304a4014436f873e0dba41cc3d11071115607d811481d7047c06580eb0cfe26e21e7c90d0f960cb448343a7867a0d52188c39f079e26a2187c2db07f60b641fb83491355017616b82d907ee0fc41d3834f061e0c4402e845493a70e642fb49ab89160cd24bec12b1052087c404496589160cf21e2c3c509d11da61a8876891a709f41e348d1900223440e288c0900306b40dc88ea821b0f2c08647ef91e21fbc0f588d28ed30b5c16c805b075e0c423b0c2d705b2275a3aec3b106b60b6425f80cf0729043605880ed02190d0e14a80b1079625f217bc34305ed0dbe1e7836e8897111c225440b8736102a3acc42908ca10023aac06b13a50bc601b841705e11d4603e84850ea11d3603489dc8e970fcc0d24747806a200222cc03705e1068603481a0871b0e341be845901cd0e263ae838907160e341be87690e991d163aa87470e9607043a247558ec21d540e387588ec3070c0e68760928b104c0c48143805e050a23fc3f308fd1da60e8876880cb06c40324459812a03a2096c459025924060248152808f011c0ab4691808e10962168156829b0abc15482a30d210106020814c8087010c0fd814d884a0532470c4690862124244fc3d708d210a4248448f80d6123a2acc43112850b961d884cc849308bc119889e848f09241bb824680eb0eb41d88060804f009c172855900e9116e011892080cb019422d81ed041214ac09648cd8086108c0f7820912ca053229fc2610a7d085e2528216918f0e8c1e984b1135122fe24482fb06690c36186841100620bba450c3a500aa02d4072488b8f8a21f40e888f69103068c0d4806903cd0bb60188411061a0bb2439c4630832075c23f486b83aa00d403c481f882e106c1de481d903a235c44c81ad11e9207640e81af038221ca40ec881036a231a0b0c16102ce21f2400c41902851ade1478570896b0f4c25a8945135114e62b5853b04850ed63da88a10396221218cc4690345093612086b70a7104be097824d11c2) (q (ReplayFast.packedGroup 6 0xd9601480c1122d09fe13f88d286b71304284434d8a220d3443d81b110d90d360e181b711810cfe17489a30d9d0bf62e885d30baa0bf400a430f88061084267855b08790ae612f87a2856b0e6c32f40678366019a135c39b133d073626c81cc84c7232c00a425d861e00520eec1dd0e8d01b603685c2848301b42364211802a15020f3c3a50b05073626089de82d712f421682e4825b1364108410d839a079c02f40c1880e2482033c1eb00ce04b205bc1c503961e82043c087016e1dcc0be817b0ef102de0438775114e05fc4584087810e02dc0b281670f1102de043877f02da23a2043c16302d605a43c2407d880e116a02ec07d0556043a00cc3d306b5005605b801500ba1944060401580ba03041ea80150eba0abc4c485ed0b5216d42f383cd0219005602e80c1001e007400c8015010e176442986170b3d07f6076810e8257017c092c3d10c9d021e02e80870b5a0b5c46383430b99021e2f5807d002a0fdc00c80b7010e17ac1fd849105860902060c0c1016e16ec2f583fb00320fdc00a825d0ba103062d980b70b7601742f583fb00320fdc00a81270182175c3ae85d1010e12443a840c1816e16ec02e83430bdd02de02e80b7133202dc2f580c100ba04941fd83f7002a177449585d70ba212440ac84850b6604ac2d3838b0b8e098c0a588b2816f01740928123023e169c2d980b70bae04ae13280c50bde13cc2f086150bf502de09185b3023e169c2f5805d05ae003c1fd801d07ee163c1d183ad016e174424885e101561214095883a824b049409185e4824b26642f240df815a037a02ec26b0bd203042ef85eb0bfe0f541d5805d0bc60cfc09285bf019607f42614125824a17ac06085df0baa0ad400c80150216021c3ed83530c0101763b4805c856b01ec03e88690b7d09ae2f585ff0b6e17a4300826b067e0ad2135c71506a609ac15ac34d0bc509ae2d582d7001e00742fb80b9015a1b6a120c48505721fd2113c8d5118a07044384121823e032c21f40c1818217fc09080c1069a1802095c9f30be5048606086010182048409585b706a60f8c20f85e9079a274c2d585f705be0d9a0e7c47b00bd04ae06085e2824303042ff40f5844e04ac1118229039d030616b826b02420dbc07a8241056a0d942cf88c70b96168c06085650512145c4c089950b350d964b08240856b17ac135812106de09044b080f505ae231c2d1894d09a2145c4c885a0848304841b7826b0bd6169c2f285ef09a20c6c07a83c906ca145c49385fb0bae12fc37387690ec610e42f084a90481048613585eb0b3a048426883d90eba175c2d980f30bca0c6c1e6856104be151c15a8375077116762d383850b510e5608f838a824304844cc436f84d616ec2ce88530b7909ae329836f07b209ac0608373018a16cc2eb858f072a0eb42f985e1079627cc1b3426b84d6194c1b785ee8bdb0b5c46385f484d7194c1b785b3051a03cc2058859095209ac26385c7089e17ea1b7c0db0752163c1b783850caa17d42da85ed0abd19561d4858f018a157a329c6170b7619464c485bc8c2f036c30b83a906de1944140894f0be919464a785b48c2f16cc14085ee8c2b0d443b045ef85ae231c2f945ed84ca21621b7c2d7001e007405b836e8b9712fc2e5435b89ae0d6a1cac3a3097e0e522f5c5ed0bd626242f7435b87b203ec1ad4227825625f411082271125172e1ea83a9072917260c487f68b1f12fc1ec80d70729162e22b840708de252c22d455788c6162a1e2c3bf078914463e187af035a1eea26ac44f0935098613080ab0ff1119e3b8816510cd0e2e06586d0868f113c25042f3897e258a08bc0cb057a045a02fc2f3068e017c1e886bd0de90e1609186b8868f038c02f42f385e60e141a38686870b0d1c02f83d112c20d3c3298615050203842c786ec868f262402f430984d202bc29742fd868e20e2179c05f0d120bcc377841f06a61bd2179c6f500be0d4c1f186550c2e0a061e580ad055e1574165851084df144416589868097012c17e424187320b7c19f82f3061104f6132828080bf1adc36b85cb0b920904379813d05521bac378826f12da15ec2278385071612ec115847504be194414a80b106861a1426a82bd01f6119c27086e500be207c36f82df120d119e1c5838508ce126a26ac4d5120a208c14d84e111f603ec142c55705091ade12086f30dce1bc4227826e8883129447d436b897a110c266405f872624a402f836b0881170625089cd093d0f0e0f684ee84831bcc09e89c90c261bac378865101c202b42bd84a9133e02ec2b58269052a1adc3fc853b05021b6409382410dae082c25f85c0827b1bcc46382d70b921e0c378405187a60d6446384b112f2131c09e82d7082200ec4fa838b097a12ec1e184010aa201423c1c3d3074612c43c1493584d21fe2466c265018a216607c89a1115507de45487e703ee230a429c1250d711446076839b119909be0708650848f09bc123428f8ac203cc14785470a222652427c11b12d20ef23d1c4b9018e0a9c14484d10a8b08342a2471586a6107a27dc9c70dbd014622f84e2807f00fc182805109f60f92388c41112911c2e3858711039606fc427471190a606c442c470b8f4a1e9c0d987a28da3016449a428b824624aa0cbc28b032d0c561d6831486630cc41284695852e080c168465f815a0dc230fc3d312f2) (ReplayFast.packedGroup 6 0x120c16a42538e1203dc37d41fb889a0eb43708317093e12ac21785c082430a6441040f9855a0a8c37c404b81f2258409080f910720f441d48361069e0d2402582c1099e157c25f833f058d012e41c89990692123404983a907a20d3c1ea8361017602c4267855f097e0cfc1988295058e13e43a987d31036012c12981fb0a7913e6101805f05321f5c0fa88308663186c140868c8243038c07cc701055a03e414a833102421ac2198c361066217ec2fc80a48663157c198828f0e390cc62af833104be12e414a82ad05a20f8c2a583b70b2a13bc242873707ef02144344331872a1b2a07cc63701f20a0435840f98c6e0e6c38082ad07960d8405d829504d203dc2af827f0e3a03cc26880f910b6142c4c083770a8616542a683f709dd09fe15d827e81ef09a414a80ad055a12e406f80c50a06141428389b70b2a26042a7824f076615fc27c40a581960f641d8811f01d6029407b89e0858f0a54058836101760cc415782c7106a18ac31243318d3e1a9419882df09da20d2267c3430c1a1a7c27986a487230aa427c42c781da0f2c082850f0a0e0e6c4bd82c70a5d04861a184cf0561020606583b112a2263402a800d057a0202052c0cb076212fc4c2802d02420d7c0528390899f133c2af40df8736037a279c0c504ca13ca2dfc29913e10d161a287308aef114427e43af823e097c42e434584a20dc439382dd075e016c1a285768b7b0c6c39c45178a2e26044eb87308b5b0b2c42a45ab84061bca2d4c4570c59167e093859e856b0f2c455898f0569168e3f389ad118516862d0885c83c3078448881e486eb06dc1ba45a1859e215a2cfc3610176161a2cec6210c4618a407984568b37097c30e458f86c202ec09385870c1202c412f87f88b0f02b449a4547840e0b42288c29505610cc635286a906621a7a158c0ed05610ff6440823c85632654158857087c726544c0854d09f10cc60588330872f0d0c30e42ab8c6a1bfc1fe86af05561d0439f83d1135e0e5c1f143fd8e82272c39f43e384d227921dac96f02010a5e14b805e85170a2c37e433982ba225a17cc2f90921041e0798106832f0f8c0cb431d84b20c740098156866b0ff400f431d87620dac4b68157008e001c4df42fb867a005213fc0ab04d2208a12ac2550e5109ce18e833884ab1cac4c4872c84a701b413f404b84a60954025422f88f601e2113c47b091d088e24482fa844300d420941b593060ef2084c547021106be117815d02be0cd20d6c227035e06d40d641af835e225a0cac221032a07141394221843e088c1da41cb8f2a14443ff41958f5a21e40e58888825f04bc0e882210329158623c88c7136200ec37089bc89831c2c02f44b7907a279c1de44ad8132210a247c007002201e219ac781036a1dea01fc8db03ea1f92012c025007d089616d8224835f089c0d7887e835b23540d688f283a7210c42881ad10ad072616c82db066a00520d8c1b100bd071e24781c70f8607243e641c783a6071c475448f91ca1f2c0e5890c88d7135c23543f19362133205bc0b700bd07060e0888d119e06b447241c187e223040e0886c87e306d40d7887a8783127421484a087430f4c26984ad09cd0d6e27d86e8845f08bc45281ad115108be0e081b51145089616c84c10029087605d822c81a710740a2818502620fc41d0893101a60d6c12c41b3843a06cc409421d844a06ce10e822f0365087640a821d102106f604e848f093906ee1e088bf0aa106ce11088de836306ec0d984b7036206f225bc1b311b2071c3df41b38392072c0d987bc832b12dc0ca85610ffd16060f788a4886b02ec4fa843487b70d641ed44c186960cda006c00d003602f20e8c58103a110d62a8843484570ec41b5898304561d8a215c013000e02f21b7c8dd110e071447f41d1898221ea05bc1d1016e211c0e187a683a320fc4f587a4836f0dbc0db41b988ba124c4b841b7836e06e40e8842a83731eac0dc87b88b0323442c045838f6a06c443b458190da06cc4484561896e06cc40344cf876212a435d4195832a06b4267455b819e22b22a3c017001601e22a0c443130514ae0e588908a2306c43fe423f847e204c0d6880c8a13244c411823f111d13660c28954899f1304119880b03722062260c801118112de407880b038a1ff223fc9dd0b92131a238c3f50b0d06de1b78883119206dc3e3439180960962120c295051219920d1c391108208a443040ff834a09040d180ff078d11b6236847111c6087c4424471846a088c43c446d91da21ec11488dc88b70c442c0839e88af0a540588995087f24ec128443987d611fa210c4ab094d104634586fd0dee0d0c32b4067836607ac033852b0411103e39f839b0c710ac6285837310dd091e158814b048d0fee1d183fb096613121fdc411081e26a21fbc27103da0b42072c9b901c90fb601c841283bf077c4f4805e847b078411e805e87c7150c2a543b98f0205b447a43ab87621aea1c5c1f504110df622b832d08e101060f8804086eb078c02f4033806612da0dfc37b06f906f60d787d0837706ec0df87b9037a1f120dfc1d3037e230a0ddc7c7119206ec47b436f86de070c0e581b110e90dbe1b787b3035a1efa1b7c1b3038a1ea2139c2350c2109261f583ed091508e6116827301e908c61808940845b08e41168249100a08d4419422d8472092411682311011)))) (q (q (ReplayFast.packedGroup 6 0x2ac134873d0dfa09541e6800d138201c4375850b040a11ec2a186c904e20d1c0f587f901261f5203dc07b009618c438d839501e60a3426886c904be083412386fc80f7012c29f871a809701ec025870f0da618c2025c0db017601ec387804b051501ee14a80ad055218c41ca83f710d21b2439a807b0dfa0a94102814b090a152c2968200815b0a5406d80bb04ca0aa412a80ab0dfa01cc09086ea80e701cc1da869480970ab413f401b92f2231c01d83d306b2012c00d80ad13e9012e4bc84b107a60d641ec80fb09ae012c27384e30532117c2b082e6815b032c08f867f07b203ec26b83f701060f1c19a8320813f032c040c11f132501b61ee875d0ae5017619b80148097135c30f400580ba1454002400d852202fc083400580ba0f441a78005001a189c036860f01da16a2006c05d07a20d3c002806d01020f2c1b080ad07360a0435a86a106a6003402582c10d360a341b3826908ae0b8405d83df068220da006c06d000a0a0435a80ad00ba049414b800d00bd01b602e80cd00da272c02e800505061c8439d87330c760c6c481406d80ba03ec09180cd07aa0f4426b893907c20dec1c181bf08aa19fc48e806d011a117c44584c0801b1a8400686a680bb001402e824107961c7c05880f309a20a8c04f86b3134e142c4a385430b2a043c4da827106ee13bc0fc8702813f001402e871f0e860d5c07984d1079602c44d3850b0a9217f42ff8703018a047c04f85bd0e61031602e80050e3e0a8c26880f3048202c41e589a70a16150c138859506c2103c31c885b04d20ddc1e1807080bb031400283cb01620a5415680d50d6603b414089950c72142c28789470ace01744da873906e60d1206ac005018a0ab414a80b106c2035415d86d3017620ac14c85ab102d035600280c5052a1c4c07b863901aa017c14c83af0e25035600280c501ee18e412f84b9055a0a54101869507c6152c1db859509de12141fb8738818b001438140b785520abc34b4081855a0abc347404b81da03cc34d404581da17f42ff81fd00ba01ec39c834b04461004243827280730b3c4824005809602044298004801b01cc0224005810200140258039001a0abc0768361052a0d0c15889950952142c1d589470a86165438289b503fa13441bb827109de07e4208403980960014040800d055e03b4058829506860ac44ca84a90a1626041d585bf128e153436b8709136a01cc22b837302061c1c16e844d0dc224a400e85470d8100360068039075612a425f899b016e1a0406780c5041626aa05bc4bf0762113c1ff84cb094a086405b4039801a1a641478692801b0d8401c815b001a12fc4cd83ab095201bc10580c587961a74058829504ce0e642b4406f87620dac06784bf06390036006803880b70e3c02d400d82b60f2c2dd85b9001a1a4c0588295045611d403784a9018a0b941c780d507321a7402dc05b06a21a0a06ac4b9052a02c41e583690ae2158c1db8595090213ba062c69306c2113434e839906d215ac2a980bd854a1042037c5bf098e038422686a300e6011434e4039807212fc4b6868080731a044b6839307620dac227836100b2064c0c880e9007202f4009815880ab09d413b825680a7014c047809500aa26e407e819f063e01ba05bc0590a61020602580050102262406280d5016e03144c48396818b26242cf4081809600141b08989024e02ec04084bf133602dc15780c5095215ec2df84c712aa11241748363046a08e428440c5855e144205bc98906c202ec09385870c1502062c782af04de0e5a006c2a9055e1a4a002c04b001a001200ec25f04ce1b02006c361016e047c06583b101ce25440068055017a007404040b786c221a41fb8015072a047c06583b101ce2544006847f011202441158475093a02dc23481e281030294040400580960e140024045887e0402002c04b008a001406280d5897e266c2ce40c5800a1884147861c80e30a343714005815a0a5400284a904d6102c2b580f30aa614ec27280f904d2090c06e82d1027201340b880d4800b00141b080bb00e211ec25f839b015a0f2c370857b018a035c4818367064a0c8c19382dd0ff614e404c879e81af1c5c08a86c280e30a5425f80ad07960a6c02f80710a1e159c13584a90dc20ef423c857b02820314402825102761b1206ac9cf0d85031638c872303fe1b1a038c9a7020201cc38c4005852a0e6c1e580050e121c14079890306ce115c18d82dd0e0e1c3422683ad05ed001646680050e310116025804506c2169c2d280bb01620a5403884bf05761f8449586190126021404782ad102e20dc31781fb1056080c14c84fa80e318a430e82a90b360a540588361017604843098073020226042a686950c3101161b0804b017602b402284bf01ae0aec3f0892b026e024c042808f011600540fd826901aa0a54090807100e6031206ac79705921e72062c2f506b60ab441b40718df609a41568121102e080c372404580960a541cd80ad04a600141348045095209ac27a856b0272144c080807100e61b5c14c89ee808b0e6c05683cb0b7e1b5c03981010a1e141c2b380dd06e2094402682dd0e0e11341d6897f0dc100161cd80ad07960d5c09e80c501be099425c82a909e60ad4281850509ca0de4169840905c626dc2ca89810496093c06a81050766128c022842701e203bc277800507d2) (q (ReplayFast.packedGroup 6 0x1de020849b0cf9010600085c9000202a402080770cde14a4325802102f602d203bc001093a0d444ac80a9059e00863e581c70f0e243c48683cf120e008403b840509fe13dc1be40b7905e1e6c196882c8083010422984510cf900de01b88bd03de1fca020c0a9000206144ac82cf0f0e1f2c0e3890f079e22bc010804109e201da05ac76b0f220cb43c540b183ca06c2056c37f067900e616480388157260c4d884cd06fe10da021c5a10116010a054c001025202a42d0808b007e1962054c49d00ff02642d0407982fe059445c406982c61e1a033c17b115d0136026878f02f6242a026c17f02fa1e1a021c7eb121a019c467403f807e07b40f587f28077235c48c80670fe10006000804300750006021887d00021e040ba88e480870004086804300d2226c026886702c222641768895012e127403c8896809b010c0348001009a22640be888c80d30004086817302ba01a445c88bb05da22d404b849d116e01e6194866e80d300040b7817312160136000815b0d21010e00080430ee205ec4464043800205c40b787868047119c0b8815d0eed000601180010f0200ee086809510ad000e04b87808003008c08680010076025442181c510c90006011810d0002000c3b8400180020434001c0950b41000602180230f1a1e443c9804d0eda07d419782090a6e14cc290850101820004001807e809b008c086808b0edd010e011810d0132025c3b7403b8ee207143c8403783e207d43f140238046126c02681930c95008e0868023093a08f4034803b11e621f447b8043035601e4337803700fb0ca447840438b1623e201dc10d016202a40d580ad0b160b3c4864023815602d401d81ab00fa21f447c802306ca14742928043011a1f9a03ec1ab016e023403e87f3113a07bc104802312d60d9203ec0410a4e149428f853300fa0e2c3ef40b79236226c02080230afa0d92055c0ab016b02f4058c23d00d202dc056c2cf111902ae0d5808d016a08f4256803b015602c447840ab815a02ac3f580b30436087c3f440bd8132215a05bc05f038a24341198975105d02d64548867117622f43f1807d12d60e2a059c7e705921fb2058c0990fb202ac42b40ad920e0b3c47840ab8052147c29a838b01530b3c48740a191f213b4477409f8ade135c07f408386162562013c403065a009a040c417129101c60e1852a80df011c04e405382e6210a022c4bb084100ee01b859080370acc2a24013896208ea006c3ef0779001600d800d000a0f4400985990555004e01d8013052a006c38a800d0e661ad431d83cd0aba02ac31d40138026006a01dc515003700ec038800d000a1cfc38f80f3051a1c0c14f804500a61acc040854b0a1601bc00d86cc80df1c7c07983a500b214c4054806f02090206268829f128e150c2ca8565056e09c41bb81f909dd014e06785fd0bfe0202022c03b001a1c7c389804505721aca022c071000a003439f85fd0bfe027a01dc0530142003401d83d30c9e017c38184d70232073404186b3055e01140768516810701c4369803b8142014c006803b016e0f4c32787130d661bcc14a80ed0a36080c381403b80e202841d2800d07b2032c07d811f0cfe00ec2618083114202cc2fe801e81430014006873e80e7032c08f867f01c901c60068639001a1c0c039871f00a6003413482ad09a20284379847b00de003413482ad09a2014c07980ab052a01c44d382050a161b342a185950aee09c439381ed073a13bc1bb885a814303cc0cb869480e7003438180ab04d20a5400282ab07a6014c327805f001a0ab4039873080f70a6402f406f879a1cc2029c00d0e85012e16c82db05f500ee065811f01cd0076258897907a6191c26b856109c5003600e8989001900c6153851a805b12c425f83a9073e0c4401d841f0b22131200cc93d050a1002006c01d001a02d4028800d803a0034002896107a200641a786ad01da18cc39280c3015609a414a89a4803b0034050802d07460f4c2588979118e191c2c482d70076007425f83ab00961b844ce8434803b25e446384b100a215ec00e85290062257402982bf0426016e489888f045223f2029c4b109ae079c226805b0dc100c646382d70b721e0a016c0a1001a001403d84bf0bde1aac2f8829501da0abc0568631019e0eac4b6822b0d92099c016803112ce26aa018c475097e266c37380cf07622614074809b012a00c42e4849d04aa11a41e781e3053500b61d584a9045612fc4b680cf076201bc105820f005a09541e6824d0152014c07440ad852a00641b6407b8d561c3c14a825f054e031c4978519128e26cc2a5824f029201ec05680bd0d9102b62278059032101ee3878127017601ea050c0050142106c39e40a1800a003439e86b10142157c15c871c8143257407684b107a6135c27382870532157c4b2851a80f70984318404b874612cc177401b84ce1b5200cc3cd04a90036071800c8027048c36e400d800a0034025801b12f2231c16b80a9096200641ec801301960e5408f85290cfe01b403d81a28027006c4bc88c705ae12c41e983a306b20f6406889f50c3a004c05084bf0c6e1b8410883fb0c3e0d2c0dd401b803209141548051023e097c15e885e8033006400d407b8ae6099c2e2404b800a003406d8050801b01ec387800d0be617c40528630801b036c025871b01e60a3426882a30176) (ReplayFast.packedGroup 6 0x16c2011c039004600a40008191031a015c4148701006e023c2d0402980c6008c0148000805f1544253892c804700040dc8022805300a420c802900d200bc0a24039800211ec0008023008a1d5401c807f0112077a01cc0230002124c02f80450eaa00e40c8811a8073124c034849508ba077c40e81ad031e1b34021808100721b12022c001008a01e403fc02f011501e60008045004612544f1809c808b00040118493031a011202ec2d905b60172022c0230002124c022402b88c6027a011c0010056008c0eb80758832051c14e40238046063401180458052018a011c02b0002008c42281d710e6126409485570139008e0118001081a00ac231813500760114176807908a6111c02c807f06aa024403a407f888e231c0e48983043901e60118045000201e4176802b03b6018c2c980ab00fe026c05b407f80fe0cac3974079808a000420689530055011601d8023005601e40008463026a103424c81c908861004226844f016a260c2a88045077e000423d8463026a08ac2c680b7011e049c08e827b0152069a055c7c50f6e05743d8407d8eae1d7c0e187488047008c0c5806280f3113c0314075809615444c189b109ce13241dd80ac80cf00bc03a402b8076000401584190262019c03c802f0116131c4f384770bf602aa03cc06700d20644031406980fa01a4454406780d600ec000802b089e11ec4a2806700c501a603e80790eed019e0348066811711ec25b40858122127a01dc0050cf500ae01581df010a022c227803b093d023604b849e810b077c015808501170234044818a810b077c000847b00be021404581d2801b12ac00640bf88f6000205ec415109102de40188428057018c0ef802b011a0224011408d806e1c02015c063000200a424c802308ea11ec046805f006e27a401581c90b9e1c0c226848f0456018205ac4430a82036203fc8f3067222da014c07f1152058447a40238052008c454408d88f6017c4f48089005206bc433403f807e168a026c04d11ea23940c08780804b1e043f388f1004a23d203ac0750999021601b87028107001433e4037806e07da000c005000101f61dc816702ca1e3a033c8a900ce1dda034c07d02ca01a203ec78102d22392014c023005221f203bc02f0bb501ae002867880c700143244043875a1a0c4cb82f88083001432b403980720c1c3c5403986020c0c3c74021804222643b8818111190086010817502ee1e3a010c90b02f21e1a001c15302aa00443a5400180020084001803907a213a426983bd11ee010c020841d00c623d4337834f0cd225644788329060a0cb44798781012e1f12031c25d0eb10106000800307a213a426b80b48073000c03b80010042000c1e884e909a623dc021849713aa1d6447982d700fa16ba001c0030cf1009e0938856800719ec01088f7000216cc1de806311ea128400180410c9224442ed852900721f1401788f1004e1f9a020c001004219ec2d9800311ee018c47a83bd096212bc02087c512ae23c4196866c8083056c201804112b6230c0d589330b0a13ac1f2843b05fe108c4b988a911e2060c18287808007018c47a83bd096208f405b84311152058400140638852113c05b806a804f1e0403180268053057c3c0400391ee08f4086887d127e116420381ab11e200a429184f70ada11cc237832907ce23cc24b88f5087a0c1400140398ab20244454816d0f0100860218001077a00e401083d109d2119404284af0752020c2da83f0810b19f4041c021007201de1a984a0804319e40108657040a1922035c0bd077900860ad83bd0cf6000425880390942195c2bb834b103e0084470820300d6024404d807680d700e425080010cf60ef432b834b0962056c2bb881f004223840c8403b812e063a010c0b1012e023401d80210fde0c143334043826204d411e4039800200e40358043010a08f421485b5016d010e0ad8039000210a44bb82cf008602c2035c67d007300042148497007201ac41c8083010b10a411084130162003c05b4083800208f42d980b680d7196c102864c8073113c4ea8001085200e411e80b10262061403583d1137613a404182fd0aa101ae38180830b4100e62278001092e10a41de83c508d2227c24880bf0312010404e81bd0eaa01ac042833309ae04fc1ed80d3058600e205fc0010aee113c24b810d0e220b3c338890d120e0ca448440bd847a078442740b7826a11a40da40b5847a11a41fe40a98022002403040838082022c01b407f80fe05740b3889880ff219c0b988b880ef218c426886b0fb101060ea893e806f00dc3f281e90fc500de0f5858080431db40f5877c800300dc01088f711f219bc0208001077a12c44ab867511e20cb416f87c50cd224444af845302b606ac18788f4808319f401bc001004200dc47b849d0936113c04188f1088604c402087c501620cb42d783bd036a27742098955033a06cc00589228083000401b849b089e088201bc0210ce2126c24e88f7000201043e28037065a0c2c478403792b200dc47840418082126c110800080830084000849b08a2127447b895911e201fc3e28037865a19c2010c0010152010424d802100ed006e063801a804300842d0808f0082126c0008021030600dc32c40778cde19f41de84b113ba255c33a80b7015e19e44b08604804302a40008077059e0ef425889570041))) (q (ReplayFast.packedGroup 6 0x143398019003a192413480af000a0034409820700360094336804f0ccd00760068007003209a40028673015e00d405d87f9000e02ec2bd84df104e113c006833b0aee1e6433682eb065a209200cc0050c05005e00680628027001c028400f80ea02c2003c00f000e004c010811f0061001e1d88015003a001c0078023007e028c2cb400780f6004c02c83b100a612c427084df000e006400b8065025d005e00a802f003e067c1c3835f0066005c0744019800e004c25880650719001e00984ab095e137c270805900a600741d88015006a0dac014827904ea212c0158019000e0e22015c00700b900a602c801300a6137c1ba401d802601641d884bf0dce033c12c842d008e1094258802a802701641d583b1002a1d8c263858d0976004c1f688fb003a01ec01a8039077e008c02b401d898e01641d883ab0ec6163425d801307da23ec25e8015006a007402180650051004e1c080e90b9203d410a8277002601ea02cc05907620184007405780d6015a02dc0cb0fb9015e15f814d00b5007e02b805f04ea09dc00f404d858a000200ec015003a013203ac469093501ce1d8836a807b0fcc1fc803c80e3073c26a406f8596000201ec043007a13a2034c0690921000e00282ad0005004e04a8012803f09e400f406b859e11b202ec7650ece087c3ad405593ba01dc0744031842e1104064400f801a001400786408037073c01a400f808200c4136801b0216003400784bf05820154067855b04b601ac25f83ab0dce25b4492842480ab00c4136810b0582003415080050c06049c134885e80630104037803100e212fc067807300aa0ec41d586e7000a003401a807b09be0bcc02e864904ce0742039c9f904b101c600d800d001d01be002800d0cc100c6006806d00620054006803b003a01aa018c10b000a003409386030ce602ec13480af0ff1006e018825f000a0034143801b00f61982020c00d007500c600680410972097c06382a7050e080c1c880310a960edc4a389b70b2a276c088406d800a1982030c11f12a1007e00f806080970ec40254069888a247a02fc1ab08d50046008805e805b00b402f406783c2017a032c1ab021101860d580fe80bb06ac26c405783560682029c1ab12d101360d5829a806b00340354011802200d2013c011004d0076008801c8033004400c404b802201ca024c01103690116008822a80870044286403f802203aa01ec0110aa100e60088574802f00444dc4013836e0d3426f8013002e08dc0e5402988da06541b780710f9e08a43d7401380261f244424015801a00a2008c011000a16da008c015002217ea00ac015069220e2008c015069620e40084037859a000201ac13513b100be0ec89d0805b11ec1de849d00ba0f0425081b5089e11a40f0402b885603a200dc4d10972006a011c11f022d0086065811f0cfe0f64011875d0041009e24484870369009622684fc8047033c036402187ba029200fc4db0509005e11a823e80271f042c14011800a16ca007c0050cb9003600280110752038c4b083d1135e0d3c009866f0c0a190c2af86690572003c331867509ae12c4006401387520f444d7802d0cde181432186690cea003e1ce800e8023001433883d10b32181c1a7866b073a020c4e586450e2a19dc007c3c9015e0b7c2bc8308801b12d422d4007800a0abc154863e80070abc31e40018046000c003800d009210942ac80850046001c0018001001a003c024842512021d0c03180890dce077c49b808f1256005c013400f928610cc1f58049084a050c033847b0e8500360118007000601242128007009a018a003c03b0002008c001806b001a11ec2ab8006801b01ac22781930046000c0998001001a10c424f80930b410036015800f0115001e044818303bd000e000800d00060774009801f0e9a00fc003849f012e008435f4007801a008c2128011000e0004001822f0025007e0098001001a000c0118431044e055a009c00300021d3401182630072004a00bc05310c5000e03580170002008c006801f093e0d44012802f03be000c0cc829d0022018c01080610dce00ea017c11b000100ae23a8036804b02fc035401f885a12640374017801a008c0008431002e125403740178002008c218845d0915003600f800d0046005c012818701190096000800d002e00940c9803501150096006844f0075005e01e8023004a060c02c80570002017c4f484630e8a01f40d2802b002e0f4c26e80b904590096000800d003e00f40ad809d09320d440c9895900ea0094167802e807b02fc006402f921e1f2c03288ce803f008c000874f07ae0034249843108ba0894099847b0a1a00dc1ae8703003e1554015831909ba04b200fc1330862089428683a108f6017c22e8493006e125400f82f106261fbc4f18193103a07040d680590461007e4f4818301390036000802304c600e4006874d002700fc380400d8002008c1318039002610e400640138002008c13180390e0200fc23e87430266004c00f803d0165007e099846308fa26c40eb821b005e0fd4216814f02a205ac22584cd057a015c1c1827d0336007c05d80a6807b02840fa81f3122900be4d88983005d00e6099845d086209242388400801b1d0c00681df017a254a006c1330096003420c81850306100404e8461007a0c5418683a6806f260c2634029800a) (q (ReplayFast.packedGroup 3 0x942d64003839e00540108003089e01c400280688007073c00d8019002a001c2588003017612bc2558017028a0024005800f0026110c0088923004a0072009c0050936021c2188012801f0f4409580270351000e01683b1039e001c25784ab002a214c00c801b13ba0514005804b00060dac02a801100b6003a016c015039e113c002804480430d2c0e780210939003e012802911cd0016002800e805700140264029800a01ba013c005007900960028036804700140164021800a009a00fc00500cd007600281b2803700140584019800a0432000c0050001004e0028048800f0ef4002c0410026003401a80070176) (ReplayFast.packedGroup 2 0xd006a00041498007004a00ac01488e7000a005401d80030586044c04c8022800f000401a8293007612fc012802b0052239c00281cf000e12bc25580090576049c4b680730022007a004c001051201b2001c1cf000e00640018077068e003404d80058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13911 : (runProg 6 (evenMask 217) (s13911,get4 s13911 0) p13911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h32 h63 h64 h72 h78 h87 h88 h90 h92 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s13911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7191,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1173,(R u113 Z2521 113),(R (R Z4712 u56 56) u60 60)⟩,⟨⟨(R u72 Z328 72),(R Z7429 u88 88),(R u72 Z328 72),(R u72 Z328 72)⟩,Z1515,Z2787,(R Z5203 u48 48)⟩,⟨⟨(R Z692 u16 16),(R Z7695 u92 92),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1849,Z3382,(R (R (R Z5577 u48 48) u56 56) u87 87)⟩,⟨Z1009,(R u107 Z2229 107),Z3800,(R Z6820 u88 88)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7248 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z1310 26),(R u49 Z2576 49),(R Z5007 u48 48)⟩,⟨⟨(R u65 Z434 65),Z7484,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1575 32),(R (R Z2892 u88 88) u128 128),(R Z5282 u60 60)⟩,⟨Z810,(R Z1939 u102 102),Z3491,(R (R Z5747 u56 56) u60 60)⟩,⟨(R Z1089 u87 87),(R u107 Z2270 107),(R Z4092 u102 102),(R Z6917 u16 16)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7297 u16 16) u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u26 Z1330 26),(R (R Z2654 u56 56) u60 60),(R (R Z5068 u48 48) u78 78)⟩,⟨⟨Z512,(R (R Z7568 u88 88) u92 92),Z512,Z512⟩,(R (R (R Z1622 u87 87) u96 96) u127 127),(R u107 Z3041 107),(R Z5358 u48 48)⟩,⟨(R Z931 u90 90),(R (R (R Z2075 u8 8) u48 48) u56 56),Z3575,(R (R Z5857 u56 56) u60 60)⟩,⟨Z1106,(R u109 Z2325 109),Z4254,Z6969⟩⟩,⟨⟨⟨Z191,(R (R Z7360 u16 16) u92 92),Z191,Z191⟩,(R u26 Z1416 26),(R u113 Z2713 113),(R (R Z5143 u48 48) u78 78)⟩,⟨⟨(R Z590 u16 16),(R Z7639 u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1745,(R u126 Z3203 126),(R Z5477 u56 56)⟩,⟨Z993,Z2155,Z3690,(R Z6460 u88 88)⟩,⟨(R Z1143 u88 88),(R Z2485 u128 128),(R Z4604 u48 48),(R Z7083 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7200,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1224 u8 8) u56 56),(R u49 Z2530 49),Z4925⟩,⟨⟨(R u72 Z380 72),Z7440,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u32 (R u26 Z1520 26) 32),Z2819,(R Z5219 u60 60)⟩,⟨⟨(R Z697 u16 16),(R Z7735 u92 92),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1858,Z3439,(R (R Z5682 u48 48) u102 102)⟩,⟨Z1031,(R u107 Z2235 107),Z3830,(R Z6843 u92 92)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7255 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z1316 26),(R u113 Z2602 113),(R (R Z5031 u48 48) u102 102)⟩,⟨⟨Z459,(R Z7503 u88 88),Z459,Z459⟩,(R u63 (R u32 Z1579 32) 63),Z2946,(R Z5294 u56 56)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1955,Z3501,(R (R Z5823 u48 48) u102 102)⟩,⟨(R Z1094 u87 87),(R u107 Z2274 107),(R Z4108 u56 56),Z6933⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7305 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1382,Z2665,(R (R Z5083 u48 48) u78 78)⟩,⟨⟨(R u107 Z542 107),(R Z7574 u88 88),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u64 (R u32 Z1634 32) 64),(R (R Z3101 u92 92) u128 128),(R Z5403 u48 48)⟩,⟨Z936,(R u72 Z2084 72),Z3613,Z6066⟩,⟨Z1110,(R u45 Z2334 45),(R Z4350 u48 48),(R Z6980 u88 88)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7411 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R u26 Z1425 26) 32),(R u113 Z2720 113),(R (R Z5161 u56 56) u78 78)⟩,⟨⟨(R Z615 u92 92),(R (R Z7647 u88 88) u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1778 u102 102),(R (R u126 Z3208 126) u128 128),(R Z5489 u48 48)⟩,⟨Z997,Z2178,Z3713,Z6616⟩,⟨Z1149,(R u49 Z2505 49),(R (R Z4640 u60 60) u102 102),Z7119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7227 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1293,(R u113 Z2551 113),(R Z4952 u87 87)⟩,⟨⟨(R u72 Z386 72),(R Z7449 u92 92),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1527,(R (R Z2839 u87 87) u127 127),Z5247⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z7739 u92 92),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1885,Z3456,(R (R Z5698 u48 48) u56 56)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u107 Z2239 107),Z3868,Z6852⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7262,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z1320 26),(R u113 Z2614 113),(R Z5042 u48 48)⟩,⟨⟨(R u26 Z478 26),(R Z7526 u92 92),(R u26 Z478 26),(R u26 Z478 26)⟩,Z1583,(R u126 Z2984 126),(R (R Z5303 u48 48) u56 56)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2017 u47 47),Z3540,(R (R (R Z5829 u48 48) u60 60) u102 102)⟩,⟨Z1098,(R u107 Z2278 107),(R (R Z4170 u48 48) u78 78),Z6937⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7323 u16 16),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1397,Z2673,(R (R Z5097 u48 48) u78 78)⟩,⟨⟨(R u107 Z551 107),(R Z7593 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u32 (R Z1646 u16 16) 32),(R u63 (R u45 Z3121 45) 63),(R (R Z5426 u48 48) u87 87)⟩,⟨Z972,(R u72 Z2094 72),Z3618,Z6160⟩,⟨Z1114,(R u126 (R u109 Z2358 109) 126),(R (R Z4404 u48 48) u87 87),Z7005⟩⟩,⟨⟨⟨Z247,Z7417,Z247,Z247⟩,Z1490,(R Z2757 u56 56),(R (R (R Z5169 u60 60) u78 78) u102 102)⟩,⟨⟨(R u45 Z627 45),(R Z7653 u88 88),(R u45 Z627 45),(R u45 Z627 45)⟩,(R Z1782 u102 102),Z3322,(R (R Z5499 u48 48) u56 56)⟩,⟨Z1001,Z2204,Z3735,Z6784⟩,⟨Z1155,(R u113 Z2509 113),(R Z4674 u48 48),Z7140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7234 u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1305 u90 90),(R u113 Z2555 113),(R (R Z4974 u48 48) u87 87)⟩,⟨⟨(R u72 Z394 72),Z7456,(R u72 Z394 72),(R u72 Z394 72)⟩,(R u126 Z1554 126),Z2878,(R Z5263 u48 48)⟩,⟨⟨Z774,Z7787,Z774,Z774⟩,Z1889,Z3463,(R (R Z5727 u48 48) u102 102)⟩,⟨Z1065,(R u43 Z2244 43),Z3884,(R Z6907 u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7272,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z1324 26),Z2628,(R (R Z5048 u48 48) u60 60)⟩,⟨⟨(R Z507 u78 78),Z7534,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u63 Z1590 63),(R u63 (R u43 Z3018 43) 63),(R Z5322 u48 48)⟩,⟨Z883,Z2046,Z3569,(R (R Z5844 u48 48) u60 60)⟩,⟨Z1102,(R (R u45 Z2312 45) u47 47),(R Z4234 u48 48),(R Z6959 u88 88)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z7339 u16 16) u88 88),(R u72 Z184 72),(R u72 Z184 72)⟩,(R Z1410 u92 92),(R u49 Z2688 49),(R (R (R Z5111 u56 56) u78 78) u87 87)⟩,⟨⟨(R u107 Z558 107),Z7601,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u113 (R u65 Z1720 65) 113),(R u109 Z3150 109),(R Z5459 u48 48)⟩,⟨(R Z988 u87 87),(R u109 (R u107 Z2129 107) 109),Z3635,Z6316⟩,⟨Z1129,(R u109 (R u107 Z2421 107) 109),(R Z4498 u56 56),(R Z7059 u16 16)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z7423 u88 88),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1500,(R u126 Z2771 126),(R (R (R Z5183 u48 48) u56 56) u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z7657 u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1818 107),Z3339,(R (R Z5537 u48 48) u87 87)⟩,⟨Z1005,(R (R u43 Z2225 43) u47 47),Z3773,Z6801⟩,⟨Z1164,(R u113 Z2515 113),(R (R Z4694 u48 48) u56 56),(R (R Z7178 u16 16) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7192 u92 92),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1203 32),(R u49 Z2523 49),(R (R Z4916 u48 48) u78 78)⟩,⟨⟨(R u72 Z331 72),(R Z7430 u88 88),(R u72 Z331 72),(R u72 Z331 72)⟩,Z1516,(R u63 Z2801 63),(R Z5208 u87 87)⟩,⟨⟨(R Z693 u16 16),Z7728,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1850,Z3432,(R (R (R Z5578 u48 48) u60 60) u87 87)⟩,⟨Z1018,(R u107 Z2230 107),Z3811,(R Z6821 u88 88)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7249 u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z1311 26),(R u49 Z2579 49),(R Z5024 u48 48)⟩,⟨⟨(R u65 Z437 65),(R Z7489 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u63 (R u32 Z1576 32) 63),(R u49 Z2902 49),(R (R Z5287 u48 48) u102 102)⟩,⟨(R u72 Z812 72),Z1944,Z3496,(R (R Z5791 u48 48) u102 102)⟩,⟨(R Z1090 u87 87),(R u107 Z2271 107),Z4100,(R Z6919 u16 16)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7298 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u26 Z1333 26),Z2659,(R (R Z5069 u56 56) u78 78)⟩,⟨⟨(R u43 Z519 43),(R Z7569 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z3047 u127 127),(R Z5368 u48 48)⟩,⟨Z932,Z2081,Z3589,(R (R (R Z5863 u48 48) u56 56) u60 60)⟩,⟨Z1107,(R u109 Z2326 109),Z4256,(R (R Z6972 u88 88) u92 92)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7365 u16 16),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1418 32),(R u113 Z2714 113),(R (R Z5144 u56 56) u78 78)⟩,⟨⟨(R Z591 u16 16),(R Z7641 u88 88),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1749,(R (R u126 Z3205 126) u128 128),(R Z5478 u60 60)⟩,⟨Z994,Z2175,Z3707,(R Z6462 u88 88)⟩,⟨(R Z1144 u88 88),(R Z2486 u128 128),(R Z4612 u60 60),Z7086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7215 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1254,(R u49 Z2532 49),(R Z4932 u48 48)⟩,⟨⟨(R u72 Z381 72),Z7442,(R u72 Z381 72),(R u72 Z381 72)⟩,(R u32 Z1521 32),(R (R Z2835 u87 87) u127 127),(R (R Z5230 u48 48) u87 87)⟩,⟨⟨Z724,(R Z7736 u92 92),Z724,Z724⟩,Z1875,Z3451,(R (R Z5683 u56 56) u102 102)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u107 Z2236 107),Z3854,Z6849⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7257,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z1317 26),(R u113 Z2603 113),(R (R Z5032 u56 56) u102 102)⟩,⟨⟨(R u26 Z471 26),(R Z7507 u88 88),(R u26 Z471 26),(R u26 Z471 26)⟩,(R u32 Z1580 32),(R u126 Z2973 126),(R Z5298 u48 48)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1956,Z3519,(R (R Z5824 u56 56) u102 102)⟩,⟨Z1095,(R u107 Z2275 107),(R Z4112 u60 60),(R Z6934 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7308 u16 16) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1383,Z2669,(R (R Z5084 u56 56) u78 78)⟩,⟨⟨(R u107 Z545 107),(R Z7576 u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u64 (R u32 Z1638 32) 64),(R Z3102 u92 92),(R (R Z5408 u48 48) u56 56)⟩,⟨Z941,(R u72 Z2085 72),Z3614,Z6068⟩,⟨Z1111,(R u45 Z2336 45),(R Z4352 u48 48),(R Z6992 u92 92)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7412,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1430 32),(R u113 Z2725 113),(R (R Z5162 u60 60) u78 78)⟩,⟨⟨(R Z616 u92 92),(R (R Z7648 u88 88) u92 92),(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1779 u102 102),(R (R u126 Z3210 126) u128 128),(R Z5494 u48 48)⟩,⟨Z998,Z2201,Z3715,Z6722⟩,⟨Z1151,(R u113 Z2506 113),(R Z4656 u48 48),(R Z7128 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7228 u88 88) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1301 u90 90),(R u113 Z2552 113),(R Z4961 u48 48)⟩,⟨⟨(R u72 Z388 72),(R Z7451 u92 92),(R u72 Z388 72),(R u72 Z388 72)⟩,(R u32 (R u26 Z1530 26) 32),Z2867,(R Z5253 u48 48)⟩,⟨⟨Z758,(R Z7746 u92 92),Z758,Z758⟩,Z1886,Z3458,(R (R Z5699 u48 48) u60 60)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u107 Z2240 107),Z3875,Z6853⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7263,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z1321 26),(R u113 Z2616 113),(R Z5043 u56 56)⟩,⟨⟨Z489,(R Z7528 u92 92),Z489,Z489⟩,Z1584,Z2986,(R (R Z5304 u48 48) u60 60)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2038,Z3545,(R (R (R Z5832 u56 56) u60 60) u102 102)⟩,⟨Z1099,(R u45 Z2300 45),(R (R Z4172 u48 48) u78 78),Z6942⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z7328 u16 16),(R u72 Z172 72),(R u72 Z172 72)⟩,Z1403,Z2674,(R (R Z5098 u56 56) u78 78)⟩,⟨⟨(R u107 Z554 107),Z7598,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u49 (R u1 Z1688 1) 49),(R u126 (R u109 Z3137 109) 126),(R (R Z5427 u56 56) u87 87)⟩,⟨(R Z983 u87 87),(R u72 Z2095 72),Z3619,(R Z6186 u88 88)⟩,⟨Z1115,(R u126 (R u109 Z2361 109) 126),(R (R Z4408 u56 56) u87 87),(R Z7041 u88 88)⟩⟩,⟨⟨⟨Z267,Z7418,Z267,Z267⟩,Z1493,(R (R Z2760 u56 56) u62 62),(R (R Z5178 u48 48) u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z7654 u88 88),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 Z1789 43),Z3325,(R (R Z5500 u48 48) u60 60)⟩,⟨Z1002,(R u43 Z2214 43),Z3739,(R Z6794 u88 88)⟩,⟨Z1156,(R u113 Z2511 113),(R Z4676 u48 48),Z7142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7235 u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1306,(R u113 Z2556 113),(R (R Z4975 u56 56) u87 87)⟩,⟨⟨(R u72 Z397 72),Z7457,(R u72 Z397 72),(R u72 Z397 72)⟩,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R Z2888 u88 88) u128 128),(R Z5265 u60 60)⟩,⟨⟨Z775,Z7791,Z775,Z775⟩,(R u45 Z1892 45),Z3465,(R Z5738 u48 48)⟩,⟨Z1076,(R u43 Z2246 43),(R Z4052 u78 78),Z6908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7275,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z1325 26),(R (R Z2650 u56 56) u60 60),(R (R Z5051 u56 56) u60 60)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z7535,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z1610,(R u107 Z3028 107),(R Z5323 u56 56)⟩,⟨(R u26 Z894 26),Z2047,Z3570,(R (R Z5847 u56 56) u60 60)⟩,⟨Z1103,(R u109 Z2315 109),(R Z4236 u48 48),(R Z6961 u92 92)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z7343 u16 16) u92 92),(R u72 Z185 72),(R u72 Z185 72)⟩,(R Z1411 u92 92),(R u49 Z2694 49),(R (R (R Z5112 u60 60) u78 78) u87 87)⟩,⟨⟨Z565,Z7602,Z565,Z565⟩,(R u113 (R u65 Z1723 65) 113),(R u109 Z3151 109),(R Z5460 u56 56)⟩,⟨Z989,(R u109 (R u107 Z2139 107) 109),Z3651,Z6318⟩,⟨Z1131,(R Z2482 u128 128),(R Z4500 u56 56),(R Z7062 u16 16)⟩⟩,⟨⟨⟨Z300,(R (R Z7424 u88 88) u92 92),Z300,Z300⟩,Z1503,(R u126 Z2775 126),(R (R (R Z5184 u48 48) u60 60) u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z7664 u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u107 Z1827 107),Z3357,(R (R (R Z5561 u48 48) u87 87) u102 102)⟩,⟨Z1006,(R u107 Z2226 107),Z3794,(R Z6806 u88 88)⟩,⟨Z1167,(R u113 Z2516 113),(R (R Z4696 u48 48) u56 56),(R Z7184 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7193,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u32 Z1206 32),(R u49 Z2528 49),(R (R Z4917 u56 56) u78 78)⟩,⟨⟨(R u72 Z335 72),(R Z7432 u88 88),(R u72 Z335 72),(R u72 Z335 72)⟩,Z1518,(R u63 Z2807 63),(R Z5217 u48 48)⟩,⟨⟨(R Z694 u16 16),(R Z7733 u92 92),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1853,Z3433,(R Z5658 u48 48)⟩,⟨Z1019,(R u107 Z2233 107),Z3813,(R Z6824 u88 88)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7250 u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z1313 26),(R u49 Z2588 49),(R Z5025 u56 56)⟩,⟨⟨(R u65 Z440 65),Z7492,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1577 32),(R u113 Z2928 113),(R (R Z5288 u56 56) u102 102)⟩,⟨(R u72 Z821 72),Z1949,Z3498,(R Z5803 u56 56)⟩,⟨(R Z1091 u87 87),(R u107 Z2272 107),(R Z4102 u48 48),(R (R Z6920 u16 16) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7300 u16 16),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1360,Z2661,(R (R Z5070 u60 60) u78 78)⟩,⟨⟨(R u43 Z522 43),(R Z7572 u88 88),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u64 (R u32 Z1629 32) 64),(R Z3099 u128 128),(R Z5385 u48 48)⟩,⟨(R Z933 u90 90),(R u72 Z2082 72),Z3591,Z6044⟩,⟨Z1108,(R u109 Z2327 109),Z4266,(R Z6973 u88 88)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7366 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u32 Z1419 32),(R u113 Z2718 113),(R (R Z5145 u60 60) u78 78)⟩,⟨⟨Z613,(R (R Z7643 u88 88) u92 92),Z613,Z613⟩,Z1754,(R (R u126 Z3206 126) u128 128),(R (R Z5483 u48 48) u102 102)⟩,⟨Z995,Z2176,Z3708,Z6502⟩,⟨(R Z1145 u88 88),(R u49 Z2490 49),(R (R Z4632 u48 48) u102 102),Z7098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7217 u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z1255 26),(R u113 Z2549 113),(R Z4933 u56 56)⟩,⟨⟨(R u72 Z383 72),(R Z7444 u92 92),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u32 Z1522 32),(R (R Z2837 u87 87) u127 127),(R (R Z5231 u56 56) u87 87)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z7737 u92 92),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1879,Z3452,(R Z5688 u48 48)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u107 Z2237 107),Z3861,Z6850⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7258,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z1318 26),(R u113 Z2605 113),(R (R Z5033 u60 60) u102 102)⟩,⟨⟨Z472,(R Z7509 u88 88),Z472,Z472⟩,(R u63 (R u32 Z1581 32) 63),(R u126 Z2978 126),(R Z5299 u56 56)⟩,⟨(R u49 (R u1 Z849 1) 49),Z1962,Z3536,(R (R Z5825 u60 60) u102 102)⟩,⟨Z1096,(R u107 Z2276 107),(R (R Z4136 u78 78) u87 87),Z6935⟩⟩,⟨⟨⟨Z141,(R Z7311 u16 16),Z141,Z141⟩,Z1384,Z2671,(R (R Z5085 u60 60) u78 78)⟩,⟨⟨(R u107 Z547 107),Z7584,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u64 (R u32 Z1640 32) 64),(R (R Z3103 u92 92) u128 128),(R (R Z5409 u48 48) u60 60)⟩,⟨Z959,Z2092,Z3615,Z6070⟩,⟨Z1112,(R u45 Z2338 45),(R Z4400 u87 87),(R Z6997 u92 92)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7413 u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1466,(R u113 Z2726 113),(R (R (R Z5167 u48 48) u78 78) u102 102)⟩,⟨⟨(R u45 Z622 45),(R (R Z7650 u88 88) u92 92),(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z1780 u102 102),(R u64 (R u63 Z3220 63) 64),(R Z5495 u56 56)⟩,⟨Z999,Z2202,Z3724,Z6739⟩,⟨Z1152,(R u113 Z2507 113),(R Z4660 u56 56),Z7137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7229 u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1302 u90 90),(R u113 Z2553 113),(R Z4962 u56 56)⟩,⟨⟨(R u72 Z390 72),Z7454,(R u72 Z390 72),(R u72 Z390 72)⟩,(R u32 (R u26 Z1531 26) 32),Z2869,(R Z5254 u56 56)⟩,⟨⟨Z772,Z7773,Z772,Z772⟩,Z1887,Z3460,(R (R Z5702 u56 56) u60 60)⟩,⟨Z1042,(R u107 Z2241 107),Z3880,Z6902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7265,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z1322 26),(R u113 Z2617 113),(R Z5044 u60 60)⟩,⟨⟨Z500,Z7532,Z500,Z500⟩,(R u63 Z1585 63),(R u126 Z2989 126),(R (R Z5307 u56 56) u60 60)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2043,Z3546,(R Z5838 u48 48)⟩,⟨Z1100,(R u45 Z2301 45),(R (R Z4176 u56 56) u78 78),Z6944⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u72 Z178 72),(R u72 Z178 72)⟩,Z1404,Z2676,(R (R Z5099 u60 60) u78 78)⟩,⟨⟨(R u107 Z556 107),Z7599,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u49 (R u1 Z1694 1) 49),(R u126 (R u109 Z3139 109) 126),(R (R Z5428 u60 60) u87 87)⟩,⟨(R Z984 u87 87),(R Z2096 u102 102),Z3620,(R Z6304 u88 88)⟩,⟨Z1127,(R u109 (R u107 Z2409 107) 109),(R (R Z4412 u60 60) u87 87),(R Z7043 u92 92)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z7419,(R Z269 u8 8),(R Z269 u8 8)⟩,Z1494,(R u126 Z2762 126),(R (R Z5179 u56 56) u78 78)⟩,⟨⟨(R u45 Z634 45),(R Z7655 u88 88),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1807,Z3327,(R (R Z5503 u56 56) u60 60)⟩,⟨Z1003,(R u43 Z2218 43),Z3756,(R Z6796 u92 92)⟩,⟨Z1158,(R u113 Z2512 113),(R Z4680 u56 56),Z7149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7238 u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z1308 26),(R u113 Z2557 113),(R Z4997 u48 48)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z7458,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1572,(R (R Z2890 u88 88) u128 128),(R Z5280 u48 48)⟩,⟨⟨Z776,Z7819,Z776,Z776⟩,(R u109 Z1930 109),Z3488,(R (R Z5743 u48 48) u56 56)⟩,⟨Z1077,(R u43 Z2251 43),Z4056,Z6909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7279,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z1326 26),(R Z2651 u56 56),(R (R Z5059 u78 78) u87 87)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z7536,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R (R (R Z1620 u87 87) u96 96) u127 127),(R u107 Z3033 107),(R Z5324 u60 60)⟩,⟨Z906,Z2048,Z3572,(R (R Z5853 u48 48) u56 56)⟩,⟨Z1104,(R u109 Z2316 109),(R Z4240 u56 56),Z6962⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z7353 u16 16) u92 92),(R u72 Z186 72),(R u72 Z186 72)⟩,Z1412,(R u113 Z2708 113),(R (R Z5133 u48 48) u78 78)⟩,⟨⟨(R Z586 u16 16),(R (R Z7633 u88 88) u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1731,(R u126 Z3201 126),(R Z5461 u60 60)⟩,⟨Z990,(R u109 (R u107 Z2140 107) 109),Z3653,Z6320⟩,⟨Z1140,Z2483,(R Z4536 u48 48),(R Z7065 u16 16)⟩⟩,⟨⟨⟨Z320,(R Z7425 u88 88),Z320,Z320⟩,Z1506,(R u126 Z2778 126),(R (R (R Z5187 u56 56) u60 60) u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z7689 u92 92),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1833,Z3375,(R (R Z5572 u48 48) u87 87)⟩,⟨Z1007,(R u107 Z2227 107),Z3795,Z6809⟩,⟨Z1169,(R u113 Z2517 113),(R (R Z4698 u48 48) u60 60),Z7189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7198,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1212 32),(R u49 Z2529 49),(R (R Z4918 u60 60) u78 78)⟩,⟨⟨(R Z352 u87 87),(R Z7434 u92 92),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1519,Z2816,(R Z5218 u56 56)⟩,⟨⟨(R Z695 u16 16),(R Z7734 u92 92),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1856,Z3434,(R Z5675 u48 48)⟩,⟨Z1025,(R u107 Z2234 107),Z3817,(R Z6839 u92 92)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7253 u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z1315 26),(R u49 Z2591 49),(R Z5026 u60 60)⟩,⟨⟨Z455,(R (R Z7502 u88 88) u92 92),Z455,Z455⟩,(R u32 Z1578 32),Z2942,(R (R Z5289 u60 60) u102 102)⟩,⟨(R (R Z826 u78 78) u96 96),Z1950,Z3500,(R (R Z5808 u48 48) u60 60)⟩,⟨Z1093,(R u107 Z2273 107),(R Z4104 u48 48),(R Z6928 u16 16)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7303 u16 16),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1381,Z2663,(R Z5073 u78 78)⟩,⟨⟨(R u43 Z531 43),(R Z7573 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u64 (R u32 Z1632 32) 64),(R (R Z3100 u92 92) u128 128),(R (R Z5392 u48 48) u102 102)⟩,⟨(R Z934 u90 90),Z2083,Z3595,(R Z6056 u88 88)⟩,⟨Z1109,(R u109 Z2328 109),(R Z4296 u48 48),(R Z6978 u88 88)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7402,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 (R u26 Z1424 26) 32),(R u113 Z2719 113),(R (R Z5160 u48 48) u78 78)⟩,⟨⟨(R Z614 u92 92),(R (R Z7644 u88 88) u92 92),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1771,(R (R u126 Z3207 126) u128 128),(R (R Z5484 u56 56) u102 102)⟩,⟨Z996,Z2177,Z3710,(R Z6538 u92 92)⟩,⟨(R Z1147 u88 88),(R u49 Z2495 49),(R (R Z4636 u56 56) u102 102),(R Z7109 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7223,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1292,(R u113 Z2550 113),(R Z4934 u60 60)⟩,⟨⟨(R u72 Z384 72),(R Z7445 u92 92),(R u72 Z384 72),(R u72 Z384 72)⟩,(R u26 Z1525 26),(R (R Z2838 u87 87) u127 127),(R (R Z5232 u60 60) u87 87)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z7738 u92 92),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1884,Z3454,(R Z5693 u48 48)⟩,⟨(R Z1038 u88 88),(R u107 Z2238 107),Z3866,Z6851⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7261,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z1319 26),(R u113 Z2613 113),(R Z5037 u48 48)⟩,⟨⟨(R u26 Z475 26),(R Z7522 u92 92),(R u26 Z475 26),(R u26 Z475 26)⟩,(R u63 (R u32 Z1582 32) 63),(R u126 Z2983 126),(R Z5300 u60 60)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2006,Z3539,(R (R (R Z5828 u48 48) u56 56) u102 102)⟩,⟨Z1097,(R u107 Z2277 107),(R (R Z4160 u78 78) u102 102),(R Z6936 u92 92)⟩⟩,⟨⟨⟨Z161,(R (R Z7320 u16 16) u88 88),Z161,Z161⟩,Z1385,Z2672,(R (R Z5088 u78 78) u87 87)⟩,⟨⟨(R u107 Z548 107),(R Z7588 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u64 (R u32 Z1643 32) 64),(R (R Z3104 u92 92) u128 128),(R (R Z5423 u87 87) u102 102)⟩,⟨Z971,(R u72 Z2093 72),Z3616,Z6072⟩,⟨Z1113,(R u109 Z2356 109),(R (R Z4402 u48 48) u87 87),(R Z6999 u92 92)⟩⟩,⟨⟨⟨Z244,Z7414,Z244,Z244⟩,Z1489,(R (R Z2756 u56 56) u62 62),(R (R (R Z5168 u56 56) u78 78) u102 102)⟩,⟨⟨(R u45 Z625 45),(R Z7652 u88 88),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1781,(R u63 (R Z3237 u47 47) 63),(R Z5496 u60 60)⟩,⟨Z1000,Z2203,Z3733,(R Z6770 u16 16)⟩,⟨Z1154,(R u113 Z2508 113),(R Z4664 u60 60),Z7138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7230 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1304 u90 90),(R u113 Z2554 113),(R Z4963 u60 60)⟩,⟨⟨(R u72 Z392 72),Z7455,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u32 Z1533 32),Z2872,(R Z5255 u60 60)⟩,⟨⟨Z773,Z7778,Z773,Z773⟩,Z1888,Z3462,(R Z5720 u48 48)⟩,⟨Z1044,Z2242,Z3881,(R Z6905 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7266,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z1323 26),Z2626,(R (R Z5047 u48 48) u56 56)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z7533,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1586,(R Z2996 u90 90),Z5321⟩,⟨(R u113 (R u65 Z876 65) 113),Z2044,Z3547,(R (R Z5843 u48 48) u56 56)⟩,⟨Z1101,(R u45 Z2311 45),(R (R Z4180 u60 60) u78 78),Z6950⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z7334 u16 16) u88 88),(R u72 Z179 72),(R u72 Z179 72)⟩,(R Z1409 u92 92),(R u49 Z2682 49),(R (R (R Z5110 u48 48) u78 78) u87 87)⟩,⟨⟨(R u107 Z557 107),Z7600,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u113 (R u65 Z1714 65) 113),(R u126 (R u109 Z3141 109) 126),(R Z5449 u48 48)⟩,⟨(R Z985 u87 87),(R u45 (R u43 Z2103 43) 45),Z3633,Z6314⟩,⟨Z1128,(R u109 (R u107 Z2419 107) 109),(R Z4496 u48 48),Z7044⟩⟩,⟨⟨⟨(R Z273 u8 8),Z7421,(R Z273 u8 8),(R Z273 u8 8)⟩,Z1497,(R u126 Z2769 126),(R (R Z5180 u60 60) u78 78)⟩,⟨⟨(R u109 Z657 109),(R Z7656 u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z1815 107),Z3328,(R (R Z5527 u48 48) u87 87)⟩,⟨Z1004,(R u43 Z2224 43),Z3763,Z6797⟩,⟨Z1160,(R u113 Z2513 113),(R Z4684 u60 60),(R Z7173 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7246,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u26 Z1309 26),(R u113 Z2558 113),(R Z4998 u56 56)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z7459,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,(R u32 Z1574 32),(R (R Z2891 u88 88) u128 128),(R Z5281 u56 56)⟩,⟨⟨(R u72 Z808 72),Z7838,(R u72 Z808 72),(R u72 Z808 72)⟩,(R u109 Z1936 109),Z3489,(R (R Z5744 u48 48) u60 60)⟩,⟨Z1088,(R u107 Z2269 107),Z4076,Z6913⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7295 u16 16) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u26 Z1327 26),(R (R Z2653 u56 56) u60 60),(R Z5061 u78 78)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z7567 u88 88),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R (R Z1621 u96 96) u127 127),(R u107 Z3035 107),(R (R Z5335 u48 48) u87 87)⟩,⟨Z921,Z2050,Z3574,(R (R Z5854 u48 48) u60 60)⟩,⟨Z1105,(R u109 Z2317 109),(R Z4244 u60 60),Z6967⟩⟩,⟨⟨⟨Z187,(R (R Z7354 u16 16) u92 92),Z187,Z187⟩,(R u32 (R u26 Z1414 26) 32),(R u113 Z2712 113),(R (R Z5134 u56 56) u78 78)⟩,⟨⟨(R Z588 u16 16),(R Z7634 u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1742,(R u126 Z3202 126),(R Z5476 u48 48)⟩,⟨Z992,(R u109 (R u107 Z2141 107) 109),Z3680,(R Z6458 u88 88)⟩,⟨(R Z1142 u88 88),(R Z2484 u128 128),(R Z4544 u60 60),Z7073⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z7428 u88 88),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1507,(R Z2783 u102 102),Z5193⟩,⟨⟨(R u109 Z664 109),(R Z7693 u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1837,Z3380,(R (R Z5574 u60 60) u87 87)⟩,⟨Z1008,(R u107 Z2228 107),Z3799,(R (R Z6819 u88 88) u92 92)⟩,⟨Z1170,(R u113 Z2518 113),(R (R Z4700 u48 48) u60 60),(R Z7190 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13911 ok13911)
