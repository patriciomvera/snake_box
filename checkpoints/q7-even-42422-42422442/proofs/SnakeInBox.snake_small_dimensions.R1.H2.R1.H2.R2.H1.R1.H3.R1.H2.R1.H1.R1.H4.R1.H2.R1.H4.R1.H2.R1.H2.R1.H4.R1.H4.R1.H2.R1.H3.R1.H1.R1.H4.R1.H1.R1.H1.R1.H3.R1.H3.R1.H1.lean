import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 1071971071530221604) (lf 57349)) (node (lf 12416524453) (lf 774698303697911824) (lf 12416524453) (lf 12416524453)) (node (lf 110514274869385) (lf 7379535391378320605224) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 882780298318807048) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110510650499207) (lf 3309933) (lf 8560145031993947045938) (lf 110510650499207)) (node (lf 1581201) (lf 900799098364952592) (lf 1581201) (lf 1581201)) (node (lf 114912858316945) (lf 113261912113206) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 1062963870396416008) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 102258473984024) (lf 1153052362060709992) (lf 10134659219)) (node (lf 106115288719529) (lf 864793387331960856) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002143725928598) (lf 9372026953419035902006) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496542763149099064) (lf 134154378182668) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014166282383) (lf 13691805772) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028284) (lf 112160789856286) (lf 175926223028284) (lf 175926223028284)) (node (lf 942183) (lf 122606552645644) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 855781796473192498) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293511) (lf 855775192826740774) (lf 1597575)) (node (lf 11611234443) (lf 9371657637358869921808) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 8855355982071061905448) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 140748226887688) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3342709) (lf 1098992670636671032) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 1008893184392282136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353681) (lf 112163071557696) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363537) (lf 13959954444) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691192343) (lf 13087522846) (lf 3691192343) (lf 3691192343)) (node (lf 67624193450027) (lf 918844280247222296) (lf 67624193450027) (lf 67624193450027)) (node (lf 761931) (lf 1080966173204283450) (lf 761931) (lf 761931)) (node (lf 17248985325) (lf 936842190511226894) (lf 17248985325) (lf 17248985325))) (node (node (lf 303139) (lf 918834390481076278) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7527109338470707314718) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 17181179999) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 1062953976402378814) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 936846590436851754) (lf 4630683653)) (node (lf 59927477723149) (lf 8855211853688846254096) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 123156845821996) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 6789167505832317108232) (lf 15906726093) (lf 15906726093))) (node (node (lf 43432789794827) (lf 3473791) (lf 127557308317756) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 11543085080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 13691191372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 114360349671436) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 13087604776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356244511) (lf 1080980466318344216) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 8855392024062220468288) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 1044949472289554446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026915284316102818) (lf 918841539252813888) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111747289221) (lf 900806794946347038) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 950367284923760682) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 8560036937906308562980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 8560145027595900534826) (lf 11208302727)) (node (lf 1958031) (lf 7379517363785671557136) (lf 1958031) (lf 1958031)) (node (lf 12322920488879339946054) (lf 9371783753541599313964) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438324303) (lf 8781478916191355863048) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 918823943845543952) (lf 1062963874020294718) (lf 1187857)) (node (lf 9076626847213796245654) (lf 13825064984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 7379535399074901999670) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 140749836845068) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797013) (lf 94566053412899) (lf 10805797013) (lf 10805797013)) (node (lf 17114341567) (lf 8855193846986918133790) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 9371900865823608832078) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 90170691387428) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 112163273244748) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 7084324435803647606824) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 17180647484) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 936849888569131044) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 1153049058962374692) (lf 155655)) (node (lf 128105521160357) (lf 918813493921251344) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 837761897721184296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 639585917903945736) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261177481) (lf 3342703) (lf 855785088431390776) (lf 110512261177481)) (node (lf 11611218065) (lf 8855391997673941401616) (lf 11611218065) (lf 11611218065)) (node (lf 132506252353743) (lf 12214796342) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 8781695088973470040072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 107215269134360) (lf 1220629) (lf 1220629)) (node (lf 12416630952) (lf 954865381221548056) (lf 12416630952) (lf 12416630952)) (node (lf 8120901717) (lf 8855301948771138011194) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 140753326931980) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 16107044899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389089) (lf 131951999451166) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 14161674252) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 114361558630456) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1062940778772791334) (lf 1335443)) (node (lf 15772115115) (lf 7379454313390888255504) (lf 15772115115) (lf 15772115115)) (node (lf 13893214411) (lf 9371873823335123632168) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 7231862342004387381256) (lf 1941613) (lf 1941613))) (node (node (lf 42332338626565) (lf 3424633) (lf 1153052358839484472) (lf 42332338626565)) (node (lf 837769598262853778) (lf 11274616856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8855446076609906966672) (lf 131954281152576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177961) (lf 765702099425329164) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 1080973869248479256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 8855337980866691924032) (lf 680011) (lf 680011)) (node (lf 16779215084) (lf 936849887092736014) (lf 16779215084) (lf 16779215084))) (node (node (lf 1351843) (lf 107214598504502) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 8855274911780210950174) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 116012436717604) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 140750643003460) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 828755793951522858) (lf 13221568645)) (node (lf 130303739125925) (lf 102264245534736) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601103884) (lf 6863008545114027376684) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177933) (lf 1153014972222357512) (lf 16175177933) (lf 16175177933))) (node (node (lf 87420906365063) (lf 107212047581200) (lf 1062977062656868412) (lf 87420906365063)) (node (lf 105015777091763) (lf 918828887084204056) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 13825409102) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 855777391849848844) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959676955) (lf 107213658980392) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 123153356161048) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126021966727823514) (lf 9371954901322555981888) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9408965512754617893054) (lf 1153049057485979662) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 105564055994432) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 918821193455861790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1071972721200316458) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 6789167521225479897124) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 1153029268155433002) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 7527109330774125920272) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644899552838074382) (lf 9371864818334892130348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584176538450182222) (lf 882780298319200264) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 149534722342920) (lf 107212048367632) (lf 1153052359242137662) (lf 149534722342920)) (node (lf 35737953558569) (lf 983064) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 9371783759039157452854) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 127550328635404) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261716) (lf 1144021519279570988) (lf 1261716) (lf 1261716)) (node (lf 140200551866551) (lf 6715389548831227346974) (lf 140200551866551) (lf 140200551866551)) (node (lf 193520556818520) (lf 1144030862041350228) (lf 193520556818520) (lf 193520556818520)) (node (lf 3252619) (lf 828753601639153702) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 116561319755860) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 109962437656616) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 140750239719486) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 882795691481989156) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 765703200144965670) (lf 1106053)) (node (lf 15637749897) (lf 86871082516496) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035209) (lf 7600923341861002149928) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 936830095480487944) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294115631238) (lf 3457393) (lf 1062950674377441336) (lf 900812294115631238)) (node (lf 12953395345) (lf 774706000279355416) (lf 12953395345) (lf 12953395345)) (node (lf 132505178579145) (lf 112162668904506) (lf 132505178579145) (lf 132505178579145)) (node (lf 202317723697256) (lf 78069352218636) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1243039678052057092) (lf 131954482479128) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399027) (lf 1144016568389681176) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 9371846811632964010042) (lf 6510288921) (lf 6510288921)) (node (lf 2056379) (lf 114359947870222) (lf 2056379) (lf 2056379))) (node (node (lf 106113677910161) (lf 1335416) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953526433) (lf 7084369466302363254814) (lf 12953526433) (lf 12953526433)) (node (lf 1876131) (lf 950352989393338382) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 104464342564924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3457357) (lf 936853187238281254) (lf 872488965)) (node (lf 24741897609229) (lf 8855193839290336739344) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 9372026945722454507560) (lf 13893197963) (lf 13893197963)) (node (lf 62129722466349) (lf 1153011673687425032) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 1062953972912341052) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 900812289282998296) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 123158724870216) (lf 1745107) (lf 1745107)) (node (lf 17248952553) (lf 855774093314916364) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159239) (lf 918841536971112478) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1008918473160097816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 7822338327135587500096) (lf 614427) (lf 614427)) (node (lf 14093884496544902398014) (lf 114358739238926) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7527136360068471586846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 950352991003951142) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 134154378543220) (lf 3522841) (lf 3522841)))) (node (node (node (lf 882795696851320965) (lf 3539287) (lf 882798990016872490) (lf 882795696851320965)) (node (lf 1564843) (lf 113259361976336) (lf 1564843) (lf 1564843)) (node (lf 1062963875027697860) (lf 9371765739143089799212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 8560090965708674318344) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 774698303698001936) (lf 1071986461069115452) (lf 13892722831)) (node (lf 105015777091735) (lf 1080958476085461016) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 139652204838996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1675403390463279188) (lf 1071950177184858124) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 69823216672799) (lf 139646433427480) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 918844283200045128) (lf 794719) (lf 794719)) (node (lf 141304358904033) (lf 765693304540315668) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 954849990474891294) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 116010825252920) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 8560054952304818077732) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852209157) (lf 3178857) (lf 1153049059365027882) (lf 40133852209157)) (node (lf 1071961176328683662) (lf 7527136352371890192400) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 9371954890327439704108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 1071931485487333384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940559) (lf 94560953065496) (lf 1153049061109858372) (lf 14026940559)) (node (lf 66524279136297) (lf 900819985864507416) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 7822320307239519846454) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 17180360716) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 12483584058) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 7600833264370896437278) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 950352988990685192) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3318163) (lf 801734202898137130) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 1144037463741677664) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 123156577386536) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 127557510496360) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 1071946878650122276) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 936849888703348774) (lf 1597573)) (node (lf 10994736873683535806474) (lf 7379409277394614468624) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 8855337967672552390696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 828750301493657608) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3195253) (lf 8707718987882426777656) (lf 2885804043)) (node (lf 1080969475229286544) (lf 864777994168942616) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 132505178579089) (lf 131953878499386) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194349) (lf 90170691190796) (lf 16175194349) (lf 16175194349))) (node (node (lf 116558232961156) (lf 756694358199435294) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064487979) (lf 954868679756480536) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 9371873833230728282170) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 8707601871202370748430) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813457) (lf 837769597188259894) (lf 15100813457) (lf 15100813457)) (node (lf 1153027620231119008) (lf 819742001653530654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 116009886548010) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 129753110380604) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 140751448358950) (lf 1409392645)) (node (lf 59926403964941) (lf 6715389541134645952528) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 109962706092076) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 8560036922513145774088) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 3359103) (lf 1062957271447273532) (lf 1171471)) (node (lf 31339772698647) (lf 1008898681950502936) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 113263388508236) (lf 1744981) (lf 1744981)) (node (lf 8255348851) (lf 1062939679260966924) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330428896601853558792) (lf 89620801847326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173726931304492) (lf 1080977167783411736) (lf 173726931304492) (lf 173726931304492)) (node (lf 2056415) (lf 9371864829330008408128) (lf 2056415) (lf 2056415)) (node (lf 141304358985975) (lf 140747018305550) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10773348921001831055364) (lf 102262634995770) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377215173) (lf 8855301933377975222302) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 950360687853895722) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 6272640672762163413028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 1071950177185005610) (lf 4764803079)) (node (lf 1368207) (lf 9664659472) (lf 1368207) (lf 1368207)) (node (lf 129756332400836) (lf 7600896322462261133356) (lf 129756332400836) (lf 129756332400836)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 13087408144) (lf 140753863868476) (lf 10671480967)) (node (lf 105015642841239) (lf 12482723864) (lf 105015642841239) (lf 105015642841239)) (node (lf 680007) (lf 16107110512) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 140749434142732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579275) (lf 900827139401121836) (lf 10671579275) (lf 10671579275)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 9372026963314640552008) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 140747420958740) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005875314855) (lf 1144024269602144328) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 1080950780041494558) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 14966980668) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 801730897652367396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 882803388063383602) (lf 40134926082057)) (node (lf 1974445) (lf 7527172381168909221904) (lf 1974445) (lf 1974445)) (node (lf 8781650092016033906830) (lf 102266795671606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 1153025967338799112) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071633) (lf 548888) (lf 140753059315816) (lf 14027071633)) (node (lf 66524816023577) (lf 1008906378532012056) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826967) (lf 9371864823832450269238) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164312) (lf 140750642249740) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357615247) (lf 12886237248) (lf 88521357615247) (lf 88521357615247)) (node (lf 9371810785588751548574) (lf 100066161770526) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 843877) (lf 116012436488200) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 114360619106346) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999369) (lf 139646433427523) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532535098123534344) (lf 7084369471799921393704) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751456828358694338600) (lf 17181696208) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277113) (lf 1153025969217847332) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 140751448342564) (lf 90117)) (node (lf 11342749833) (lf 9663873040) (lf 11342749833) (lf 11342749833)) (node (lf 114912455614601) (lf 7822257249148155150376) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 114358336192520) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110512261111943) (lf 3342701) (lf 8707718984583891894322) (lf 110512261111943)) (node (lf 1974465) (lf 9371846788543219826704) (lf 1974465) (lf 1974465)) (node (lf 123709085573321) (lf 116560447045686) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 1071971069651173384) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 102259078152216) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 900822184887795736) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777753) (lf 7379562422871689527354) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 17181573132) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 13826023502) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028280) (lf 113260301500446) (lf 175926223028280) (lf 175926223028280)) (node (lf 942187) (lf 116009885581324) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 114361155977266) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3375433) (lf 882796790993616934) (lf 1204363)) (node (lf 15772000427) (lf 92368640737296) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 918826691014000680) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 909820593553129611) (lf 3252619) (lf 140751448506424) (lf 909820593553129611)) (node (lf 11289920815357025861650) (lf 1080950779503951896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855446076609906966728) (lf 113262583201856) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17248952559) (lf 127554087092236) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080563219) (lf 819744752982736926) (lf 2080563219) (lf 2080563219)) (node (lf 102816351084699) (lf 927851479636181016) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 9372026955618059157562) (lf 1007709) (lf 1007709)) (node (lf 140754267570412) (lf 936846588557803534) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 319523) (lf 918841538581725238) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7600896314765679738910) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 950352990869733412) (lf 1597603) (lf 1597603)) (node (lf 3277077) (lf 1071961175657136190) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 8560090984400371990570) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 774698308798349328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153092) (lf 131952938975276) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726061) (lf 765686707470549000) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789794823) (lf 3506559) (lf 129756331606076) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 819749693805658136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 139651667968076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 801734195516096524) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 864783498371137576) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 116556286296088) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 954868682172563520) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 1062963870799069198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 9371846796239801221150) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 116012436766762) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 8781397866791225835556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 8707718980185845383210) (lf 13355786375)) (node (lf 11476983951) (lf 9371765723749927010320) (lf 11476983951) (lf 11476983951)) (node (lf 12322848423038629232654) (lf 900814491527741484) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438291535) (lf 9002839845076273135624) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 1071971073275052094) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 14227767320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 7527109351664846848054) (lf 974871) (lf 974871)) (node (lf 8523800691) (lf 104457765879820) (lf 8523800691) (lf 8523800691))) (node (node (lf 10738679956) (lf 94568939716652) (lf 10738679956) (lf 10738679956)) (node (lf 140200686117023) (lf 756691606870229022) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 1144027563506466894) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 114360216453156) (lf 3195139) (lf 3195139))) (node (node (lf 8486322021408760414342) (lf 1144026468625399884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 100066832859176) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 17181696060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 8560118002699601379364) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 1153051257985663012) (lf 155659)) (node (lf 128104447385737) (lf 79172890460176) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 9371783751342576058408) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992018976014504) (lf 936826796945555464) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 756683911430455428) (lf 3375473) (lf 882806686598266936) (lf 756683911430455428)) (node (lf 16174653609) (lf 9371900831738748370960) (lf 16174653609) (lf 16174653609)) (node (lf 123709085573265) (lf 139650191573046) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792662171752) (lf 1153049057083326472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46730922074131) (lf 109964249595928) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532897448) (lf 1008908577555300376) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385241) (lf 864793391090106426) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 140753863868428) (lf 2089211) (lf 2089211))) (node (node (lf 10805829777) (lf 16107462768) (lf 10805829777) (lf 10805829777)) (node (lf 12953575585) (lf 10604183582) (lf 12953575585) (lf 12953575585)) (node (lf 1925349) (lf 14966980620) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1044936279357980728) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3490121) (lf 1071947978161750054) (lf 1597587)) (node (lf 8633913990596238000266) (lf 7527028265980833103888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 8855446054063609479208) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 936838891573641224) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217707533) (lf 3449251) (lf 882809985133166652) (lf 42334217707533)) (node (lf 1089971177395601554) (lf 819747494782369816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906933904) (lf 12885884992) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 801730896981164044) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 109959216431128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007699) (lf 900825486644019264) (lf 1007699) (lf 1007699)) (node (lf 17181868268) (lf 1153022669206519822) (lf 17181868268) (lf 17181868268))) (node (node (lf 1368227) (lf 1144021519950659638) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 837756400163045406) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 122609506484260) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 127557308776552) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 936849888971784234) (lf 11074183301)) (node (lf 15906218149) (lf 105562780467216) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323595) (lf 7379517379178834346028) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177901) (lf 6789203534629336137736) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956871) (lf 734173610343907344) (lf 1071984262045827132) (lf 9731956871)) (node (lf 101717107957927) (lf 927836086473162776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 139651802185806) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528306045013) (lf 114360618139660) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959644179) (lf 1144021519011135528) (lf 3959644179) (lf 3959644179)) (node (lf 34638576148511) (lf 1144037459110920216) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 9372026958916594040896) (lf 6510321749) (lf 6510321749)) (node (lf 17249067249) (lf 114359947919380) (lf 17249067249) (lf 17249067249))) (node (node (lf 10846928731713944436742) (lf 107215269593152) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670170696942895236) (lf 9371864810638310735902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1098994318964588586) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 765702100633337892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1044949474168602666) (lf 1122313)) (node (lf 16040419471) (lf 7822257235954015617040) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967755) (lf 927836089292013612) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 114358336585736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 149534722326536) (lf 1144021517400522768) (lf 1044949475913433156) (lf 149534722326536)) (node (lf 35737953558553) (lf 17046683672) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 7527136373262611120182) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 129749620326412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1310868) (lf 12215148598) (lf 1310868) (lf 1310868)) (node (lf 12819325087) (lf 6862963501421172195358) (lf 12819325087) (lf 12819325087)) (node (lf 123709622460577) (lf 9372026976508780085344) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260675) (lf 91270203015206) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241189) (lf 1144030866671910996) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 112161460944936) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 140751649882174) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227955) (lf 114360215633956) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 801731997163995174) (lf 1138821)) (node (lf 128105521160329) (lf 6715326490739862650896) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 864783495485456424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 738678308946083848) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812294115631236) (lf 3482023) (lf 140749836877880) (lf 900812294115631236)) (node (lf 16174817449) (lf 10603446296) (lf 16174817449) (lf 16174817449)) (node (lf 114912724066449) (lf 113262180548666) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107241) (lf 114358738862092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039678253408260) (lf 10939727896) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638710399019) (lf 900825483422728216) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 8265060181606887161914) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 6272631653468280750094) (lf 17114816755) (lf 17114816755))) (node (node (lf 123705863954577) (lf 1597560) (lf 123705863954577) (lf 123705863954577)) (node (lf 17248559289) (lf 7527091324072197799966) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 116008006680590) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 107762877497404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1044949473900167206) (lf 1409359877)) (node (lf 59926403964965) (lf 756683910288834576) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 100067101294636) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144652) (lf 6789149491433807593480) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797121270329483274) (lf 3187075) (lf 140750239547452) (lf 9887797121270329483274)) (node (lf 34638441930803) (lf 918826688060915736) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 16175145169) (lf 882795691481792524) (lf 16175145169) (lf 16175145169))) (node (node (lf 819742003734659206) (lf 954870333990141982) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738222026797) (lf 112158239719448) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007643) (lf 8265060184905422045248) (lf 1007643) (lf 1007643)) (node (lf 14093884496544365527102) (lf 1044913185855340558) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773096719422698307588) (lf 1008913531397734458) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681115943859833552900) (lf 7600923336363444011038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 116009617293350) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 17181573280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3359067) (lf 114360618287146) (lf 1105927)) (node (lf 1400975) (lf 116557896908816) (lf 1400975) (lf 1400975)) (node (lf 114362968260804) (lf 7084387488397454164012) (lf 114362968260804) (lf 114362968260804)) (node (lf 130307497500845) (lf 1153019370268934152) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480971) (lf 774698305241579536) (lf 1099008059235991612) (lf 10671480971)) (node (lf 135802505339063) (lf 94566053412888) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 131956428636256) (lf 729159) (lf 729159)) (node (lf 1675405039932047444) (lf 140748897206284) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1269899) (lf 878301994438541356) (lf 1269899) (lf 1269899)) (node (lf 106115691405495) (lf 92369580261406) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 927851482454802504) (lf 778319) (lf 778319)) (node (lf 141304358772929) (lf 882786895388966932) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10847144912192639614982) (lf 1008916280780783688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912860231) (lf 9371900839435329765406) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 140751649833016) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 8707628904894762926116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 1153051258388316202) (lf 22541666230281)) (node (lf 1417385) (lf 8265006115321614434320) (lf 1417385) (lf 1417385)) (node (lf 8191291231262545068174) (lf 1080958476622889004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 1098953083654209544) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715081) (lf 94568939094040) (lf 9003074065242245660740) (lf 10805715081)) (node (lf 66524279136281) (lf 918834384642424856) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 900819989085880374) (lf 2023635) (lf 2023635)) (node (lf 66528440393785) (lf 114361960480780) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777399822) (lf 12482797626) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 8855211861385427648542) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976446263456) (lf 116007604027400) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326211) (lf 828755800662409258) (lf 3326211) (lf 3326211))) (node (node (lf 31338833158153) (lf 131954482544752) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123534404) (lf 131952670539816) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500509225) (lf 129756533751916) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506487) (lf 1098968476816998436) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 8560118003799113007142) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 7526983229984559317008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 900812292504485928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 87970057519112) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3228021) (lf 8781505964177399201848) (lf 11476787339)) (node (lf 1466419) (lf 900806791724777496) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 12483231802) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 93469226123276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 1080969471201902616) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 954865383637680186) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 747675607495917582) (lf 16846250171) (lf 16846250171))) (node (node (lf 15101075617) (lf 878304194132918326) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 9371765731446508404766) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 14161674400) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 17181179964) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 8781695105466144456742) (lf 2483134469)) (node (lf 33538124849165) (lf 6862963493724590800912) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 112161729380396) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 8707610875103090622472) (lf 16175177963) (lf 16175177963))) (node (node (lf 17043571204107) (lf 3383707) (lf 1071964470836232252) (lf 17043571204107)) (node (lf 65424767508519) (lf 1080956277062172696) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 116561923440716) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 1071946878649925644) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 107212987891742) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173727132655660) (lf 113257751363608) (lf 173727132655660) (lf 173727132655660)) (node (lf 1826971) (lf 7822347334334842257472) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 936853185627668494) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773348923200854310916) (lf 107214866939962) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 864777997927317534) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 116009885728810) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 6789149506826970382372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 1098971775351881770) (lf 2617368583)) (node (lf 1958055) (lf 139647641436176) (lf 1958055) (lf 1958055)) (node (lf 1695823) (lf 8264979109117012951084) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 936849886690082824) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 936856487383826494) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 12885426200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679959) (lf 139654083887216) (lf 679959) (lf 679959)) (node (lf 2023543) (lf 101159096745996) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 918828892922937388) (lf 12550660251) (lf 12550660251)) (node (lf 106115691372703) (lf 7527028273677414498334) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 1144024264971583560) (lf 1827023) (lf 1827023)) (node (lf 141303419248833) (lf 747687708834709540) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282290311) (lf 954875282128011340) (lf 12282290311) (lf 12282290311)) (node (lf 15503794375) (lf 9372026940224896368670) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 129757338239036) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 7010564478907416199204) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 1044932977064640562) (lf 79790579942186610048679940)) (node (lf 1581225) (lf 7600959357463881646096) (lf 1581225) (lf 1581225)) (node (lf 114912858317001) (lf 105565330604086) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 936856483759947784) (lf 17114718443) (lf 17114718443))) (node (node (lf 936836693155233928) (lf 1597464) (lf 140753327751276) (lf 936836693155233928)) (node (lf 66524279021593) (lf 1080963973643681816) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 8855446061760190873654) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164280) (lf 127557308317708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282395) (lf 12885450816) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 102265185058846) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 114358336872456) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 1044928582776586282) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 139651063988344) (lf 11342766245) (lf 11342766245)) (node (lf 12101532535098123517960) (lf 8264961092519480180776) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789404873) (lf 140753462091886) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178813) (lf 936856485638996004) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 8707908128071660404772) (lf 155653)) (node (lf 15637749925) (lf 864770297587499024) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013061) (lf 8264979106917989695528) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461608) (lf 140746615259144) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110510650499205) (lf 3162479) (lf 1153025970157371442) (lf 110510650499205)) (node (lf 1974417) (lf 8265060158517142978576) (lf 1974417) (lf 1974417)) (node (lf 132505178595529) (lf 123157516910646) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 1098992667415445512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013723795) (lf 107214866432024) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 918836583665713176) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 7527136375461634375738) (lf 6510288981) (lf 6510288981)) (node (lf 8523833459) (lf 1062977062656868364) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140627843104918) (lf 15033720928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223011896) (lf 116558836432926) (lf 175926223011896) (lf 175926223011896)) (node (lf 876611) (lf 14160461836) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 101165807665208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3408201) (lf 114360349851686) (lf 1335435)) (node (lf 102815948431499) (lf 6862945479326081286160) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181295691) (lf 8265069178910537269288) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 6789140484234552836104) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740152582155) (lf 3375481) (lf 1153049060304551992) (lf 24740152582155)) (node (lf 102816619585683) (lf 86869471903768) (lf 102816619585683) (lf 102816619585683)) (node (lf 8265082710607389065360) (lf 116561118134336) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194321) (lf 129753110380556) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080563207) (lf 878301993499017246) (lf 2080563207) (lf 2080563207)) (node (lf 138001260109995) (lf 954873077803057176) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 1144016568390189114) (lf 761883) (lf 761883)) (node (lf 17181917428) (lf 1153019370671587342) (lf 17181917428) (lf 17181917428))) (node (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 7822257243650597011486) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 116009483075620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 140750240350270) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 8707664936990316838954) (lf 10000343173)) (node (lf 11611234469) (lf 9371720687753653223440) (lf 11611234469) (lf 11611234469)) (node (lf 12249052438445024641036) (lf 11543707692) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177957) (lf 936842190108573704) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 130855843250236) (lf 9961376916589078724614)) (node (lf 93696104703966975552176150) (lf 837764092583575576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 123159127523406) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 828755793682972684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595987) (lf 900827139132686376) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 1144030862041055256) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 9371900858127027437632) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 1071971070053826574) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172896167502018) (lf 8265060166213724373022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1044951123436044330) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 1153012775078117412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 1153025969620500522) (lf 10134610055)) (node (lf 16040419495) (lf 7084387473004291375120) (lf 16040419495) (lf 16040419495)) (node (lf 12322920488879339945998) (lf 7822338316140471222316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13503584177088541573222) (lf 1153022668803866632) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1224988445433233416) (lf 1008913528579162128) (lf 140751448555582) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 15033171992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 8855274924974350483510) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800679) (lf 107756703416332) (lf 8523800679) (lf 8523800679))) (node (node (lf 10738679956) (lf 94566053601324) (lf 10738679956) (lf 10738679956)) (node (lf 12819325111) (lf 9371702681051725103134) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457348696) (lf 1008922872817385556) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 1044925284241702948) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 102265856147496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 114361960652862) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 1153022670682914852) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 1153055656032239652) (lf 548883)) (node (lf 12416524425) (lf 6198817656675055681552) (lf 12416524425) (lf 12416524425)) (node (lf 128106595131529) (lf 7379562412976084877352) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1152999579059339272) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 3408241) (lf 114361557811256) (lf 900799099506311300)) (node (lf 16174817453) (lf 9371954874934276915216) (lf 16174817453) (lf 16174817453)) (node (lf 132505178595473) (lf 105565599039546) (lf 132505178595473) (lf 132505178595473)) (node (lf 202317723713644) (lf 738668406630367244) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 46730922074117) (lf 112163272884248) (lf 46730922074117) (lf 46730922074117)) (node (lf 12886417576) (lf 1080966172666970136) (lf 12886417576) (lf 12886417576)) (node (lf 6510288969) (lf 9371810782835944980538) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 828750301896310798) (lf 2056435) (lf 2056435))) (node (node (lf 12953329823) (lf 16107044931) (lf 12953329823) (lf 12953329823)) (node (lf 17248559295) (lf 139648580960286) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 129757338238988) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 1062950677867495480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 1098969576328626214) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7600815242275805528080) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1008898683561574440) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 8560027915313891016712) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 114361960480828) (lf 9887652990688889487364)) (node (lf 1089973376418857106) (lf 837761893560287256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855446076609772716176) (lf 139650862661696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952557) (lf 828752495148040204) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998013082) (lf 1144024264971190296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 679963) (lf 9371846814931498893376) (lf 679963) (lf 679963)) (node (lf 2089087) (lf 855761998687207438) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 878307492936286266) (lf 1400995) (lf 1400995)) (node (lf 46734143692805) (lf 9371783745845017919518) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 129756332032108) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1153022671085568042) (lf 13221666949)) (node (lf 129753983303844) (lf 109960827043856) (lf 129753983303844) (lf 129753983303844)) (node (lf 130305886871749) (lf 7527091331768779194412) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 801715504489578504) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671497359) (lf 878288798419763216) (lf 1099005860212703292) (lf 10671497359)) (node (lf 101717107957911) (lf 954857684640038936) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 131955623329876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1675405039932162148) (lf 1044928579017981964) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3959644171) (lf 11543085091) (lf 3959644171) (lf 3959644171)) (node (lf 69823216705591) (lf 131949449314328) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 1144019866925072448) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 6272631656766815633428) (lf 17249067233) (lf 17249067233))) (node (node (lf 10847144912192706764834) (lf 1144021520621748288) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172895966150788) (lf 927828392710619166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 140751649718314) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 7010528450110397169700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 1062963872678117418) (lf 13745036271623)) (node (lf 16040386703) (lf 9371783738148436525072) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967695) (lf 9371873825534146887724) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 1044909887320457224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417992841) (lf 107212987154456) (lf 1062963874422947908) (lf 88520417992841)) (node (lf 66524816023607) (lf 837769590141796376) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 864791192066850870) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 130849266171916) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 7379472335485979164702) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441441) (lf 1144037459111116896) (lf 141302345441441) (lf 141302345441441)) (node (lf 3285391) (lf 114360350670886) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174537) (lf 1080987068958376032) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 113260972589096) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 140750239817790) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 1044925280483246116) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7010564480006927826982) (lf 1204357)) (node (lf 10994520700901422022666) (lf 6862900443329807499280) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 9371810772940340330536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 109412288176133265261412394) (lf 747685508200841224) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 3506545) (lf 936853188446240824) (lf 1006739467)) (node (lf 16174620817) (lf 819741997224149016) (lf 16174620817) (lf 16174620817)) (node (lf 132506252353741) (lf 116560715481146) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 1062927584632881164) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408787) (lf 13087211544) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399003) (lf 918839882200645656) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973286937) (lf 918836586618650682) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 738668408241160206) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454623) (lf 17046986878) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 7600878300367170224158) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 1071979316391034894) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 13959954492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1062963872409681958) (lf 2483101701)) (node (lf 33538124898317) (lf 9371702673355143708688) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 102266124582956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144620) (lf 747672308961034248) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 114362363183164) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 927833887449874456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 13422755912) (lf 1990867) (lf 1990867)) (node (lf 17248952529) (lf 114360215437324) (lf 17248952529) (lf 17248952529))) (node (node (lf 31337759301641) (lf 1008913529518686238) (lf 31337759301641) (lf 31337759301641)) (node (lf 1423172670715281452) (lf 1144026463994478616) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 104576584825608356753915930) (lf 8855355995265201438784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884494345342271550) (lf 1062927584633257998) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10773348923201055662114) (lf 102262634922019) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747322053) (lf 7822284265248361283614) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 116012436733990) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 140753058922600) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1044928579018129450) (lf 1006706695)) (node (lf 1958059) (lf 123154966773776) (lf 1958059) (lf 1958059)) (node (lf 129756332400842) (lf 7379535393577343860780) (lf 129756332400842) (lf 129756332400842)) (node (lf 15906480301) (lf 828737102253850632) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124955787) (lf 878296495001272336) (lf 140753326932028) (lf 113810124955787)) (node (lf 101717107859607) (lf 1144008871808172056) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 15033368672) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 97860561813516) (lf 16443662549) (lf 16443662549))) (node (node (lf 1532059) (lf 837764099630121004) (lf 1532059) (lf 1532059)) (node (lf 12953575611) (lf 6862945487022662680606) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 8265096218100487585864) (lf 1040479) (lf 1040479)) (node (lf 17248952545) (lf 1044916484390223892) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282306727) (lf 1080973874818842696) (lf 12282306727) (lf 12282306727)) (node (lf 5302181895) (lf 1008893186003435550) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 140752455139384) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 8781415881189735350308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 936849889508655154) (lf 40133852274697)) (node (lf 1581229) (lf 864770301345923088) (lf 1581229) (lf 1581229)) (node (lf 8781650092566125297806) (lf 9372026947921477763116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 140746615652360) (lf 17114734831) (lf 17114734831))) (node (node (lf 114909770817673) (lf 286744) (lf 1062977069367787624) (lf 114909770817673)) (node (lf 35737953443865) (lf 927841584031383576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728663) (lf 8265060179407863906358) (lf 1728663) (lf 1728663)) (node (lf 66528440295481) (lf 140750239547404) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613777367054) (lf 13087752250) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 774706005379743774) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909216) (lf 122604673794056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 93469226270762) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 1144046259834699888) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101460469257547055112) (lf 11275272232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751488355205487820840) (lf 17181573203) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178809) (lf 140748494700580) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 8707691956389057855526) (lf 1204359)) (node (lf 10994736881380117200906) (lf 8264852992934283558928) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443753096) (lf 9371846801737359360040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 114359947821064) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3277173) (lf 1153025970560024632) (lf 13624270987)) (node (lf 63225878437907) (lf 918821190502694936) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709085524113) (lf 139650460008506) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 101165807632396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080579607) (lf 878296495940796446) (lf 2080579607) (lf 2080579607)) (node (lf 67624059232299) (lf 105561169854488) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272265) (lf 9371900854828492554298) (lf 15101272265) (lf 15101272265)) (node (lf 17249034477) (lf 936839991487938574) (lf 17249034477) (lf 17249034477))) (node (node (lf 123708011454609) (lf 864791194952532022) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 7084387480700872769566) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 14966980768) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 114361961283646) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 1153049059096592422) (lf 4630618117)) (node (lf 59927477723173) (lf 7527046280379342618640) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625468997) (lf 113261241024556) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 8781397851398063046664) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 17043571204103) (lf 3408255) (lf 1098986069003108412) (lf 17043571204103)) (node (lf 34638307680295) (lf 92367030124568) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 123158993305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 140748494503948) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988180) (lf 1144021518340046878) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 1144027563506122776) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 927847084408291392) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 1153025967741452302) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692598437) (lf 1144016570873266234) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571875973) (lf 9371810767442782191646) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 122606955495466) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 747687702123823140) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 140748897353770) (lf 9597689991)) (node (lf 1564815) (lf 6863008529720864587792) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 8855274919476792344620) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574823) (lf 8560117987306438590472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892837519) (lf 878304191582781456) (lf 1153029269497610302) (lf 13892837519)) (node (lf 9076653869361651925158) (lf 13422362648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 17046683768) (lf 778263) (lf 778263)) (node (lf 8523817079) (lf 114361557778444) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 1008913530458210348) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117047) (lf 7600815249972386922526) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 1008918474770874444) (lf 2089183) (lf 2089183)) (node (lf 1157564758318907584) (lf 765702107344224292) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 15503646887) (lf 954875284275494988) (lf 15503646887) (lf 15503646887)) (node (lf 13490512007) (lf 1144001175227400222) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 17180549180) (lf 15638257831) (lf 15638257831)) (node (lf 3260715) (lf 8560090981101837107236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 1062947375842558002) (lf 79791760605864921497911300)) (node (lf 1384593) (lf 7822320286348798918672) (lf 1384593) (lf 1384593)) (node (lf 123709085573325) (lf 109963377180726) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 1153029265873731592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 100059182293016) (lf 140753461969006) (lf 1204243)) (node (lf 11511308769138242404392) (lf 100063611633688) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1630359) (lf 1008906380142968886) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466033208) (lf 129756331606028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521357582479) (lf 13087801408) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260921) (lf 105563719991326) (lf 35738356260921) (lf 35738356260921)) (node (lf 942181) (lf 122609506254856) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 1062942981286101034) (lf 3178761) (lf 3178761))) (node (node (lf 12416524455) (lf 711647907975200784) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 819747499211669544) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 828737101985054728) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244349) (lf 1044949473765949476) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 8781695104366632828964) (lf 90119)) (node (lf 101716168319113) (lf 900799095143333904) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 8855274917277769089064) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 6789041405042750504968) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261111941) (lf 3285391) (lf 1044949474705473586) (lf 110512261111941)) (node (lf 12953428137) (lf 918813496874467344) (lf 12953428137) (lf 12953428137)) (node (lf 114912858284177) (lf 131953610063926) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 140751448113160) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 105564055535640) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 927843783054671896) (lf 12886417590) (lf 12886417590)) (node (lf 5973385289) (lf 7600923351756606799930) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 140753058463756) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843104910) (lf 15033983072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575609) (lf 123155906297886) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 14965768204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 855785095008075832) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3424585) (lf 1044926379994873894) (lf 1597579)) (node (lf 12550758539) (lf 7084306408210998558736) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 927833890268758056) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 738665109706276872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626571) (lf 3408249) (lf 1153051259327840312) (lf 42332338626571)) (node (lf 133603213631667) (lf 1144001175226662936) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855378520966094717072) (lf 123158187999296) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 17181179916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 878304192522305566) (lf 3691241495) (lf 3691241495)) (node (lf 855786745484361882) (lf 1008916274136809496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778315) (lf 7527172407557188288576) (lf 778315) (lf 778315)) (node (lf 17181917420) (lf 828740400788733966) (lf 17181917420) (lf 17181917420))) (node (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 8264979101420431556638) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 122606552842276) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 114362363936836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 1153019372550635562) (lf 11074084997)) (node (lf 15906218155) (lf 100065222246416) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285601153036) (lf 139649520484396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823949) (lf 8560054936911655288840) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593089371192508422) (lf 139651063988259) (lf 17181573180) (lf 9961593089371192508422)) (node (lf 93696104730989123407757334) (lf 900814488306286616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 131955220676686) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 93462515236876) (lf 2007157) (lf 2007157))) (node (node (lf 2080595979) (lf 1080971124227833896) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956087) (lf 1080987063388209176) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 1008911877701107776) (lf 2056347) (lf 2056347)) (node (lf 9445881518900173848766) (lf 8781695092272004923406) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026915284114751620) (lf 1080971125838446656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 8855355976573503766558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1062965521945559082) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 6567806592340562624548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 936856486041649194) (lf 13355835527)) (node (lf 12819193999) (lf 7379535378184181071888) (lf 12819193999) (lf 12819193999)) (node (lf 12322920488879339913230) (lf 918828890037256236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13503521126143666995278) (lf 855758700152324104) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 149534722342924) (lf 1080971122617221136) (lf 1153051259730493502) (lf 149534722342924)) (node (lf 1515577) (lf 16107044888) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 837769594302578742) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 13959135244) (lf 8523800631) (lf 8523800631))) (node (node (lf 1310874) (lf 107213927415852) (lf 1310874) (lf 1310874)) (node (lf 105015911309471) (lf 94568603549726) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556818524) (lf 9372026969911710318676) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227907) (lf 1062939682751217700) (lf 3227907) (lf 3227907))) (node (node (lf 31338833174565) (lf 1080980471888609364) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 105564391079976) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 116012436930622) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 855774093315112996) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 6567806593440074252326) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 6346391609265000529936) (lf 15637881001) (lf 15637881001)) (node (lf 128107668971721) (lf 7527136365566029725736) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 666607515668217864) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 1044936275599523896) (lf 7379454313395251101828)) (node (lf 16174653585) (lf 756691601501437976) (lf 16174653585) (lf 16174653585)) (node (lf 123709085556937) (lf 109963645616186) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317723713640) (lf 765690004797243404) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1243006692703223812) (lf 123158389325848) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 102262634922008) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 900822188109135930) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 87970460172302) (lf 2056427) (lf 2056427))) (node (node (lf 15100813471) (lf 16107724912) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744801) (lf 6863008537417445982238) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876163) (lf 17181696012) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 140749837697080) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3391821) (lf 140748628918310) (lf 1089541)) (node (lf 33538124898341) (lf 8264898028930557345808) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 9371954888128416448552) (lf 15772278987) (lf 15772278987)) (node (lf 62129722662957) (lf 8781388844198808289288) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 1044939574134423612) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 864783491727163416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 113263120072776) (lf 696403) (lf 696403)) (node (lf 16175177937) (lf 90163980304396) (lf 16175177937) (lf 16175177937))) (node (node (lf 12282224791) (lf 918823944785068062) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 927853678659469336) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 7600977398250670227520) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902529118) (lf 882783596854083598) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 900822190994817082) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7379562407478526738462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 140752454975524) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 130855843659886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 855777391849996330) (lf 13221798021)) (node (lf 1400999) (lf 112159850332176) (lf 1400999) (lf 1400999)) (node (lf 130306155323589) (lf 819749698234925100) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 936846588155150344) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124972175) (lf 878294295977984016) (lf 140753058463804) (lf 113810124972175)) (node (lf 135802102669491) (lf 1008900880973791256) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098997070630109332) (lf 14228062292) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724918087124272316500) (lf 1062942977795899404) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 69823216705567) (lf 1144046255204073496) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 8855355999663247949896) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 738671706776043540) (lf 17249067201) (lf 17249067201))) (node (node (lf 10847144904496058220550) (lf 918844288233209928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 8855392005370522796062) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 140751649783858) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 936842191987621924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 140751448391722) (lf 13745036271621)) (node (lf 16040583311) (lf 7379562399781945344016) (lf 16040583311) (lf 16040583311)) (node (lf 131405532717199) (lf 954857687056285740) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735783) (lf 1062924286098374664) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731956873) (lf 107213658325016) (lf 140751448604740) (lf 9731956873)) (node (lf 31339772715033) (lf 864791188308672536) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 9371810780636921724982) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 134148203708428) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960965571011592206) (lf 12482723875) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866527) (lf 7527046288075924013086) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345375905) (lf 1144046255204139120) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293443) (lf 1044926383753330726) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999399) (lf 123158389522528) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 116559507521576) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 116012436979780) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 1062939679261163556) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 828753594928267302) (lf 1335429)) (node (lf 10994736881380184383522) (lf 7084261372214724771856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560226109437932765320) (lf 7527172394363048755240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 765699906710355976) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3178869) (lf 8560145035292481929272) (lf 2885787659)) (node (lf 16174817425) (lf 837756396002066456) (lf 16174817425) (lf 16174817425)) (node (lf 123709085556881) (lf 123157785346106) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 81367887151116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408773) (lf 139651063988248) (lf 14295408773) (lf 14295408773)) (node (lf 67624193466427) (lf 927847081589604376) (lf 67624193466427) (lf 67624193466427)) (node (lf 8120901657) (lf 927843785873408058) (lf 8120901657) (lf 8120901657)) (node (lf 17114816699) (lf 936838891976294414) (lf 17114816699) (lf 17114816699))) (node (node (lf 12953329809) (lf 17047249022) (lf 12953329809) (lf 12953329809)) (node (lf 17248559265) (lf 8264961087021922041886) (lf 17248559265) (lf 17248559265)) (node (lf 1892547) (lf 950352989795991572) (lf 1892547) (lf 1892547)) (node (lf 3293455) (lf 127554087092284) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 1071971071664439334) (lf 4630585349)) (node (lf 59927477723179) (lf 94567664025616) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 105564659515436) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 936839991085285384) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 1044942872669356092) (lf 9887797121270329483268)) (node (lf 34638441930791) (lf 954855485616750616) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 139651399532616) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 1044925280483049484) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 1080971123556745246) (lf 31337759285257) (lf 31337759285257)) (node (lf 173727132655674) (lf 954876376337989656) (lf 173727132655674) (lf 173727132655674)) (node (lf 1827019) (lf 918839885153534016) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 1071934784022216718) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274378863047984037892) (lf 102265521111098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 8265006123018195828766) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 950357389318963242) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 140753461575790) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 1062942977796046890) (lf 2617319431)) (node (lf 1564839) (lf 131951059927056) (lf 1564839) (lf 1564839)) (node (lf 129756131049668) (lf 7527109346167288709164) (lf 129756131049668) (lf 129756131049668)) (node (lf 8855504637150434525356) (lf 7010591485112017682440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892706443) (lf 10939924496) (lf 140753461166140) (lf 13892706443)) (node (lf 135802102669479) (lf 12214255640) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 139653010145376) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 114361155076108) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579283) (lf 878304193461829676) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 7084306415907579953182) (lf 140200686117051) (lf 140200686117051)) (node (lf 778271) (lf 9371900862525073948744) (lf 778271) (lf 778271)) (node (lf 17248952513) (lf 1062930883168141332) (lf 17248952513) (lf 17248952513))) (node (node (lf 100616656707719) (lf 109964249989192) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 9371954882630858309662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 14161674300) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1153014974101405732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 1153022671622438962) (lf 40134926016521)) (node (lf 1417361) (lf 9371810759746200797200) (lf 1417361) (lf 1417361)) (node (lf 8781650092566125265038) (lf 1144008871808794668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 936853185225015304) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940553) (lf 1335320) (lf 1071984268622545000) (lf 14026940553)) (node (lf 66524816023593) (lf 954863182198259736) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 918834387595395126) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 114362363183116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572064459407374) (lf 12885426211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564843680) (lf 114358336774152) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3449251) (lf 855777398426681386) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 139646433427491) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 139649252048936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 17181597904) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211577) (lf 936853187104063524) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1153022670817132582) (lf 1335431)) (node (lf 12550774955) (lf 711647914015047696) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8265060171711282511912) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1044923083607834632) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476885643) (lf 3309941) (lf 1044949475108126776) (lf 11476885643)) (node (lf 11289920815357227327522) (lf 954849988058529816) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178546321) (lf 109964048269376) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194345) (lf 10737909772) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910023) (lf 10940039198) (lf 1677910023) (lf 1677910023)) (node (lf 34638576115755) (lf 1144019866924613656) (lf 34638576115755) (lf 34638576115755)) (node (lf 123159866671304) (lf 1008908579166224442) (lf 123159866671304) (lf 123159866671304)) (node (lf 16846332141) (lf 765690006005432334) (lf 16846332141) (lf 16846332141))) (node (node (lf 1008911880453079184) (lf 878307492667850806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 581699) (lf 7379535385880762466334) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 17181179987) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1044939577892864062) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 801734196187250730) (lf 2483200005)) (node (lf 59926403915789) (lf 7600833256674315042832) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 116559775957036) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873069) (lf 1153012773199069192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789811215) (lf 3441023) (lf 140750642249788) (lf 43432789811215)) (node (lf 93694038668630720082395158) (lf 1144006672784883736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 131955086458956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 91263491948556) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 11275624488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244535) (lf 1008922871206674456) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 9371873836529263165504) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 936856484162600974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 774711505958748292) (lf 1144021520219095098) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377247941) (lf 8855337962174994251806) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 950363986388828202) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 936839992964333604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 936853187506716714) (lf 10134560903)) (node (lf 1958079) (lf 7084369458605781860368) (lf 1958079) (lf 1958079)) (node (lf 43435743043599) (lf 837764096744439852) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 8707691939896383438856) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 1044949475510779966) (lf 7600770206283894702214)) (node (lf 9076653869361651925142) (lf 13690830872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 7084387493895012302902) (lf 974919) (lf 974919)) (node (lf 8121147495) (lf 1044936275599491084) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 1080958479508570156) (lf 12550627467) (lf 12550627467)) (node (lf 12953575583) (lf 8264898036627138740254) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 9371954907919625748556) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 828752502127525924) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 1008918479804039244) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 94569274638376) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 17181597756) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 828752495416639524) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 140749434224690) (lf 79791760605869319544422404)) (node (lf 1974441) (lf 8855337954478412857360) (lf 1974441) (lf 1974441)) (node (lf 132505178595533) (lf 112162400469046) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 1044949471886901256) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 107214597963800) (lf 140753864622196) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 1144014369366392856) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023575) (lf 9371954895824997842998) (lf 2023575) (lf 2023575)) (node (lf 13872496543862660726840) (lf 130855843250188) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014166282391) (lf 13423370312) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441187619047702584) (lf 109961766567966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 140751649439752) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 97867272781874) (lf 3211529) (lf 3211529))) (node (node (lf 15637749927) (lf 756683904919994384) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147973) (lf 7084387486198430908456) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 74770817318920) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277117) (lf 1062963872275464228) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p33180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462c73d81a9038246440df42bb849e3912005ce6b057639dc0058e850b9645fc0d48335061e0c448c08e4e866b45fc71b82bb1cee0cd4722918f1cb60df415b81a304aa094c7418e0b0baa016c0e987cb0ec21fec19b45f582aa0caa19ad17f231e396c15d8e7706fa38dc0d183131c06025c11a8335042a0fa68d687fa8577002c74282bb07d10fbe0d481c687d33a042e5917f0352071c0278e031cf611642208c3b047246d215dc00b1d0a0ae63908e86801738dc0d191a51c2245fc8c78e5b03521b1c8d882b71cee39ac0058e7f040a17048c581c31cf600bc25e8e0318ca1aa4743838d05320384128825f1c8a3a0c3098235012e02b410c817ba35a1e1a005d17f231e396c0f785d30dee16ac8d28e110c4217e41f388990da6225c3b087cb22fe463c72d86f70b56469470881ef0ba618842fc83e711321b4c44f87710f4a22743b6881911361da43fe878b0bea0aec15c82b72356393c3638d7b1aee35e400586b91cf60e7402083ef07d20ecc272884d0eee20e445f84d102f630fc3188e808d730e8c02785cd079105ee44288690d0e174c2d581a31af6171c32b860d0c2e18742c38e831c8a1ae48bc87310cd21084231400ba34a384421b800b1cf60e7402083b2801710dc8bf918f1cb60adc73b91a51c2206a46bc8d7d0746013c2e683cb099e14648dd8e81089a46cc70186c3007215240888725001638741c680af02f603840cf51bb8d0e1a247438e83071a1cfc3ae4899897212f473d87658746013c2e683ca8c4345fc8c78e5b0dee16ac8d28e11035221cc3b288990da612f473d804f0c4146d61288e44a36739ac1588e0323660cdc19d830f046a0abc72280230c3a08aa8d9c0391cb607bc2e981a305d6043c00481cea36338dc0d191a51c2245fc8c78e5b236207941028e7f0b561bdc2e991b5097212f473d83a3009e17341e583e70bf246cc43851b59c6e46c4102917f231e079471b8e7f0ba6396c37b81a3236616ac44b86d2a3634694708917f231e396c8c58e7b0b6a12f48d88e7f0dee46d436951b9834607328dbc7710f4946d60f785d30346225c8d9c7610f9607328d8d17f235f06a42e081c098cb380c73d8d791d021164220824109a231928d6c8b30fad46ae0d191a51c2245fc8c78e5b01fe1aec15a82a10fce1d8440988972356462c73d839d0b6a010425e86cf07621bdc1f38e7f1d0e1ac430451aba2fe463c72d82b503461aec8d28e1101fe0a843f487650f9a07941028e7f0ba607328d2d17f0352012c8d28e810b8e071a8d4c7cd234f22d43f451a59c0618a4025917f231e06a40e385c10b9a172c73d845908823a1472d8e7f0dee33028cbce7b0882116461d517f8352092c1228e811cd6380c722919722fe39ec2e682730389468e2168454a343452c0b4519f8c7202d4440878d90b21e328cec51b099d466e3c591999146205a8bfce03007a092c74084410b620e7473582451c8a465c04b8611034a08b40d48273038a16342e58e850c7221ec43f87610ed21f5c40b821b07660c3c18c84bd1c9e45fc7085197812e18440d2822d03520054017804f009639ec708839d0b62110405a87870f161d843b487d7102e086c1d9830f063212f47278e85232b1afc156518f840206a48c58e7b231e07048c8c04b1c22380c0178015073a06a42c685a70b82171c2e58e7f1d023a1422084bd0766204c40b87610ed21f2c434878b232239148c9c097047202d28c8c25504a6093c7418e0b1c6e183c2e8805b0346161c0e986bb05620aac727518f840246360d481bea31706a402785cd0385462643f918791461f0a8c2c625014208aa8c1c5cb23031afc1568015038d45fe08182aca2fb18dc3eb88b310f545ee28c8572a2f3069402d81cea2ef1e648bac8bb0f6545ce35f86d8a2e30bdc17682f915550bc617882fb15dd45be0d7815102aa0ab28b6ca5915d201d465a516b80ae174c0e75169814215228b3c6dd0dfe45961c19163915222ac40451618ab215b42b587410a8611c2305c60b16b22f042f78bbea2bf224c414515d8ab2147424e8572819303248ab460b8c162d8c2f68b608c1717c42f98bd88c13182c2c48608a2b7156425885190a0145662ac847d085211ca8abc14f03053ee60d181a1034a3ee28aac40b07fe14028a9c61f0d09107638d87190b490566892818902b200b220bc41d09d6105a8a8c3a3099217241e6514f835218862e681c68c3f188430f8548a29b10bc2a4861f08f1452e0a881530059452642e9147916e210a8a2c159014520f621884788ef31de441e44dd89c6137439851438ab60f64214847b08e54506388913f843e0cb289ec559090644ee1ec8476a2730f642ac848308e544de38b8744a26b15642478570a2671c44394513188521142897c55d0dde1c5c3a4912d84d60cb2895c5570a2e047417c8175027e44a63d988bb0f4d449e2ab81490e1205cc194c7310f76219446143278652151c19351258252055c0c451238b7a180a890c6410c9e169288fc6430ca2169288ec15b0309446e4c989910b49446628b82f30df9445e1a2910ea22b1544282854b0ac9444e0a78184a2232ba465582eb1911443e0938170a21b15442888568a2171534884c551220f14442b151058096071a881c1a50626085a759c103055538a60d081b69c0338a401d80351c0138a675980311c51) (ReplayFast.packedGroup 6 0x7940058e2b03421f3c12b825d04be38dc7058e8303ce016c2ea8e5b03a60e1c2bec2b106090b262be8e6b04a239140058e2b045e0944722800b22a238aa0e6c2b70baa07320f1c1e3059239120f1c25103c50b260f182c91cd6473c5f04c53813e15225f0c00b1c56095c12e8e7b1c6d0c8e12f9191001638ac0d0825d06450b260f182c91cb6002c71581e70afb095c71b41e3a3a2078a165c24f23ae391215dd1830f85078e5f082bb03c60b2472d8c3717be0bdc62242bb85760c3c0058e2b034207941658e4518a638dc6be857c98a707941658e4505760c3c0058e2b034207fc73f85af04b63a0c30991bb042d0aee15d8be19c3a0e5c74342bb9cd6473c1648e5b1cee0df40f18c530626391415d81e5059746c43df88b30f960b2a15dc2c91cb6078c8e7837d001638ac5f08c5303ce0c4c15d8e369c231aa42dd85dd03fe1812191c6351c150b2e16482cb1cb5078e11682c91cb6002c71581a103c60c8c7224899835e22620f1c22d0592396c0058e2b03c6384471b41e3801638ac735822d0342096412b8e0b1cee026418982150fae22cc0f18e02a2c3184c31a4e1183ce38448a8c25d1cf7382c0dac05b034239ec0e785790afe06d48f486349cf706843e587cd116622d43df87d9036a15ec31a4e11801638ac0f3822d034239dc15b8e6b238e35f645987bf236135e60328500914313ac27691608fff221c3ff463581320862191c2471d02380c2d9803b03761efc45987cb059507360d081e703990b2e0058e2b049e094471b8e7703ce4602164d1d923be0b2c71b82c91cee0ac419191d10c6a39140058e2b034222843df88b30f9609548e548a1801638ac708803f114118d60058e2b1c2200fc73581a1045e471c45987bf11410c8e73591df059638dc1648e770562002c71581a10c6a0c8c11682471c8a380c8e388b303c50c8e31a8e6b23aa002c7158d791afa465c73d83231c8a08bc6be8d7923aa18d48cb8e7b064639148ef82cb1c6e0b2473b8e6b0562002c71581a1238e22cc3df8769114322848ed8e7e864701342e28323064a18746bd91510cae1ab439251979cd6477c1658e37059239dc158800b1c5606842dc8043232e391411791dd0f7e22cc8e3c7cb0fae471a8eec00b23c238aa8ebc00b1c5608bc0d091dca32f477c1658e37056247440058e2b008616e40d0825504a63a0c70585d500b6074c3e588b30f7e06ea31ace6b23be0b2c71b82c91cee475415282cf059a0ac40d7800b1c560684740823d0c6a1efc45987cb0fae471c7018e45064a47bc8cb82b1074647c411391d6a3e3132439451ef801638ac0d091df056239ac740823d0c6a1efc45987d7059638dc1648e770f96471c722821f23a947b62bf81d2a3af002c71581a1009a00b402991d703a616fc2e98e7e8c6b002c71586351cd6002c715823d0b6647828f5c5db082947a68d687bea3bb440c8ee8214a3cf06bc35f82aaa3cb06bc36182aa9037216440d51e390d21efa450c00b114238aa8f0c1a10375477e183830984f60c228eec0991d06098470551db841e0c328ead1d523b30e4c74351d5860e0b2c71b82b123a206bc0058e2b0342476415691951d0a16dc8ea8635037547560058e2b03421efc45987cb23aa16542c6820f0c0a1ac474351d9820e040c0b451d7801638ac0d08d791afa0f2c8aa91d59cfe174c0f581cca3a708c470151d19cd6473e0058e2b239b08ec70151cb84a63a0c70585d52393016c0e951c78626085c10a857f000e074a8e2c2730cad169e34485a6a3870f7401651c1812e02d28dfc39d097a0ec28dec1a1036946ee3ed88a30f8606d28dac341067e2de2881c613220546c60058e2b034206cc3b4c00b1c5618d601d8e028b4f183c31a457d8fae1f2c10b82150afe001c0e741e3812e002c7158e770342078c8d8821483c71efc0058e2b007639dc0d08d791afa1f6c3b487eb03c638dc0dd81b30afa169c2d985af0b7207940f38e811cfe39ec72d86a90c12181473583ff081616542cc85d9062614048da8e4f057a0a7a8dac2cd020a0aaa31fc51b0a01078e3df800b1c5600ec73b91b51cfe078c31f8e4ea36f1a4c303463f8bba06ac0058e2b034206ec0d985a70b6616dc2dc81e51d023a1473d86bf0746169431f860483c746d473f85dd03561efc0058e2b0076068418f81bb036615f42d385b30b6e16e40f2829f05463a047428e7b056203fc0f18e11002245443268604a36b1efc0058e2b007622860d085af03751dd6026915082bf1dd4450415d82be057401651b386aa0c9a8d8c3131cd51e2645a8788a35722ec45251a58fb61db48bc51918c263a0a3afc75f001d463e0d182b5053d1d8e3b1800ea307228c3fe518183460adc0e681cb0baa016c741826b1c1545fe451887ea2fb0e742da84bd076544160d491049af711342a447e791661f9a3d8c13f0ef71dec3d8489f8a861152088c6d1022246dc44f41c5835217040e24d77835207121e6c3a307992276443889c98cb172c0e0c1a90381226e0d491829133040c8ca48838eea220a434c8b30f95086e04b844122fa086a3d2c1a9009e17340e247778bae18123b8c43701691db63b487ce8ec3184410b46d38c32186c2a441e18b4a00b40f085a5005a1bc4310c13105c5071e0d485cb0d7e071c00a82aa866b1f340dfc8b50fb1002e00581fb22fe)) (q (ReplayFast.packedGroup 6 0x155c1c18805101222ec45587b3115205c427186fea507185c91a528185ee0e0a93fc69111524986455888ea49b0d2436e82f70aae0474930924c8edf003c42c876ea4f71c4493d520b8aae482a93ec11d027949ee1b6926aa4cf01cc09f510f8aae0d4488743238aba0c8a71ed15f0f59211e37f865f24ce22b2408c865108d1e7e408879e8f371eac3cd4e2f9d1238bc0f58e3c828322ec41a41398282135c09c52798eaa48ca935c55d24d549de91e8804a4eb1eac40451f9896247e22f0c4b10bc149ce2f9851300ee49c61e883f8a4df219c936c80f070949ae3a586750e8949a61db8458a4cf1a3c932c8931121498e1dc84ca8fdf1fbc930c8bb24bf20141c1525d8c921ca2900c55724011f3e1a0811d06fe1f3c715525b8d0644f2897c36902b644bc92a5259869e0ca62aa832885bb145c16e5257a47e1bf273dc5551cf549562af812f02b60622929c5ed07f14946214854884db09b418682e2a49f18a4394524d8f6622e40b885330e610b7609e82c90df90b6e16d84ff05b91ea608e87a8a41b483437c4329865205c2925c6ef245715743a7922a9d07157c741432386d20c8a924c6dd068639ea923c171248b1f3c1c152438aaa1b741a187090e6249063e583808eb715643ad9226a47f451c453519d8962467291ec8bb0fdd48ee0a78166a47319ec91a5237a32e2292424c8bb1092139291ac6e90dda16928e3d1c707054476299911ca467156424d851d0ae1203e408880ea4631e9c8bd813ca45f230441dc893107548b6324849908a948ae3858742a45301d409f5227894215da912c7590ae9488e3a68574a443144c90fc5ed0dfd48562ac818f24293a1620e8e8486b7053c1ad45638a1a158a90ec4b50a913a161b2832b065a0a9c742521b8bba181a90cc0750009485e8a58166a42b04bc1b89112a427034c01652118e1a1c92907c48d08ed483626f83f8a39b12542b84863900a203445d88650f66218c8e68170a417441c08e886702e21ef640887bca413125c2b952078a8e1c923f8c8ab0fe1481609e920390be1eae45587aaa4031f5c0b851ff8e221c928fec805101a22ec43287b310c605c429285649c9f0d1c72791808f971f2c45c43638aba0d8c88951c9a3921eca8ddc7150e2616923ddc7bb23760e028fdc55d0e2e0dbc3a444cf8962133a8fcc3b5099547de240842908a547d60938e2aa3e7107c22b51f1825e47428f7c4b1099547b64328862a3bb06642ba51d98c2e1a4c00651d782060aa28ead1290279474e08e8e2aa3a3062c88940938aba0ddc33a8746812302440088092a39f15741bb8742a36f175c2dd91b6a39b135c2b251cb8cf619fc2d2466f8cea1d02335c66b0cde1692436c55510d9472645d885a86b7157c1ad812f030921b62b2885b11761ecc45c886c819304b406447a98a1612bc3d451c790c646ee432880ca363216c8cbc8bb1171464638891838c921c9a8c0c5550dce0d1c398517b821205928a8c85b222944762aa86e706a21cc2742c2290b493a0e1b3812f223939ee3988e4f917222ec402837e9c6f0f6420d4e2b8aae0d040a4817090870fec412c843116e20926bec4af0a0a130c5f0d14922291ea6261813d108622dc3d4486d82e2138c39847ed86da1d0a3f5c5d70e811fa605f80e88fbb21943dd47d990c6219445747d786fe1f3e3d987cb91762012219c4330a911f0e2ac917a836f010c0db47698a3613322f0c3b50999177e17c8517027d173e03e87cb11661df21c3c5e10bbe1402191c717060b1bbc3a141078b36167c08382ac859322bc15cc8650f5d0a7e2dd8604842f026406241e38b7a18120ddce7703c60e1c727400d8b76195a002c2c91cee078c727800b1c56068410b8e850b6e1aec006831f1c8a094c12782551c1638dc741805b057a17540e987cb0f9a22cc45a87bf0fd20a8400291d1037500360f18e4f042e3a1435d800b1c5616dc0d082b91c8a0a7c71b825b04b20c147418e0b013208743ed88a30f861fac43682a3000a00340dd8587046617447408e111cfd0a7e15c8e4503c6393c10b8e850d76002c71582c91cee068415e829f0fda221c3e887dd0b9e382c1308e830c26175419145cf8132016c8f6821c8573078c72782171d0a1aec0058e2b059239dc0d08253049e09547058e371d060af402d85d5053e46a40e94217801638ac2e782170b660ae474045cf859239dc0f18e4f001638ac0d0857f060a38dc15e85cf1d0609541308e451c160c7c02d81d30f9a22d43ec91d71cd5173e0f18e4f059239dc1c3800b1c5606841828e370afe078c72782c91cee0af43098e4504a6382c02d81d30f9a22d43f48583053d0c16127825b2322391210bc2c91cee078c72782170b9e1da415882bd056638dc72d825b03fa3a0c2e88e7f0b7a181414183048ed3173c1648e7703c6393c0058e2b03421da4741825504b609847228e371c160c7c2e9805b013239fc10e85bd0d3e1f6c45187cf0396079430247698b020b2473b81e31c9e002c71581a10baa38dc12782591c8a382c18f8099043a1f6c45187eb053d0e1e1888e6a8597132436c41b9834206e210bc769001638ac73591cd03c6393c0058e2b059239dc18881a103761efc45987cb0fae085c1658e451c6e094c15e91c91c150c8e0e9800704390b260058e2b04a239148e982c911461f6c19142c98592) (q (ReplayFast.packedGroup 6 0x1b1c97f5307885a114a982c12105e604fa981c3d108c54c064288872a41b17b490652ff875212fa454c13111514bf633b8474a293452425f52fba3621592418c83110894be63a0846b0a914bde260914710ba1592265c54f0756132c26045358a6a230a3bcc4610d161de444a52f3a5e61d2297ac12900594bce32c8466a5e313bc8ab52ef814600b2976c5c907914bae2148470a5d31c241a58328a5cf108423152e58a62118a971c5af1c514b860aa8164a5bf1c2c3a252dd8ede161a96dc0d108ed4b663a68322a5af16fc1e4462183ae1882966d2cd0df147f642b91fd257a0ea436384d0a5ab4b4c09f514f809e453a969c7ab25154b463858742a59f1f642b452cd89be0fca95ec5ed0e014a2e42f8568a50b45d4907c85b0ad147f695088570bda0fcc26f86fea3e71c2c3a0466b8cd61d028eec42108c145ae02683c8a29b03349255127889615226bec65f08c122ee2df83c4916f00cc085807d0ec61dfa45ac04500921332459c1311157018c28048a9825600b2416c44308c2050441648a38aa647ca449c553257922262589284843716c410d48878aa247f2431c55110c505662af8158910b0524945487d8a9635f243cc55b229921de1a7912690df156c90741b78b7206da435c55923b9169e2d485a68c6b068c31a42f185ee0bc2432c1f122d51d860d2876082e7155c0b941cb8346072a2b4c5510ad10a860d382a08547069c15141cf8346073a0e9c1a303a508660d28218842b069410a421d834a08721d7c39d075d0ec61ce83b087670e741d944638aa6118a261c4af098512fe25784be8acf15442b347318aaa1cc20bbc55702ed05be2ab816e82eb155c0ba47338aaa1cca397c5550e5d1cde2aa873688d3154c23444678aa6119a230c55308c111962a98464836706840d9453590ca14d2410c865104120ae432882a8ecf228c3b3478191461e02428c8b510a11d8e45a8762902b22d440a47c1916a1f0242cc8b510f9185644986149063224c418479d91261e72425c8ab1095215e45588a8909b22dc426482f916e20ba3f1c8b70fc5213e45d884e9007200c4444855900621da40ec80310390f5e42c83d68f2f21643cb478390b21e0a3fcc8870ff11e8e44387a28ebf22cc3af4853916622123c8c8b30f21185643c86148b0f21bc2c3485190d6161a29ac8570a69213e4298534909b215429a44e590a21392425c84d09c9208642784e4903f212c27243d790420f5a3b9c81f07ad003e3b9800e8ed71dac00747678ece003a965c6dd24b31c240a49258a593174c0e8c1a303a1158e2a88562a58f049c0b8c55702e14a3e35f8105059a0aaa8fcc51b23f11cd62aa8734a2331b8488c51178aae445a3f5c55d0fd548262ac9208a4d71d54947513b890a44ea92ac70b24d51d6e0ce875a86c706341b151d7835e475a3b4c4b10ed1488e2ae9222a44b1564912517d808245f28b0c1a522c103262af80c8a2af157c8ab51738b9645ca8cac1af232944de2ae9136907b156c41e43c587460f121e5c3a307951b1625a86c4838706a40e145778ab215da2b9c5590ae515c62ac857089a312c426844cd8962133221ac3a708690f1e1d183c687930e8c1e444738ab611ca1f2c3a507c908ae0d6822a88eb156c23a44718ab611c223bc55b08ed11e62ad84788e9315743a447418aba1d023a2c55d0e890ab60d782ac855f06bc15742ab835e0aaa154c1af05513ace0d78eb2a227157c88941838abe060a0c2c55f0309061e2af81868e8715743a147478aba1d1a419c51d1065492e1b3925486b706341ad435d86ba492a8c2c1ad230944d628e9134a24b157c89252278ab2066491352c58092022a961c14f258304bc1b881898abe06228e8c55f025e0dc48e852bf87b6140295ec16f0a62118a95dc42108854ae600e8118a20f14442a8813f2406441a3d8c5110f62445295bc42908a91ec63d88866a56b03340ad836b0abe062c0c352b1a46e1bf28f8c55d06ea47c20eec1dd0bc503d607a8090a4c71654302526189621b5c93147eb8dda1faa335c6d70daa19aa8e6c11702c50fde2f983f68c7718ec91a517f8ab60f6428048338ab2123c2b94817a2fe205a413d261104d20a64328832904b15648e647ed8b82181a3d7c55d0e2e1fb2265c82507e50fde25880790a2e0bec95884e309be04fc3d687af1126219441488af07ee1c041d486c709954ace44984df10520fe22b2c5510ac94ac6258851705f617cc95786ff09c222b4457889310ca20a43d783f702720ea408484cca55f145c17d80790be64ab609f82c90dfd4aae23e8450a553155c08e817091231574404880b1156224c45488910dfe1a3c36d86590e811f2e3e58382a357042426747b389ae1eca41ad1ab10694a9e4028380a54b1c3c38685a4a547151c39452a19156209a94fd20302714a761819092a533191494c529b8a2a04fa94cc63b0b4944ee33b913aa4931554924466f8e961c2c33752498e12492294bc6ff114a22e645d855511721cc22bac5590ae919be2ae866ea52b1f6437f52938e1215541a686e70e6121b6436929189ae1354194528f8ab2064c913528d8dde157432c83730e9147ce34584610c5247ca945c50f0e120d3c43652898dc21bfa182c55f06ea0c12943c141104544ee2af80dd2275130625784c0a50b132c8fc83b90cad491e2ab92468f67) (ReplayFast.packedGroup 6 0x61c08b812d24255296218802ca94711dc23a84fd0a8a0622a50c51b0bc1527e30d8434a93b045c0b5466b8e1618ec3355353865a4d4c193549ba46a1d1a91cd1bb08471d0c91c874487af14a421084231092161c02c83d6a93317dc42a87c8a7c74f8c2fb54978e125002a4ac15b030d524e27784fd08314b1e9ed92c6a92316bc714948fa3c6073aa46c0150555522e2cd86d8a9131d5c8c154878dce0b0a9d3d3a7075d52160949112a907053c0b254818caa1c9aa3fc65508ad51f62fb807d28f71e0c43a547988da12a2a3bc42108c951d636382dca8e7192c3935471843e0c9aa37c711065551b62a18744a5eb04b497a4d7d88420f446be546b819a061aa34c48b0aed208641086fea8cf19643a0546599b617b465b546390ae1bfaa30c4970aed517e28b80752609517606e8186a8b7166c32b545982a210d42a453f18a8e058a0bbd3f102ed515e0a88164a8ab047419448318a9e0eac4185453845609ac38a8748a8a3461c3c55447a8a2511c6455451a8a232741a58b8ca8a30d341a88b7aa88f511c63c544f820204caa26c5950db14ae600892b8a897012c2e583eea893004c0118118a77f4f0c385922b0e4e1af49df47a98a961ea2a23c34f16f12cfe2878b3ea3ab04748ea92a8a88b1c343935443a8661c9aa20c04d079950fe32f8b06a87b148c2b2543b824e04845524b3f8a12145c59f54398a9e130aa1bc5db0bb21402a1ac7252867151c0b35431823205440b3426f84de11caa17c54b09852c9ea178d650a1e145c2898b26a85f14142858507164d35965a185111ac909be1378470a7eb20bc223433b8b7a4fd215dc2bb06755006a008564a85b4814885542b824204f2a14c1030231509e0aa8166a4af153c92b542587561302a11c6fd0fb21592a10c51710ae1eac37f84e30279507e35f8eb2a83b026410a541b891215daa0cc5250a460ca2a0bc355227d505610f832ea827048416e5411892a15daa07c51d0ae950361a28127110e0dfa9ddc1552775502e1dd81170ed1502623b84eb0ae14fa69f48412a80f46b410c5405892a192444f9182a807192489854019172216a9ffc64908a14a0e2e19282a7fb004c0464ac7959244d4563534f87a24d3a007c81d001d4fee03980e8a7f3026c01653f7810600b29fac5bb0e554fce23684aaa7e34ccc23353c1a78247fa933c2fb24cd4fae35f93eaa7df447442d53ed86aa0caa9f5ceb302d14fa602483cc86af4f0c3a7870b0e4e170c2ae815506ae44dc196922b0c2e06b4279923527cf0e9c2a453e58cea1d1a9f1c855001d4f8633a9136a7bf0ea422953dd90ce1e7c07453dba3924452883cc370336441a9ecc6c723fd4f5e1b086830e8d4f568ba936ca7a713fc0c453d180ea17b498c510f8696052442d9175258d441e8838c408fe71fcc3f887dd117e443a9e7c1d517bd441e8838ac090db05241a7870910d94f3636e86fca74b05540b440878106021c0165107986e4e9461f8c37188a441c61b93cb831a2d9a883c54b023a441c9dc53c9821205a29e3c5fd0bfe16929e2d3c30e161d3c39385c324564a0c3a253c38e9e1c2c39253c186561c9c35f93bf8b861b62883c07305f6441a9dec01323414eee38b832aa77309ec5ef53b785f617bc38053b58d061d229b3c0bf26ce11929d9c16f2763050c0b453af8a62111a9d6c22906594eae05f816ea6ab05249aa53a980e61ec29d3c81d0f914e960cb8a368cfb19f433c85a4a74717141e453a18e821d0c32c833d273a119a1f2c3e50a014ba609392e8a73f02fc9814831897e20c4224523f897e48fc37c539d907e1ef40b94821904222ba9cdc6e7109622fa9ccc3a908ad45661f080db22b14e5e3de88b0a72b47b42b253938e2e1d229c8c3d908e14e3e89092a50e454b3626784cd0d8e0ea4966538d8a5e111a322d1ed0acd18ee322863aa717151422a53898b920f2a9c3c0bf02e54e161e891dca7070f2c2e28454a70306249bfc0d301b200b297ec47f08524bf29bec3d111254dee9a18728a26311fc898537986d21d229bbc2a70d894dd62148478a6e717341e653719f563db40f58f62a6df20ec430536d86964dae0a492c6a6d3197c233846509c24d9e298816ea6cb19643a453638c2e195a9b0c4fb08f14d7e385874b263d4d762a18728a6b720ec460873490870eac2a7884309814d6605f8876a4af495c261535782124c429aac34f25514d4e3618eb2a6a31184917872ea69f047405f813b269b1eac989534b883e110a9a4c49b0a3a15ca0c2c14f025e0dc40c2534787a202fc98992a107f14d1636384bea623145436384d107520fec98883f4a687150c22b41d983b21bc42f153418092023299fc6ef06ea1d228e7c70b239d4cf60aa8711265d4ba60a492e8a6770174046532b8dba4caa99cc11d112702fc44953378e2e1d0a97cc1550e2e4be299ac7430e820cf432c817508ca4cce41d87b8a6634a942a4532f8e4e1c942a485c30c36195a996c4e30df94cae32f872ea653179420c5327a24210ac22853258a5e1cba991c5330e6144768ba9197221f447488753218e9a1c2c98fc6ef06e61d0a98ec5190ae14c6e36e872ea6334c141649288a62f056c0c45315808a0232989c7b71072224a988c4e10dee04fa987c6290d194c36384930b8dba1cc28d5c6c723554c2630f846f08694a261799288a5ff)))) (q (q (ReplayFast.packedGroup 6 0xd861b0828c9f870e8c1d285970b1e146c7e1554387460e9c24c8452a5570e8c1d392aaaa8314648f7553f87460e942cb858f0a3a12747e1c413082a02243024e89815620c2717ce891c5e07c40fb8fc2aa7b0e8c1d38456aa77156ca96511b8b1e16842ce8597223554e62498452aa6f080c0e14f478cbe02fc7a3503b8a8e1c9a803c9150bda242a744ce89207607a480344f989f21522a6cc54d28453f4ea6c89ec9d9f3f4c7675535869e54ce398953189c605c2a97c1b11d8e08f475c552d874e12cca95c1552a531c442a45387869e4e1aa93c47f27ff0e8c1d393feaa4b1c2c2ae9523874e12cc0a78548aa430e8c1d3864908ad4f6e9ed8170aa3f04bc171551d848e195a099c1330a01546e4f189d9075627aaa8cc2f92959209e93888270d21482e24581990aed36be0ea836505c536b626483ca9b2b148c299920a9b1f197c05f8d949b1b363c6d78de29b0336b46c38d81047a3632a8bc1af035a0cba432c1a310c954568f181b8aa2715742ac875caa230ccc924550f835a08ac2ce802caa1b15344365509aa1206e2937d26f2229542e35d82a2a9eb08ec01d94f49b5f08ec6d74ddb82924aa26d6cdad047e08ec6ed55098f061f1aa83c5930cad36b66d382411b59541610886b3053153d6a7a91e0a6b71c949ad8728aa0728841a08a6caa030d3c66f54ff8fb6175402d876d03a553f63088218a55b047495654078c26501a31bc60f0c6d53ee022808ea9f3038c02a807aa5d31b9c97454f7a3c6539a5c7c349068e0d0c5c754f5a8a202b2a79c54b10d930561a78c14869b0d441a68b9ca9e3015c9e254ef86963432a76c099043153ae02b81d0a9d3184c10c54e780b64f12a72c05b039552de1a48c0aa933016c0e753c58baa073a9adc64b0eb948ae02d85d3039d47a62b385690a42134c231518f8bee21543ea5189807606ca160d1e904310afe16084e3057d451601e83af233602ba857c0351c5142062d9903f231218da821c5d10b5e526481fc03b1c51406e03e881d0f0906461af819093bb02fc942817293b727744ed802c83230644a35501581ba492a338c67107be11c206ac0d52289403e20685bf00920f2a418c50710613f7628685689f8f2c4c8fc8b149f83197c7e0872f09aa137c2b2936f08c13f0646088c3107647b423084d30ac93aae32f8d7d0dce4d6a71cc6bb231d38b602485bf081a0f224afc61d0b8e092432b430984925342146c74f29ba0c2414693c50e1616742c7874f0e8a1a6413a865686770cec7f18fc103da38b219dc33b03ce07cc71c433b9cba07a480d43098e161d3c14693c52456163c3a2865506120d5c85743098caa0a349e280190b1e0fbc32a828d278a48ac01583090dd20d7419d895f1d5519d628786750ad13dbe932886086770a349e2922b00561ba41ae833b12bf0d5c1574675a96e218219dc28d278a0c243a7832712ae411c83f831321090a36184874f0e161d140d781a9035a0a34755867512bd0a36116922b0dda1d3c143828d06763dba4afc27b12be258c184922b0dda1d3c19d8bdf0bde3f1a7edc3e70c053dbe18481ad035e0c9c0d4900f1fba3f647ed8f6ea01f09d45ef4fdd9f8e06b40d581af03d6403c80a9013062652c27e3c1ad035e0c9c0d48fdd20f64204821822f06263dbe13a89549ecb17142e4872a9dab2fcc2f68be89d87193c3934e1f9c3e3dbc0f48f649d573aac76a903f04763b0a76ac22f04623b52755cfc71fb208d475554d7a9ae3f5c769823b20b9535ea6b8235045e3af2a6bd4df1fe93f4e7e98feb04623b9a7e9c235045e3ad2767d0531d9608ec7e74ec79d9e3f4c76382331d5d3f4e11c94d69d9f3bac7f7823120ad3ae675c823504763f4a75ccecf045e3ae27edcfdb06263f1a8dec1eb2379538e11c90c2a847143ca1149999332266c91a4693a0e208bc804429f8d260a7a857c1ad0c4642bc11554dd8e161c9aa6cc9ef0bda274aa6ac31920c942be0139234a0c3418418f831120a94186857831920c14efe3cf886686131d3c38593bf29aa48ac27984ed06ba157418493c504ea253a184c3a707461524266816106120e62a6ad22b0e9e1c2c3a294dd045a0d5c39394d529c6536482e874f0e161d143938617035a08ac01393c4a9c70c4418c94e30476095476454e384aa3f32a6ec35729b9538623e8570a9bf3bc4118905ca9bb52c44ba93c486770cec30254db9d3608bc74c54d9845a0c7c7718239046242c4a6a8fe6a9af08fc7e554d58c2e171ca6783eea52b143c2f792950ac9534e101918ca9a3171c0e054cf802e006491a54cd8a3215d2a65c50f0ac953260c6923a8cd719ac39354c788ca53162908564a9870424a5051cd89da024a8ddc7450e8e1bb48dd40c9829e473406454c18a9a1592064c0c9242d52fe28880750ad2480c98254bd90be442a007c00f07614c0698085f6a977012c02784cca97301d465b54a795d6506609386e10a1e0d44a0c93efa7de1592a09c8570f56529a967c50f259e487a2f0c51b23f217843638109282552de932868ca96b042497054b3821205aaa58c1af035a0c9c4b854af8f7220ec3db8557295d38f628b85ed00ea04fc71e83faa95f02fc1e8884b0a52118aa56c517027952ae28c9224a7a3145c9e854a78a2e529c88c54a98a5e1182a53d1ab0279504e3709412a4275214a419113029e) (ReplayFast.packedGroup 6 0x896153861d0ca20894a2a44e9874654b427491eeabf3040c15655e7820e1b1c9e18f8d992e335cae28ae4871b0decade8687020e1b1c21b8f8d02aa1c448ff838d2bcd3e3608386c727860decade95f90e560e4cae58f8d0c6209d462d55f986f656f4140862904f657e2b01c6f10dd6447a2cfc5910b3e195aafcd5f915c95806387822a820f52ac08355ff82a608aaa55c19b2955579e1968711284e0e5c8ff87270dae5472083c361020e572c08495e6ab9709ecae555e799ae579c57255fd87ba18faa2dc58d28b5575e30e822a820f4e940835455835e0a940f04107820e4e5e1c8816aa0ef44649cb936c820f0d840b5827b020e0e5c3938703192e335c57281490dba0d3ca2a410784ea575c21b95cb06f656f434386570c3a05a41cb81072126413483b8319192d316e62d8acf2b8a31c291bd237244157ee34395e2a5af101c96b55f997e217bc08e8a5524ce57de34892650f5957d62e69104abe7055438b832cabe30d3c51d55ef85f62b02af6c81b0f8e06e2af5c6dd023a4aba16ec11d05b9579e08e95e6abd302fc23155e78dba0b72af2c05d0115578e2f78ed4abc32d141d58b2cab97572c57255d5abaa2b92095c2db05c604ac15655df83b60b8aaeec6830951576e08e93aaabb313a42a455d78b86171426855d585e63212ae9c1492b85355628485131aa957461ee841aab9f171c1f755cd8b9635daae5c2fb17e157263db87ab24cd571e1f08478ab8b1b74acf55c387a2565aae0c6dd255d56fe06d802cab7b0a0c44255bb94924b2c52d530d869e4c32adcc63b0e4d221644294c919514e8605f93a0910b221465455b78b8a51028a4c3ab22921592ad6c6830e92150c6b5c47508f20f64256461f8a92187c6b553ed8aba1c5c8b4832ca7ab065c0b54d6b8d0610d260cca3100ea3062680c2fb17e533ee179927c910b22145c44ce58e522d1e2a38168910b22146728b470a9a2d1c2878afb2b5a15941ab885b27aa2c32672c885023a33941ab8cfb1ad6340488582f310be215c3d59119295a1b1c08491ff072e4b8267dcce50e22055408e86dd2b6633ec17987f306a20b0c14d93ecab6750646434885ab662212adac11d02124ecaad9cae719a6442c42f87ab0a2e0554ad993c924f956ce17d95b184f62fcaad2c7291113146c4444ce5ab4a4f0c14686c7067a33948858cd299cb216c42f917510ae376c88c8ce4ab5f3acc8f3858d0b36195c39455ad968e2d3ca0c8afa910b0d7444255aba4064422ad4c6292b4f1b1c3944885910a569608e8c992596336a442cb47169e2c342a688849b5f13b42778daeab474f2409d55a185f22b72acfc11d24b1555e1a2834119d12e3e5c79557175956760cc94269c6f14742418e36ab373e442b790acab332024405885724ca1bf434686db28cd4cde89f9336a2cf0d2445c84d722cd1ece0a483410f66563299bc5590e9a4cdaacbc421017e05bcacad33308c549fe93f86fea4ef0a6c1c192770585561e8ba91972b0d564e1a282f922ca4462a0ac1550e225052ac8c349240214cc73d558f86661f3aac6c1490682491a99bc36d267a13cc99b5583ab063e629c6c88b111a465c41787310a464e328adc6f107be456aac5c115022e00b2ac4c15506ca450245cc6dd06920e0c92388050a6622e29fbd3c70a3a120c1ec8413083601249fb5587869218b69858533255118ae316862b10a156161a187cb2aa9560e86a856f218544a61a0811d1bb644a42ef558181ce1e64abfd175232e05cc299930aaafb145c17c86fea55b145c956557b82920d04199954c889302ac31884490d2220a64148894aaf33e1c7c283131ee54b463a692d0aac310841e89560a27f0db438b908382aa44fa831c15302cd4116822906321060c648585045aaf2415c1889044aaf30c7c189907caaef0e942598500a8b3008c25b9458aaeb18c4346557384b6095c3a4557187c2128a065c0cb03b655b2878c3ab0be643c2ab7c1530862028a170c4f3096a0ab4170556d87ba01a2ab5c34906862deaaabc3412aad55a62df83cc908f12bc2a7884c8e031b7442346fb8df6135438048438bda210aab3d1972aa9559632f8735245e51daab1c0d71079248e4918925005952561b59494a39f15d427691cea917162ca4555618dba1c2432f9350aabf14742418572a6cb0f4421084af0a9e0eac1f988230282213c230870326c929b6275857294c70344341847694bb298c536834714b955762aa9197109214ac985555b891615cc27584ef08e615140c155598a9e5092531c33f0686298a558c5ef0bda2ac2aabc33f06862e6a840c23f210126663778998a8a7026ca2954058eaa5012933c51724cd4ede28b93b6a43f143490f53198a2e4c62421c5071085132e28384caa57b143495e551d8c3a5472a82c0f72a090d361a3834ca9a716f43bb5305808a022a8dec5af2379359659f8d64a513145c94447738a2e4c121cfc39f0ee536b62e48dac853f175c14f40d5886203520dbc04729a506860d081b6a5ef14142a592f6899b146426652618a364982aaac70906864c2aaa9c7ab2aa320241c1554f8cbe52a4399554d8f7605caa52c47708ea0f84a52554b8ac6218493286908c7f12c431f554987a21182984c549013a4c22aa3c19922b920b6210882caa8b10849814fc18e123f02a35c18b029e51aa0c8c14f0321)) (q (ReplayFast.packedGroup 6 0x29f4343899902aa20c438b95170ab210dc96c952d10d61d3418391ff0e4e374c85185c30a92129c30d923525f11ebe2a4861b246a1eba53ec8311332055428b8a7d02d2042464f8ca9149601d4339934f194520c64cc8155023a300c1798c9f195a31ec36e8831195217b4ace8a4b00ea482c652854f07561124ac48c36a417145c0b4810902761eb43bd915f11620fec696d3c10df120c664f87110eaa577c8ff872714961b1c314864b186e02ac4188ca50d5e4c72601c999023a495cace8c032416292a601d25713321c440aa811d086e05a408b810918060b2469686dd2671300e4cc815502d2042492b959d023a29dc53786dd2442300c457525793321c440aa8ca9193e1d54aef91ff0e4e292c36386290c96495c61b8e891949495e28b843724ae1b740b48109022e4ce616e86c72a824e8c3945257823a352c696875500ea4c7409f84890f4e34fc8ba814107a24ce253ed2571951266653e96052c1658343a6870b0e4a1c9c36385c30c521c2c3a682f90a2e564cacc8383067a4b443a2861713312a269528a88ac1f4c84670560d85f2047445c8c9cac17582464e8c9912ea25c46b0560985f2047445c56078dba5642b02ca7d2bef0be408e958cabcf293452d85ed26424a2452355c380ea32dc9908c7ca7d3197ca3b883f10761ef4460816f0a664c6a93bc48307b214749f48e36a35717142dd84129e57145c42b87ab0dfe04fc2f2806b1c6d29f66468a7d05e631ec990927694fb49dc385874d029204744358a7d2356292cae1851d0ae2120c6518421017e05bc99a87b90dde20ec18394771e56196412e8744ab870474905cc9f1c7a32928d5cca924f2292c0a4811d2356570c64f4a7d90d61d3498e8a7d2356482c2418ca2a417047452582c9193d46ae6548673194529f628c886b029246ac525486b8e161d3428b954724ae482c43584ed0e82196465494ad1946108453e85ed193d52b631487269c7b0eac71e51ab823a145c05f959702de137c3db88570f561bf48d594acabc70e3c65655df8eaa489aaeac2f9023a1b841a2955185465542ae9c6ef06e61d229f2c6ef06e64f92274c2f90a2e1b741a484e8ab9702fc70655b98ea24f92959c0ab0c62111a89ec0b90cb244f2956d17701cd22ee7d388bb1f55228695692b30f5919ce3a886730912506c4508570a8c722a437795fca82f1d4491942c99c7a0b249e0c3a90d8e5502164c51700ea17b409f82c90df54dce24587c2a65f1bbc1b98746a4ef047492ccc8d259632b292bc751244d1dae3b587a3021d480637082ed0df9180e2dd8602a3530bb4093920085470be442b87ab0fe24a2488c95190bbe0b0c16386bb01fe0a8a878c86500ae173a0d9d45103650a8e15191a910c93586385874b2b7219ba6acc54502d1300e15c94ac94ff2b946ac95d5020e29fc0aa811d194e3214370834518061c5c1b69277065519ae388874b0cd647fa6accae514fe05543888c0306d21bbc9c98d5784aa0cb2601ca7f020e329c17c811d0a2e055466b8349180531c638891ff0e4e1b5c32b4c1d8dae19443944c19823a145c601c62d0f4e4f2409e462da2ea465c3164c018dba1c4432c8735117e215c37e86c723fe1a543944b298e960c8a31dc70b0cde1d2c31d872294ff325c53f81070292329c57282f9023a491a545c70b0e9651ca29ac7090a6a5552544c7270e4a1b5488f4a8382a6152253fc107194e0d0464b4a7d8d161de444784df28c5211641d884494d71b548e54a2d915257f240fc58f0b2e18122ccc58f0b2e180a1c4c5910b321812083c1070712207c343819b244a14743ac827b0c12578c7da4a29809e4dca423c3c7009a05aa40fc19b086e207c91287590a3a2a344238b41165209ec51448478eb2066c2bb86af2885207e0cd8437244a1d6428e8a8d04f60a04048881f108e355c60c8e20908f2a2453f8f8d1461207e21b8a8d0aee145ca0d86af0e561c9c36385470e161c440b28a8302121b7440f82fb1aae495c4234a2995761824878484794d6356453e481f823a2a2c40f92591c4201d4600481f895e155c5148a2d144a10841e881490e12211c40f4a8b823a49646014a8398e2506c60e8a8b1f1a2a0c6abc0731c412a2e08e8d1d15163584ae98d56983b28d460e80751c413e361d580791cf9359e0488e209ab317cc1c74c718c1230c46ac90f11acd2a367b283c4872b042c96e438f8dba1c241a792968713041c546838f02aa1c44a13839507124f0262dc58b159f164c3024a8d86f656f43438437151a31c45678b0b02aa1c4462d832d284e0e5c8ff87271bab170ca8e4acf951a0d845a5837b2b7a1c241a7930b1182499413d827515722b3c2f786310d2131c6546836116961b74083837b2b7a2cfc13d827515722b3c2f7863124fd2a36ae58a8c98b70d4caea4a8d951a041c1bd95bd0d0e10dc13d827518b605543889427072e37546e9932e98b71b743968b3f18b618c4ae28c050bde49fa546c281023a0decade827b04ea0d845468c2f18e217bc93386312bed1fce3f98351058513a637e88a522ea465c99192a8871f0d847c6438d88221822112c04b2b9d041ea5581070d8e579c89995e702aa0decade838d0d0e041c363843702d2045438891ff072a0e3c196832b044a505cad7422589d218740d68117044a195c2e2822723de562c45484ed2bbd) (q (ReplayFast.packedGroup 6 0xb9c17682f70f66122422481550e2247fc45387270d8e18a429a8349106a4e7c3b5483586922cdc56680bf015656023d9c75507ce10dc2b88ad9151a43bc1d58af71b5e2ada21ec7550a2610f4224871123fe229c39386c70c5214d436e8835166e1dae7448aca8a6b0f9c5a2854f108911265888b091206240458386dd0ed510f63aa851307ce10dc244857109d62b643888a8d114e43bc1d595e1159a0d2460080ab08ee02e4ac044398a261de43d782c90aae052443b87b305ee1124aaa92cb117a22fc46084db09c2451c9509265157e2d042f6869107e610e421e8534957f144c2a783ab097e1bdc1f9444987ce2d14af08b4f157e153c2f6844904e62b523d9c7b32b0a2d3a3d9c5ed0f6521de3d782c9247e1d541a084890ae24394275867704ba11da3bcc7af059210dc696877910ee2b745709417017e3cac93bd33715b13cae8d5924490ef1de469687af05922b745758ae124f21b741a493c115cd21ae58693c1160d1de669682c90ef21d3498e848315b91de6696851909621ebc164855910d62b7457588f711f62b64a05926106922c040aa8711100a15241c1843105da2b5c454877890d714642588add15d623dc47d92610dba21dc96592e90172046c4358ad69a5b14643d780e1059210dc1f38f2b24ee129c69693458e9a15c293bc2c90f5e3cac93b91c302920d049ce8ae0a4ef1d5498e8f2b247e2b6438886af0e4d48fe5758ae1227b1b749ac4f2b8a263cac696870b0e9a44f42f691ab11220e0c19e92d10e4e1b6c314927ea3570bb48bfd32115ad44f67958ae69a5b12c42ac843715ce17b4575834922ce0bb456b8d2d15b25624a138365267a2b0489cc56f01563bca696c6dd0a26555496588bf09c2215c9508d2d07e53cae3aa848926391dae2a78509095e10842ab83d10756266441b8839105e451c4258445284a048c09280a9014e1daa59cc3d90906147493b84130b9246ac3944a058dba155c0a4834f0e1221dc98580b9117a44e420f884c9177142491f486ba2721de68bf86eb1e551d060838a7f0e821de2416c76d0f151d06164886b14060b24aa381992bbe2814385874d2446533427685030e82196456e882d0bda2b8421083d108c220e495088bb07e520b659c8b4108420f442a783ab08c220b441b8629228e4d143914a05aa8e0b24502913d165a2c8c36e83490cbe1cd4460883b23ba1384965959d160544f61648199284e28145708ad92ac22baa6e9c6c70df12c0636e91972afe44f439a486b8592280cace886a91770eac571486b859228140cc848b0ae613ac6e9954711760d047ce826f0a8a21aa45dc43716062c242f688ba940b577c5734779820e29fc1648437140a551c0cc95df16262c6c2f68779162e374c24588bb16311de6aa38b132bbe2c6c2f6819908420f445808b1f0e161d3491194ad09da519c3bc4b01aa8e2c4cab0959d160149160a48341248a05ca9f0c51d090615c29e0c0bf2ac94e7605f939d13314e7e05f9373aafe21042a78509279250929a7d59502e920d62898999106a1bf299cc6ef06e656e297cc5ef0df545968b286fca4af1c5c9f6920b865a2cf63128434908b2d1459e95e11332211425f51c394fa2b628adc3a907e522ee1d588ba9ba706649b9499988424e7a418c6dd10ed1ebe56d82c9859220c44cc874d23fe1c5c39385c302aa545c2ac952d25b20be438b8559060e374c3d74e3d8e2e355a166c2cd0a0129f63a8889386da4f823d6c519099d0b264cc8831059238f438882f9061e1eb444986c723fe1ca453e95d5191529f693c8155086e509cac483650ade311c52f80ab0b8a16ec76e8417041a0c32449c99910620b2471e87ad05f2047438881552b2629f4645836506560a940b481090232546416e8045009a1e9c26f915b22ea05044498ccaa2b714741ec8483082929f641889991c7a564c645899902aa1c442ac84b10a920b24930940b086e54b453e4f2b885e456c2d247ad933220c41648e3d0f5929f6a8b8a7c9c7b055460cc11d2b0e1e9c60c4a7d86ca3a14195832d0b26089c53e843498070e948e147adaa8e296a164c8310f5a300c17c811d0591300e4cc883105f2055408e8c030692554c60cd3c92a31300e3d68831023a26640aa8169021254643bd88b12b3a579a3d6c99910620be40aa87ad069230623d6c8311806266408e8711061e52e42ef87ad188e229c66d47adabaa1eb43ce80ab2b8603aa601c83105f226640aa811d0a2e300c27495870d8e48c48ff81990eaa295a601ca5b2bbe336a453c75528e521ae0cc8166859322e417c8cb7059238f466843ed87da212a418c999086e20c44359417266d223e1798c7a90d720c4aa3899902aa21ac44782fb05e6229c6564a5f8e220cb48a082290cad229e08e8be712fa25e463d88a70e220d94196832b0452089c15382a527ed229e52588a71945223e52f886b10621474aa3899902aa047421b8711149632b436e88a719460f642418f2b111e300c36387290c5246ac93b85e50d21300e9e482dc94bf20c4a0584b12a8e26640aa8559086e1c44a9692612a2e15246568c19067a0d44196832b0142189421a848314fa0c1c52f91411dba02ac61b4a7d854e0a94a2a93f70619229e05f93e890d720c493c8ca88997153c2f694250996451c26f88a7244120c64cc883110d60bcc96c8c7a90d7) (ReplayFast.packedGroup 6 0x58626becdd30e4934d6385874b230517f6249808923f20ed436a84170bfa4c9c9e3452b9afa197c21083d110724d44295884a85e309f41784ab1991a2ac46ed4afb8b8a0f32442c8851a691da60aa951685e30bc44159619061a1a1c3b485612a8e041c57d874d19424824a13850317ce17bcb0c95e319192bee304946115f642923b4c82b2c320c34343959910565864186876910562f9c34385ef1f1618242498f888ed320acb0b882b2c320c3456d882b17ce143c343882b0bde3e2c3b494b31a611da6304870b281649846bb86051ebe1bb42eb85dd0e923da419e81e92b5638640848e2d0ed1303e69c8d27181e57ac58a5259963e50645774d31a4fa1eac42f94b9222a34c2448c89129de33ba178c2f110562b6ca13811d10564962b0ccadb05f62f9a91fd547247d58561198f7485e320acb0a82f106163e3c3a58ca885e30bc455782f317f158564159614ac2f041c6995615a6be32a2900c6c72401584e01a85b303714b6e1d589dea247122c96d47238fd6180e30191230e45584617682f915f14de63779378ac1f0d041c1523f892e059c2a2923eac1b115c6d6c04d1b5952e68858106962352e4588560b90b645d47158c9cac0b0ccc1c055e78a2647f2ad7c1032b5d20ae13e882aabc320348f68fdcab871bf4922c8a5248a22baad5d1d524fa1494ad555b990061f52a5bc341296d561e314954aa76b564c1c1539587a23f7494bc85b0282477260fc107183d30c69ca880c98571b7494b4c0786820d2464e4abb80964632558c33d276920ae4158c2b180e30c41f384a115762ac43048561020e2acc24b8faa986320ac1f38c2b0942182417b8c30980f570c61584a12b7220aca1382f9023a2fdc36e9587259622949108c06ab870be441583e7185612843048c318be60c347c543ed85f2047428985570dba561c1a48329114a1e9c954852b0dfe177c1f687b6985756e441583e7050a1d743048fb50bda17cc6188c2b18022aeaadcd59d061a20ac7c7874b2b7156f68908728ab730f9c304959d061a3e2c2f685f317e5567617b82f9155147268e48ddaab331d747c755938a1e564aacac127068a05d2ac9c805101a49168cb91ed248956060838cbcaaaf0984ae955018692555a8b3c5ef22cd23f60a1816689431d542508576905723f4415915d15b92c860838b20a5631b74958955491fb20aca13915d2a020be428b88fcaacb0db4ab0d22309da4b42a80c341068a0d24b078d10a94f18043ae48fd823a491c1c181431012058c3d588fca73f1b549bb482ba84e4e7c57282f9023a20aa9cfd427273d51cea538ad6a8cf562c8ce539fa73e51cca3354b990b6465caaa8aeaa8e751cc17b827d155151ce28794730ad152b613e830ca8e70d048e35467a73e2b62a12c0b922854a562f7868e94c70f6453140cb810204c406548b78a96143c08e885f0f5604fc93e885b02824774a3b84df00b2030494a88b6a82f06bc0d68326a7d305241a094b323a94f0602595cca73f143c2b4939d85f2143c9ce885e94d74984535919ca73b1eaca59927ca71b09743a453838df21b74656537387a20fd29acc83f0f7a05ba410c51705e61b84410534f85e6041c6754cbfab7a32fa996c54502cd4afe3d28456a55b13bc6104d79876a114a033c0671af149de08e926d9a0a4b2c69c525b806a06e2922d43d261548fe9c18452a37b46f48f192c8a3870d140939246a357125c3e1517fa2ee03a2795d2ad02e53a262c7802c9c7b0424a104d4f82924e1a696c5b923c1014645a94bb00a11eee3dd817098430754377837305c5300628783490dba0474ac38d951673216c53f8328961313c42a44b01876a146c601808108292bee57d8d4f0be6308257dc5ef0bda305a57bc2f923a92bb617c87ce94db11f453692ea959b11f42b94abf82aa1522516d40b145a562a55bd201114a22bc8ba91ed222e29fe29285648c9b193422a4a05841e1822458d26d1161240e26b932c92031a0cae948fd821249f2478c2ed11770be456b489586820d1463c489186a2540243bd427191d21ae37783691c7a4e4a422c54508e120d6284854f097d20aeac68c968f67495c2a447af84fe2fc23bcd585192d1dae176812711711d0637892be8bff02fc210934e8a6b12d4375850089b716542d08e8488931dd48ff443d8dde0da49c944398b8a0f121fdd427192d041e0838a7f05921d043d783fb087210f4224843724ed11268d59321248a563405c80bf024e2bd492d8af088730fec3d782c9087211248d585130e9a1c2c99084db0bda22441c1833d068a1d1457681551c79136e5868afb23fe1b841a286c722c9112616487af07f6470c21cd1ab06820524923812722fd0fee3bc87af059210dc1fd84390892136c17682f715d61b741a48ae727822b6456e8ad70ab254b40aa87112a2e2aa45708b390bfa17fc74244db88722bac36e834915ce459c45c83830bd2179c0918127024a201440391972afe20bc98587350176148c29787070e0a1a2422192b3088e0e7401e84db25ba23c4ac488fc89b71b745818b0110d5112616483fb087b49e456e443995d64b2c26d8ae30a9e2b74502923e87f71de43d782c90a2610e421e8ad902aa1c4457586dd06922b8c2a783ab15ce17b49b988bb0d8e1ca43148691112a4e3441580e307f510f621c85130ef21ebc1648755087a))))) (q (q (q (ReplayFast.packedGroup 6 0x164086810b0ebe1d8c3c387cd015e0c84230858725590c861e9845f03a6213c760832104ca3b2a2fec4db00a21c2c45d86ef0aba12c48fe81610a920e9c2168c9f12f228b226dc051195a05b42b08051033e217c42b885b232e22ec287930d09b60f9c64693a50e2217f424c864908b236b439445fd890217b465444db90b6465c98686dd10be158467d875d0bfa32340aa871123fe3b0ca8b84db0db117f63d588570a1e2c4c681810924fa58644bc897d0bfa327a681d4a1274a340a67dc85d228e143c24c8649245a11642a183a919f61ca436384bf194933ee24c864908b21a1c1da8cfa9afb320c9d240598a1e152c02c84c289031cb436e875d1af9034606884811a5310a423a4cfb850a34a245dc50f1176049c67d82ed2261483632a872899f7143c02888bb0ad2143c42d885f22ea1eac9b68c8d274a042467d8adaa3fb528464f5131868a44c28c1c50f05da0d140939131910e0e0a678d3c7082d320e22c845509924d7245dcad700a222ec0848c7b0a1e2ade9698d789177014465f8ab70a1e31ec45d8c83190e44c46d7885d10be19548a3885702d24e6480d85450d8e0ea422a92bd097e124c67851319176143ca50856910be47f463e4c8398f636bc64193a518f136be28785689af30474a8c4d0185f2563a641c867101e216c8ba83412c0a376c56148198f46206225fc54b097d2ade028850f0ac205b43248c831a022adc36387290a8648b40cf4d01990634046008ad69a0334d46454cbf82da1584028819e9907014464194191a6a32b2641c05118f51806300841297e7133c26884ed09de0f0417181db23411d5e2ad925080a30a0c02846718eae19248c194c70e550efea618d1086a7156c214847f0ce244c4323863d243901460288ae700a20d841a995b319b50d4e02881971906047436e92cb14ae340464c871106a605541968229044e0cac15282a72a2e04741bd850f0ac232fc4c7947519664abc1cf856917e60b9c42d885f03aa36bc1df91750282215c36386d726fa1be47428cc70bca1bc434083df0bc5340608e827b1a0233349d48bf299070144638c36119b52fa6214847b1af10e7e03a92d480a301441b0839e928302fc9b4439f8a1e15a4430926510be215c42d919715d651cc47d88f70dba0e7c9868ad902aa0d4c388832b065a0a9c15282270452250456e85ed0df256a43484941872251521cfc6dd0a1e15a442f885715c6152c4368ad904f62aa42f7960d0df1014608e8361032e143c028839f1282443442d885f10ae4a843d5920d22ea04742878be90dba5064965862d18f225ac63e833d02aa1c449ab8c70873f065c1b0805112820474886885f0f56216c8ba850f17d21b74a0c92cb0c5a31e4641833d02aa1c441cf8c71a2820cac5f7d5af02d12fa664582f326da49f4b0d8c9c9283296ca0c8a4680a3143c08e8bef18e2443442f885725421eac9069267032e0d84ada80512b76250413d8be892831b741a9830f2962055408e827b12821c44966832d06560b9c1138229054e0a94a2a405186a60c3ca58850f023a443442f885725421eac906926702aa56ec36e935712fe2fa438883011b5e0cb4195822704520a9c15283bf0dae07841e0811700a14d5e0aa84b1023a502c28d94a123f20ed408481150d8e04ec37c806b0bca106427b8c03085a54a2906c075241a4d5c09d52cd82aa1c449308a5f274a4edc39443bf854e0efc2674c7186c22fbc0cb95b52bce1b741a98155023a1c44196832b2b1208a411392cd072e31c2a2ad26128160782966c2a5054e236446b850f28ea29342f68569255e38f442f8a2305ce215c9508daf0df24b3436383bf822e47bc1df9454a8eb4984a05947505ce0782af3c19714b556d6af3811d2b6a4b2c886885f0f56585aa3ad4a123f24ede08494749c7b143c2f6856910be38f48fe4bef823a57ac9db910d10be1eac933961d04f62fbab0ed60d10fa586e08493a4873f443442f92a110ae21748a3885b0a1e583490686f90bce17a41cf53b7abd6065cb068a53222a217c42b93b704f6288ab06c6c7072e47faaf5c19706c256d408e910d10be1eac933885b22ea57ac9aa960cac2f499cb06c27b17c957ae0cb83612bcf56d408e910d10be1eac93395bb84f62fdaadac11d2b750e7e8ba8437023a155c257854b10fa12fc424810d2b6a0ebc05f80bd073d56fe06b95be873f20541cf53dfa03605a29ccc65519c9406e2a284568de704249cc92f6898313ec03443eb82124f7c26040598d9612bc08e850f0aae49f409d92f705f61bcc01b884907d6016480d83aea6cf18a434546df817e4d9a2c3c0c301821b2436584af0f5604742ab845f084a212c36f86f30b0e49f4085810d0edd483603a920ca61f10a423d959908aa19649875367a6ce138423355e3ab6a04eaaccc42908f64e42aa5c07501d153163dc91751076216ca628462a9df156c338921ca98f150c22a84910a8e150cb068168a43b169420e921ca97305bc9b385250282216c88453278f7245d441d885b298d4ab625f84c30752042473fcd5908a517ee24f851b0bf60f6c20987752749351673f8ffd03d240ca6a0c5ed2a9534ee2898d411a7617b41e883f30752228c32c865f1a8a3f1e38595d29f170f7c2804f69a84e3232589c907121210dc5898fc70bfa1b1cb0c86fc9ba7579c96682e7255a) (ReplayFast.packedGroup 6 0x4944428659274a0424652887d0d8e1bdc9b387288453223c56d41258962055438595170aba54b41b486ef0c424fb4068d58b2749030602c850f018203440928229198615342b28867101e583c64e4229824a0344060805905ee330c64e8bf70a9a05241a088632c0a09cc62341718a9632ea092c0c101a201646008adf2a1a2b62091c50f24890346388805900a215840918b1b01a1048e060856100a2188c388815500b2143c93082290eba47fc39386c70c52048c661854d0aca219c4078aeb156e2b8a091c50f0dba0d24ae183490dba30042878561117623d447c8ae70a9a1594a00885b10ba217c299852f0e0a1c1c8ba91972afe20bc42b81710886111c39a8481024a048c2d6803d012a197496e42298c4603040b6856100a2067c8c180590a1e08a42a6856510be1eac4e08c8b24c20554388951715d6265c6bc8109233a17ec74248bb85f22b7a068c75d23fe1c9c2e180d08c47158402887110182143c45d854d0aca217c42b87ab16361d748ff86c70c461bec37e86dd274a04246bc8b2d0bda2d3a311c2f92b42188c5894b1b818222ec4e0850f0a9a159442f87ab15d6586c6bc4b1385f22baa4e0c50f0a9a1594433880f06920e0c13f959c9177016406082299986300456f40d18db21afca0a945a81830164028850f01a222ec2a680c10ac903462b0805100b203443ae8229067a27041b292589383014459c4229a3fe1c4439385c302aa297a068c05115b6014459c8b2502da1584028819f093e01642878b1b2c320c345a2871102aa0cf419580d1054a0cb408e95170a1e08a4885885f10ae1eac09f927d00d604245a0919d0bca1b1c9c142298e22055419e832b054e0a9419695171382089c114945481a3143c068910b10be1eac5894b45ac3634c25a0c4b12816146c20d84f722d2300a592c05100b22c9445d854d191a21b46564b2580a201643888b250a1e1584442856910be215c64f85ed090232b259cccad166f365408e850f0dba18b459c4b2580a201642878b1b2c32303c2a6856510be1eac5898ada963705b42b08051052a067a58bc4fd05c52c4eb0d927c95c70be41c14a63890e298a41ac8352b52110a55bc33d14bd22ee93b8b148de7038c73c45fd85da0d141c140d19a72506467540598a1e15a445d805901a215742fe816102121c2cae986590d062adc589850f02920d0457b867f1622107c2a488fb15c623dc25a91210de52c4e287814902120d0457b84b10a92107c2b48b1190b645d40a08e2b09c211845704ab78e16574c1b9850f156e15a2586c3731aad2ade084885f0f5635e46ab8ad8945b0cac15395171d0a448455b45fd961a034445d805100b232fc38595d30cf619fc1b9850f145a15a40b480590682143c42d885d10ce45d48a3880f1bb62b8cb02854b0bfa2b02516c50f0ad20d0442d91751bb623dc47d8a2c961b143c2b48cbf01a222ec38595d30cb24e94142886124ca326494a827d17c928b651691210b4a2ade36b8728945b1b54a568bf29147326456c8c8f05f238f23d4c655049917f632a939925fe406a2c3c4b327cd0efe17b92f881a30164028850f0ac205b40cf85fd0eba0efc2c380d1168a445442e914711462c42068c50f0f5215a41a486dd10b6217442f9197228e215c98595550e6a1c0c32c8a2d161a197c0688b06945b143c2b088a3090217b45a047a98a1e15a41a486dd0a1e216c42e91972afe451caaa873501721ea44518b03161a450ca1f48a3a74a47fc08486c7285d1ea65a08b250cbe450c59b458780b201442fe83bf0a1e15a42b0875d0b0e300408e960a8b0f300417c93a523fe042436387a919a10efe02885610bfa1d742c38aeb0bfa01442b0875d0b0e016417c83bf1c7a336a1dfc0590ac201442fe875d1146161c2878569023a216c42f91750f5638ac1df8d789147143c9d28109156d161e0b6856100a2067c02c88bb0a1e15a41a48c010a1e158442d885f22ea465c42b930b2aaa14cc38181710b0e188e24085ed15cd161e56c91ff0b0e1b1c24995a1120517f60b6856100a20a140cf40598a1e01642b4458782aa05a408b8115190612c438891ff2a2e1b5426484c708a64c1c29b83a7005a22a489086f107c6140226dc45708b210a4255445f8b1e168436c40c190b6465c06043218c92124422840c3896a1b62060ccad261a323202cc8bb00a215840b6819f09b60304061828500b2323456d870b06410166142870b0aba0384430926510be1eac950885d228e216c0a0843702aa4e941b4952d2a2e4eec084944925720a94016804d23ee34ec02c8ada8187136c02888bb02da15840cf80c10e16157442d814109620a140618c8d06422c6c22f81610a92107c2148b17251a552222fc5ed10be4a8442b850f1ba50c86377885b22ea376c19e87490cb22184932885f2542216c0a091750a1e32a45588ca30bda0f448ad88a2818712c42ae815526f2152432c841f0852552465140c189b615740b6856100a2067c42f87ab1176143c38585fd15b604740608155274a0da49bc952d2a2e0cb49dd81090c460a9c1528c9f24fa04ec08c84932c3201ac0268cf08183136c028885f0f561c2c45d86ef0bfa323442d91751bb60cf43a48659029204740b7816d0ac2067c070885d228e050415884370a1e155c4bd8977193e32945588493095e152c65180c10186)) (q (ReplayFast.packedGroup 6 0x4d41fc4b4d9b3636742a44b458abe548a5a0cdaf2362555259cc141232e2ac2596c51705f21bf2594c04703890f9601c80ac830f053c0c34387870e0f92593c70b0e9a1c92592c37b11e2444258dc7110e4d2c4e0a7818b02cd2c465a38726961315342b344d986f60bc222ec4d908ba2132558c46708ca137c9924747819e1d1a39bc4fd030511a642d91972aaa217c36e8121068e0a8a0b9c17502e6138427185310a6611a4917873692f7216c4bd4a7f833615d2535c18f2225298e01885a9088228b61f883ae93f305241a0817289bb0d2426e49f78d063f1a47ac34111e927060a48709252215a226ed19722ea13724dcc9b9069e0d0469f49b99a0e0d2468c49b59a1a197c684497b82ea05cc26b8a7e8dbf05048ba86de92ef1ee4993883b09a6119a47ac44310b623d24a0c56102da03840cf836102ed23e63a691ce8fef54045c747478326556a25fc505097d19c637593768bc3143c6aa45078a0e5562293c69b29a50f5e29383d689030bcca09447b85e617821f5d49d242d086e0d2821a866f4d843a343298a1a02fc47c41778ac205dc194885b222a35942b4432982ee05b42b080e1033e0dec310843700b245d43388329066e2704a12897a866f016421b862102da1584070819f06f605dc3388329028245d45878d1b1612250408e85110a962174214914308f6451c05c83eb27650ca68ba80e10ac22c9c531856910be219c43087ab0f3e49941948ab712f64db45a889f713f235bc6b480bb017a047403a839f00e204ec08587630ebe1fdc3c382fd03ca17c4048860901d61a44736824101690ca60708561164e15a442f87ab161e34944da89b91a3634844bb8a2d023a0e7c19480710216120405d80bd0ec61d7c3fb87fb05fa0cdc0f285f10122182473641778c4201643388ab110b63f745358be9161227043de88c5221a2d4459d8b4d069e02fc32f8176961344345874a6ba21a2caa4e0c9c114d525066928d211282345a558c0591562337455bc149232e45d43849534956301643108c9a8ce305b42b080e10ce2067a535cd6326aa2cea531cd5b16564d54687497b829205cc0b7834f12f528b65878977023a144409d49c1817e05249c3816f12f704745a849779a1e01d458749738692197c4514353a1c6438434490de818310a438895170c9211fc06083530e521724a774623824e188a47ac0bf11ea15a4292852109a605cc99995e892df02fc9ac8464911f447444748f987a2531226ec17302ea14cc26e48f58ace110c42d46818d0211e245bc36d2725228e8ba91970e661cd42999530910f0d24402880d110e465c8f6943d09b922561ef9562911f216c2b348858056006408c486ba40a4432383d44b044a1ca233eca3300ea306a33dc4b7096a0aaa310c67b0c420164574815500b219f464487172ba619fc1b681550aba161c4c893a5145a3a140848ccf0c9e569c43e41778e661cd429984e309be05da33dc05915d2016466e87070cf61584310837b00b20ca43ae8c8923fe4e941b2958928963bd48598c4504763fe2383c62100b20d2466e467da79219f2382c73509be553a33ec51105d60d14ad5467b82da1584310837b033e126402c87110c924e946be87290212333c363887c8cdb1444175940c8cbb1e9c3d5917510be1972335d14304c2566231dc4292b8d1886310863b0ac205b41ab819e85df01cc177465da2121494954463b8c4218ea194c511023a0d4437393ef1b2a1494194463b80b22ba466e816d0ac2067c02c81550e22144408e948919b22964886885b10be21848ba81410f5649944a08cc9261e45b4ad146238dce0ca2310c059032e32aa2fdc645118501c6038810d02750bbe177813e8903047442f87ab10b645d4af140c18e3619b40604443828245d405f817502e613849724125823a05d2060c55b085211fc58492ea80b31204221812502da1584028819f01c2030438580592ba64d7c32c86830a1e17ec2a6856510b6217c8ba87ab0c46047417c86211c56326464a897312de324c9ca88b68c47143c2a6856515b22b842108b108c4304746bc8e2b021225c44ba8a6b114517ee6488adf068214be9428dda8903110c0aa886b0181110e092918300b2110c63c8c7f15ae22548e4910a8887030402c81550e1644fc1b6927b17de4eea092c0c100b201442b0816d033e0494221848107ce3234070870b0ac232844bd897715b63294885885b22ea376c9b6833d18f6298cae992551946196444288b704fa5862240cc8d02921c2c28785610aae32844bc897d15b6329464f854d221604748a4885b0d8e4f6c8ba833d069618ec63d88850dde17b455893651945110e092816d0ac201440cf80c10e1601646468ca112f225f456d910b10b645d49b68c7b2ba61a0c9af86590cf6328c9ca8c9f24c2472c36a82772b490496221805100b20304092850f168a2b6a221c05100b203042b0812502aa1c2ca8b855d2a5a143c3358885088615342b2885f0a5e120428d8adb18f60474a09452f8aba055438584b10a920da49bc868324ad1206028805901821584092855d2a5a055438595170cd6221456d8e3d193d110e2ae870b09621524a8b8b151c7a349c930844319d60da4377937924ae4e7c33e44439c7a349c28d811d0a1e504c94541258e16143c2b082e72c3232842a6856510c249941148b2926f2) (q (ReplayFast.packedGroup 6 0xbe4175873596ea06146274615867a0d0c30a472f8e5e1cd43848347284e31240c28b6a8c57197c0a0919712e62ce48d591dd01721c2426f8735067a18560c3942716d5085e51e8a3f1486291408386dd0cbe283c10b919716721cd405c833d030d085e52286dd186e0be4452888b2afa2cb410b8709284e28ea10bc5e90bce291432f9295141e1b7421088d311a24c6c9a888bf118213841ea87f1107651dc05c9157030e04bc19e8a39058e0b0c35d82170c561f340e742178cbe1084a4c87cd0fa621443cb82170c29517617c8c44a4834904399545ba3c621929a4d1e3215d4c069a48c428d971b2c3649300a75730e428e922490972b240838ad28a5b52bc425852d275551561e885fea69b02fc1e8811d269a359a301c70b0fd615d4a0784ed23e61a7430153478a2a01d49a3497b96e62dd42f68b6c865302fc194844312f528b601b8a2ca87f487471a529b80f24a6aa1bc54102cd50be0a491d4a857011408c54258242359aa09c51105df04841775213831a0d7c90943879586049c54842d7a9a2319439542d585aa0b5c1c3540d80d644a2a00c19d28d14fb60848d68a407480c6b444e587a213929f3c05b22f203143cb87d28d33185c34c8656a55b101c95653db826e00cc03f48538ba217dc9be88708ccf214c333518f83e2174c1f880370b622fa44328631231d46fe3148e9a808301048df53d3845a453a3ecc0ff0fb14efe02b85d303e207429ddc22d008e46329dbc22d036d20668be8041097a20629d9d515039d486e0ff921aa75352dc5a9537b81fe542a74dd37b1d3e3a6c11b8ea49ebb3d747b382371ec148be12f91f28d9b16dc1f881f7245e1f143e4889d10aa1b342c085f8a72b4e5411e9614a72b3df41178f98801b1aa40065393808e54da9c3c04927453dd69c38f5d04763dd29c3c23504623d829c1c20129a14df643488649ef73dec11a8f96a6f74dec7be82351f314dee12082391ee9206640c8112a6f30f9c04653778d860ab29b4c4bd00820442450c11d0a2e0be42f680751142359a9b3c6e105450e1e0ed83869147566c85945eb80ea0be42f6838310124a843d583f989ae359a1cac1210901033627780cc81770d2445140718a16047403a807101d20fe409d80bb017a17ac1ca4ab18f7a23143dc883b017e197c558536589aa04fa9acc2f92b09058e98a8162a6474c8c28340e580ea03923ebc34105da1f5c9b6535787a2119a8a4d149222903360669156a64f152c4435325abc20e0a991c84102824e12988c15b0a914c3e17c89032a314c3693a8138866f51b419b530788fa114a97fc7590aed06560ca9224826b4c44084813902761bdc09a52f980b20bc2975c0cd29294b9632a937aa5bb4cb422b42db835e06ac16d4a2d8b5a28b296ac15b0e2e0dbc19640078baa184c00352cd90d246b48bc857f0c694ab610786069a8b4ab47df81f11a894ab60d881f71a8917fe1a4811d0bfd382e7058f409e7f1b7439a4e0b9c160fc479f4e45a0ce0fc47224e01806e3802948c059020d4a3e1bb80dd0e92150c2a3847909fa0622945d29f0ac9314e8c2861d18a608aa942c4a923f212aa7d0c7590731339e1a2834119cd35be7d086891add49ee01d92778c22025c05a926182f60862198c1af035a0cc292dcb7f07562e1292cc4b50559495e03094faa4ab32ac6509251820e2df28cdd19b016949161f89144a47f17c465a522f8b6e496a30fc55d0e76187a8aac5d922aa1822862d0c521821a24861522da1263fd40f3902ea453436437b90cea43b07cc0f68fbca42f08148d75205808a08348fec0ef2bc9473e2d9823f207d47268e48fff0b623fea8e4c5b90b6643b28d5c141232e47748d2c4df0e5d45ee06e8434a2d3056c8b44c3198620e028b3c2f722cd45a61b591409c9f1c24727515b831e15d28a4cb3910b5221e28792fb2aa9218e402888710c6465c8a1c4d5264544c60978a6aa25b0d0cac996049a7f0dc469f510982420bcc09e4e4f85d6393a73dc6dd05f239ea874d0d51fea08cc82e49c193822adc42d50e382020462840c18f11f13e8e9e987489eef0be492446478c8e169276ad1a50c693b1e30894ec9d87101c1e24eb98c1216f494786bf0c0a50dc28d86d89d5308b432b41118d7603fc0884e899d0a3e44188831f1ee93a1618883191eed376ea7b81b89ba7006c009808a9b3b3b1c75c8241046e3aa2207c40f0c11366e2db803f037136562d781b88fb30ad43ec4d7d83ce06e2003c1cf000e08626b7d0e31f4615bc8744d6985d650aa6b3c51524512c06249940b29420ed498381151602562a6b1c0e100ea359a6abc35f28b9193624b864d02ce05ac2a2804d08a519368d5923e8307451c326415782ae060a6aac18b22ad34fe09780dd1a77053c0c44d318eaa506a3f9c6e70fe534863548608821f03fc0874d0d9cea0fc485f4d0387b6106267dc0430f8220540d08631075d33c6217847899a311048404ccf8dba536265fc7a51aee170420c4ca5a77e039a3ecc8690fce53ac2c082a08df3143c2f685630fb21be264ac1a91d1235da63fd5fb1daa17cc659464da2f6141a23fc42908fe1932607c19929992fce385874b06092fbe02a803101c601f25f4c5ad10ca0ebc40a87cc971f083404547b386de056c38b855d0f65135e26b84e107f12d3e0ad8717225a47ea09ac51509c2) (ReplayFast.packedGroup 6 0x512caa04a6d8bda1a3a300c3a3074a147424d8600948b47348ad4a4182920474acb4a3f80ea01cc4a24a3d9f223a147c04a398292576a500c3a3074e54e24bdd52f1b3917ee2fd929292cb268c4b289e282f705eca7e473386861cca4b2c12127364a4a399c7090cbe1cca4b0c149258d185603a861491f30e8c1d38450917315640aa858690971c4442548b583160592459c49527fd22960aa83789097157c0ad8586908f082c5944825a72a3d72411c55f025e55da410c50d24e11dee65285648e8f0d046914735823a4d1a380c24527251b9e10395cc8cb7184c334462b9ef63a8a30ac3d1075610849b9928708c50e1e384930b2362532a151c65f1f6d085e32f91aa832701c462041758cbe4522066c7091cf501c6151838700e249ac62181750326033490441758326196c31581750e8e49ac3738759186e185410b834718ed185617692eb28d60cf430a8c468dcf064c06685748cb7064c47c46158a2648842f688a5185605048cb870907f2316210bcc7718e631ac7558c66832b17b4615407180e20a8c1c38195031e05d43ac8c370e9a1d5410b86150cb6290c5228a41068e31a432c865f14da28fa30ac66f02ea2b4c56a8ad10a260d1c2f687010c29085e3ac8c370cde05d43a687550ac2085c5698ad515a22b2428983470bda3aac30acc2b15961c2406e94951589085e61b866f0a2a196c5218a4514820d1c2f68c2b042e1c2430a8a3a8cb7509c32d419580e20a8c3738c37032a13bc1af8a6a8c07048430146e7831e22ca32dc65b0c5619bc0908d67057222d43d3956718b9196e3378ad318ee04841a3865a8cdf0bac1768ad28c571b9c3708c76870f01c461942a3870e066c5b3838700e2066451b8199054630cc2b0862b15a2212c3aa8825232213b4562866f25d2311a315cc370c56310c93c8c388c57049c1a28602854730dc2b0862b020e0a8c51c8ac3189a2284b048c4b18a213963a69134854715840838c3705461d341768345024e13942fe958d158e1c8e9b3880885470bb43708345024e17f4ac688b910120a8c56a462b946e1a1c3158c328cb70e0c93a8d668c57049c1a28ac105d6180cac68383100a447463b8c5f18c61d3489a93368c0701d428a82eb2aa604fa295c3470e0a497a250c2f302421b841a395852aa10e1e038817507ce0e1c250860316ea2da45b9897b0a261b8432d8b6f0e462ddc2958759186e18ac548452b8aaa05d42bb8a91091604842958b708e471d343918fb48cb712845b98b7502ea51843ac874d152230dc3158b768c0705d43018c4f024e2b4c28a865b28c21d643a68c3718ee0bac974911d2462055462f465b82ea0f9c633865b186e1d64a668c6f0756211c7d4465b95a6313c1a282eb0cb631dc88e925e8cb71d3445946038aae12840ba85610a260bc43ac94010aee518432d81270dc21cd45688acb159217b42958fb50c062b5239ac6e1255e4ee232dc107189918ae09086e105da488445291970282144c1a38c6907f2557432c8b71079e448a272c6e105da48848b185fc870f01c431584e515a62a4456183870cb61d643a68c370e6a2b5232dc56115a6041c56486e102ea144c2bb847d284e2b2c56294af26d91396315817507ce145403a865b16ea2da4090877326321b843bd897b0eaa34c46d08d9f09ca2dc232dc62b02ea01d41f3865b1ac638846368823189e20841068f8e90430bac41048238c56196c0ba83e71ac615dc03a8823116a180c1b08fb5186e17b4ab2912918b9208e0ba8961104309ec61b465b82ea1d643aa874d186e258445a462b82ea15845218a0f140218ac51c851305e620842bb87590eaa1d3461b8a41116a0fb441185ed0cb5208608e855714860bcc3708175092a11f45208a3f0bda48841e888a5104244746cf874d148925864b08c871142313a4b0c11d223a0bac51e48b598ee31445228ad527a231d2459d1df164a3e3a411c34506923142038c07110451c8e385872290474c8462346e58836105c1db8c028dc722cc45a808a87f30f4432f94a926350ae603a85ed244222b4457915f05720fe2038cac11e7e45447d28c3700e2136462240719e7e3e9461b834922a231b40ba851500e2290c52085ed07da0be432dc533185501c67d28c37246e3cfc8a88c6d02ea01c43e1960928ba11f4953407186920474a1391dd0e12567c9aa92cb156e137c37186e50f7a25844b28c7318de208c3cc87a7118a01c432d87329f4b48dc8a8817507ce3cfc3ac835928c2509c13d8fa51ac657c291bc561246e3cfa636c17507ce05b434387552bbe31b413f8d62a54f4d346355237988a041c61d51519e7e066c8a88c36a3bb582462f5151ac12311279fcf3f031e2d9a79fc18516cd31b62b08a0f0c5650445204c698dba0be491b8f3e98af06641784ab186ee51aa05dc0bb22a128f63d38d6692e72d3c98b48d3868e4474175925e91a32adc95347f1a69253c2382d1970282197c382473585da22e2397c34902e518ae51e8107148505ce32f8ab1017e05ca30ac0dd292905d661c8ac1260220cc28e93ab186e1584aa3955f244605d46338c6905f25614a138c5682eb30dc0ba8c6b18da0be4ac2942718b105d661b821702ea311a0c3c26104be061a0bac1750c2a1b74373873482eb047405f8349156205d230ac62b100a197c39788c1107651dc05c86150706)))) (q (q (ReplayFast.packedGroup 6 0xc5688d850f12fa260c2b48867101e216c2b0814b0aa612a4a92875d13c637d487284210a9a0e1418b8315109d053688d897d25f20534190818b12410c864c1897d011a446c5008b4125f2143c2b4885b10be05043d5832123e224c438584212ba6196423084e129665462190c185127905365a085e08297260c4be911b0c02133437d814b11922d0447a85e08297260c4be808d2236180426686fb0e6604bc17c850f0d0e0f9c2a983a307360e9c5f98321168a2d0438188eb118e330c210854d2982216c42e885f0282215c3d583711a7602e4232846309c2137c1e983d508ba54642ef92670dfe2cb40a5814d006616ac9f1473392fa446cafb84cd12fa446c3008b4126be24f237dcb4126be550c28786fb1986530442d917523a6474449e46fb9682245a266c4cd0119185617b95848c03023430084cd930e551c2664601a23625f4294c52912d917864769525122d166628d91ee8a531434406851fa3da36ba286c2ed067e0e0a266c3a300320e94010851d0c02126c563449580d64ca2228c3a3074e51fa194c3a3074e268ca3f895283070cfc4b0408d92fa260c0c1808d08a20ca44f789d70a1a24542b4885b22ea465c8e98733127654944fd432992fa060c0468329092a060c2cc808d1fa61334a928529094724d408389de892b143c2b4845110b6217c8ba919710ae555424a890b122e128c08d84e3243e0b9c17682f711fe308447744a39c565494476449585f2474c71e84818df624b2228c9d513e627b42898911168215a44fa885b22ea474ca9289368653060c4c7808d03061144251897d065217842cc8983092a1c2c28f86590c2a274c2409525125918561d185ed21d6208439e94c10756217c42b95d30c2a269239ec0190056009c01089db222a574c42f89a310ae185637082ed243d147e30a84a30bc216644c183a30fba17b487590f70e7e1cf486f8341067e208441589311346147c411482ba9824dbc9c24821a5b627923eec9d313a2273c88a886124ca4a54aba87dd12891856251859921f23f4c2f685ef13a2273c4a2911510c2499430a95750fbb09cc4ac4615a1f216742c78689238a43ea24ac4a313060e8c2ce85970d0a1d7487e90ef0cbe546a228c97d030602341948599130616742cb845113a2279c2f686150d0a1d7424a89ea8c2b260c4be808d03060ca42f084512a4a279449983410292277430a8a5288a325f40c1808d0652260c22889d30fba120449647dda22a216c8cb95550df754944ec4451811a25f40c183290bc214a42a5856510b6465caaa84510df61d46a9289f488a325f40c1808d0652260c29485e10aca219c40783a3074e1d4425584510c5219543ee834102922774b0288d48fbb350449b47518c2a24dc37dc5ed2b0e54f230ac059105514a604681830b3225f47e984cd2a4a24d4a9e8655121e34044ae44cd8b3a165c4f6898313e21a143ae84958cbe4402194c98313de27cc4f4911510b6219c8cb880f0e6627eca928329127623a41a0960504ee259a046c08d071f2d140c79432811b02340c1897d071e24dc4f989f52aaa230c3ee935512210e3e046897d13060e3c4fd893b0e66230c3ee935512290e3e046897d13060e3c496893d2aaa197c460926514d90e3e4be859d0306165c04686850b32260c26685130bda315c29482f9092a0e3c47545298bda260c013802101be245c7a388c8899b2764aaa88c30fba4d54485408d92fe25f40c1808d03321d34607845f28690236a9280211306009c06f808c892b474c3dc879d00ea1fa2046c019004202342ac8599074e12cc385874d0a92050c24a88c911da244405f90071e9112561e883a30a2a12541a091d30f6e215c950852911d2239c17c8af70bda04241f986fb099a12f4529452980ea572a24ac93b119a24dc03a85ed1d15060e4be898300320e9c2598021030615644bf95df092a023429488b315161c2c038854902861d4430a82f911be208446680750156380c35788ce90430f4452088d88ea32324476890d068202fc0558f2a8a531d4452244958eaa0e8c1d38529092a114a294c9830a520f442b0890d122a245c2109555020e2304476883b031e456c23184ef0172455a294c9830a52185417c882111bf238c9a68930904315844108107119920861e88a41124118561e889e111d2290449d45298a2a260c0c7818522b653342779157017214a44f088e90c2a27a2294c51507a2154c41084630a5210844b2482185f220e441d87ab1182555447594251355060e0c1897e8903143c1a0814900b2277441588de8307261c56489830a1a530442d81412a8a02e48cb91750a9a25f44108183090226a419f929313f654949b5893a8903120449d812f1aa91206436935f13f5060e28694c110b6465caaa81412a8a02e442f885d123a062c6aa84ef023604bc0a79525030627ac4d58481122d247628694c110b6465caaa8141270a1964433880f147e20ac49e870b0e962a2c3a2891d067a581251fd291127a23b417c870b0e962a2c3a2891d067a2526199837e919f1c2c3a587269043261c56489830a1a530442f92a1086e006401084a504fe023c4a48a3f119e17cc4108079119128fe9398005147e23ba4a4c8e912922b4603b8004959704bc69d4ac9aa42260247cc6b50d5a23e2194c9ef1276275c1a08328958f022c20a4a91899a) (ReplayFast.packedGroup 6 0x7946e685790a8214fc29e84b3096e13cc358860907121d7414c95731b6207a46b8808101de021497740a3896612dc0d58061005a150429e808b01de028a45cc4b7285520e64118d988b4f07a46ed458187e222e22bcc00906fa36e2142cdcb050a1c846e6437d87223662142c2851b8e08fc6c142df896a12c44674285850a372a159c54102d10a160048db91b9a0e4c6e385b3096a12c436c85bd0b920a146e080431b8a00246dc8bdf1c5208340fe87bf1ae24df46d84285801236e40f2830c83ab169c6e341cb81f23662004c00911da3662004cdbb001236c412b8dbf06fa150429f832d09ea09640c48d9109e214f412d84791b9213ccab984b5096e01ec15781d503960a145ab8bb3177a07d432f8dc51b9a1ac45dc428593720d3c6cc80bf1b8603e453b41cb9a0e2e744da80bf050a299203dcdbf06fa0b9c27984f51b6e0b7c18882b319bd002600481e70962072c3e387830af216e42db85af1b82372c6e2900f1b0635c401d8057054201f403d83e7026e36b46cb4579801209740f381cb0af237040218d911bb6372412f80088af31f1c3c1878d0012079c2588d83007615e46dd823b0b0235c402b82a100fa0f9c1e38437016d16066e1853f096210241e39389089e1ca2150c0e3054115e600481e7009201346b88d97026e20e4150c25d1b21072e0f381ca8013079c00487cd0f82072e6c19189039308ec6dd40099b7e0adc0f384b100121f9c3df81c9259207446e285791afa010c01a8dc1201e35c20e4c1e70962000402b8d7d1b2a35c42dc8dc5201e3702004cdbf056e079c8dc8dbf056e079c2c081c91b6e0a8400481ca839313cc17384f503920b8c33d48ed872e3732475c4e72bb11e263c480ae8f2f539c3e98797018d239e35a84ac91cb11046f748e385ea2fd246fc4b10a91236e9488d3291ab2e1c9488cd4919f16f436c48cd89b612b2464c3e727450cd60e583350ec1231e30994f1066a0862462c3f11d01230e1f883b085770aec8f048c18d4a51e2431c34910c522fe1b78b4e917300dc5f448b38b7233ea425c34113810e7e28a839e8bc3010c2f04839806253e241ac517221120ae2da9368904703cc5c7482194022c02170c4b705c100960138024843708e410d471980d63802020c5b500811bae38c86ea8dcf011c373450981422cf21ebd2ab00a10e862a7883485b70e841eb41e185b60782060d5270181132e28484ca8fe71444a1647dd8a2256aa3a8c1270fe50b8627a82e08e7b29f499b4025804a4ef210dc61104351ce6288927c8dd71bac9cf4733ab3a5862322d1c307061494322880c8ce31c6433846fb826e01fa300c097233517862dc93a70341177e7f181f11f75165e2ba84aa8a5739940f48fe4838307048c6858b002608aa294c5b3215d139627a8548899b115425583b708ad0e6e2c69262862b0ddc34180dd066e4a3c39c8fa2811b493c33a4051811a1c4445c8051011a0e6c88d8315011a0e6c88d832980b2509a18ac10713be23e48c8405180a2509c046414d89da47ca028c08d062a0ca4046871100a222e44f640518b3a165c342832900a202344c1814d0cbe27c42ac952c829b0534a89952c86530e6c02c911a80a30e6c88d8051099a16742cb808d06ae1a142728329033627c2272c19b13d90ca60468329130513362ce8597011a0d5c342839b02da446c4c1802700421d64a968051032e27c44f680df1b1e239224ac51d14fd117641c88bf07f10f56370812110910e6e490884b01190ca632f814c862b1574a96430181563bf2148c54d09aa137c94b8564829b37eca96408d811a25d20a5c11d017e25dca5c408da236052c141808c829705340a582911b5e216c55b808d0e9e265a0a6c14d130d0a460a6814b011a0a44180890f023a4b2c4f893c306ba1b1c83b89a6860301641808fb503ca207a148c291029a052c0468983062a17bc180890f020e047422e92cb147227c43db93c306ba215c3639119134d0c060a480591b5e216c8ba8ab726da0c0419e92a911fe0d7448b4301851a0e644a5830113550a460a6814b011a3f4c15180591f660a44255431592220474965836113e90a8e15185ed0be6251a151c9d50bde25120a6c08d2956117c0cd87592869052e49094c9011b053488d808d12fa260c0a582a3130e02fc4fc87bd118a555408395f7122e139448642a3862a0a8c0c2892085470a8c18a911b12fa063c47682f92b0a4c8449e42a3829a261a0a5c315029a052c88d808d12fa260c2ce859707360ca41ea893511ca47c40c5868513e21d7415143d5aa7e4854466432987460e94083845d0a3a54fc471848f082a50344644315829a052c88d808d12fa260c18a8329020e1174a9f88db25d20f5222ec8e51402277a1ead53f11c613944754329817e27e48ba88050682041cb0285fd06510c5688d897d07aa23fc17c958506290f560a5898f12fa023488d814d067e0bb44c1852b0706202442b87ab08ba0f540c78b452a4a245c9f8851727d911761d183a5126a14744769289092a1dca1ead52513e10e6e473953f13d9053688d897d029a14a218ac0190056009c01089232a4a26aa0a6d11b12fa260c0a68b41062a178447a88c8862b446c287897d0ad2216c8ba8b4105f2474c18a43218ea224da18ac9212236143c4be856910ce203c1b883152a4a0e14199845112d1)) (q (ReplayFast.packedGroup 6 0x1f2a371c4b10dc528f60488e74827f01cc17a813e8663056c1b583312701280617582f517f5169e2db85a693eb151c9ad49f386860d245d548d1869223424f8c23f1d3d27b65cf83ab174127ae92d8b80921f197c382890e93cf037469449e584a641724f1c5bb243527861d58bc093bf0cfc61849dd8dde0dd4a8f49d793ae47ea4edc70b0e9127668f986432469275e1b784ff262d27564378bde93a72be41748ab893a31a0c02891ca939f0d1409387ba93830eac5df49b989ce1d5a4dac3470c0520a6aba88292565189e2178626935726649998d4e935335ac254432b8a86151419549a78a861c924d2c50f1305191e88785688c7b18f432349a388f2014245bc4290d064d8445b498f88f213f498b4983a38e15a24bbc37b18ad1f2e8c082eb0f9525b64b689771fda090475b4977847a08fc774496d9e0a401411d90c892d307ac7194967835a06bc8d942ab8abe0aac154867b0d864c424b2c1eb202d21be73a8ff503ee433a067c18b019d1cde1b5867729451236288928a819f19dc067848d08ea21bc2a287368e671ccc88848e38e662ba44718caa8b0f01442ad858692c3015c2e9947c92bb1c44197495987e21bea4a9c3a5074e11c4028494b813e059a1c3caf9070e2bfa4a3c5b91bb5048e09193cc928b46fc7be493782aa0cb2498ce1303d638520a6c14d0ae924b603a8b58923b4f748864915a99a0462488c5472901243e445868c921b0c9c8f2832c9217151495f48ed809657e42c68d7685bf28f474482df06263dc240bc5b111de205c31c466f91da45c448541c7838e19bc627490b85ea0ba457e48ffa612062247cc6db09be4bca47ad54122d61eb231bc6890c6d23be2d8803d075d23b64768aaf22e22af2476c8ed17f20bcc60948ed85d645c45fe47898b8e092c9c9844f11d91dfe3c4877e91db092c3b2918b040a106a472c5af03ee38a245cc231046a369241cc5892a0d1bee0f886848d4f025c0f48231118d1a1601890f085a30b4428046078b82081430345798b820814302443980a248e4342437d9aca2cfc282850b16910b8e7338e43063e3932170c7130e2a472ca4d42df9d123dfa15ad0b320fe0c7c82e4285850a38d2150d0990d12426a142c285204d0a1e830907a850b07dc7de4213896e4962104d53b00a1081e23e92b683a323946f941c98b7e3b0a0e3c2f90cde2b0a077c4f309ea099413482e281db16dc8f040b180b60312051c047040e022a042c0ed2bc901ee25884b7008e046201fc209038900260048da3096a12dc01f8d71010a360c6dd80a303f6080414382891b6236e405882ad05c236dc03d82b50542291a058c03f1ae200246d180a303f636c402b82051b8a02140f28d830062092c6e385410a7e12d425884b7065a0cbc15082ab05624b243e687d3102a1e0c531807d1b820f9c3b240a38012368c042824b0a7e1ca40048da30a824f040b440858012368c0428c65007e35c40048da3010a512c6cb803303ca07ec10082051b6236e46e280570ba6028c6e083f10df61df443481d105620ad40e38db6814700248a78da2810b00fc0048da31b960acc0428201040a36e46e286f72bea37146b884f109ce370420c83f1196902160048abb1b4500fe0048da3036e00246d1820305664f0429f824b0e51002625884b701620024a158d96801336640428d91007e07246e280091b6207ac2e9805b291e23b2004c0b101e600246dc820d01220e440e484f109ce028c02484130a8213d412b818911de067a042c2131b3200246dc80b11b820214077805d0392371411684b5096613c4279820d1046024400b83e71b06098412c85e31b6207ac2f08441223e371a109c0091b7202c402e8049107107560248afa839302c4042822d001236e42588213201e370402185b9039207546cb82df1b9647843e3881b039601020eac0b1096222e20e5c3e7012102c66e18d71006a02c412c8db103d20752058c0091b720df405886b3001236e41078285010a08b429e84f1039610e46cc85791b8223d41f384ad095611e42eb86a709b523d62a0853d09e213d42f08437033e12a40c4825f08f115e6359853d09e2101c2df92ad0956175c23c44399ae207a46d882850a7e13ccab9875d1b9902c66b88085036237140588dc308720932058cdc5016235c401a81f711da1f2442a85af050a00246dc853f09e615e46e485d10bee1a1c6e683930eba360c15087488af3371405880e1050a00246dc854109ea15e46cc8391033e097c0c445799b8a35c401a81f703ab23b43df88690af102c66b8803503ee23b43e387830f1a0a14042822d1b8607546e488f50d4a0f9c6c188f9086e02c404a8d9101e24fca47cc3e7039612b20eacd71006a07dc47687c70f061f246e188830f7e21a4042822d11f210e40ea48f980fa01542bc8d9091eb01f402a80571b2209646d848ef8ade3732353c5bb0d4e181a21cc4b107ce0fc46e0844f08710a166e682851b8523b6042822d1c5216dc2d78dcb05be37122bcc26104b23724a788db0850b15bc6cc41c984ee021604281c900e102160048db90af207f46d8820f1b8a23b46b882850b6e00d4042945b037115e6042857891db02140048db9041a15e65ef81c98392360a042cdcd0af20a142db86c70a7e07940428dc503d636ec3948db10d5a0a6412c80e11b22360c04a94f4810b) (q (ReplayFast.packedGroup 6 0x377c6f1933c80e301c42aa807107aa01c406680930bfe0dc4859828306c6335c1a18c9686c709e41b145ff819a09e413f828306c6274c94e43639a6629cc5fd8c36812703349f28071019a024c27f83630cde329a2c3c22d0531033603880cd0aab063c7cd40cd819a2efc1ea8070819b033403843d583163e6a066c0cd01d6329c69f83d50aaa347c67e8e4f1ad91556b088c0c87ab2c2c5a48b4b2c224922075c14f062903360c68f9a80e301c45fc8f9b0b0e03341ea80eb244e15543a282f68aab48cc2aa87bb0ce617fc66087b91a4a515468b47b9a3a61ee441d8999199117fe6ad8d511a1e354cacf84df0bfd1eee08e810705f2581c6614555a4661f5c0a483410aaa1d1c3dd8b3b166626ac5a847bb820e330c89e8b2e8e8f2c845954555891219dc2b884eb08ee02e4aa640eba466489c185811d01d6342c2aa86738912431a1ead233244e19cc1ea434d869a2a6c03b8a8e8ce7489c339922724662a4c3a380751cea09fc048467393fa19cc50f474797862f047bb8b9e8ce728547bb8a2087ab2a6413f87ba819b033499c8586869b01cc49640cd87aa1fdc066834c87ab161c3399233244e0f543a3866f84fe19ba1bfc34506fd1f5e587810716091d1e1858747269e342c2aacd3714ea34ac2aa8d3c8f7702444b98e748e8f1d1c0838a711a4e4d34697474794ea34ac9a68d3c87ab489c3398de11bba48cc1ea8747060e424c17c82eb17311d1e6f08ddd244e48cc33983d5154a2a2c606466f8cde4a721eaca991776285c5c88bb307aa2eba2c3c587170e2fa45dc88d10cfd1c0e60f8c2c8cff357c0838d6c8b0f2e1c5f4814927ca2ee41a08587235233522c3ccf5020e33f22aac3d1148110e60838a84819b0de444890b280e32fe42aa8071019a10e47cd81990b0e19fc66c8a59023a1c0c6928d15069242cc1c087bb16b2201c29285310c6202ac9fa47038292280233fc587161e23445a84587820e330c36e8587023a0be4ac8458791a22c1221cc30b023a32ac075c10724d903365be8439033203ac3a38bdb15462ea40668bd881d7161c50f8aa517922eac5ee89f30e1242cc1c0924116b2202c32f80ab0f3a2f3407593e100ea2f022c3c58705f2145c5c686dd2492285415c838515fe2e7c40286c727c2465c3928ba30e064caa2c3ca9724862a9a21cc575299a503c46d8503151a42fc5e985870cfe0be421c8bc713822f3a33fcbc913c22f422c3c9ed174910e61a18709185617b45bf434d977a0de45c8834d216501c65fc855500e210e42c3867e8e8b2964576929114d1161e7cd811d0e161c9c59385c30d8e377c6f193210e8a339c85987bb04be050c0a491f30da6161c4db92348e8b2bb494885171602338a33fcbf9087215540388f9b164e1b1c990867f2222303233fd2911a0a41dc67544398aaa01c47cd830b264210e457e8b0f0292273a21cd291160a1f5c579430b962a041c58e42f79416041c5044071964e1b1c17b8f9b03322a7c9908071143e285450982f9067e1b8456a4071a6422a7c3858727164e170c363830b23e61d1436d86ed0dd20cf41c0880910ae2cb45e489391276447c038430b8c2e4d8c12f867f0d0609cc12584390616235448c4a9f97764c845c882f318190bde59386c715322a745518aa511b6066417b89fd151e09cc038cbfb00e1236ea66940f151a2a7a2aac55511b63e6c5fe8cd491b72a845db8ba717ae3ddc5ea4555981e15547cd8be919aa2bb446d45558aaa2cc2607c70b263e2edc5508bd505f23036183909297f32d3c5fc4bd397962f4c1d58bc297f30d847cd8b8717fa35b468f92e9069e2fe25fed2911abe344cae28b3097f702ac7784bf9a1660d6467e4be99a26041c68f4bbf8952431a54fd0bf153a2a7c1d58a9a977334cc0838d46973b06647cd4b8f868628525b8d05d04723bc23a3cb8f16e21d1c6a54b8f97722f6c1a18ba896e30d241a78d0896b30de4128825f04ba095c158905d21ae3ce481794ff22c12a1e54383ab15012d3e0cd8f9a91ab096c91648bd9f36235465e483796622a842aac10716911186210865f0aaa213441b88bd234a118259fd1bf1f312cf611691330e5258044bd4a6f9db63f7c118904893e33e644f88f6087ab517c1e883d50f4d289e7f88eed04624162311c3510c4525ce4b98a2700f229ba4b9c07500e63032423c8471ce923fe27a84f312e51c8e2af88fe86ff048417c872306fd19962ea81cf2b72199259cc4b12bfa55c42804b298cbe2ce2458c2ed13491b9632c81d887f3190c88f93c71a050efe2f683f8810f4f1c24780870dc90bde17b88b1077d2c0637082ed15ff22c437e468f8eaa1d3466d43d78a320e8c02883d723de1c84a7043f98cbe1a3c4458141232e0fe257bc1210e4522864508cb695ab0dfc8b18b2c92a7254ca524ad386f6238a39bc0dd0e6d18de2d486368cdf0dec33748c38b5a230a460c0f111812b261339452829b1d340a648e5806a2392477c44111dd2b1e1259382804b006c01241358a2604d2429c1f110a50f5628b83d48fb307b43ec4ac381324f9a55cc2f915252a561bd830711e23e12545c2ed05f22a5253ecc03083529b66bd954086634bd41984a459a8a001251fc55b0de23e2a211c3a5074e268a170c2e1084528061a087ba8c8b0bac1a2864493a728044e947f786f21fdc85947cb868e) (ReplayFast.packedGroup 6 0x184c9308666836f1554119822d036e19cc86a42338aaa08b486b90d504662dc473a8071086e093c8179217219e07c4778803104a63ce40718095080508ce73a8ff50bc240bc86b81e921aa1554119905d006a16cc1298ddb1e71178686a85551fea08cc127905c8aab435c86a8071086e1554867863710f621fc8d691990bc21a1473a8203008e1a6482e916123fa3ce234cc2030e0209142e585cd21b242fc8be8abb1eb11a1686b8071086e18dc440878d10f621a43428865205d1a160388437049e41747788097006202d22f0d0d700e210dc31b887b235a21a47fa85e120ba458479c8259205e07ac0034667807647022f0c071086e18dc43f91871fea093c81781eb239e3bc22aad0d50aaa211c7788071086e00c42f08205048a46ba2f0d27720b905ee0bd80b48aab43542aa8e7504221784863461984221786359838c8aab3fd42d990d70c3241742aa80350b6609642f046198b66093c2aad02f03d21fc2252c001039d100ea73882d015d075e20881d6858300c404a877f17dd075e34e81d684370154a84807c838f1a5c9b1410f8d6610443dc40ad91661f32038c10f217e01c410d81c680e3043c85f80ad00e2092c8a740ad821e42fc03881c71fea3bc473a80310b8a0f9c16090c7015a101c2d790ce85833fd473a822d04621a6482e90d70c3a094ca8e800d1e721a1c867886f0b5e17445f7947b0bed01c608790bf038e01c410dc409218d04de10187a480e343540e3810f217e3bc409b93d3021e42fc77881c7026e39d41f380710ac2431c20390cf0b52086c79c88c121ae1a24429902f03f61e9210dc10f217e17340278ef10062071c1f380cd0f161e045f781e51aed04de7fa823f1cea00c41f380710ac2431c20390cf10de23943e3878d019a3ce446090d70d12410a087c137021e086c86a82998b8e092c9c9421b826e043c0e383e71de21d848638411219e4edc477881b110216c40388561043618dc04a90d711823ce209bcef1038e043c09b90d51fea01c42b08ddf1bc60a64118905d218e03dc3578403094a12a214ccef1038e043c09b90d50f763fd403885611bbe378c86380f70d5e100c20884a9219e129482e855521ae186416081eb05310b0630982c10341186686b85b91de200f42f0cf3922c21f6c8c391e08aab230412d8f39205e07ac96687bf03411296123933d04aa558caeb421b807a466c1d741379fea00f41f3876111de08fc40e878f0f7602d2087ce751de200f40e380710ac2377c6f1821b094a092c2e386990aaa1abc32b87f7267a186430d80f90da61c942548161158e226c6b58f5904b2424c83f902f026e1f643d0810e8aab092c2aa44a5843639d4778803d038e0f9c86a85b1088223bc40d881d10ea1e3c3c284a5045a08e482e824f205e485c86781f10ba62fbc2fb8f390d1209ac86b45558752485c20b44a5819a02d479c809713c9086e73a8ef1007a071c1f38ff50b72129486a90c70d5e02b4118905d04a654741278f390b7640bc07190cf10de1a12056c7bb00e2158405690cf11ca1efc3e391ad0f1a033479c88c104a6435ca74905c815b1abc3dd80710ac216eca8e905d043602b43c59187215e07a4708902e8437038407184a91e7211b410d44a59fea39d401e844111de08fc2f0881d03d21e3c81780cd0527096479c420b845a573a0ebc5d704161fb20e3c7d70aaa1f5c34386671de201c42b090d5218e03dc35284a521ae183c4488ff5047e20ec85f804901224cec9a0828b052608340eb8c37038e424a448c203012120ee7788cd103ca02423dcc0f70959199e77887d70cce155486a46678d0e39d40388561218e1acc35290cf21ae199c22d84a501c20a3c14a80f11e72025441d90bf0d721ee241dc5a908824912333c60f219e174473a883b217e1ae47fa886f047e14a433387be9077183c2d4844114c6206c44086328fef05ac125944b28691eee04b80950f751f5e03887f70fae431a3fbc561095a431a3ebc0f91f351eee4f28f388f733fd411f89d48ec311048638747881242fa14cc259205d086e12c90d70d4e40ba066c09501c602b2049c2b729c901c60668b9d019a01c404982990436155635790c6843709e491980911cea1a1c0aa830f21aa15543a3902f049e41743b0918b04351d8643786b3218d1d1e0f48ff5157605a22aace7517be2dc45ef824f04a609548178f3921ae539c3e687c1218e1acc867918f217e462c2aa42998e8e2d3c14c4747843e41741168155061e1d1c1258ef102d23fd404b803b042a1f6c3ef91870f1a02b43b08e7501224c1428e80610ae240bc2088409219e42fc0f581a08ec33bc40718f3904ba45023a3d05d045a43543b087db0fbe461c8cc878d0e8e0f9c1268ef111de1e9485f4747845a024473a87471fea16cc01a91e08e8f08b435c8ef1217e025c01884410169024e13f8092843742fc10d8ef0812701c40aa8093228205541b291ff27d650523a2c273267919ce7fa866f847e3bc22ffcab917151556b098ff487ab568465a41d785620794029813103ae0f8481780690422080c86791bd1fe90d8e3a38a9a819b22f41ea80cd117a15541ad836304fe2b4c18690928aab033445e80710506329c1b590b3112632141a38cd6819b22f403880cd1d06062c80a8bbe819b01c445e92b501262efc0aa836b01ba087c892890c8127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1612f895295034c140b44a778c5a1e9c6bc4a7585d60e0a539d40b180618fa538d3fb17bd29a6402880d028247b48f44a65a1d2299480582371fad2996117823d20e5298e74581e920792906641938b02d128e634490f883bb1bc40ee48e781f215bc4734a3599ba218c5c54a259762016469b4a2186662f9250fca1f1d1a090478c4a1f847a08ec74a4a17942e08f411d8ea4942f3a641208f66942b143c594920e94273dd47534a0babde31123bfcf7529b61dfa504c25504a6108a500c91f124200b2488c3a323ee0142243c4871f850b2e32a9481122205a49a1872b0e1a3d94165462380b22842291c5230c45240e8bf812485f70bec48192668ecf52cc283410d821a042c3b349ffa03e38fc0f98fc493e7020cae8415993e613f41f0815893e720f423c8545071927b64ff8a3514662834ae28a2493cb079c718467f8cfe2f5a0b8c54d02e127865c3958119a910e621c8a1c93b30d3c66148db91b629624ebc8330c110aa68eb945705512756a6a908493a74d5408e95c8919f0e6c46748e591ca2d42261c50b09851c0e3818b5e939f31fc5fa923f19b127063418b3a818f163c06348ffa1ca0c4c837436f86de23fa4dbcf071dc21bdc78548a5a452424a449c8a511251fde1a096048583038c1604229964a08a2066c4b70fed00c601880cc92c307c44b04601847218023c4c7891451242e125890a902f110440b49ab81ba01449bf471b8e364eb21c0c3490701218e1a4886293474bec94948b5829e22d24cccbbd00b235321c0c38110c720144319175232e1494291953292e706b49fc8158826b01d409a477b8a9a02ac3bd493986ea2b2a39ac683265d1bd62c4944c8aa707ac71f452d87a2154c28b811d017e4d3439a93130dea14b23f4ca3922ee1fa2496ccc3171a041c66e47bb844255ba0b1c14f0f7600840b147bb829e058c3dd8011003e01742074919892e1162487c34f121d2436289925291cb2a9c0838b3491b7293c0838a10845308a488848819102353246acd6f1f3d230e5ab8c1517fd22f612e8e191d3a038c78648b994ee224e4498a16832b144c0ca48b784aa094c4eb48b3817222da455c0751cb522961a48b8e86ff4a4452742d385f21f3c1bf42d185a60b42180c6310601224e1a78a6491231b1c5964881977a041c69c430b86162a6243fc18f14d613bc2b9487b831e4bc42b9486f90de01cc03b8b2a90df2a0403c8a0a85ef0bdc4fe467d8cfa2af2429cf1701c63ad2423cf4501c63bfa41dcecb01c63c82416cf1f04623c523ecc7d91bfd207601b88c28fef05442a44105820a0aa23f8cabf18a51fb68608e6b07e242d23ecce430462389a0abcebf1dd237fc2c08ee4825304a40ab47d7829e22923ddc01b27f91ee60b394272bfd1e863a3816a8f1f002445c8d848f0b3fb4774823120a91e067f3904f04623b8a3bfcf751d3d100e02284028ec319444ec474782d2053c0cf40f5882203d234ec69d1c3519963078664898313fc2604701a0a6538c77346c38e165202352c3e709591a7e07c8f988d3b3a7c0718f0e8d33017c455429380ae0a4a342c25d25bd16867218e6f047237fa063c5a1074e274406346678cce50fc80b46678cce07a490e8fde8ccf389c0f38e548c6f28ac60b80751565165e55d9396850b165c14245e19e6a3a4411f8f148b2f165c0f581f11c4d165e7f68e6d03d2409a2aad0c31fd608fc773440fa5ea455a1c6d2f503110c968cc8040855f0c9436182ae816f02541c640b3809e115a001c0b3000602da201d2b901150e9639593c116210a4e018807c800f46b4003423387ce129a0bdc5d10baa409a063c3a5134502be1f383c880e302bc03885e100e210dc06380af02f6092c14c8e75242e433c12d8233205d05ee06380af1fea05ec0f2825b205e07ac14f90ce836f08c4333417b9fea02bc0638071086e05ec73a829320ba3bc401d82310cce1e2c8c38e29034216bc85f90cf042210348db417ba18e3fd40578071086e113c85f8ef10b720a4c82e82310cce514485740afa18e031c0578e7502f6079403890d51de210dc07b826104aa3ce482e8095047253f43ef878d232600f43a3809082f7031c86a817b219e3bc412d902f0ba6096c81782611e72095482e861104723b52057c17b219e06dc81780711de200c421b84031e72025407180af0f161db4432440384c2031a119c581217d05ee86a80c700e21a7c2eb8ef10806181c11980c704aa417411c809700e210dc018817a880701c477890d5086e3fd411f829324f64172149c255018d08ce73a81d7081a11620dbc25b018f01c421b81b7018e0a6473a8233219e0a4c81785810c6d0e3601880e308050a4e11990cf036e031c14c8e75049601c421b81fb23163bc485f8d0d0f7616b48a280e3052508ce0db80c70496485a063cff50aaa031c79c825329bd031e7fa80c7219e08cc81781eb0b5e435c778803b1bb508ce7fa8555049e537a063c5551fea537c03881b71fea08cc708902f0d52435c21b82531e72016c77887bb00760e34057878b0f0e1db43c894e7018e079491681e908b639d486380f70822541420783910b2d0e3635480e31cea431c108838c8ce7199ca28903e8aab06dc7fa8071086e3bc43dd803b016a1e2c2aa8637a17e178622790c68aab461c6964233836e435c0388437045a091c778905d0f76) (ReplayFast.packedGroup 6 0x264c0bac1071301032e0d380190056009c0108a00817709dc10481a7018e02ec49d892b1266249c49e9327126902ee063899704ee082405d89c3135a53cc4e240bb841202ec2288033019626cc0b8c33311a1032e104884b12e902ee0d3824d02e209dc104886d135a26c406580bb10b619640ba84dc854729941cb882484ef09dc0d380c7004200ac1048027003209d4a87813507460144a0180330b1e09ec33581c3021a0e5c3bf410d821a00642c782750386207c019807114261a4c1518fd311d205dc305413584ea16742c781350506195a09ac2750032163c09a4277850209da09ac27b038604d213bc9110412069c0638277033209341be81710aca216c15f89bb25f2249a15fd197057e24ec495955512790afe97c8ab713f509de442816a834f2d144428b4683271bdc366416f829e063c0b34165829e059402840c78e1601442ad84b3074e15240a195250412069c1b08193018e114412640c784ee01442d18683018e574c05c82bf10b645d40b782dd024e267a16ec9f9222e266a15fcdaf222a27a213bc051003200ac0138021127624ac4998927222a219c407850d1202248a0c9c361034e549438582770e9608242d180330326031caab80b9057e24ec4958933124e2494287854b0666277a15fc033057e55ec4dd91831335064e2d189c5136624d40c9957a857f00cc010802b004e0064a8789cb138e26b428780590c8e46fc4cf928d0ce909de02885a30d061a14063424d894627ba0d3c45f164d064e05c80c6830709dc01941758172108a0b2c18d1aad04f689f8032826b282405a410d80a20e8c1d39306819705c42b340b5849a25ec019408d8aba518a019cac1016a311c019835d011a00cc0aa912f019603840c98561033e059a065c0cb188903960aa862102cd032e0468033016a064c0658a3725f245340868b76819702d4623835d00650236019808d186e0d74072408d811a032c433880f28ba0e0a086cb6723e228da046c08d068230d2046c33d011a2d9c072833d006604bc69d86ef15920434377833d032604bc69d80b9029e157c288856910b6219c0a0880f070a0c4c004870b13b6152432c841f08de119461e410d821a00ca046c08d16d5043617382f5279e2772046c033016a31848f880cb10be1eac42b837b03261584377810d18ba1c2c3d08c5f13b6042498786590d8e0232086c0b517e63182065d10d032500ce0658c37186604340198135068a0cfc5b54135819630cc61b82eb032614444c140338066064c2b080cb021a047e0cf9426821b30cc07280cb186e064c288814f062a0ddc028810d25aa505c113811f117e34ec09680d102d230fc08492032229047e1bb92d509fe094c69d410d819630dc61982eb032630d419f89a5188900ce0198c328193068c0d382be8067064c0658c370192144488a885f0f5635a408488b516ce064c2888c37222a217c3d58d6902160bac09087b10066216c8ba866d0306445caca8339028e015409a87fa8193032c61b82eb024203940c98511187e043408f814f03160594084813d0f56217c2b2854d2a4a256c064411f96ce047c61f4135929a25443af411f8326032c61b82eb068a1f7408492f9021a319c885885b22ea4ec488b410d819630dc0c98511021a35a408494a102d205ac0a1814f023e016488b917510b63f74631411fa942032c61b82eb01ca064c5b68d3516ea38f45b9410d83261e9c3d5917510be159429291171626064c48d88211fba2db2065c0b5188e30cc62280cb05e61d3c8ef8f8e8197032c1bd8197031a441c08693cb189e065c52181931282064c633910b10b645d49b68c5e821b064c02c8a0f16d252fc5b6851b08f60e54a5e8b6e81cb02d462340cb816a0d5c62340b5821a064c62280b5186e300456040b58326043462286dd019628dc07280b5187e2b0408e95c5186a4b84084811f05ba1fcc1cf86c7187647e461c411f94164ee2072c0e51531032e0728b670326047c06593d4823f4be462240cb9582032c0cb8c37021a0d24084819328ba1f72065cac1021a032c0c98b37188904360728b66819703945b3810d06920d3c1a88c37284e2b14624811d12ae02d461f83eb04f6032c5ef8c5f2b823152086c0e5035e06b448d810d069e0cf41938954821b03940c988f312362cdc4b140e596262b0407280b5187e253c0c6814f1aae014490940e58326144405a8c3f186e311436e80e5023e0cf41a183471476255c4aa8c49025e34ec06c80d30ad2217c42b92a10f562cb409a86c70219047e6228c3705f24ed40c9410da8ce3152072c7110ed208240a780b5187e0dac1968227274a045c08a8330816b02d4a1380e4816b2b0405a819306b630dc61985050a961594433880f068e29d205ac0b501cb064c282854b0aca216c8cb835b186e30d4aaa8c44816b2a640c58d3f02ea2b0492580b9032614142a5856510ce1e7c42f87ab2542216c0a0835b186e30f461c8951129a28dc072954507a24c0c03a842707ea0eb4a2e80b51ace12343c5811f021905d65608c3d07ce492c05c835b186e064c0ba85050a961594433879f10be215c8a486610cc625444a68c45146e1b74abe8b2d14e207943654a9983262d9c02c8c4486b712e41bd910706b6064c2a5886d284e30d21adca9906b62d9a54ccc33032614142a593ef29922d9a545c19b02d5)) (q (ReplayFast.packedGroup 6 0x8b455d400d845a0032365c22d26c51a4e97280328d1f08b490b4685845a3192337c22d2c0111fe23f80328cdb08b43834663845a5692330d39900650a3e14780328caf229c0194225845a08922cfc22d0b3d0f4e1e980328cab50540194653845a5342328c22d1591192e116944a8c8708b4444463d845a4412310c22d2315182e11691848b4b08b444d45a3a28200ca1a8c3510065167632180328497092c01943ef845a0fba124c249006509161228032848f091c0194223844600ca110c2210065070e11681c285170a2c019427984f200ca115c22d0455163e32980328aab194401941bd837a00ca144c2890065154690680328a571954019450d825e1d02282cf650dae550227fd5890065137613d808c89a30f44267440f9356103a259d1690065128e3f78347290d12563d48032886b15243698434870b0ccc1c24487957605aa0cbc275032e1ee2240c27503361ee2046c27518ca0232237ce751c9208d470242d7a1221bdc864408d84ea00cc16b94d1011a07041cb8e9a811b09d4a689132800f21a4003401980320232068c01901a10cc600c833088cf00645444465803256fa0acc01902b1117e00c95bc88a300644b94427803246ea207c019081d0e3600c838c87f300641fc40878032021a212c0190ec1108e00c863c883f00649c042e180320b8220ec01925310fd600c938e87d7006497a43d7803235821e9c0192c050f4600c958a875b00649fb43a7803222a21d1c0192661057600c815c872b00641f5439380324f1a1c7c01925490d8600c923483c300640f0435f803246821aec01922950d6e00c841c86af006489043518032447a1a7c0190b4900b600c802c86430e4ca6b42dda28e1d9a0cec19d0c9a1d6c2ac8275006648943ac84e7267a05ac0b38547240e40eca258c530efd08f611e82dd1cbe079c71d42dd83e607a480e42c7858e07d44b242c79f7a07bc7ef420984121552162d0c104823bea104c209047a090475a421f843e00ca15fc255016909de892924b23cd09ce4ff852b03da2792136cfd504763b42126c24d1fea3af4120900a849b093433790d4849b08f411d8f0884133ffc11d8efc834f285c4f841359b5236ac2a440bb8c9600ca014c0bb12f205d4014899511ee4d644c8402982ea264401481352bee23da0bac10d12e104d648f813511e225ac19f89a4805300a44c241358dde06ac0d78375025e0b92014c175026a06443a6802911ee25c448f834123a645d44028ae31321064638b8768805300a400b80c7031e245209ac0bb026a25e20c6c6af016905d605d8978826b26144ca8135123e2644b0488f682cb09cc019413591ee48544b584a113210436388876881770a0405d891f12ce25c446b827b127e0d844ca899113a623da05dc35f12ce25c40d681af031a0b7a028c05102ca2e22028cae700a232a405d813519b501460288cd303362b9ca138c990176336cae28cd881770144669810d19521d4c0b28b890176295c66c8a7f092a2b9c2768cb30a5a4f5c663410d82ca2e240868ae682cb01440b78cd28177014466980bb19b20144669836118ad0436086805119a60db41b98c99190e2c9c363907719b1052e1758750821b043466d8ae7026b582466c410d80320144669898b0e5a1a3c59392d125be4a0ca6e40cba10600ca063c18f290502ee0b78b8880db20243d58805232e45d4954914324f9014666c805119b602ec6548ae70a22158417c875d168215a464c885f10ae4f649e6405195ce02ec6548cd900da2e2402895f7193101b60658a57017632a45738cd905f214442a8814f062a331c2b4885b10be48f442b87ab018e321c090883522321dcc37094bf2512504c08486c700da32cc2d5919d199a12bc42483d30bee21c443487e7039e0b14163833f26f5031e0a78315198e0ddc0658a570e16031a065ccd901764be45588b88818f02ec37789db0cb233642ae8ca915ce14444c6898902962e242b4812f10b6217c69d814110ae02e4136935708ce119447c81e519660f3c1e984252afa2cb431f86cb199902ee0638191171202ec63840c7818e53245c440c795ce031c0288c9914ae321c9b687b70f56504cad840c781760d7466d40bb80a232641a78cd9166e2b9a028c32919b100ae00c81ad27f1009e11d8fd0804332e466481071705006606380192a4204d200cc0c70502163c00c80c704ea0fbc010802b0412009ca878033054602ec1d1858f0032031c13a83ef004200ac10480272a1e00cc028855b074e032c390871d09a2237c067c1610efd032e06780cb004200ac10480270032031c13a950f026a0144335827b0219033e1b080c7818e25f2065c0c702ca25f2063c0c7132602ec065898707ae05d449040cb818e0e3c4c340c791f60dec4c98051003200ac013802101964be406380cf1401032e06588d8818f264c17c81a706f6244497c80c7049a221c2a68980849b02ec4c984811c7a0c820d3c0cb06f608244c988dd25f22c4c49340cb841225d44c980cb0d8e23ec17c850f2562264c47d95f7124254944cb40cb91f602ec1d184d1021216644c982f912fe3f7403a929e818f02ec24380508177032c13b8209018e02ec4fd89cd137e57dc48b40bb819609dc10480bb139626b436e959f121102ee0658209017626ecb0489048177032c05d8561156e20143fb803308a2) (q (ReplayFast.packedGroup 6 0x8a40ad856910be215c37e86c728de1f9c388913324ba19ec284877282b70a3c1eb8c8b052a0d245bc8ad706f608a419e815b018244ec06e8c7d1a76046c1cf4295851e32241eb8c8b06f60304ac982aa851f0f5c060828f052a0d1c16a959314690b561bd8347055708a41c1429599ba460c5c6428f86f60f5c060814f045218dc0ee8aeb0ad2217c3d593c91ad107761a38383100a20348cb91ed287a46020adc3d70182076452d8a4714b20d1c17693b4818307740608ae507ae076452a8cd702b6331414784851a7e32c44da8c8482b7077466a83d719ae030457282f92b0a325c1b587e7029e1c6c0ad87110abe116c14a94590a120aac129924a852b07740ec8cd507ae335c0608ae505f2561464b836b0fce056c38885170dba2954324925d24761b1c13b8b2d22ca02e406c817d115a0d1c3ce8c852a960a946588451092249a2060c3d703ba335c66a81d914aa2e1c0608349198a02fcabf880525021eba147c1dd051e2b92060c3d703ba335c5c389e108fe05c464b815501810a3e1eb81dd19aa335c17c877903ba07641eb8cd7051e1cdc5c3428f99aa1b741bd816d2b3e067c1fd41dd87ae5014036816f1259076614793a507ae076466e8b13171601b466a8ae9069219740848739052a2b4a0ecc28f02aa0f5c0ec81dd12ee2b9460c8cd683bb2c4c1eb873083b30a3c0aa8b1307ae0dec014850f25f22e3454985ff0dba07745c284b103b22dfc24f88210a36502c5c0854d0aca217c234885716f22cb437f86c70bca46742cc8671021204541dc848d00d6106c53e84f707b610ca0eccb1306f64be42ff8a9307ae2e346d7846916f22c4c1bd92f903ba2e141eb8b8d0dba2a4c287828f00521bac16a83f7165a1bfc36385e50be647fc8998b530d2a076420e43f78a3e22ba16acb1306f64be40ee8b85152613ac1fb829516a50776589837b25f22a4c1eb8b8d0dba143c14780290972152c88a848710ba217c5bc882f10ae2cb437f86c70bca1c448ff91330ce2497434a8629083a2e040ee84f109ee0f6ca9589eb26950a3e14a8b1306f60a3c16a8a9325f22ba216ac28f15ca03841eb82d515d51cc65c6806d170d0a3e3988b13051e0cccaef876115a61f3a3b0c3d7171a2d4c5c3956b05ea0f5c5c687090666252473d8a348eab0bd494d473186f62c4c5bd83d7193a01b464b92f9193519ce0b78cd68caf017443846378a22143c574459785d6471a1ebc02907ad15ae98683828a6704741a48383248e20144048533232e1eac9b287308747162c1d144e9846219ca1a6c2010699135601b87ba8757010c696403381ae00ca1d2c1af0d7e0d3a1bfc35d0a91021e28e8086869b165c13a42f784ea1d82036c27f00d90b563aa9233244e29343aa82d52466489c0b7940505ee294c28288f50d8e29642748a1085ef1d54913940505ee0eac52742f78eaa489c919940509722a3417b8fa906fe296217bc75509a90b56913816f280a158417b406d8eaa489c0368a0300da2aa4036875524660b5403b8adc85ab0b541a4806d0eaa48cc91380911cea39e412e8e0d017e22a45918ad104f21abc1998b1b160d0b5603687552466489c048816f13fa0d3445a8e870d5e2c6c31b8a9680db05bc0368b530eaa489c0b7923300da13541a6809105ea399471086571d0e15ac35986af1d1648cc91380911afe0dec2ac8303074a0b542a98e308c6f0ccc13c44d5a44e05bc508406d8eaa489c26a8a2306921d54919922705ea18dc954814307064f24036463785ea04743db87ab2536293226ac3490cae135405f812522ea201431b82f5070518de32b84d50eaa48cc913816f280a158405f83490c6e44ac60d94551845195e3aa9233244e02440b794050ac21224a0d931d0cae21bc44286371d0d22161a4875500e639e412e88a890df0244529888514662a1c546886f1cf9221692692911455195e3aa8489263a48cc913809102de501432b8a1b1432294c5068a8d1f19195e3aa84890ae213ac4429233244e02440b7834d0cee11c42a1846f0cad13563aa9233244e05bc5c18bed023a0d2417a8383248e20144048533232e1eac398929b09aa04fc53d48b5869a28f2219c35b08660d3a454c4890cee5022453c6ad0169082e025820b08b1226e034802c91131154305897a8c9b0664326402b80ba00aa442c4890cee094c3aa940890e34c540b442c795522fd45f582c916a508f619d82c710e208f40f881f91f7521c611e833b1c4a07bc7114637869a18dc083867c8afb15f40e948498a56116241cc613013208723cbc05b0f2d20967ca8ea104763d8a40fd34108a51fc68368ecb0882419a286c55f0a191bbe37782e48ca30ddc32847ef8e121f2a328c14f0abe182c2a484f509e6194469d452f8a2214ba1e7c3cf25cd1f9e38889368d2309f40e1415b82b60daca3745938d223dbc2b443a38b2610ac1d1426984d20e323ddc5ad07e2258225fc3a917c212fa3dcc9b915991ec62958206890f11a488a422d845a121a019c7bb00651ea660e803288cf119c01942cb859600ca3d3d471006509d613a80328ee708b43f84597845a165a3b4c22d0f711b0e36180328ecf08b48ec41c7845a071a3b0c9f500650fe61fc8032884b1094019475fa90200ca3adc22d10711d661168a908ea7242c0194741845a314a383c22d2bad070611681c08d9b) (ReplayFast.packedGroup 6 0x507c9d246378ebe14ac9a14601a0b608c477745f3a9161b64754944485030a043c045e3a4aa55ac49645e1a41615222ccd1370e86185c1b0446588ca571c01640f7833a060c13e830d01ed159665583bf195915063a694dc8a7f11944a9452d86da57ca28fc8932a0622e227bc7110cdd13be35a86ad041113660cf877e896f2894699449fa00608ec78144858d6a0932240cfe104763b7223fc7d702d1117ea37825112b911466fe82351c8110ce0fb81eb1c750fe60f88f5a8183030470d415b82b629ba1fbd0091f8a07c471841ef83de07e471143f593323522149c3f110e621d440a8783145a02ac14943ef8b5a16ac2d490f2862b00d46ed40d3862a0ddc385855d0e5218a433a865913b63e8c27986e90dda034c2a4845f293d0e66116839883a307446c4428385660a0c112824a87d30fa419c4283856614fc1418729072f05949e04283856614fc1cb407b850612c403d85cd01850a0e03d93d3096228a429f855084f305943d24177807a110430088ee80f715040b481a90a7e12d425884f109ce012c03d8419197e17041f786d907f21ca2012c1770e42065c3208275004a08ac23f415b82b608d413c4025832e05dc38f8153085a0094a2488df02ee1c846c68274850312147e6823b086505de13d8275045a535c0cb822d240e059c1c580290c9e09d490883f505024f0ca648707049e09546e982830bb6558c2f28197045a481c0b3819b278653243148d2123f20df413989ed02ee2d7c2c98b6082ef05dc0288c2f180a243c6124283883a0fdc64d8c8919ba4ba45c5419784ea114430e822d04a60034141895f1baa54740ec87690902065c8ff85c504aa0e44383824f1352107413d8dd3082e0014522867c891b2d1c9d281690a821d02244c355126d121e131823b1e2512163c08235086511fea6b827488a308b413a827b08a111a62348231046a3d3a234cf5104763d32228c08d29ad10ce3c08ec9045e3ac220ec8a5136e08ec7f2900d0dee4022136ca2704da08d41178eba87f72ab4555834b151d0fde3788b170bc50f3e0ef85e282b7056c76d439f82d650cc1cbc64b0e510e061f080db08e508b613d839704ea08b411e822d072e09d41c083858c3a1da21c0c3970efe09d2194c2f103850bbe7bc8f95045e3d8a116c22d05dd0bee84881ef205108b613d8397045a09d2178c04b02d50bbe1cb81a704e90b563378548855713d427884b711350a5e27584ef00d10a3e77e823520d909fe4168262847b05ac2e3804b0385009e3c28027046a08f213ccfc91d8a08ec82442639d1e3a341178e90847b08bc75b41d98c36269c2e18ea8838308dc784415b9d8a08bc75641418a8e1dfc3a081a681ef026c07b81412776316c0e081a681ef05049dd809b02b6273c04880f725fe238c7f18edf0476423a0e0c5bb13ae3aa20a0c141038209445fa809b1f42161c5f384d902de2d4a0e0c1410136509c3b481c118b61874127823c82b7457428e92250b0d009e0138ecc82831dfc3298e9a823f287c2f0409b8506026a06ccbf116a62f8c5fb941917e903469d287068183385c1178e128137026c08f8ca101a203043a58cad195603645be8141191a20c405c80bf25fa328a0a0c09b023e3284a028ca7195603641948b7c81b3026c08f8ca1280a329c655850f029e03642b4411f8136047c6559251013605bc653411f8136047c5be814f01b22c2208fc0d10a9a026c3a58cad195621b402c8f6881a30304070809b01a2329c0b78b7d24662b6c64f8075023e328c2968caa823f48cc24486770ae20014a0484eb108a195a06cc8670f3e217c3d5809b15b61444060827f17ce01cc1778c7b258202e407440d181a209fc18688e32145034604d8adb195636bc42f88570f56030404d827f0d5e2f9c39586c705f5030606880c10136036465582f116262df206cc0d10182026c0cc818b194e2df402c8caa81a30a5c060c09b0506292a04dc1d907ae047c52d80c114b2026c5a08a488137047c0ec8141149e19245018a5905f20f5c52d86dd04f20304288815b00520d9c92587e72266026c36386fd115e47b488a8a5301b203420a0c11f03b2280c1478a5905f20f5c52d86dd04f2053c060851102b600a42a694cb110e216c42f8a490282215c1b3924b0fce51bc59686ff01720a9c36385e522661aac34a8263083a1cdc37885e3079e2942147c11f03b2280c06083d714b6296436e82f9051e293c2a694cb110e217c5248857112247fa147c11f03b229641eb8a5b23220b2ca888a4884f3047c0ec8a0301820f5c52d8a111802296208fc3d7023e337408f82ab01820f5c02c9427193a57dc575411f81820aac431828f04f20b543fb8c9b018215840ec837b023d0b560ad80c109fe212c64d427981820aac431834900b24a04060827f04f20e04a138a2085570a3c1eb8b8d06f60764060856117162d0408f8b7a852b016466e428f851e09fc569428f82b634fc0ad814f258202e406083d7051e332c5348295193a0e1413c428f84f2030431b856910ce203c1c2815b029e4b041b882ab051e326a155c6dd02b6053c96080b9018218dc3bd829519222b64324856910be219c42b879f0dfa552c3638c8f24ba124444f429582b6053c9608371051f094c3f3415b86f603041eb8279051e322c64486dd0a1e0a5419e834906862de463c855f029e)))) (q (q (ReplayFast.packedGroup 6 0x4b3401f405380764b8a023c00121a243543518437006243242eb86071fde3bac01d81b3000500e604990908063139400090d1007e014c775803120520004868837b00b6038c8618e6f011e091410181d72192097c2e9803905f6024437380a307ce10241f7801d217200f4023881310d215f2023c6e721a601041d88f57097250aa01cd0b1000243440eb90c90ba6415c023809500b6068c9668ed5039e1fd444b857b0b0a160c3e687d3037e5074187904511da57347ab90d300721dbc05b830d212102de15b86f70d9e042c17f408f80020afc8684053800243441bd865d00a639bc10182be80a73bac00090d101c600fe1308f348063000412d90d08003430c1d6837b000209140188e6f0406139a018cf99075a00041279029048a0dec272865d040a432402990b9009e17347758031058e023a018c0011dd6093c814803f086e094c018408f84a61bec0718f3480a70eb4000824506f6139432e82052192093c8148731075a0004122837b09ca197410290c907e216b4100824f2052175401f81a90cb23bac0fa829305ae17dc86a958321a61a1c47384a90eba172c129825107b233c41b095ac800300fc1d6905700020804101820503f6424473790c9205205ec02b805329e21f4c3ea878310aa023c85c85ad07e217e49ed82d71eae192c869408fa7a60eb2018c0b71e690006272861306f61974775809704321f6c3ef876d0f1a00c473780010ee23e64272837b21aa00c473786130cba3bac04b82190fc2200c2b786b5021e12a4864845b0ba219a4396875c800300fc1bd8001007200f49e28f57217240a420492568063184c1bd865d1dd6025c10c87df0f1a014c814825900623cd2029c03f118e025c775403f9f32430c0f2837b011e139432e803f1e6a0eb4122905722c21f6c3b6804703520af40298061205217540e982b101ea432418182fa857b0d74540408f875a023c15e824520ad0af601f8f35011e39bc77591610fbe1e34018408f83ca0dec273403f875a023c73781e5064a096481481ed212200fc2e0809b0c0900fe1bd83ad069a197473782592052015c2968eeb0b2a094c12e90572162184c04b82190fb61db40e982b1057a41f4a46803e864b023c73790c903e2129a047d0c31dd607941d6837b09ca19741229057012e09641d681e506f6139432e824520ae0174023808f081242e420890c907ce0beca7486e7240a1f6c86983251ead14b62ea84a784b240a21d6c3ad04a602d21e4c30f23290eb679a8fef1dd602d486183ad079239bc359805501c600ec04a837b049e40a40f4879729ce116c3e9878300fa0f9c2538437016d0f2630c83ad816a3fbc86483c903d60eb21e4c0b5049e3fbc86485af1dd600ec1e444e78cba139611690d488470f9c6d643c99bb640a21d6c24f20510dee34f90c2867716f41d243239b5a05aa163c3e707e20f2485c4207840e4e2c8a942a5973e343c6888c011605070603881c120e6090476941c1846a0702148c6790c4d07be0f7833b052225a4712429183ee177a113ce5f1cb211046fe41898522508a07bc55f029e13940c440ef809600fa010d321242a10dc2b080ef020e2a4c2ff80f70042236a077c4370ac2485407788db01ef066407b40efa42a2ba4355843701de00860a084370e7a0d9435580ef242a10dc0708561125a0a9401040efa42a10dc343855905ce2b4c17c85ff058e0d940778cdd0692089c6f58744844f0d9427f9139284d03be0aa852d087a0c8c11380ef0c3d0b1e17c932106f608a490a85ff19ba2b4c0b88164857322ec66041418282158449685e3070620141638ab705710b1e5c5958516f505c60b882b995b2582464d42a5a26215843f381550e3651bc15382a509fe089c16388db284e1aac1bd82b906920e0c402880722ea20bc1d68ae919824aa431880ab0a4a4eba1d6d2910c5a2b7a15cc6ab17162e0436e863105710b1e0cc875e85732a4c5c585170d5600a415c927f16fe17bc1d682c680431aac898856111b61564010865f0e5e2e2c5c084212b0a2dec3f381550e22142427f88df1052153c5c2441d89fe195a1accb1b048e1f9a0cec6ab14062b6c5758ae10e5e2a4a0cdd43102d505060cd9437033a09d42ac816b02ce509c31e8140833b09d40ce8a8b04f61b320cec19b005216242c684e70846065c2e185bb045a15dc23e85750a0609d489a80510c520674380841d06b2477a380d16d196a3324413827b139d139e0cd822d28850d6611682750ab20d641c8857509ce059ca13814086b30d640cd83988257093c113812a851f1c041478241046e3b2a211c423032d1b5e73b90db07e2437a16ac60b05a91b5636a86d7069d1d8638e85488ebf45bc0b3469582ca0c0a219ce1f1c5e1a242198f6683eb16b434a41ef867607d40f747439dfa3bec3448efe8e83144443542a18542425a39bc20d0cb91cc621b85808dff00dc1f886fd80ae173c9df46ef9ffe1a248004523911e1494291426984d609a2061c4b10185078e04d81e28b0f1ac410785868ddb0d843a444ad89561d5c25642d985b20412375c03d0b6211048cf46e9845a476a356c6b114091aae04d80508d2b0fc42e982930bf119f605a83978c960e5a33dc3a70ddd19de18682010e160c1c98f95d30e420afa337c5c30e420b841b0922e84cf099c13589da8cbb026c2c346578caa) (ReplayFast.packedGroup 6 0x53c1518293030a343c581850f221a217c42b920101a50a4e137829302de32c2149c27b05460cfc16b428d8b2e4432137cb7f04de09ec146829314c20bd4658897719e50a4e13d82f1051a05b415e8295196a009413d8cb1051a061462b810705a629e4533833305250a5614a8cb0857b32c415e8a02851b05b40c2827b051a0a8c093834505ea2cac2fe82ed06c62014ac6917508862c0caca88b3195d0bd613d82a305e30d1416bc8b119690a8e1378c7c851b09ec0b6826f023a0a8c65882c70c8a338413780e104f60a3417c8cf2854709ec13782950546343c679814905d6470a151c27b04de57dcaea8ce0852b0614062c19101890a361518cb084df09bc0c2c185196d09be13d93211962062c146826f052a2f0408e82c71a1e0f5415142c7868214ba14ac18b16fe09ec13795f7052a0a349908cb10a1e1c2c53385691202574c42d8caf0cb21b7a14ac70b087a0554586426fa642062c14a826e854700943a0819f29690a3665a8025264232c497c828c852b00946588a9b0e162cac97c8a07017e2404657426f804a062c658826f1536281c97c8b2a84df32c4137883f10ce15a42b384d30a42118c4fb8cae84df03840c587bd04dd0a360c58b7e84df009413d819f153627e4a138b02831724e43859556830b32d40c5829504f609bc58182a309420612137c28d04f5062e13d818b052a4b84084827b05ae0b1c65a826f16fd0b5e14a923a858f2a6c13d809b00a2055438882950ac20d8c32687b914061cbc65742bd8c9a0d8a0c2c18519c10a9617a80730a650a8e13d8b9f2c122c0a14accb5052a2dfc13d960915b90a5613d818f03150a4e3a686c284f7009464f41dd8a0a4c7428c91ef0e56113c47a40c586da1d342a08b270b8603120c5ccb5004a0a343968cb1031607740cf9427054907761468cb1029e1aac0ee8b03221a128442d8ce1258234fc05c827a83bb077492580b9202a285465741dd8a1e0a4c57882ed03b90a4e28782f903ba31f20c5c02519624be41468b7f031621da146d35915b909ee5948cae84eb0d1c1758121094509be1a48a7684cb00943a342638ade39d2116c21f016907d622083f11dd1078673484411bfd075e1f183ce839f0bc40e241b3829e0e32099d4590265065e0128ca6830f0094181417b81f21dfa0b8c34919ae301c1a48295284d04ae0a78168811b06a40d680b0804b08b40468391284e0092046c08d004a04ac1aa8398825700940cb84dd02aa05a438891ff0c9e1904058838b0bea040ca0f86bf074a1bc436c8117025607820b1c621047a4b72062c7170b31009626e822d04ea09340128275032e05c4062402581360e44012816282e3252c3834163845a023613a827b011a09320adc7290c9605a2094c26304fe08d4243410f885a2a0a04ac9d1012903d69d488c281630314051809b01ea1d7432680a3092a03142ac80b1085211f40948a4b14b6043c0ad8171142104a624a80c50162028c335915908fa10a42ac881f021e04a40ad8163193e486456d41638d5605c466e88a115d5056e388952b126e13c4137412996fe4864549410f88fa063c0c389e68163028c06280b1199633246518ae12c1212845c19215190102c607a80b1025220ca060ca4b14b629640c78a032c122842058c0a3092a031435580f50162043c09480c114b60efc52c4129892a15bc767410f8aca1aaa060c6ab0136030466e8aeb28ca144c03a91bf104d0306355872f077e2e2c8b68163018102c63558c9f196e29343978b7f242a063c05840f5a9ae1252062c495054603d42a387110189042eae28a58818b1924062816681eb03d4116872681eb522424a80f502aa0c8401240f5a912059c24480c587220092051c0a3051a12543a7838b142502c618382291f0a08a41838f73045e3d7a051c0a30162125205bc0290a822c9c320866e816308a4183815a81471254051827d061a238c0ad40a38e1612541b9955726422b2c26c409586c2276a049c12904ba5212048c313056e0cd2047c5d3230e1db425292e280a73be411a9068808f41c411a8f0680730dcc33d403180b61992001cebf04724042000c00121a2097c00185412162000c018800121a20dec2728f99031e147c12a87e6800713947cc800321aa0004868837b04be42c401c816d033d00e600090d106f6098479a825520ae026412d902900b619740f28031158603142e9879521921db42c38038800700c400090d106f6000c0b6825f04c2096c12a90b11e6a40a482b805b013203143ca87930eda06fc31a941d0afe074c19f8a4a8007435400090d10d460dec018800121a2000c12f825521621f9c28f4003a1860004868800306f6577201fc6a128f1000e21b80311dd6000c3c38791235a1e2c3b6803f0002434412f8255008e098412d90b120ae3cd48148097042a016c2e9834b03a5011e018800121a20954130825b20ae3cd48148097016100fe023800121a24354864803f086e00c41bd8eeb00061e2c3b68053294e1cfc39d90b10e52023c0b4867d0cee099413590912052024c79a408fa716101c80d40538d3628c4517852723f2294c88a886124ca1a2a023c00121a2435486481e50a4e1a6c3bb85bf0d2500fe86a800121a20dec01f81e50d46136c3d282be807f011c21b80310002434477580030f161e1c8c380531fde096c122902920ae)) (q (ReplayFast.packedGroup 6 0x9c3b283cb078a004c02680d10161070e0948e6a82f31ab40384129821e3cc2046d01104623afa013c09b0b8a023422784070eb6167c754951d15f656dc514838f0c361e3c3ec8011002600bc0c48549004e3abc0e1802501c604a47b0817901be120c0cf41c381f23d82013d51d0fb2009c0e383e70b5e07dc0e18e9705820384078821b04fd0b06a8e80270fb207dc754861b038e0aac12c8ebf10ca1f34a6b87c10e42366c30042ab804a26a434e82978ade535a0e1c26d004e17443ec83e708d208c40e1905b0e42535a0e1c23103ee16bc6cd87bf0f8e1f24434878310aa2fbc2fc8f1f0dee03c4824841103fa219480841899b0e36f41188da6821f038c773408d8a96043c0a981550e0e05441db808d04b602c40d4835d18061e241308296821f026c038871d27a611344758071086e0f9c05881ad04a6121c6bd84f1096a35cc6d28d851b26106c1ab82c10bba0622046c09b0a9601c41db808d0e3a043c0e193d30161070e0d6835d1bb2375c6bd410f8e3a19041db844d0036007c08780b104a608ac0aa824f055613e4ab6410f87ba1c741db85c5038607ec3c484ed052e4e34190408d80e20edc226864d082214742ac86410e3a02341c9837f2a56043c4f98707040a02c21c9c4f1096a0e4c20d454b81361714a8e8a291d9d14ce225852d8e3a1dca294c4f70e51124624881848a4f4f840c2451f8ade0c12289c6891ce240ac8c790ba89e7478c29444e59c363e5c1f88f9289ab16a4319447b9dca135477444399e660fc479742e58e920b94a2343a380422faa1b7c0570693174c0f594908667129401f4305864209de385872884cf3d5485b84bd219906260f48db2828339c485d83f12195048e71a902307e2409a086c4170fda0612085c229007f15840a084d2804b0094a13803f14b103061f88184814712c4536403f804a043401f84e5018100fe2898a030a2e00fc0c2834905f229543558fdd1c7a17b4967885f14a6508426f885725420fcc25e92bc807f280c01f834905f2028c08586c714aa293c6678a5a821700fc01280d38a0a47fa051c03f004a1c4405191ff24ba0c82051ca03007e0d2417c8517004a05543638a5514b6048c19e87e728de094c13b403f94060d2401f8a5501460be4012810d02aa1aac52386e108f6294c2a594230d8e034a051d12f004900fe01280eb06de1eca012ca0304ce042c012830503121d2c051803f01d612a201fc03f14b20d2417c833323be4232199c03f004a2964085834905f229248ef904b06260ddc84a403f814600940a7810b060a0624524870b06ea04bc49c933f0e4609ac01f800885ab059418640098012379c1898dd684cf028c012814f02161c2c2ae80eb06ee142407b854909e6099a051c025029e042c38580a304d302c40c8c37704a609547d140a382161c2c0518551004a053c0b4808d0aba012c2e580c3021e0e8c1b0819104d20ddc4ed4191804a053c051816902161c2c2a8852b0cf9028e52c810b069229241998025029e0be4385855d08723744087841105aa07941bb80a30322080c10281fb27a6395484790170dfe422a21cc02502161c2c20882010ca202c2012ca59060a042c0c4874b06920be428b8a490e16067c21c805127d2287428f83331f0a49bc5298411004a07f410782011c7a079454a8e1b1ed63e5c7b082b1006a1bf228fc52b0aa205ac96e86c70212132428f4439860a296421c834914920b1c508430594b2042c2b0908109ca232c046810711c1062652c834905f2042c38587250d8e53745248029060a0ccc52a86c3084a293c32c854d03120b1c52880eb14210c1684991df060a067c7cd4019a816418c00c839482172964524852714b60d24896852714b6042c1a4852d0a0a0b2a296c8870a9a293a293ca550217296c2938a490216280a293c527031e2842293c527242a2842293ca030692296417c8a5d24760bd48ef8f868a4338dc0c240838106061228fc87d14a50f661ec81848a27188c52a450581360c82272c4e504f5139e28e818489cb0cf41a486ab1406296417c851709bb15043148b270d8e1d348b283830db6202c8f992650cb21a3226dcb2910b644320e8d09f03ce40ca03dc07b03a10096012873681830094060419d804a067223fc02508fd136601284d889a7009492a44b7804a12da1fac02507e9129e0128732894b009447140f5804a03d2114c0250451128e0128880861700941854495804a1f5a244c0250f41121e012951285930094164447d804a24a2231c025128510b601289c88823009432e419f804a067a1fcc025120d0fbe0128cee87c700944ce43d5804a32821e7c0251a650efe0128d3c875b00946514399804a30421c8c02517650e360128b18871700946a1437b804a2f9a1bcc02516ad0d8e0128aee86ab009458f434d804a2aba1a5c02519190c36012830c869300945254335804a2b6a192c02519550c86012875c860f00945dd4303804a2eda17fc02517690bee0128b7c85eb00941bc42f1804a3532170c02519590b5e0128cec85a700946a342bd804a3522151ce1f03ee0fe203dc4b100f61d9214ac0250d2906360c68ece8527105c0c2427b964e15043a685c305c109be9c8818482970a6c0a54191867e0bb484441858d5609bc1498185032226ba137c26f030a09ec45b92d484f709ec91d818f1962) (q (ReplayFast.packedGroup 6 0x95475f80cf03d2173ca7840319d5e02d4000841103ca07fc12a82531d7e033c08f8031015a53c2091c037013e009c07f88cc813f01f401b809f093a09f4304409f8006086c05a407d804e000c000807f016a00f44b683f1030a01f404f849d0435027e013800312da00f4000807f07e202d401b809e81ff03e474f407d800625b401e8027000201fc1f88185016a00dc03e849d013f01c4127826680fb093c0e04037800600dc242807c80ff3b9411f8fe880fb000c01b8027021a1ac41264037804e01f2001c027000600dc03ec6af0d52043201bc027006e01f407f40378362000c314812304861f94408803d013e3afc02b81a3004e3b9401b839d0b8e10440f2820504023ba476d815710ca0fc42e985ad086e1f343e987d51d5220543c188550c1a207403f93db0bf221442a786c9098501f60d880030c52048c12187e3111a00f404f8ebf00ae009c772803701c203c474881411dd211ec1f881f100fa1df443494e70d19050607c82050479048e01e809f000606943478027021a0784091814101e210e20a0c027004a01dc03a80a5015607d485b81891e664154130825d0282184ca7887cd037e08741878287044a16947aa8819219907d6013802509ca104410080a500ee0f9c08683f10ba6219411c8f2f21161f343e887d520a2098412e81bf0ff2200c0a090ab0c260adc10e8d0d061e0c7c2b790790956169422d90bd0cb61bdc1a182fc83c3078420882010822079401280ab014a07d48118f1b204e405c2d6826104a60974516902b20224084409881b0ba2184c8d68875043a17e4187831f0dee404c2d2902c83eb10440f2805703ea3ccc8478261219653c43e9878327b608947aa41f580ae10440f28025015621942c087d321161e0c9ed82251ea5078607080f11e5e3ccc4ac8f1a834b00f404f802701c600940d2868f021a03e40f08f6b01c61bec31541e183ea00920d2c00302b709f41844003813e00f401380010006056c086809b034a01c4133829d03c2098a14ec03d013e009c0ad80010006043404d81a500e2099c77281e10471099e1338ee5204642dc11c80e10df5099e13180e101f2099c7cb89591ed5099e774918f1d7d098e208825504a607047768e911dd23afc34480308383094c012818901c6463c78d41a5804e056c0868003013e00f40d28185093a009412981c10312038c0558f2f0b023c6a0d2c15b000600f401381a51dca07d411cc02501c6094c79741f5804e04340f0c0f909c90696013815b0eb2000c000803d07e207d47748189123232ec13e86cd0d0a099a0c4c02501c6094c799415b82b61acc35890c682b70814208802702b608143048579093a14748f5415b8006081412885c1035201c404ac39b0642316c04a40038006081420885c1051e03e41944003804e00040ad809f000600f48c7818882b73b9411c9050813f07ec1278411013e056c07c8b3e8313415411c8ee882b7009c07fc68f0219027e0fd8652807b00f404f87d9004e1a3c0ad403d9bfe027c72180970fb216840138e69004a104405581e5040a07ec1008e6d1c6a39542e9803d1c12098412e8e711cce184c15b91b90f9a06fc40a821d061e0624171403d813e1f6420882051cda07ec71a85d3004e39a42d682011caa07946ff80250156390c04b81a50b420e7401e917900b61f348d388150ec60ecc0f08e7104be098c72682e31c7203fc739864b1c1d098e25c80271cd20894707917d22e639ca0f0c815037e06940138e69073a184c41c8851061e0a747268189844a1694707917d1ce5027e0138e691bfe00f41298e09013e09541278e711c6a062420881e5040a251c713409f804e0434160827d03ca009c7348e6d0b5a07846ff8253007a0094055869d049e38d404f87cd102a0ebc1f38e75004e04346ba8d730a66239a0f0cdff004e00040f0824f1c6a098c736831503ca095404f85131ce21f34307885909a9056e0ad810c862b009c6ff800104c60434160c15b0821098e11f8e27040a10440c4ce6b02b703e470d409f84a648ac7044027804e027c012815b03121684129869d04c6070a0c4c15b03123b9c778856f1d3d086e01281c184a61a740e1856f1de1062604f802501c607040c441c78ade09320e0c15b013e0094129869d038615bc79c4189804e000411c815b128a0a3c2b781c082b7009c0ad93d30169056e04d809f082207940128027000201c4127825504a6056c0c480e31dda3afc018862f0d123ba410283151d5d00c60f280310e5a0c820c4c02727a6047a0adc027000237fc11f93d31c4d027e04d809e81a303e40d340cf9dda08fc7f8409f804e027c026804f02d603e4104409f804e027c06780d1079a1724aa3830500e10346249938b113e05a40ad88892852117a067c76507960f1c9c480b10b1614a43b480f92345027e013809f019e03e452086b90411033e831832327a62cf204fc02700e24f4c0149547076a146c1dc80b5034e03e4182877502d24e9404f8151045629f413e8ace804f171404d8027096203440e3821b1d520b040c486d306fe4e8c0388721019e46721bfd49d01f23b3a160c1c704fa188210dc1c701a2009c2e283c10d2202c20e3c09b01a2009c25885c527a602c40c48ea90da6053ca6b84d91d9e15bc3bf40d1804e171404d951d089a113c25880710e3a37643b940278b8a) (ReplayFast.packedGroup 6 0x11c04484a5214600a4006954701760c840798018808f00a400683d30a3600dc0b286e2806f14dc29c853b169a157c2ac819e804f1a641ca402381360c12006c00d00463b3c0bd800d00463b3c01380b1031a12a4a6b84d9006303ac1904027801a008c7678297001a1dfc011c00d013600dc0b580550532171c01884110c4203e4013802318b63aa2018c055006e05ac13e820500a6011c390856f0ada133c018404780a6081402a85c7053200dc0b4815102a614ec5a3809b001a01f402384fb09fa1c940d4913514e617ca03ec053040a015414c807d0a3a4f4c20c407d840a015414c800d008f06149e980470005014e13e80370911011e029804707e211ba02ac03702d62d1c006828f0e4e03e42b78488806f026c006864b0cda50cc11280cf051d00d62278afa80630a64006802301ca1d92011c41701fa0612006c0230a8615140b4866d004615140b482510c160cac12a809b265a150c00687270e520824a0f856f087a0c82006c0230a8a05a4128860b0656040c129824f04aa026c99686250142150c29b853d035a00dc390805500fa00c405284ad224e198c00695b729264c5c0cf40318a860cac081807d0062001475a8ec11d263bfc78080350b4d01f6079807c80630cac081809b0a86021c012827d01e6000c002823b1f7e00c40268ffb12b203c42dd80948063150c018802c810f038403e80030186001203ec0450662067a02ac037004615140b482510c160cac081825304aa026c99686250142150c29b853d035a06642b7802500fa17840068a5f0a7e17140228055000a038c060407d80464cb401b856f0e4215140b482510c160cac08185430a6e028c03e80870231030e11d80e31e2d021e022822923be1204001407d8046150c29e85450eae4cb40cc8411004a06b4128827b0ade05bc0b4860b0656040c31280a10ce204640438045030a001403a819c806f008c04d81d90896030a011c03700fa033438e80c3006e033438f871d09ee008c0098b4701361c3c12a82530e1a06b405280d10232190c0ee40d18046004c04d89a906ae22549428118819b01f401b809b28661c2c0668321049903360e3820880fb00dc04d8b472866192c06680cf27a601f413e86cc819f147c39540cd806e08945a340c3893e431a01bc0cd0c3a1da412980370186094407b819e819b00dc061872701a236042778209019a033c12a824f04a2094c07b80ff033e059a07fc457035a054c0aa822b01fe01242048465095503fe190874909f6130467884cd00590346394864b091100de13e841101a21874052876901e6000c0ad80371b1608ec6d540d188221ca407f80f90d0a0822061c0c30822066406840ff873e069a061c27d0ab2030c07f8037050614b49e9807c81ff15bc068c16702d60e14951864b034d030e2ac87270e4a187424685c30ed205840618548806f082430e848d0ed205842a480371bad00c6260803080fb104410280ff0406000c06880c1030a090403e40ff858a43d207ec00301fa030411a8e4481fb03f486040f181e2430207ecefb046a41aa078cffd04763bea072d3d301a310441018205082d033e35a84a904a609546b540c19dee380c77d80ad882e0302055c4830309027e3818b5b00b2308a046c13f0f364fea03fc5db0bae11da03ec8c521d9015620b8e0b030900f636b8292806f362411d8134804f09f401380f902ce058c3a94027804e2124013820b1cfd00c63a48320804f013c2e6869105121e92001c00300623b3c0138003006200dc01e80551e2a038c03e8024806300dc01e80550006009c78a80e3004a00c405280031fd6009e02a8031004e01fc30e808d013e02ac128946b014a043407d800d0332114c3058bf101ca2d4a055c27d013f027c046807f00aa00dc01e802700061c64012823901c6093c12882550b723c6c7938f2d1e6e54540e6409f80fe015401b803d004e027c01284110472038c055820f03fa3c6c2c08f32813f00c403f809f014b03e41c2409f804e04343748070811b00c403f861d007a000c0f281e90822093c3338285001a4094249817880ff00dc01e8055000609fc07180251d9e01f607c8f7480ab00dc01e802700061c64129825904c20974136828100aa03c4012841103ca01f4118808d20a253c42dc951480fb07940528fb90e323fa47e58fbd073a184c02b85d529e21f340df8763043a03f4187831f1fb201f442886b7055901f62da91951fe5015600182531d9d00de01b8e9104b200f40018eaf1d7e07a402b80371d22009c77285b90e32098477685d5276500de0138ee500063abc2dc8031006e00f438c805501c210440f2807d030a0fc477485bb13c63afc6ed8eed04aa02c4365407d80aa038420881e5007a009c77280031d5e16e4018871907ce01f40ff8ebf2bda0ebc21b87671bb63bb203ec05501c210440f2803d004e3b940018eaf0b721c640dc8031007a009c0018719006e3b94757805501c21044774807d1dde170c08780b90f7e1f1c434881b10ca28b475f8437049e096c754861b055501f60f285b903721efc43488651d7e07f40c98eda80ab009407f802504fa009c0868ef10dd2129476d403180060824001803d0062034405a802501c6094c08f403180fa009c001800100fe00dc01e8719013e01c409183e700620384078811f00aa3abc05a8001049e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a844128253048e059412a809b03063c447d68faf00a2038c30786891c3a3eac0c4811f102e3e9a0dfc0b901c600920a3c00d0489051634486aa8277139c2b941399ef20c647c1408d85be01e6193800e80db0664142400f95b20d2c03c806d028a1584007828080f301e4036c06d18f101e61a5814502de2dea036cc9b00da09fc036932100da003456c851700f2023464b81391742530443092651f8e196494a816516a904e656c834b192e0be402c8ad9023a325c0b581090e8101e60368079016e325a03cc08d027201e409d8ad906960be428882410282443402885ed1c7a4b3c42f942109be215c9508109257a0fcc0b584bd052d01e609c834b15b20234036800d07ae014409d814100f208e4604413b80da030436381dd03d607c499684bf052d04e604681bf10be215c3d581390ac22b640cf834b00da05ac08480c1034e051c36392dd261e056c68d41398ac22b640cf834b0a2201d47ee885f0f5605ac084813902760be408e8baa837f443456c408d831601b6036834a80fb06642bb406d837e325c03e808d02de325c56c806d17560a9402f8c08811b2b6403e9609011a2dea0bfc17f00320612046c1bf02de325a036c00d193606640b5932d050604240b38143050a08dc036805115b20be436e83ed24422e8442b84cb08ba2e945d1823d0f8501f60df8c9702de01f411f8ad9037e325c692800d02de2eb408e807d03ea346428b80bf011a059460541bf95b215842888145001a0a8c4de8d2519d20be41558bad046e053c0b48109056e01cc03a8c0b03c2330ca6087f310be138c42b9421165a1794363828b0ac2014419087250e561c3431481bf0cea042c37241e182d204242b081a7028e34740f08292856f2b6428892d302710aae17c856100b205c4a5987dc8547326c56c8c0116f62b6417c86ab134a0cf456c814f02d204243a0811b1a7602e406e84db192501e603c8fdd0be2217c95087ab09ae1d52142c4e705090a761eb833d09ba014214cc68301e10a5e68d805917490a4e190820a847f066411f8291a65a0772147c033005909fe1eb805083c3056c2488458828f21f497b86c7075207820a2c27f15b1049640487ab279204e2007c2eb068a0e0c57b8d1f068a0bac1c1880522ea049405e80b9247a032440487ab100e20bc2218af72386051c0a285310a4a050c301816d05624f2493e856b0a1601bc071800f1a2a02ec779828f05e9003e22384450b620e74007428f9a2e1a0c144c3d908ed0a061758281068a09fc0cc94b303320a1c47e91d4850f140c28a8285819a15ca13fc27f192d0a0e11f87c30ae6115422984e70b1e01340c94281846e2dea13fc26d04fb00340c1426d82420bac3a081090ac209b413bc19f02d509b617581210e820424095426781ba4b02132c1852ad205ea131c3d908e50386070937884670384119424d81c21a920d1c0e10345022e070808a8487038425440df81c2037a0e5c0e10395067e070819e81f70384208402581f600920a0c1410049060e0c1802484831264012423f892e009211ec48b004903e607c80248333066401242398512009211bcb130049024611b8090846301ac151422585720f5210ec4510005086e0d8866e83d7069c520408f83d6023a107c00d06b108362a692ba841700341654209801a119a100c00d05ed07fe006842483fb1c5414841f7801a18da0fac00d0f6107c6006884883c3003434941dd834e11520ecc00d0cc1071e0068654838300342d141bf801a0d420dcc00d096506d600687a8836300342ce41a7801a14aa0d2c00d0aa9068e1f384aa833b0f9c1e2419387ce0f2a0c6c3e7078d06261f38608830b106c0c2417f882606120bdc415030905e61dd818482c7101c0c2415f881206120adc3b50309055e1db81848283124c0c2413f8816061209bc3ff030904d61fe818482470ef40c2411f881a061208cc4050309043e28d8184821b0f740c2410b87b6061207fc3df0d0103f617583452c361f72079c00d09fd03c6006842529b9039610f832e81a30fdc53181f70aa5033e0068638819b061424e80248187126c0c240c1801a14ac13b40bb891e0612052cef50de63cf2051cf3b1de6038c73b40a187460dea040c00d071e020204ac00d043d022610087a4810f1dd40b4408186a21ca203ec561198623945d682c91a49014e02785cd00be35da015c53b02d1006601580530032100c02fc00d02c9006600c804900560f342e48ce480ab0e9c085402b801a059400c8137016a012402a8729168e0454015870b0e5644cc02992c500be026c12884a5060a34ec01f40558032014c0148e2d00921dd497684c502d212241af93a50812053c2a089f30665014e00c80f302ce05ac3ba92a2808f1bbc0f590350d1240da01bc2cf0599009e7f09019209606d47944019a70e1004204800d03aa1674716802900321c843ba86d5263a011c01382291f1e03cc13240278052146c258800d07a614340138089094a428a013d31d005212c401b819f004d011e106830c8033006402380890619011e014800d23be0f4c28d8037041a1b8a00cc51b099e00640238037001a155428d8229096212e405d80532a3a3acc8eb86c1284e1f9c31f869902fe513a029c00d0176155484f908d214241d42d586bb2a3a1b44825815f0632200419c4047810200a407983948033) (ReplayFast.packedGroup 6 0x381c12f8e57062650743ed918701da00ec6fe41019c8239547258319001e097c19340ef8ade386206ac7211cc902b67038e4122c2398200ac0610115004e06a80150006003c0098255131e150c00680ca8007004c06e80d504aa000a038c0ad00e1000e18780ef0026000c27e84f5029e21e406a81ad025e08dc41e8159066e08ac0258045049e0a540b28071014a09cc1888be306f62aa413a8bf681df004c06a81010d6a03ba080c255294503be0b78031002503560b780ef0026000c01480d507d6012c453803081df000c097814f26a60414077800e8027026c00940ef80f20ad2009c237016605bc12180ef000604b4097814f02fa068400981c3014620ec1899353001d03be0018013000613d40a780b30a12157c2a48101025e0abc0b7812d046e026c121817d0342003411b80ef0252003a0bec04500be022a056c0a506223c9476c80e31ca501e60de8078809f06ec0e180a3007b0c4c41d40158006004e0be923a8007004c0018d3b222601141018084802734ec11b8a6b0136004c06e80148027444c0018d3b008a02141298ecf02c9000e04d8d3b01ba000c0c89449002629ac69d814f046e157c129800d009e06e405681650486003c004803d086a1ca201ec00f0e1a1c74afc80b500961e940e2803d06220c4c82041a18486001204ac09b002b013c1214003800629ac69d82370136013c0b2830d094a0374121908c8027053c69d81bf002600540e781a1012a073c0a78d3b037e004c00a87e70343157c0f08071034207542a482ad0b3645ea0f0c00f26ee075412982b483ab003c12981bd837a27520e7c1bf009a07da0d0c00f042606820dfcd3b039e003c0db8253037e0c9a0e7c1cf04a606dc0df82b4839f06dc0e7825320ca0c640df9084839f094c1888313036e411c0dfc103135506de0d781ad282e003c15a81b7037b0c4c1889046836f06bc0d69417001e275415a41a19b9e0c446f5419ba14e429434490a883274274189904c8323053c08a81170052107a094c06b0252028c18881419e46038c76b40b789ce14640c940b38136013e13e804f001a069c9c5816908aa4d740f88423016e082c2738321265a227c05940b7801a0b540068165016d04e67a28f410d123d0a05bc1a7009e00340f8845526ba4e2c0b484230a7a07ac2e486d90d7a082c243804d21c6140409b86f5027202dc103816f08560e9444f80510f4a1294058821f04a2093c17282a0827300340d3804f271611540f8820b265a227c190827d0167067c0b287a504d1013e02781a701664d0c22b81f725ba151435a856f01f2067c0c883208167069c059816b02d22c442b780f9029e067a059c00d0166013c01484c90846013405d81410442094c12880c18366067c0cd40b3834e1cac95180b30ade059a059c1a70e560304282404f834e0034058804f027206849ae80b3036e06f40c98456836f069c05881a126ba4afa0d0c0b1034e017c9e087a527bd04e60d38139034204e428c81a701821cac35a8320827302c4006813904f247ba09cc0b1034e04e4ae681b7009e082c35a81bf0992115c96e84290ade068a0dfc16902d6053c2b7819e836f003411c404f809e02c405d8491072e069c06083210e55013e0ec80b1034e06dc02793de836f02c400681652b99068626284c727bd051e3f58fda81cb07040728365283d04e6a5d80b48227129c0c3944705ea4252085c13d001d03be1b587a6815b1c8433e40918372003a02bc04d033501060068248800f3ecc0a3805705de3de400380ad02261efc8d681a11f1201049b8825b1f5e05ac8b092051e2101060d081130f8e206c056806b000e079404d805100ae3d8c0488fa70b72010c0a38f791f2a17940c4813902760ebc1d88fb106420c1421b84bb0082042c31480ef0b2648ec2b588368343044c3df91ad000e051c02b82ef1ec63de40f38f6d04b63ebc12c91611e2104e602b8f6301223e9c02181130f8e206c2dc809b000e07940c483b10972233a089c0571ec602447d3814705de0eaa003c1471ef23e54003833d0626043e3f3800e800f3e74003825f1f5d001e02b8f6301223e9c0a382ef03421efc7bc800704ae3db2085c33d062657cc00740ef80ae3d8c0488fa70b72010c0a382ef05763e52048c0ef0fbe1e34048843700ae3d8c0a38f79036e3a82077c14700ae0bbc7bc8f951d42025c10c82150c260c4c0e78fae8123024471680ad9c3a051c02b8f631ef23a840df8f1104b23db435382611f5d024602b8f631f5616bc0a382ef1ef23e5404d8051012202d475085c500760a448f087c50ffe0ce41898f9d015a075470e81bf04ba3c42056c1471f2a015c17780b51d423d8c7d585af007647843e287ff067204e40d7889d1f66043c25c80571ec63eac2d781b10e4205fc7d8810b0da21adc1a7409180ae3d8c2d785f1028e015c1778f631ef202d475085c5207e1f143e387a30f1a024421b84e88123015c7b1803b028e3de404b82ef015e0674026804909723d2c70e83e500ea044a044c19d09cd015e0a38f791f2a015c11a8ea080af015c10181471ef2092c7d686111d42025c37587a51f4d015e1258fad028e3de47ca8e1d01123e240778fab015a07e43d2828b03f601447b6868900ae3ebc04881cf84be3e72077c205039d022604480ad01de05aa056cfab1c3a02b47d34147828e)) (q (ReplayFast.packedGroup 6 0x2af2017c04d02ca014c0168087005e4e94018874d02de028408940319eca02242b8402f809a2d1c0178031033900be026816500a600b40c1809b010e05ac02483a9014a13ec1ec81a1005e04ac9d2800f0642276c7e3809f0e0609445f18b09016a216c42e862922ea20bc9b6820d16b900be017802d00a6024a052c04d005a060c6ac8b4702d601240c2819f029e23aa049d00320720dbc87c40878092291200cc1a7003101a628c819e80af053c020c01302d100fe1ad80ca805b059402b802d00d215bc0439063008200fc061805102c6046402980a50126030491180f48127031c049804d0052103a060c8d50177094405a40a5805a01a42b78041007e02ec0b587752265021e043803f005a01a42b7816302be014c12d8100810f00fc01680c300a201a42b7804102c6057c029843300a6010407c407182ba0702034c04102ca00fc01680c302c6015c028830d094a066a02bc04100a60afa020c247007e057c01680bb019a0104038816f02ca0c34252805704be01a41994071807e00b405d807080d300a40784057841e003c0c99092808315bca13800f048e059418684a5117a55e201ace83001d00c62e285c90e5100b6018802d030600fc09a809b04a6095401a812302ae015c0a24035805a094c1288031044206b40608182806300b40d68183007e04d4029817902b6095404d824304a2094c01a8479033e4cb2016c0530306051c01680310136097c121868300a6051c0c188c1007e057c19080a4805b014c07b804100a6060c04d802d02ee051ca2082768083014c0a381830136090c01680db02ee00fc0bc802906ba0102016c029007e04d402981470306026c12184790a8a150c6789563005a05940b1815f02320344138810500ae021c26783d100d213040eb812d02620d3c36282d906da0362082c05301ef171405a40d1807e04d402981470306026c121847901a217142e4935c81a300fc09a8053028e060c04d824308f2150c2a28257065a015c0bc8035033e02341ca81db0551015e2a2944102d100c6018833d00a6051c016818302ca026c130824308d61a0c3f380f500262d1c07b40318052014c0a38031016900d604d817702b100c601f81350306026c1219563067a00c4026801300ae0102018c5c502ca0cf4016803f02322d1c06581b10062133c0b48035029e03d4a6789da80631c840ff812b01e900b6016803f02c6057c02981050306067c080402d80a6060c01f816302be041406886b502ee00b412a81470062090a0bbc25301ba051c121402d807e058c0af8053020a034435a802d06ee0c82016c03f02c6057c02981050306034435a813504e244940d682210062090c0ab802d07d601a20a2c4790485041601f81350306093c12d8259013604140bb82431ab211e2082c09b028a04140c1803f026a096412d824f02ee090c996847882ef014c0a3c44f01690516082803f02c6014c0af8100820b07940c1803f02c6057c029810503de067c0098371030d04160c182570026067a080ce1f046224c207cc24f016901c622493a4807f00fc0c140578a8a0544232403f813600fc02981a3049a10a422780b5035a087c128825304aa088c07f863b26ea13f469d80410a8e0d7402683c3009213ec3a4800f03b20e9419080708083067c0b3403f807e1714227819d015e005ca4e81990ade01340b4854500ae098434b804080af00fc2e2844f015e0674a4e856f015e01349d2816f02ca02bc00b80f10665010611980ff041100fe0298183007e172421180c7016a05ac0d6856f274a026c0b2824f04a2094c12a81cb084e03e201fc053007e02d404d816500a2040409e8189049e094412a81cb02de12941868057008207bc150856f00ea4cbc1fd410182ca072c04d803f00a605bc05a824f04a2087c12980570ade03e61868189014a07bc07a405780ae05aa01fc0b30a32133c026809b046604540148053016a00fc831932d04aa119201fc053016a026c119856f045a05bc07c803f01f7059425240f984a2094c12a833681df02cc05740d588da090a00ec01d022a0d7a067c5f100ee394473683191c8d02b61b4800e808301040568dfd0496397c1228100815b026c0678e631c4a16dc02080f900a202b472f80d51cc2183c3448e5d1cb637f401d91e10f92220c31c8437044e072496b8163009a1eb412640d581de02b472f8e55008209541308e411c0e0c4c1f48ec6815b39540678e631c4a16dc02082471c8237f401d91e10f7e46b406a8e07015a097ca0e83131cad035602082471c8238940678e630b6e37f401d91e10f7e46b404b804104c208643098e60808339540208e25047637f2020c21d01f203ec1028e5d0082397c12a81451cc1033e06a800d1cbe033c1228dfd0203390404b86110dd6014c72c40cf819e02d2077c25f1cad033e72f8e65019e1ad472d40cf819e397402886890209033e00680ef1cca1ac43908e5f02ee38942d98e5b032239640a387bf0f9246b4441810104aa089c730860f019d040672d800d1cca1ac472f8177064203e472a8e410162090c0fe81011cc202b4881825d1cad0646006816302ca06220bbc245040a37f4720818902ee39640b18e5a828f389400683aa82531c2c3a6814681df39940778e5a81f3396c07c8e18820b095473041019caa3894720822f0bae040419d8e6304c2) (q (ReplayFast.packedGroup 6 0x33e2086c0b3179504160598cc2820302cc6af40fd81660f5207cc0b3179103de0598bc481eb02cc59940f381662b7a076c0b3125d03a60598cf481cf1a3435540e38bda1aaa070c0b31565034e0598b34815f02cc54e4073816632f201cc03900cb02cc6604039807205bc01c80650166021c9ac9321198501960598b932c1257dc03c8cc2807302cc01c806519ea33dc06985110ad2067c9ce8b9280cb1aac05980af00e6145c070819f01c615a442f87ab00ca03960598b8080cb0be4afb873902120192071c0b3178a57dc04340e181661aac69f80ae80e702cc6ae80731a7e2f22039c2c7010d00e605980070072330c039819f0316034a06fc18b033d034e0598cf519ee0be44d280d1867a015a039c0b30d5600e46619321134233dc13d82f90a2e0cf426e4039800e00e403980b319824d640434073816633dc0c79609172500e60598007033e00e467a8cf71682024201cc007033e053c068807301a64d6401c805481a702cc02f8c2281a302cc06880d31ab90346068891c81b3563408540d79ab209bc06ac26104c5034e9ac809081a302e496140cd81662322065c30301660f3c08382d2812f025c25382370056061c84e40c7860e031c1694097846e025a063c0b302da12dca8683f4802b098400a40c58302004a061c2550029030634380d4816f1a1c09440b18d0e0932057c6870485003e07e800e814b039400740a38d0e0622050c0d3001d027e20e800e813b17d4007409b926e003a04cc7a7001d025e187944681271a1c59c408f838e003a044d2d9001d021e079800e810b032c0074079818a003a038d427001d0196970800e80c7492c0074061a3fe003a02dc30f113101560e0800e80a31c440074049865e003a023c155001d00fe153800e80770d94007403986ce003a015c30f05e9009e273817a80331a6407040158032094c013801904a600ac029801501ee02ba00ac0150ab20064129825d0056026c0b28183005a014c273803910fe04ec2b880850076061413284b1008e037c01f80b4808f16fc03291550c0900fe2588153013a1d8201dc4f1021a037c0a9809d0ec202d201cc01904ba00b41ec84710a8a094c2a1832d002a139c217853d01b600ac0b28183011606142df80150032037406b855904ba00ac04d816507121814376805522a9009e02980b0802b006412e8183002a009c09e800f033e000e001812a802b026c190801904a6097400a809b02ca00b40298df71bf2400c863903921fa439403c906f22061f6c8c3876d011e073487c90a31d7243fc076803b1e05009e0168006803300b40c18027003200be0cf80068033060c0b2802b005e022c015802f0036007c0d982510032014c05a402f80a600e405a802d005e16fc013802b0136060c0d68223044209440d9819f28663ecc3768320807300541238271005e026c0b28183005a014c0028847107600f401b807703d207b409f81371b5636a47f082d1007d00be00a8183005a014c0178247000a2914423883b007a00de4638099012e3a4a017c02d013601440c180050272038c3a14027805600b4013847708ea0a2469484eb07c210c40c680af0b2217242684027805a21ec00a802b013601440b28183005a014c0138271043e091c007802f006e00e4002803d03d2214a01ecf1d01c63b0201bc0470ab2291486f90c521ee3ff40e88df121ea0c4451c9087000e15b44118063006e061a01cc0b31c5900be00a802704e2087c0078247044200ac04d805102ca060c016802f00720d4c05181cb023d00e600781ad067e03d45f180392ba61c4cafc8b46805f00540b28183005a014c1cc8379069a02fc3f48f1d1e2e3d147a184f329e1009e00a8165030600b4029833d04a2009c017839906f200f41a6402f804e094400a809b00a205940c1802d00a600bc8008f171f7e3f3c2ea805b22c21f6c3b681d3056200fc7fe85ef060e02fc1df403f8312047c00281ed007d009e128801502ca00b40298027005e400478b8fbf1f9e175402d91610fb61db40e982b105d200fe0c38fe0805f156400a802b01360594016802f0b7e062409b80b7023e00140f481f31b6a40641688186805f014c016801504a2026c0288a45005e0064023402f802a00b40b290f720663d040e8906b0baa016c8b087db0eda074c1588186804f060c0b28251067a00540168053005e009c5478443017e1e640738f1d1e2e3d1479086a701d1009e0c1816504a20cf400a809b00a200b4029803d007e20143828b6506e6061c2538026807f0cf41c182f916c500f622180bf0f32039c78e8f171e8a3c843538902805f2d7455a8c272bee5824007836d18510056029824f016a171412b8259035600ac0b28183005a00bc038800f002a013a017c24f04ae09640d5818300c2077c051802f007e003a015c183005a0124026802b04b2095c12780a3005e00c69d2800e805f001401e81c280570134015818302d604ac0cf402b805616fc026801101360594016855918b60624302813f026e055c2ec802f05662d1c6ac816f08e20284099402f805a00ac0b2809b031204fc9a28157026e1584026804900a2060c00280731ab24e940b7830b08e22394007861506862a940b98b3a805701340168d5903ba01340b28053005a060c043802b1ab22d1c0b58049005e05e446f814f000a01d45478ab32522) (ReplayFast.packedGroup 6 0x9400040558012472402a8ffb00be0d0405d90da80bf003c00683390ffa461c8f080a91ded0156006805f06721ff43fd9187235a0eac02a405f80120d0405d800f00b743842208ef280b30024007825d0172155c02c8341029227e486d8de5215a3cac3da843f0876110442690e1063a091c82f405984ba00e202acffb1d6a003c0538441042a3ffc1238fce8073011c02a4025801e3b9c22090b480472c240074009864a02c4032805900e201940b6803900b60024065854102a90026007805b00460c9403280090ab615842a680590ac6418c02f885d10be4a840b594330e4e1ca405b85050d8e04d436d84df0dc2058c035806707f20e341b184c707a2045c1d380930049019ea1987290a5e0cf404682550e91016e007832500ca016c948816a80bf1584050405b80be18a4011832500ca05b400480390146019c0658155164e016c060819903960034123821b019e118a060c6830299019e007854d0265008e01180c10ac2019c282870b064a019428780091202191c1b14023818215840338505064a0194004852f067a0314011800f0d8e1c2c34189010e921b6c11494d8811b023402d816902a20f22062c065064a030402c80090a5e0cf42b080670a0a1c2c0d281b1018e02340d780c4818f06b4062c6830dd9019e00783250182143ca60885d00ca01642a6800d0292155c01c80c506aa14bc0038f9b1b3e0c5c0168067109903160048735064a030428780650c8e00241f18298818301940b680090072032c0aa874d0a4d02de16e800e816301940b6817880cb0bec00480eb00c90026004816f0012158401c81550162558412f814c8163003c0048199075a02c423e83f9059210b2058c561007205542a081b1034a01e4385874d01e20d8432c82fb00c3003c210814912de13849d0400984fa00e400480cb015e0af2004c095001200e403082f106aa14141f782f323be428a030c061015f0ddc02b406181620312004c06500c2032c11b8009010d01860308065010e02bc11b80b181620c92057c009033d019601c82e080c3031413e4041801e1534210812c80730cd400680af00c21cb4020803900ca08dc06380cb0163016417d40af8e5a019428240a58122067a020c0650072067c0488041001e1c240328039033e053c169854d0a2253044d1885b05ae056413383be8083019401c819f0122065c00786dd0a2e053c2a69497067a0102032c039031e0192050c0b1000d00e60078039014248ec0b3807102d602bc0a18709021212bc2a78173016e0c1c1df80a50a0e2adc42040b7801e00e4050923b015e153c2578167028601c4384817302d604241648391014a04c403a823d000d02be007838b05920bfa052c0ab027502860cb800f0e5a00e41be94c110ba451c2a6923b02ce01c40b5820110da0424363943905fd01ce05280a0807309f40149063247650cc996816b036a0f4401c80658ac205e201cc72d0a0a3ecc104809501b603fa007c0fd007208dc03280f900ca003c07b80af05f200e405b806d020a0434060870902a50196007806500e603d400680b701a600e409b823901c102de2a081a50e9a00e40cc806d01c602dc7da4065801e00e40728105001e019407280b302010396039834100720664143811902120604a174065823a0394965806481cb003c01c8105010e023c0a580e8801f0394079800d02420b1c08582c7001e021c089412181e60394600806480cf3ea421d8ea6804b12c41ca80670049047e0268188823306640b54111815609ba082c19900e103b627380ab07b205fa06cd4dd01e218a432c80e68193024419f809f0562003406c908101da03ac1bb8b49012a0bac06440ed813e024406c9081067e0ac400682ed01d60ddc04a80c9852a4252037c6e11012215c0958805247a03243d58807228e20bc0908517106a04949449119058620ac0378119023e1aec08882db0741036606c82ed2b0a19ca06cc16f16921fbc6b6409f8072027c06c833f012103662a6828d116202442fd8b5106ee000a04fc0391612216c8ba8561001a03b4282810511620364030c09f00c10416006833d067e0216028808481db0034076833f021503b601c8b0910b645d400688b1021603668fa8b8a807300e406c800d01da049c082810b067e22c403241278a460d1c45880f881db024419f826d116203d206cc073024e036401c8145028e03b405780f904f6145c14e4147a102049e06c8039020a05bc05784a101f1036606c8039020a1dac46980f481b300e40a2800d024e03620a2c2eb05da03d2062c095000d02ce006810a807300e407940638012067c003890101290026385812f029e3f1c49c8375028a09ac0598008806b018c01a80c5006103061a18147021902ce05980c10d55033e06786aa816f02dc35540b1816602c43554189816606320c3c0b3033905fe059817e8147028c3554185816609920c0c0b3044905e605984d282ef02cc496417388c21aaa0b1c90d0d55057e05989e082bb02cc33f415b816623920acc2170d55055e18086aa82ab02cc2514153832a1aaa0a3c0b313b10516059872281271aac0598092827f02ccadb413d8e0a1aaa09cc5eb0d5504de8b386aa826b1be435541339a821aaa098c8430d5504b67e086aa82574884355412981665102091c0b30ee9047e2f486aa8233179c35541138166)))) (q (q (ReplayFast.packedGroup 5 0x1c08d8ad705ce30842524045803a05b40af401d8ac200dc02f874d0a82244c0d281b103fe0d8432c801d00ca01840cc811900fa5334084823d1686011459d40618cb21c2c03089c080cb01e402f401d80be15043a68561006e244c0ff8659036206941b0870b02da01b40008b3b003a02fc99a80612876022457e405f8ac200dc0b6815b00be021c0478afd053608a43a840018156000202fc02115ae4ba4575405d804208a202dc31d0636213c1d5888b0f7e501c073400981920022007c06f001d016604f800880ab0b1c0044053a6b20022027c171001100860048021001d01362ff80088097269400440498f960022022d323001d010e5a08008807b0b240074037820e003a019d58d001100c67158008805f46d400440278882003a012c0a7001d007e21d800e803b1084007401b887e003a00cc54d001d005e17c800880230d04004400b86860022003c3830011001600790e71dea110486e40018002001c002828904c6356412f8012800b0374000c00704fa00bc0008d5901aa0442000c00104fa001c01784e707b2156c00580110036007c0028521004e061409185bf09624d1400b83a70a6a28fc040401780122a4c5c58b8d09422de2002c27d005e001c27383d901060174012817f000e0014131400b84fa001c01784e707b203b4005817b008a0844045400b84fa00bc00380ed001a002c026811500520a3a005c0070b7e04a406b400784fa00040058007000209f40058017012200245728003067a4c9469f8228802f09f4000800b1a7e09f4000800b01a2002413e86030272322200ac33d0005002e017800f0012008400485ff001a477c0058e5b115601dc0b28a8e801700340b281ca800f063c003400580fe0a7c0f1935c800309f4007800900020014003801d02ae014c03d804b048a1fc400580150682026c04c803302ca150c08183811929002e02581610352097400b8543001601240818a848017012c0d4855b04be0a2423b895309d613ec08180190016070c18c8140803b0024002800100a635640188341002a097400bc25f08e90056007805b21b50016000800d04950006003816d0002003400e8017009a04fc066806907b205fc0148015000a059414f4017800200742e28d59002a11d413184730c2e03bc0c384eb07be005c36a84ce802b003400a8000803b02d400680c30001001602689530512007408f4001801a016400082470086001441d804f04be095c1448847007a01dc01b404f809e043a021c009001a05940008247004a097c12d80430682026c2a18b47070205f2021cf3b1fee436c81880bd00860d2414f90de804b072c144400180aa) (ReplayFast.packedGroup 4 0x43740028ef5004e006c00f824704960094832805b1ff1002e0048015036e09ec01c800b00222e3200ac0030072005408e80170065005600480150e9a05dc001803900a62e2a00bc05d001100562b0800980060074011802f002a00240298709009233f2004c0150046007400c815d001233fa00ac003004600bc00e801900b20154018801700a6012c00a8b9a8063008c02c801d191100be05280708047003400c801d046e008c24a847f005601440394023801a021400680190a0a007411c8096803b00c40af8003010e015401180198e1609f400c8063003202b401a4019800609f400c910d10ce203c057801d002e001c01780b2803b000c0068059015e2e6402a810a8033007402b803f003233f401b8b96807f007413e870b00c600d613e870b013a00fc06f875e803b0dcc00c8cfd003200dc1bb8b96803309f4004815e800700740018a9280270084015400382de00c411b8091002603ac572801900060cf4004838715f9004e0188237029e05a40098377006a024401880190ace216c8cb8aeb00824a4c57a403580122be2018d2151a7e062c2828035025e08dc04a8371218e34ec12988fe80472e340218b8a803b00340c1800d008a00740118867101e00c402780fb000d00c6006810b008a01640118867101e216c8ba80110062)) (q (ReplayFast.packedGroup 2 0x4c028800f002e00ec5cd4017867a04f401d8b94802b2f3409e8bdc8017002c00440138012000c0088047000a0cf401e8017000e2014092844300ea000466440118012001400880050052004c0108008802700ac12f80f080231d34009400b8e9a0362002c00d001200e400a800b114643946f48ded005a) (q (ReplayFast.packedGroup 1 0x240018013002205d40238005067a001c402880b024a499403a8001001600540048003002205d4002833d000e202c932800b008e049403a8001100a) (ReplayFast.packedGroup 0 0x40b78008800300340c18013009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33180 : (runProg 6 (evenMask 217) (s33180,get4 s33180 0) p33180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h76 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R Z7476 u40 40),(R u1 Z3 1)⟩,⟨(R u88 Z1026 88),(R Z4736 u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1867,Z5364,Z1867,Z1867⟩,⟨Z2673,(R Z6724 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z174,Z3816,Z7707,Z174⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z4873 u124 124),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2079,(R (R Z5591 u26 26) u90 90),Z2079,Z2079⟩,⟨(R u87 Z2832 87),(R Z6870 u40 40),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4077 u76 76),(R Z7847 u64 64),(R u65 Z434 65)⟩,⟨Z1444,(R Z5002 u76 76),Z1444,Z1444⟩,⟨(R u107 Z2241 107),Z5704,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3078 u64 64),(R (R Z7025 u40 40) u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4440 u26 26) u90 90),Z758,Z758⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5239 u26 26) u90 90),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6044 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R Z7345 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7531 u94 94),(R u65 Z27 65)⟩,⟨(R u87 Z1071 87),Z4783,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),Z5393,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7757 u40 40),(R u65 Z239 65)⟩,⟨(R Z1278 u26 26),(R Z4932 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2095,(R (R Z5609 u26 26) u90 90),Z2095,Z2095⟩,⟨Z2874,(R (R (R Z6926 u16 16) u40 40) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4204 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1481,(R Z5021 u76 76),Z1481,Z1481⟩,⟨(R u45 Z2299 45),(R Z5747 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3195 126),(R Z7101 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4482,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5260,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6291 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R Z7373 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7582 u40 40),(R u1 Z44 1)⟩,⟨Z1115,Z4809,Z1115,Z1115⟩,⟨Z1962,(R (R Z5438 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u126 Z2768 126),Z6808,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z315,Z3884,(R (R Z7782 u40 40) u94 94),Z315⟩,⟨Z1382,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1382,Z1382⟩,⟨Z2177,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z6953 u40 40) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4264 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1575,(R Z5043 u76 76),Z1575,Z1575⟩,⟨(R u109 Z2324 109),Z5775,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,(R Z7158 u40 40),Z3258,Z3258⟩⟩,⟨⟨(R Z931 u90 90),Z4560,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1775,(R Z5282 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z7406,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z7607,(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4840,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z2017 u40 40),Z5463,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2801,Z6845,Z2801,Z2801⟩⟩,⟨⟨Z353,Z4018,(R Z7804 u40 40),Z353⟩,⟨Z1410,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z5654,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R (R Z7000 u64 64) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4357 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1607 87),Z5204,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2435,Z5842,Z2435,Z2435⟩,⟨Z3318,(R (R Z7298 u16 16) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z982,(R Z4640 u124 124),Z982,Z982⟩,⟨(R u107 Z1828 107),Z5317,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,(R Z7447 u40 40),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z7482 u64 64),(R u1 Z9 1)⟩,⟨Z1030,(R Z4743 u76 76),Z1030,Z1030⟩,⟨Z1876,(R Z5370 u124 124),Z1876,Z1876⟩,⟨(R Z2679 u124 124),(R Z6739 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z186,Z3825,(R Z7733 u94 94),Z186⟩,⟨(R u88 Z1239 88),Z4890,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2083,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2083,Z2083⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4084 u76 76),Z459,Z459⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5006 u76 76),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2245 43),Z5713,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3121 45),(R (R Z7033 u64 64) u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z776,(R (R Z4453 u26 26) u90 90),Z776,Z776⟩,⟨Z1657,(R (R Z5243 u26 26) u90 90),Z1657,Z1657⟩,⟨(R u113 Z2506 113),(R (R Z6078 u40 40) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R Z7356 u16 16) u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7535 u94 94),(R u65 Z31 65)⟩,⟨(R u87 Z1083 87),Z4790,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1918 109),Z5402,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z6786,Z2734,Z2734⟩⟩,⟨⟨Z260,Z3860,(R Z7767 u64 64),Z260⟩,⟨(R Z1301 u90 90),(R (R (R Z4939 u26 26) u76 76) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2099,(R (R Z5613 u26 26) u90 90),Z2099,Z2099⟩,⟨(R u88 Z2879 88),(R Z6933 u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u107 Z551 107),Z4214,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1514 u94 94),(R Z5025 u76 76),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),Z5757,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7131 u40 40),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4504 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z5264,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z6326 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3433,(R (R Z7382 u16 16) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z7588 u94 94),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z4827 u26 26) u90 90),Z1128,Z1128⟩,⟨(R Z1969 u40 40),Z5443,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u126 Z2774 126),(R Z6817 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z331,(R Z3976 u76 76),(R Z7787 u94 94),Z331⟩,⟨Z1387,(R Z4958 u76 76),Z1387,Z1387⟩,⟨Z2201,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2201,Z2201⟩,⟨Z2949,(R Z6963 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z634 45),(R Z4304 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,(R (R Z5048 u76 76) u124 124),Z1582,Z1582⟩,⟨(R (R u109 Z2328 109) u110 110),Z5782,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3263,(R Z7166 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z936,(R Z4578 u124 124),Z936,Z936⟩,⟨Z1780,(R Z5289 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2556 113),Z6438,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,Z7413,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R Z7617 u64 64),Z139⟩,⟨(R u87 Z1189 87),Z4851,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2022,Z5487,Z2022,Z2022⟩,⟨(R Z2813 u23 23),(R Z6849 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4040 u124 124),(R Z7816 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1418,(R (R (R (R Z4988 u26 26) u76 76) u90 90) u124 124),Z1418,Z1418⟩,⟨(R u107 Z2227 107),Z5662,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R (R Z7004 u70 70) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4368,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1611,Z5210,Z1611,Z1611⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5861 u124 124),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3322,(R Z7310 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z992,(R Z4684 u124 124),Z992,Z992⟩,⟨Z1840,(R (R Z5343 u26 26) u90 90),Z1840,Z1840⟩,⟨Z2639,(R Z6625 u64 64),Z2639,Z2639⟩,⟨Z3555,(R Z7454 u94 94),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7492 u94 94),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),(R (R Z4771 u26 26) u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1882,Z5375,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z6758 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3829,(R Z7737 u94 94),(R Z192 u76 76)⟩,⟨(R u88 Z1244 88),(R Z4922 u76 76),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2087,(R (R Z5600 u26 26) u90 90),Z2087,Z2087⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6892 u70 70) u94 94),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4108 u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1467,(R Z5011 u76 76),Z1467,Z1467⟩,⟨(R u43 Z2249 43),Z5724,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7062 u16 16) u40 40),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z811,(R (R (R Z4458 u26 26) u90 90) u124 124),Z811,Z811⟩,⟨(R u88 Z1668 88),Z5248,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2510 113),Z6118,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R (R Z7362 u16 16) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z7540 u40 40),(R u1 Z36 1)⟩,⟨Z1101,Z4795,Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z5414,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2750,(R Z6792 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z270,Z3864,(R Z7772 u94 94),Z270⟩,⟨Z1360,(R Z4943 u76 76),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5620 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2884 88),(R Z6938 u70 70),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u107 Z558 107),Z4224,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1518,(R Z5031 u76 76),Z1518,Z1518⟩,⟨(R u45 Z2310 45),Z5762,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3234 u64 64),(R (R Z7139 u40 40) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,Z4532,Z883,Z883⟩,⟨Z1755,Z5269,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3439,(R (R Z7386 u16 16) u40 40),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3724,(R Z7598 u94 94),(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4831 u26 26) u90 90),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z1990 u110 110),Z5453,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2778 126),Z6834,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u87 Z336 87),Z3989,(R Z7791 u94 94),(R u87 Z336 87)⟩,⟨Z1392,(R Z4962 u76 76),Z1392,Z1392⟩,⟨(R Z2206 u110 110),(R (R Z5642 u26 26) u90 90),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6968 u70 70),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4319 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,(R (R Z5055 u76 76) u124 124),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5793 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3298,(R Z7218 u94 94),Z3298,Z3298⟩⟩,⟨⟨Z960,Z4600,Z960,Z960⟩,⟨(R u43 Z1789 43),(R Z5300 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z6534 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,Z7418,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z156,Z3793,(R Z7626 u64 64),Z156⟩,⟨(R u87 Z1200 87),Z4860,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,Z5502,Z2043,Z2043⟩,⟨Z2819,(R Z6853 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u88 Z389 88),(R Z4061 u76 76),(R Z7826 u64 64),(R u88 Z389 88)⟩,⟨Z1422,(R Z4993 u76 76),Z1422,Z1422⟩,⟨(R u107 Z2232 107),Z5674,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4426 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1615 87),Z5215,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2482 u110 110),Z5978,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3326,(R Z7321 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z999,Z4708,Z999,Z999⟩,⟨Z1853,(R (R Z5347 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2647,(R Z6654 u40 40),Z2647,Z2647⟩,⟨Z3575,(R Z7458 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7525 u40 40),(R u65 Z23 65)⟩,⟨(R Z1065 u23 23),Z4775,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,Z5386,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z6769 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3843,Z7744,(R u1 Z206 1)⟩,⟨(R u88 Z1253 88),(R Z4927 u76 76),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2091,(R (R Z5604 u26 26) u90 90),Z2091,Z2091⟩,⟨(R u88 Z2870 88),(R (R Z6917 u16 16) u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4190,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1471,(R Z5015 u76 76),Z1471,Z1471⟩,⟨(R u107 Z2269 107),Z5737,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),Z7078,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z818 78),Z4470,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1674 u94 94),(R Z5255 u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6242 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R (R Z7366 u16 16) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R (R Z7556 u40 40) u64 64),(R u1 Z40 1)⟩,⟨Z1105,Z4801,Z1105,Z1105⟩,⟨Z1949,(R (R Z5434 u26 26) u90 90),Z1949,Z1949⟩,⟨(R Z2759 u62 62),Z6801,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z300,Z3880,(R Z7778 u94 94),Z300⟩,⟨Z1368,(R Z4947 u76 76),Z1368,Z1368⟩,⟨Z2155,(R (R Z5625 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u49 Z2898 49),(R Z6942 u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4242 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z5038 u76 76),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2320 109),Z5767,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3238,(R (R Z7144 u64 64) u94 94),Z3238,Z3238⟩⟩,⟨⟨(R Z907 u26 26),(R Z4543 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1771,Z5273,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z7398,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7602 u94 94),(R u1 Z92 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5457,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2787,Z6841,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4000 u26 26) u90 90),(R (R Z7796 u64 64) u94 94),(R u87 Z343 87)⟩,⟨Z1398,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1398,Z1398⟩,⟨(R u43 Z2216 43),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z6991 u64 64) u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4336,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1603 87),Z5199,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5813,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3306 126),(R (R Z7264 u64 64) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z971,Z4620,Z971,Z971⟩,⟨(R u107 Z1815 107),(R Z5307 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R Z6580 u40 40) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3519,(R Z7435 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3806,(R Z7698 u94 94),Z161⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4868,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2048,(R (R Z5587 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2827,(R Z6862 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u88 Z399 88),(R (R (R Z4071 u26 26) u76 76) u90 90),(R (R Z7836 u40 40) u64 64),(R u88 Z399 88)⟩,⟨Z1432,(R Z4997 u76 76),Z1432,Z1432⟩,⟨(R u107 Z2237 107),Z5686,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3073 u64 64),(R (R Z7021 u64 64) u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z752,(R (R Z4430 u26 26) u90 90),Z752,Z752⟩,⟨Z1621,(R (R Z5235 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u49 Z2490 49),(R Z6006 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R (R Z7326 u16 16) u40 40),Z3337,Z3337⟩⟩,⟨⟨Z1009,(R Z4727 u124 124),Z1009,Z1009⟩,⟨(R Z1862 u40 40),Z5353,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2652,(R (R Z6672 u40 40) u64 64),Z2652,Z2652⟩,⟨Z3585,(R Z7467 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7478 u40 40) u64 64),(R u1 Z4 1)⟩,⟨(R u88 Z1027 88),(R (R (R Z4738 u26 26) u76 76) u90 90),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1870,Z5367,Z1870,Z1870⟩,⟨(R Z2675 u124 124),(R (R Z6725 u40 40) u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z177,Z3817,Z7708,Z177⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4875,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2080,(R (R Z5592 u26 26) u90 90),Z2080,Z2080⟩,⟨(R u87 Z2833 87),(R Z6871 u40 40),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4079 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5003 u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2242,Z5708,Z2242,Z2242⟩,⟨Z3105,(R (R (R Z7026 u40 40) u64 64) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z772,(R (R Z4444 u26 26) u90 90),Z772,Z772⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5240 u26 26) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6050 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3357,(R (R Z7347 u16 16) u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7532 u94 94),(R u65 Z28 65)⟩,⟨(R u87 Z1072 87),(R (R Z4786 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1898 45),(R Z5394 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),Z6779,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3854,(R (R Z7758 u40 40) u64 64),(R Z244 u70 70)⟩,⟨(R Z1279 u26 26),(R Z4933 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2096,(R (R Z5610 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u88 Z2875 88),(R (R Z6927 u16 16) u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u43 Z525 43),Z4206,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1509,(R Z5022 u76 76),Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z5749,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7122 u40 40),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5261,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z6298,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3417,(R Z7374 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7583,(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),(R Z4810 u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1964 u40 40),(R (R Z5439 u26 26) u90 90),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u126 Z2769 126),(R Z6809 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z318,Z3885,(R (R Z7783 u40 40) u94 94),Z318⟩,⟨Z1383,(R Z4954 u76 76),Z1383,Z1383⟩,⟨Z2178,(R (R Z5631 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z6960 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,Z4274,Z618,Z618⟩,⟨Z1576,(R (R Z5044 u76 76) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z5776 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R Z7159 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z932,Z4568,Z932,Z932⟩,⟨Z1776,Z5284,Z1776,Z1776⟩,⟨(R u113 Z2553 113),(R Z6426 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7408,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z7608,(R u65 Z118 65)⟩,⟨(R u87 Z1186 87),Z4848,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2018 u40 40),(R Z5478 u124 124),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2804,Z6846,Z2804,Z2804⟩⟩,⟨⟨Z354,Z4020,(R Z7805 u40 40),Z354⟩,⟨Z1411,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z5655,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3011 43),(R (R Z7001 u70 70) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z4358 u124 124),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1608,(R Z5205 u124 124),Z1608,Z1608⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5851 u124 124),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3319,(R (R Z7301 u16 16) u40 40),Z3319,Z3319⟩⟩,⟨⟨Z986,Z4648,Z986,Z986⟩,⟨(R u107 Z1830 107),(R (R Z5340 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R (R Z6600 u64 64) u94 94),Z2626,Z2626⟩,⟨Z3528,Z7448,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7485 u64 64),(R u1 Z12 1)⟩,⟨Z1031,(R (R Z4748 u76 76) u124 124),Z1031,Z1031⟩,⟨Z1877,Z5372,Z1877,Z1877⟩,⟨(R Z2680 u124 124),(R Z6742 u40 40),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3826,(R Z7734 u94 94),(R Z188 u76 76)⟩,⟨(R u88 Z1240 88),Z4893,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2084,(R (R Z5597 u26 26) u90 90),Z2084,Z2084⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6877 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z463,(R Z4088 u76 76),Z463,Z463⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5007 u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u43 Z2246 43),(R Z5714 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7036 u64 64) u70 70),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4454 u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u88 Z1659 88),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2507 113),(R (R Z6080 u40 40) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z7357 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R Z7536 u94 94),(R u65 Z32 65)⟩,⟨Z1093,Z4791,Z1093,Z1093⟩,⟨(R u109 Z1924 109),Z5408,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2737,(R Z6787 u40 40),Z2737,Z2737⟩⟩,⟨⟨Z263,Z3861,(R Z7769 u94 94),Z263⟩,⟨(R Z1304 u90 90),(R Z4940 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2100,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2100,Z2100⟩,⟨Z2880,(R Z6935 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R (R Z5026 u76 76) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2307 45),(R Z5758 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7136 u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4512,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,(R Z5265 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z6328 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7383 u16 16) u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z7591 u40 40),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),(R (R Z4828 u26 26) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1972,Z5445,Z1972,Z1972⟩,⟨(R u126 Z2775 126),Z6829,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u87 Z332 87),Z3982,(R Z7788 u94 94),(R u87 Z332 87)⟩,⟨Z1388,(R Z4959 u76 76),Z1388,Z1388⟩,⟨(R Z2202 u110 110),(R (R Z5637 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2960,(R (R Z6965 u40 40) u70 70),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z637 45),Z4312,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1584,(R Z5050 u76 76),Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z5785,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3292 126),(R (R Z7182 u16 16) u40 40),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4580 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1781,Z5291,Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z6442,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R Z7414 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7618 u40 40),Z141⟩,⟨(R u87 Z1190 87),Z4853,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2025,(R Z5491 u124 124),Z2025,Z2025⟩,⟨Z2815,(R (R Z6850 u40 40) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4048,(R Z7818 u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1419,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2228 107),Z5664,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R (R Z7005 u70 70) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R Z4422 u26 26) u90 90),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1612 87),Z5211,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2479,Z5865,Z2479,Z2479⟩,⟨Z3323,(R (R Z7311 u16 16) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z993,Z4692,Z993,Z993⟩,⟨Z1841,(R (R Z5344 u26 26) u90 90),Z1841,Z1841⟩,⟨Z2640,(R Z6626 u64 64),Z2640,Z2640⟩,⟨Z3557,(R (R Z7455 u40 40) u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7513 u94 94),(R u65 Z20 65)⟩,⟨Z1035,Z4772,Z1035,Z1035⟩,⟨Z1884,(R Z5379 u124 124),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z6764 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3830,(R (R Z7740 u64 64) u94 94),(R Z193 u76 76)⟩,⟨(R u88 Z1245 88),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2088,(R (R Z5601 u26 26) u90 90),Z2088,Z2088⟩,⟨Z2867,(R (R Z6895 u40 40) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4110 u76 76) u124 124),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1468,(R Z5012 u76 76),Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z5727,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),Z7069,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z812,(R (R (R Z4460 u26 26) u90 90) u124 124),Z812,Z812⟩,⟨(R u88 Z1669 88),Z5250,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2511 113),(R Z6134 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,(R (R Z7363 u16 16) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7552 u40 40),(R u1 Z37 1)⟩,⟨Z1102,(R Z4796 u124 124),Z1102,Z1102⟩,⟨(R u109 Z1936 109),(R (R Z5431 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2755 u62 62),Z6796,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z271 u14 14),Z3866,(R (R Z7775 u64 64) u94 94),(R Z271 u14 14)⟩,⟨Z1361,(R Z4944 u76 76),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5621 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2885 88),(R Z6939 u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z559 u76 76),Z4232,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,(R (R Z5033 u76 76) u124 124),Z1521,Z1521⟩,⟨(R u45 Z2311 45),Z5763,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3235 u64 64),(R Z7140 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4536,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z6366 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7599 u40 40) u94 94),Z88⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4832 u26 26) u90 90),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5454,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2779,(R Z6838 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z340 87),Z3991,(R Z7792 u94 94),(R u87 Z340 87)⟩,⟨Z1393,(R (R Z4963 u76 76) u124 124),Z1393,Z1393⟩,⟨(R u43 Z2212 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z6970 u64 64) u70 70),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4324,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1599,(R (R Z5195 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5799 u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3300,(R Z7258 u94 94),Z3300,Z3300⟩⟩,⟨⟨(R Z962 u23 23),Z4604,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u43 Z1801 43),Z5302,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),(R Z6566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,Z7419,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3794,(R Z7629 u64 64),Z158⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4863,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2044,(R Z5503 u124 124),Z2044,Z2044⟩,⟨Z2821,(R Z6854 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u88 Z396 88),(R Z4062 u76 76),Z7828,(R u88 Z396 88)⟩,⟨Z1423,(R Z4994 u76 76),Z1423,Z1423⟩,⟨(R u107 Z2233 107),(R Z5677 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3056,(R (R Z7010 u40 40) u70 70),Z3056,Z3056⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4427 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1616 87),Z5218,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2483 u110 110),(R Z5994 u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3327,(R Z7322 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z1003,(R Z4712 u124 124),Z1003,Z1003⟩,⟨(R Z1858 u40 40),(R (R Z5348 u26 26) u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2648,(R Z6658 u40 40),Z2648,Z2648⟩,⟨Z3578,(R Z7459 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7526,(R u65 Z24 65)⟩,⟨Z1067,Z4776,Z1067,Z1067⟩,⟨Z1888,(R Z5387 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3845,Z7745,(R u65 Z232 65)⟩,⟨Z1254,(R Z4928 u76 76),Z1254,Z1254⟩,⟨Z2092,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2092,Z2092⟩,⟨Z2871,(R (R Z6919 u16 16) u70 70),Z2871,Z2871⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨Z1474,(R Z5017 u76 76),Z1474,Z1474⟩,⟨(R u107 Z2270 107),(R Z5740 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),(R Z7086 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z819 78),Z4472,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1678,Z5257,Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R (R Z6270 u16 16) u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,Z7558,(R u1 Z41 1)⟩,⟨Z1112,Z4802,Z1112,Z1112⟩,⟨Z1950,(R (R Z5435 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u126 Z2762 126),Z6802,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z302,Z3881,(R Z7779 u94 94),Z302⟩,⟨Z1369,(R Z4948 u76 76),Z1369,Z1369⟩,⟨Z2169,(R (R Z5626 u26 26) u90 90),Z2169,Z2169⟩,⟨(R u49 Z2902 49),(R Z6943 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4244 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R Z5039 u76 76) u124 124),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2321 109),Z5768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,(R Z7146 u40 40),Z3239,Z3239⟩⟩,⟨⟨(R Z908 u26 26),(R Z4544 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1772,(R Z5274 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R Z6414 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,Z7401,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R Z7603 u94 94),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z4837 u26 26) u90 90),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1996,Z5459,Z1996,Z1996⟩,⟨Z2789,(R Z6842 u40 40),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z345 87),Z4004,(R Z7797 u40 40),(R u87 Z345 87)⟩,⟨Z1407,(R (R (R Z4981 u26 26) u76 76) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2218 43),(R (R Z5649 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2999,(R (R Z6992 u70 70) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),Z4338,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1604,Z5200,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5815 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3310,(R Z7293 u16 16),Z3310,Z3310⟩⟩,⟨⟨(R u87 Z979 87),Z4626,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1818 107),Z5309,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z6588 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3521,Z7436,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z162,Z3810,(R Z7700 u94 94),Z162⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4869,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2076,(R (R Z5588 u26 26) u90 90),Z2076,Z2076⟩,⟨(R u87 Z2828 87),(R Z6863 u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4072 u26 26) u76 76) u90 90),(R (R Z7839 u40 40) u64 64),(R Z401 u70 70)⟩,⟨Z1433,(R Z4998 u76 76),Z1433,Z1433⟩,⟨(R u107 Z2238 107),Z5698,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3074 u64 64),(R (R Z7022 u40 40) u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4431 u26 26) u90 90),Z753,Z753⟩,⟨Z1625,(R (R Z5236 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u49 Z2491 49),(R Z6007 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R Z7327 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4728 u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1863 u40 40),Z5358,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2660,(R Z6708 u64 64),Z2660,Z2660⟩,⟨Z3598,(R Z7468 u40 40),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7479,(R u1 Z5 1)⟩,⟨(R u88 Z1028 88),(R Z4741 u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1874,Z5368,Z1874,Z1874⟩,⟨(R Z2676 u124 124),(R (R Z6730 u64 64) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z180,Z3818,(R Z7711 u64 64),Z180⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4878,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2081,(R (R Z5593 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2834,(R Z6872 u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z446 65),(R Z4080 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5004 u76 76),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2243 43),Z5709,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3117 45),(R Z7027 u70 70),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z773,(R (R Z4450 u26 26) u90 90),Z773,Z773⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5241 u26 26) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2500 49),(R (R Z6066 u70 70) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3359,(R (R Z7353 u16 16) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3653,(R (R Z7533 u40 40) u94 94),(R u65 Z29 65)⟩,⟨Z1076,Z4788,Z1076,Z1076⟩,⟨(R u45 Z1904 45),Z5398,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),Z6783,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z250,Z3858,(R Z7762 u64 64),Z250⟩,⟨Z1292,(R (R Z4934 u76 76) u124 124),Z1292,Z1292⟩,⟨Z2097,(R (R Z5611 u26 26) u90 90),Z2097,Z2097⟩,⟨(R u88 Z2876 88),(R (R Z6928 u16 16) u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u43 Z530 43),Z4208,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1510,(R Z5023 u76 76),Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R Z5751 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7127 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5262,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6314 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3418,(R (R Z7376 u16 16) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,Z7584,(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),Z4812,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1965 u40 40),(R (R (R Z5440 u26 26) u90 90) u124 124),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u126 Z2771 126),(R Z6812 u40 40),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z321 u23 23),Z3886,(R (R Z7784 u40 40) u94 94),(R Z321 u23 23)⟩,⟨Z1384,(R Z4955 u76 76),Z1384,Z1384⟩,⟨Z2195,(R (R Z5633 u26 26) u90 90),Z2195,Z2195⟩,⟨Z2942,(R Z6961 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z631 45),Z4280,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,(R Z5046 u76 76),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z5778,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R Z7160 u40 40),Z3261,Z3261⟩⟩,⟨⟨(R Z933 u90 90),Z4572,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1778,Z5287,Z1778,Z1778⟩,⟨(R u113 Z2554 113),Z6430,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,(R Z7410 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R Z7611 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1187 87),Z4849,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2020 u40 40),Z5482,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2809 u23 23),(R Z6847 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4032,(R (R Z7807 u40 40) u64 64),(R (R Z375 u16 16) u40 40)⟩,⟨Z1412,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z5659,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3016 43),(R (R Z7002 u70 70) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4359 u124 124),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u87 Z1609 87),Z5207,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5854 u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,(R Z7302 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z989,Z4676,Z989,Z989⟩,⟨Z1833,(R (R Z5341 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2628,(R Z6605 u40 40),Z2628,Z2628⟩,⟨Z3533,(R Z7452 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R Z7488 u64 64),(R u1 Z16 1)⟩,⟨(R u88 Z1032 88),Z4768,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1879,Z5373,Z1879,Z1879⟩,⟨Z2681,(R Z6747 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z189 u76 76),Z3827,(R (R Z7735 u40 40) u94 94),(R Z189 u76 76)⟩,⟨(R u88 Z1242 88),Z4897,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2085,(R (R Z5598 u26 26) u90 90),Z2085,Z2085⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6886 u70 70),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z474,(R Z4092 u76 76),Z474,Z474⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5008 u76 76),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2247 43),Z5716,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7058 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4455 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u88 Z1660 88),(R (R Z5246 u26 26) u90 90),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2508 113),(R Z6088 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,(R Z7358 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7537 u94 94),(R u65 Z34 65)⟩,⟨Z1095,Z4792,Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R Z5409 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2746,Z6788,Z2746,Z2746⟩⟩,⟨⟨(R Z268 u14 14),Z3862,(R (R Z7770 u40 40) u94 94),(R Z268 u14 14)⟩,⟨(R Z1305 u90 90),(R Z4941 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2101,(R (R Z5616 u26 26) u90 90),Z2101,Z2101⟩,⟨(R u88 Z2881 88),(R Z6936 u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4220,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R Z5028 u76 76),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2308 45),Z5760,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3211,(R Z7137 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1746,Z5267,Z1746,Z1746⟩,⟨(R u49 Z2525 49),Z6336,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3436,(R (R Z7384 u16 16) u40 40),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7596 u64 64),(R u65 Z70 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4829 u26 26) u90 90),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1975,Z5446,Z1975,Z1975⟩,⟨Z2776,(R Z6830 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z334 87),Z3984,(R Z7789 u94 94),(R u87 Z334 87)⟩,⟨Z1389,(R Z4960 u76 76),Z1389,Z1389⟩,⟨(R Z2203 u110 110),(R (R Z5639 u26 26) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6966 u70 70),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4317 u26 26) u90 90),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1585,(R (R Z5051 u76 76) u124 124),Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R Z5787 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3293 126),Z7189,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z958 u23 23),Z4588,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1782,(R Z5295 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z6446 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z7415,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3769,(R Z7619 u40 40),Z146⟩,⟨(R u87 Z1193 87),Z4858,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2032,Z5493,Z2032,Z2032⟩,⟨Z2816,(R Z6851 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z384,(R Z4056 u76 76),(R Z7819 u40 40),Z384⟩,⟨Z1420,(R Z4991 u76 76),Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R Z5669 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R (R Z7006 u70 70) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z724,(R (R Z4424 u26 26) u90 90),Z724,Z724⟩,⟨(R u87 Z1613 87),Z5213,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2480,(R Z5867 u124 124),Z2480,Z2480⟩,⟨Z3324,(R (R Z7314 u16 16) u40 40),Z3324,Z3324⟩⟩,⟨⟨Z997,Z4696,Z997,Z997⟩,⟨Z1847,(R (R Z5345 u26 26) u90 90),Z1847,Z1847⟩,⟨Z2645,(R Z6627 u64 64),Z2645,Z2645⟩,⟨Z3559,(R Z7456 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7514,(R u65 Z21 65)⟩,⟨(R Z1063 u23 23),Z4773,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,Z5381,Z1885,Z1885⟩,⟨Z2705,(R Z6765 u16 16),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R Z7742 u40 40),(R u1 Z195 1)⟩,⟨(R u88 Z1246 88),(R Z4925 u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2089,(R (R Z5602 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2868,(R Z6897 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4112 u76 76) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1469,(R Z5013 u76 76),Z1469,Z1469⟩,⟨(R u43 Z2251 43),(R Z5729 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),(R Z7073 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z813,(R (R Z4466 u26 26) u90 90),Z813,Z813⟩,⟨Z1670,Z5251,Z1670,Z1670⟩,⟨(R u113 Z2512 113),Z6160,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R (R (R Z7364 u16 16) u40 40) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7553 u40 40),(R u1 Z38 1)⟩,⟨Z1103,Z4798,Z1103,Z1103⟩,⟨Z1939,(R (R Z5432 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2756 u62 62),(R Z6797 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z272 u14 14),Z3868,(R (R Z7776 u40 40) u94 94),(R Z272 u14 14)⟩,⟨Z1362,(R Z4945 u76 76),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2886 88),(R (R Z6940 u40 40) u70 70),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z573,Z4236,Z573,Z573⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5035 u76 76),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2312 45),Z5764,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3236 u64 64),(R Z7141 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4541 u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1768,Z5271,Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z6378 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,(R (R Z7391 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R Z7600 u94 94),(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4833 u26 26) u90 90),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5455,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u126 Z2780 126),(R Z6839 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z341,Z3992,(R (R Z7793 u64 64) u94 94),Z341⟩,⟨Z1394,(R Z4965 u76 76),Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2978 126),(R (R Z6983 u70 70) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4326,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1600 87),Z5197,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5802,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3304 126),(R Z7260 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u87 Z967 87),Z4608,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u43 Z1802 43),(R Z5304 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),(R Z6568 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z7420,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3799,(R Z7691 u40 40),Z159⟩,⟨(R u88 (R u87 Z1229 87) 88),(R Z4865 u124 124),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2046,Z5505,Z2046,Z2046⟩,⟨(R u87 Z2822 87),(R (R Z6855 u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z397,(R (R (R Z4069 u26 26) u76 76) u90 90),(R Z7833 u40 40),Z397⟩,⟨Z1430,(R Z4995 u76 76),Z1430,Z1430⟩,⟨(R u107 Z2234 107),Z5682,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3061,(R (R Z7015 u64 64) u70 70),Z3061,Z3061⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4428 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,(R Z5219 u124 124),Z1617,Z1617⟩,⟨(R Z2484 u110 110),(R Z5996 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3328,(R (R Z7323 u16 16) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1004,Z4720,Z1004,Z1004⟩,⟨(R Z1859 u40 40),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2650,(R (R Z6669 u40 40) u64 64),Z2650,Z2650⟩,⟨Z3581,(R (R Z7460 u64 64) u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7527,(R u65 Z25 65)⟩,⟨(R Z1068 u23 23),Z4779,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1889,Z5389,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R Z7747 u64 64),(R u65 Z233 65)⟩,⟨Z1273,(R Z4929 u76 76),Z1273,Z1273⟩,⟨Z2093,(R (R Z5607 u26 26) u90 90),Z2093,Z2093⟩,⟨Z2872,(R (R Z6922 u16 16) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z519 43),Z4196,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1475,(R (R Z5018 u76 76) u124 124),Z1475,Z1475⟩,⟨(R u107 Z2273 107),Z5742,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3186 126),(R Z7089 u40 40),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z823,Z4474,Z823,Z823⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5258,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6272 u16 16) u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R (R Z7371 u16 16) u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7560 u64 64),(R u1 Z42 1)⟩,⟨Z1113,Z4805,Z1113,Z1113⟩,⟨Z1960,(R (R Z5436 u26 26) u90 90),Z1960,Z1960⟩,⟨Z2763,Z6803,Z2763,Z2763⟩⟩,⟨⟨Z305,Z3882,(R Z7780 u94 94),Z305⟩,⟨Z1371,(R (R Z4949 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2175,(R (R Z5627 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4252,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R Z5041 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z5771 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,(R Z7151 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z922,Z4550,Z922,Z922⟩,⟨Z1773,Z5276,Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R Z6416 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,(R Z7402 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R Z7604 u64 64) u94 94),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4838,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2008,Z5460,Z2008,Z2008⟩,⟨Z2792,Z6843,Z2792,Z2792⟩⟩,⟨⟨(R u87 Z346 87),Z4008,(R Z7802 u64 64),(R u87 Z346 87)⟩,⟨Z1408,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2221 43),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3005 43),(R (R Z6995 u40 40) u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4352,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1605,Z5201,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5829 u124 124),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3315 u124 124),(R Z7294 u16 16),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u87 Z980 87),Z4628,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1819 107),(R Z5311 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3522,Z7439,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z164,Z3811,(R Z7701 u94 94),Z164⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4870,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2077,(R (R Z5589 u26 26) u90 90),Z2077,Z2077⟩,⟨Z2830,(R Z6868 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z4073 u76 76),(R (R Z7841 u40 40) u64 64),Z406⟩,⟨(R Z1435 u26 26),(R (R Z4999 u76 76) u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2239 107),(R Z5699 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3075 u64 64),(R (R Z7023 u40 40) u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4432 u26 26) u90 90),Z755,Z755⟩,⟨Z1626,(R (R Z5237 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u49 Z2492 49),(R Z6008 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z7328 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4734 u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1864,(R Z5360 u124 124),Z1864,Z1864⟩,⟨Z2664,(R Z6721 u70 70),Z2664,Z2664⟩,⟨Z3601,(R Z7474 u40 40),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7480,(R u1 Z8 1)⟩,⟨Z1029,(R Z4742 u76 76),Z1029,Z1029⟩,⟨Z1875,Z5369,Z1875,Z1875⟩,⟨Z2677,Z6738,Z2677,Z2677⟩⟩,⟨⟨Z183,Z3823,(R Z7718 u40 40),Z183⟩,⟨(R u88 Z1238 88),(R Z4880 u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2082,(R (R Z5594 u26 26) u90 90),Z2082,Z2082⟩,⟨Z2840,(R (R Z6873 u40 40) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),(R Z4082 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5005 u76 76),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2244 43),Z5710,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),(R (R Z7030 u64 64) u70 70),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z774,(R (R Z4452 u26 26) u90 90),Z774,Z774⟩,⟨(R u88 Z1656 88),(R (R Z5242 u26 26) u90 90),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2505 49),(R (R Z6068 u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R Z7354 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7534 u94 94),(R u65 Z30 65)⟩,⟨(R u87 Z1082 87),Z4789,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1905 45),(R Z5400 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2731,(R Z6784 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z251,Z3859,(R Z7765 u64 64),Z251⟩,⟨Z1293,(R Z4936 u76 76),Z1293,Z1293⟩,⟨Z2098,(R (R Z5612 u26 26) u90 90),Z2098,Z2098⟩,⟨Z2878,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),Z4212,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1513 u94 94),(R Z5024 u76 76),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2303 45),Z5753,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7128 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4496,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5263,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z6316 u94 94),Z2522,Z2522⟩,⟨Z3432,(R (R Z7377 u16 16) u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7587 u64 64),(R u65 Z64 65)⟩,⟨(R u88 Z1125 88),(R (R Z4826 u26 26) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1967 u40 40),(R (R Z5442 u26 26) u90 90),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2772,Z6813,Z2772,Z2772⟩⟩,⟨⟨(R Z323 u23 23),Z3970,(R (R (R Z7786 u40 40) u64 64) u94 94),(R Z323 u23 23)⟩,⟨Z1385,(R Z4957 u76 76),Z1385,Z1385⟩,⟨Z2197,(R (R Z5634 u26 26) u90 90),Z2197,Z2197⟩,⟨Z2946,(R (R Z6962 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z633 45),Z4300,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1579,(R Z5047 u76 76),Z1579,Z1579⟩,⟨(R u109 Z2327 109),(R Z5780 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3262,Z7164,Z3262,Z3262⟩⟩,⟨⟨(R Z934 u90 90),Z4576,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1779,Z5288,Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7412,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7612 u40 40),(R u65 Z127 65)⟩,⟨(R u87 Z1188 87),Z4850,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2021 u40 40),(R Z5485 u124 124),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2810 u23 23),(R Z6848 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4036,(R Z7814 u64 64),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1413,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z5660 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7003 u40 40) u70 70) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R Z4360 u124 124),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1610,(R (R Z5209 u26 26) u90 90),Z1610,Z1610⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5859,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3321,(R Z7303 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z991,Z4680,Z991,Z991⟩,⟨Z1837,(R (R Z5342 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2633,(R Z6606 u40 40),Z2633,Z2633⟩,⟨Z3553,(R Z7453 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7490,(R u1 Z18 1)⟩,⟨(R u88 Z1033 88),Z4769,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1880,Z5374,Z1880,Z1880⟩,⟨(R u49 Z2682 49),(R Z6755 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z190,Z3828,(R Z7736 u94 94),Z190⟩,⟨(R u88 Z1243 88),(R Z4921 u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2086,(R (R Z5599 u26 26) u90 90),Z2086,Z2086⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6888 u70 70),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4104 u76 76),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R (R Z5009 u76 76) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R Z5722 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7059 u16 16) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4456 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1661,Z5247,Z1661,Z1661⟩,⟨(R u113 Z2509 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3380,(R (R Z7361 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R (R Z7538 u64 64) u94 94),Z35⟩,⟨Z1100,Z4794,Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z5411,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2747,Z6790,Z2747,Z2747⟩⟩,⟨⟨(R Z269 u14 14),Z3863,(R Z7771 u94 94),(R Z269 u14 14)⟩,⟨Z1306,(R Z4942 u76 76),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5618 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2882 88),(R (R Z6937 u70 70) u94 94),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u107 Z557 107),Z4222,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),(R Z5029 u76 76),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2309 45),Z5761,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3232 u64 64),(R Z7138 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5268,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z6348 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3437,(R (R Z7385 u16 16) u40 40),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7597 u94 94),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z4830 u26 26) u90 90),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1981,(R Z5451 u124 124),Z1981,Z1981⟩,⟨(R u126 Z2777 126),(R Z6833 u40 40),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z335,Z3988,(R (R Z7790 u64 64) u94 94),Z335⟩,⟨Z1390,(R Z4961 u76 76),Z1390,Z1390⟩,⟨(R Z2204 u110 110),(R (R (R Z5640 u26 26) u90 90) u124 124),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2970 u26 26),(R Z6967 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4318 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1588,(R Z5053 u76 76),Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z5792,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3294 126),(R Z7193 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4592,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1784,Z5299,Z1784,Z1784⟩,⟨Z2575,(R Z6530 u64 64),Z2575,Z2575⟩,⟨Z3501,(R Z7417 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R (R Z7622 u40 40) u64 64),Z152⟩,⟨(R u87 Z1194 87),Z4859,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2038,(R Z5496 u124 124),Z2038,Z2038⟩,⟨Z2818,(R Z6852 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u88 Z385 88),(R Z4060 u76 76),(R (R Z7822 u40 40) u64 64),(R u88 Z385 88)⟩,⟨Z1421,(R Z4992 u76 76),Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z5671,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R (R Z7007 u70 70) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4425 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1614,Z5214,Z1614,Z1614⟩,⟨Z2481,(R Z5870 u124 124),Z2481,Z2481⟩,⟨Z3325,(R Z7315 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z998,(R Z4700 u124 124),Z998,Z998⟩,⟨Z1851,(R (R Z5346 u26 26) u90 90),Z1851,Z1851⟩,⟨Z2646,(R Z6630 u40 40),Z2646,Z2646⟩,⟨Z3572,(R Z7457 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7522 u94 94),(R u65 Z22 65)⟩,⟨(R Z1064 u23 23),Z4774,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1886,Z5382,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z6766 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,Z7743,(R u1 Z200 1)⟩,⟨(R u88 Z1247 88),(R Z4926 u76 76),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2090,(R (R Z5603 u26 26) u90 90),Z2090,Z2090⟩,⟨Z2869,(R (R Z6908 u70 70) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z503 78),(R Z4120 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1470,(R Z5014 u76 76),Z1470,Z1470⟩,⟨(R u43 Z2252 43),(R Z5735 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3147 109),(R Z7076 u40 40),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4468 u26 26) u90 90),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u88 Z1671 88),Z5253,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2513 113),Z6182,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3388,(R (R Z7365 u16 16) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7554 u40 40),(R u1 Z39 1)⟩,⟨Z1104,(R (R Z4800 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1943,(R (R Z5433 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2757,(R Z6800 u40 40),Z2757,Z2757⟩⟩,⟨⟨(R Z273 u14 14),Z3875,(R Z7777 u94 94),(R Z273 u14 14)⟩,⟨Z1365,(R Z4946 u76 76),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5624 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R Z6941 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z579,Z4240,Z579,Z579⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z5036 u76 76),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2319 109),(R Z5765 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R Z7142 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z906,(R Z4542 u124 124),Z906,Z906⟩,⟨Z1770,Z5272,Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z6406,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R (R Z7396 u16 16) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7601 u94 94),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4834 u26 26) u90 90),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5456,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2783,Z6840,Z2783,Z2783⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z3998 u26 26) u90 90),(R (R Z7795 u64 64) u94 94),(R u87 Z342 87)⟩,⟨Z1395,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1395,Z1395⟩,⟨(R u43 Z2214 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),(R (R Z6986 u40 40) u70 70),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4328,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,Z5198,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5806,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3305 126),(R Z7261 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z970,(R Z4612 u124 124),Z970,Z970⟩,⟨Z1807,Z5306,Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R (R Z6578 u40 40) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R Z7422 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3800,(R Z7696 u64 64),Z160⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4867,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2047,(R Z5507 u124 124),Z2047,Z2047⟩,⟨(R u87 Z2823 87),(R Z6857 u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u88 Z398 88),(R (R (R Z4070 u26 26) u76 76) u90 90),(R Z7834 u40 40),(R u88 Z398 88)⟩,⟨Z1431,(R Z4996 u76 76),Z1431,Z1431⟩,⟨(R u107 Z2235 107),(R Z5684 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,(R (R Z7016 u40 40) u70 70),Z3067,Z3067⟩⟩,⟨⟨Z750,(R (R Z4429 u26 26) u90 90),Z750,Z750⟩,⟨(R u87 Z1618 87),Z5221,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2485 u110 110),(R Z6005 u40 40),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3333,(R Z7324 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z1005,(R Z4725 u124 124),Z1005,Z1005⟩,⟨Z1861,(R (R Z5351 u26 26) u90 90),Z1861,Z1861⟩,⟨Z2651,(R (R Z6670 u40 40) u64 64),Z2651,Z2651⟩,⟨Z3582,(R Z7462 u40 40),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7530 u64 64),(R u65 Z26 65)⟩,⟨(R u87 Z1070 87),(R Z4781 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1890,Z5392,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z6774 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R Z7754 u40 40),(R u65 Z237 65)⟩,⟨(R Z1276 u26 26),(R Z4931 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2094,(R (R Z5608 u26 26) u90 90),Z2094,Z2094⟩,⟨(R u88 Z2873 88),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4202 u26 26) u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1477,(R Z5020 u76 76),Z1477,Z1477⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5744 u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u126 Z3189 126),(R Z7098 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z828 u76 76),Z4476,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5259,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,(R Z7372 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R Z7579 u94 94),(R u1 Z43 1)⟩,⟨Z1114,Z4806,Z1114,Z1114⟩,⟨Z1961,(R (R Z5437 u26 26) u90 90),Z1961,Z1961⟩,⟨Z2764,(R Z6805 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z309,Z3883,(R (R Z7781 u64 64) u94 94),Z309⟩,⟨Z1381,(R Z4951 u76 76),Z1381,Z1381⟩,⟨Z2176,(R (R Z5628 u26 26) u90 90),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4262 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1573,(R Z5042 u76 76),Z1573,Z1573⟩,⟨(R u109 Z2323 109),Z5773,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R Z7152 u40 40),Z3246,Z3246⟩⟩,⟨⟨(R Z930 u90 90),Z4552,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1774,Z5281,Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6418,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,(R Z7405 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R Z7606 u40 40),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4839,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2009,(R Z5461 u124 124),Z2009,Z2009⟩,⟨Z2795,Z6844,Z2795,Z2795⟩⟩,⟨⟨Z348,Z4016,(R Z7803 u40 40),Z348⟩,⟨Z1409,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1409,Z1409⟩,⟨(R u43 Z2222 43),Z5653,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3007 43),(R Z6996 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4354,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1606 87),Z5203,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5831,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3317,(R Z7297 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u87 Z981 87),Z4632,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1827 107),(R (R Z5314 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R Z7444 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z165,Z3813,(R (R Z7704 u64 64) u94 94),Z165⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4872,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2078,(R (R Z5590 u26 26) u90 90),Z2078,Z2078⟩,⟨(R u87 Z2831 87),(R Z6869 u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4076 u76 76),(R (R Z7842 u40 40) u64 64),(R u1 Z414 1)⟩,⟨(R Z1437 u26 26),(R Z5001 u76 76),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2240 107),Z5701,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3077 u64 64),(R (R Z7024 u40 40) u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4436 u26 26) u90 90),Z756,Z756⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5238 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6026 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R (R Z7344 u16 16) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4735 u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1866,Z5363,Z1866,Z1866⟩,⟨Z2670,(R (R Z6722 u70 70) u94 94),Z2670,Z2670⟩,⟨Z3602,(R Z7475 u40 40),Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33180 ok33180)
