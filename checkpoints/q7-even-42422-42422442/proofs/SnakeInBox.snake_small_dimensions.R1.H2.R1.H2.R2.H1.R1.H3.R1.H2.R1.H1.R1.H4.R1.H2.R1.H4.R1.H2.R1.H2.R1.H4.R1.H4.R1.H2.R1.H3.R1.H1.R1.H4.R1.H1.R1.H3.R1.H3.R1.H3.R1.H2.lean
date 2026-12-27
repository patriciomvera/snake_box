import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s21228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543085091) (lf 155653) (lf 155653)) (node (lf 103365704237220) (lf 9298086860234290741312) (lf 103365704237220) (lf 103365704237220)) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 1006739467) (lf 1135023667417153620) (lf 1006739467) (lf 1006739467)) (node (lf 12953526425) (lf 1152999579059339272) (lf 12953526425) (lf 12953526425)) (lf 1007699) (lf 14020088513050675216444)) (node (node (lf 10330573028832560988168) (lf 131951999451166) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197695649) (lf 936836692953399310) (lf 141300197695649) (lf 141300197695649)) (lf 7852630117) (lf 3522847)) (node (node (lf 10847144904496058220550) (lf 131953610063926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 13893214411) (lf 139104396091627) (lf 3228003))) (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (node (lf 130853293572238) (lf 8855446073854818779212) (lf 130853293572238) (lf 130853293572238)) (lf 102762089264516544363790356) (lf 68727329300565)) (node (node (lf 13892706443) (lf 94568200896536) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311917) (lf 1153029265873731592) (lf 68723839311917) (lf 68723839311917)) (lf 8389369941) (lf 14093884494345342271550)) (node (node (lf 12617777300) (lf 131952670539816) (lf 12617777300) (lf 12617777300)) (node (lf 97926681115941660810297348) (lf 846777895753318456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3359031)) (node (node (lf 3825541157) (lf 139651399532616) (lf 3825541157) (lf 3825541157)) (lf 114912724082885) (lf 9298240007368016167116) (lf 3178869))) (node (node (node (lf 13221666949) (lf 17046683715) (lf 13221666949) (lf 13221666949)) (node (lf 1378164161560985618) (lf 122606552645644) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 103367511432038938879508502) (lf 17248985305)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 103364830920716) (lf 69823350956087) (lf 69823350956087)) (lf 123709622460577) (lf 141304358904001)) (node (node (lf 999903581552427150) (lf 116559775957036) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893181639) (lf 8707664933691781955620) (lf 13893181639) (lf 13893181639)) (lf 132506789404841) (lf 3178821)) (node (node (lf 10994736873683535806474) (lf 138553498501216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 131405666967695) (lf 132507192090831) (lf 3441023))) (node (node (node (lf 1122313) (lf 954868685058244672) (lf 1122313) (lf 1122313)) (node (lf 855785096552530086) (lf 1004406083345154104) (lf 855785096552530086) (lf 855785096552530086)) (lf 6510288921) (lf 8389615723)) (node (node (lf 2080579607) (lf 92369580261406) (lf 2080579607) (lf 2080579607)) (node (lf 1564831) (lf 140750105313292) (lf 1564831) (lf 1564831)) (lf 1876131) (lf 3293443)) (node (node (lf 1466531) (lf 8855355984270085161004) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 1153052359644790852) (lf 114912455614601) (lf 114912455614601)) (lf 16040960235) (lf 3391829)) (node (node (lf 33538124898317) (lf 8855392018564662329398) (lf 33538124898317) (lf 33538124898317)) (lf 53331750395977) (lf 1974385) (lf 10940039198)))) (node (node (node (node (lf 155659) (lf 878301994438541356) (lf 155659) (lf 155659)) (node (lf 12819194023) (lf 9371900858127027437632) (lf 12819194023) (lf 12819194023)) (lf 1008921229322191048) (lf 1153054011731804368)) (node (node (lf 13624270987) (lf 1135039060579942512) (lf 13624270987) (lf 13624270987)) (node (lf 12819341483) (lf 1062937482117349384) (lf 12819341483) (lf 12819341483)) (lf 1007643) (lf 139105067245805)) (node (node (lf 101715631349909) (lf 7822239229252087496734) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027620231151776) (lf 1153011674090078222) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 6778560549) (lf 3326245)) (node (node (lf 15503532199) (lf 112163071557696) (lf 15503532199) (lf 15503532199)) (lf 13893197963) (lf 139104127639725) (lf 3211625))) (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 7583670313) (lf 8855446074954330406990) (lf 7583670313) (lf 7583670313)) (lf 134704470204565) (lf 1675407238955302996)) (node (node (lf 927828394254614662) (lf 7600833261072361553944) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1423205656265465900) (lf 9002947931467330224136) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 1040479) (lf 1153061709118554334)) (node (node (lf 1540244) (lf 7379562412976084877352) (lf 1540244) (lf 1540244)) (node (lf 125908377215173) (lf 140750240350270) (lf 125908377215173) (lf 125908377215173)) (lf 7449927719) (lf 3211577)) (node (node (lf 7046897705) (lf 131955086458956) (lf 7046897705) (lf 7046897705)) (lf 1062963875027697860) (lf 9298226494919463764140) (lf 3449251))) (node (node (node (lf 2617319431) (lf 900827140072210486) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 87970460360718) (lf 1499191) (lf 1499191)) (lf 1777815) (lf 16443449529)) (node (node (lf 1220629) (lf 7527091320773662916632) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 846766893925957644) (lf 12953575607) (lf 12953575607)) (lf 1153045214564909216) (lf 141304224686305)) (node (node (lf 106113677910169) (lf 139649520484396) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893165191) (lf 8707718976887310499876) (lf 13893165191) (lf 13893165191)) (lf 16175145189) (lf 3342661)) (node (node (lf 15772000427) (lf 139654889193596) (lf 15772000427) (lf 15772000427)) (lf 8781650092566125265038) (lf 16175194343) (lf 10939990040))) (node (node (node (lf 4899151881) (lf 1135012670153392192) (lf 4899151881) (lf 4899151881)) (node (lf 855784546461073558) (lf 950373883201585212) (lf 855784546461073558) (lf 855784546461073558)) (lf 1777877) (lf 16980599027)) (node (node (lf 10671562903) (lf 6715389548831227346974) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 140750642249740) (lf 140200551833759) (lf 140200551833759)) (lf 1892515) (lf 3178773)) (node (node (lf 88255274378863047984037892) (lf 9298113870836938735660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 8781713142954398154832) (lf 119310502109321) (lf 119310502109321)) (lf 16846282987) (lf 3473751)) (node (node (lf 3020201997) (lf 9372080996614564446262) (lf 3020201997) (lf 3020201997)) (lf 7583965261) (lf 7584211049) (lf 878307491057238046)))) (node (node (node (node (lf 1138821) (lf 1008913530458210348) (lf 1138821) (lf 1138821)) (node (lf 16040583339) (lf 9372081002112122585152) (lf 16040583339) (lf 16040583339)) (lf 696403) (lf 7852679219)) (node (node (lf 5167751181) (lf 86871619387416) (lf 5167751181) (lf 5167751181)) (node (lf 12819259563) (lf 7674611221371986198536) (lf 12819259563) (lf 12819259563)) (lf 1728715) (lf 1153060609606975676)) (node (node (lf 6789122479188201341064) (lf 94569274638376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 8707800029585975410702) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3195179)) (node (node (lf 15503646887) (lf 131954281152576) (lf 15503646887) (lf 15503646887)) (lf 42336231399437) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 532521) (lf 9372081013107238862932) (lf 532521) (lf 532521)) (lf 1098995421161226388) (lf 16980549861)) (node (node (lf 663567) (lf 9297933715856727310360) (lf 663567) (lf 663567)) (node (lf 1548461) (lf 1153051256106614792) (lf 1548461) (lf 1548461)) (lf 2089183) (lf 1148555359906676926)) (node (node (lf 10551960982613777399830) (lf 9298023796645367906344) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7822338331541218279556) (lf 140751448309840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 3244349)) (node (node (lf 128105521160359) (lf 123159127523406) (lf 128105521160359) (lf 128105521160359)) (lf 129756332400836) (lf 62129856929871) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1080963977066709046) (lf 11208302727) (lf 11208302727)) (node (lf 34638307680295) (lf 140752454795278) (lf 34638307680295) (lf 34638307680295)) (lf 1826967) (lf 140753864818904)) (node (node (lf 1243039678253408260) (lf 7600923333064909127704) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953575607) (lf 1044926379994693644) (lf 12953575607) (lf 12953575607)) (lf 876647) (lf 17248821441)) (node (node (lf 1008911880453079192) (lf 7822239236948668891180) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 8707709972986590625834) (lf 57729259970569) (lf 57729259970569)) (lf 16175145129) (lf 3375437)) (node (node (lf 1417261) (lf 8855301946572114755638) (lf 1417261) (lf 1417261)) (lf 53331750412365) (lf 140203773485263) (lf 918841536568459288))) (node (node (node (lf 110511187370117) (lf 1135017068199903304) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737953443865) (lf 1098994321514725456) (lf 35737953443865) (lf 35737953443865)) (lf 15101272217) (lf 17114816747)) (node (node (lf 12282159251) (lf 9371720695450234617886) (lf 12282159251) (lf 12282159251)) (node (lf 4362592313) (lf 140753058463756) (lf 4362592313) (lf 4362592313)) (lf 1990851) (lf 3424537)) (node (node (lf 125905692598437) (lf 9372026947921477763116) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 8781713156148537688168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941613) (lf 3408225)) (node (node (lf 7315234829) (lf 9371846814931498893376) (lf 7315234829) (lf 7315234829)) (lf 7584096337) (lf 7584161873) (lf 1080971123556745246)))) (node (node (node (node (lf 1138823) (lf 1144008874291871788) (lf 1138823) (lf 1138823)) (node (lf 16040386703) (lf 9298113886230101524552) (lf 16040386703) (lf 16040386703)) (lf 1728659) (lf 16846315699)) (node (node (lf 5301854223) (lf 92369177608216) (lf 5301854223) (lf 5301854223)) (node (lf 137451705696426) (lf 1153024867827154952) (lf 137451705696426) (lf 137451705696426)) (lf 6510321749) (lf 2089087)) (node (node (lf 7969822190145161560200) (lf 112161460944936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 1153055654555844622) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3211569)) (node (node (lf 2751782949) (lf 113263120072776) (lf 2751782949) (lf 2751782949)) (lf 100344237589254090412032012) (lf 139104127590605) (lf 3408241))) (node (node (node (lf 10000343173) (lf 16912769148) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1004417075240370184) (lf 1466419) (lf 1466419)) (lf 778263) (lf 8523800691)) (node (node (lf 1225023080049508360) (lf 109961363914776) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16980123837) (lf 1062927584632881164) (lf 16980123837) (lf 16980123837)) (lf 12986944728738600517712) (lf 17249067249)) (node (node (lf 105014166282391) (lf 105564659515436) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 6936741473815424745508) (lf 1630279) (lf 1630279)) (lf 13282160193960349040680) (lf 3375425)) (node (node (lf 1044936279962468516) (lf 131955623329876) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 100949364644900102929465358) (lf 69826438324303) (lf 3506557))) (node (node (node (lf 13355835527) (lf 1144021519950659638) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 122609506451536) (lf 101717107957927) (lf 101717107957927)) (lf 6510288981) (lf 140753059381432)) (node (node (lf 14295441557) (lf 9298059816646293913624) (lf 14295441557) (lf 14295441557)) (node (lf 17114341567) (lf 1044928579017981964) (lf 17114341567) (lf 17114341567)) (lf 1892581) (lf 3219847)) (node (node (lf 417827) (lf 7822320301741961707564) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1153035866970128452) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1925227) (lf 3408207)) (node (node (lf 7315234859) (lf 7600977392753112088630) (lf 7315234859) (lf 7315234859)) (lf 5436465225) (lf 17114718439) (lf 878294296917508126))) (node (node (node (lf 900812293645844612) (lf 1135019269370642508) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953526455) (lf 936823494652559368) (lf 12953526455) (lf 12953526455)) (lf 761931) (lf 2072701)) (node (node (lf 1253401) (lf 112160789856286) (lf 1253401) (lf 1253401)) (node (lf 106115691389089) (lf 738678309348737038) (lf 106115691389089) (lf 106115691389089)) (lf 1876069) (lf 3408159)) (node (node (lf 1026915284114751620) (lf 112162400469046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769480) (lf 1153052362329145452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722466349) (lf 3514795)) (node (node (lf 59927477723149) (lf 9298077853035035983936) (lf 59927477723149) (lf 59927477723149)) (lf 123709085573321) (lf 141303419363537) (lf 878307491728326696))))) (node (node (node (node (node (lf 90119) (lf 11544059948) (lf 90119) (lf 90119)) (node (lf 129754989961386) (lf 9371873836529263165504) (lf 129754989961386) (lf 129754989961386)) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 2885787659) (lf 1144030864524427348) (lf 2885787659) (lf 2885787659)) (node (lf 12416524441) (lf 7674512142180183867400) (lf 12416524441) (lf 12416524441)) (lf 679963) (lf 14020088513050138345532)) (node (node (lf 10330573028832560971784) (lf 138549069316126) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 869299194305118368) (lf 1062937482520002574) (lf 869299194305118368) (lf 869299194305118368)) (lf 7315693637) (lf 3178789)) (node (node (lf 88859811120682653817520134) (lf 138550679928886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15772262603) (lf 132507057873101) (lf 3309923))) (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (node (lf 130854635782286) (lf 8855392031758801862734) (lf 130854635782286) (lf 130854635782286)) (lf 102762974726248130400632852) (lf 1675407238955417700)) (node (node (lf 10671480967) (lf 6715389545532692463640) (lf 10671480967) (lf 10671480967)) (node (lf 173727132655660) (lf 8560226073697495678984) (lf 173727132655660) (lf 173727132655660)) (lf 8389369933) (lf 115457101795695841518534718)) (node (node (lf 1310868) (lf 138549740404776) (lf 1310868) (lf 1310868)) (node (lf 97926681115943859833552900) (lf 855785095008075832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 3424567)) (node (node (lf 7046766629) (lf 113263388508236) (lf 7046766629) (lf 7046766629)) (lf 130306155323595) (lf 9298240007368016167084) (lf 3228021))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 122608163454988) (lf 12282388627) (lf 12282388627)) (lf 1777875) (lf 17248985273)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 129753110380556) (lf 69823350956063) (lf 69823350956063)) (lf 141302345375905) (lf 17249050865)) (node (node (lf 10805829785) (lf 123156845821996) (lf 10805829785) (lf 10805829785)) (node (lf 15503794375) (lf 8707691955289546227748) (lf 15503794375) (lf 15503794375)) (lf 15638257865) (lf 3227973)) (node (node (lf 10994736873683535806474) (lf 139653010145376) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 8781650092566125297862) (lf 16175194347) (lf 3473791))) (node (node (node (lf 1677795335) (lf 954870336271843392) (lf 1677795335) (lf 1677795335)) (node (lf 855785096552530070) (lf 1004407182856798264) (lf 855785096552530070) (lf 855785096552530070)) (lf 5973286937) (lf 8523833459)) (node (node (lf 3691192343) (lf 6715371534432717832222) (lf 3691192343) (lf 3691192343)) (node (lf 2089151) (lf 1062953972912341004) (lf 2089151) (lf 2089151)) (lf 1925351) (lf 3350935)) (node (node (lf 1351717) (lf 7822347323339725979692) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 8707908152260916215888) (lf 128107132035269) (lf 128107132035269)) (lf 16846266603) (lf 3473749)) (node (node (lf 59927477723179) (lf 9298113876334496874550) (lf 59927477723179) (lf 59927477723179)) (lf 5436448841) (lf 62129856946281) (lf 13087522846)))) (node (node (node (node (lf 548875) (lf 900827139401121836) (lf 548875) (lf 548875)) (node (lf 11476983951) (lf 9298167925027583557696) (lf 11476983951) (lf 11476983951)) (lf 1080987069898670284) (lf 1153054011597586640)) (node (node (lf 13624500363) (lf 1144046259834699888) (lf 13624500363) (lf 13624500363)) (node (lf 12685041835) (lf 140748226887688) (lf 12685041835) (lf 12685041835)) (lf 104576584825608356753915930) (lf 141304224719085)) (node (node (lf 119307817394325) (lf 7527136360068471586846) (lf 119307817394325) (lf 119307817394325)) (node (lf 1153027620231119008) (lf 1153012773601722382) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15906709733) (lf 3162407)) (node (node (lf 100616656707719) (lf 113262583201856) (lf 100616656707719) (lf 100616656707719)) (lf 15772246155) (lf 130307900154029) (lf 3342697))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532525) (lf 9298239990318203011150) (lf 532525) (lf 532525)) (lf 1098997070630109380) (lf 16980549875)) (node (node (lf 1006739465) (lf 7822194189957278826520) (lf 1006739465) (lf 1006739465)) (node (lf 12953559213) (lf 1153035862943596552) (lf 12953559213) (lf 12953559213)) (lf 778271) (lf 1153061709118423230)) (node (node (lf 12617777300) (lf 7527136365566029725736) (lf 12617777300) (lf 12617777300)) (node (lf 117111478853765) (lf 140750643003460) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 3227961)) (node (node (lf 101716168335525) (lf 138552156323916) (lf 101716168335525) (lf 101716168335525)) (lf 114362968260804) (lf 9298240007367613317292) (lf 3187075))) (node (node (node (lf 2617368583) (lf 918841538581725238) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930803) (lf 122606285078542) (lf 34638441930803) (lf 34638441930803)) (lf 1728711) (lf 17248886969)) (node (node (lf 46730922074131) (lf 9297978751853001097240) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581247) (lf 855774093314916364) (lf 1581247) (lf 1581247)) (lf 843877) (lf 141304224686273)) (node (node (lf 12953329817) (lf 7379517379178834346028) (lf 12953329817) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 1153035864822644772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481) (lf 3375433)) (node (node (lf 11611234443) (lf 7527136373262611120182) (lf 11611234443) (lf 11611234443)) (lf 8781650092016033906830) (lf 140203907735759) (lf 13087473688))) (node (node (node (lf 4899282953) (lf 1135014321366990912) (lf 4899282953) (lf 4899282953)) (node (lf 1515577) (lf 140752455237700) (lf 1515577) (lf 1515577)) (lf 14564368537) (lf 16980599019)) (node (node (lf 10268893319) (lf 7379472335485979164702) (lf 10268893319) (lf 10268893319)) (node (lf 17114325151) (lf 1044949469739221004) (lf 17114325151) (lf 17114325151)) (lf 1990891) (lf 3227925)) (node (node (lf 10773348921001831055364) (lf 9371900847131911159852) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 1153051260938453072) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819) (lf 3539291)) (node (node (lf 7315234853) (lf 7822320312737077985344) (lf 7315234853) (lf 7315234853)) (lf 62128917192777) (lf 7584211025) (lf 900827138461597726)))) (node (node (node (node (lf 1204357) (lf 1080958479508570156) (lf 1204357) (lf 1204357)) (node (lf 16040419471) (lf 9298077857433082495048) (lf 16040419471) (lf 16040419471)) (lf 1745107) (lf 111830139851395719213236274)) (node (node (lf 1171471) (lf 7084261376612771282968) (lf 1171471) (lf 1171471)) (node (lf 16845889707) (lf 7674647250169005228040) (lf 16845889707) (lf 16845889707)) (lf 2056403) (lf 1153060609606910140)) (node (node (lf 7969822190145161576596) (lf 100066832859176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630403) (lf 8781587005880947834894) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3244331)) (node (node (lf 127005875298439) (lf 138551351017536) (lf 127005875298439) (lf 127005875298439)) (lf 51132458639373) (lf 139104396091597) (lf 3244399))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 925737) (lf 936823494854443016) (lf 925737) (lf 925737)) (lf 729159) (lf 16980549845)) (node (node (lf 106505) (lf 9371720692151699734552) (lf 106505) (lf 106505)) (node (lf 16980091053) (lf 1153052355618258952) (lf 16980091053) (lf 16980091053)) (lf 1826975) (lf 17249067261)) (node (node (lf 10551960982613777399822) (lf 7600977385056530694184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 140753327358060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959) (lf 3277117)) (node (node (lf 101716168319113) (lf 131955220676686) (lf 101716168319113) (lf 101716168319113)) (lf 1695823) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 13355786375) (lf 1080971125167358006) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 122606553661476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1630359) (lf 140753864818872)) (node (node (lf 10268876947) (lf 8265006119719660945432) (lf 10268876947) (lf 10268876947)) (node (lf 106115691372703) (lf 140748628738060) (lf 106115691372703) (lf 106115691372703)) (lf 942183) (lf 9482770506746634698944)) (node (node (lf 303139) (lf 8264961094718503436332) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 8707718980185845383210) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789159081) (lf 3391821)) (node (node (lf 3020251173) (lf 9298023804341949300790) (lf 3020251173) (lf 3020251173)) (lf 62127843434573) (lf 17114718443) (lf 1080971123154092056))) (node (node (node (lf 110512261243017) (lf 1135017070347386952) (lf 110512261243017) (lf 110512261243017)) (node (lf 1405158271937331240) (lf 140753059438696) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1777865) (lf 2089211)) (node (node (lf 10671546503) (lf 100066161770526) (lf 10671546503) (lf 10671546503)) (node (lf 4362575929) (lf 140753326931980) (lf 4362575929) (lf 4362575929)) (lf 1990819) (lf 3490073)) (node (node (lf 774711505958748292) (lf 9372080991117006307372) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7969930299079227113608) (lf 1153051262549065832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727060930661) (lf 3440993)) (node (node (lf 33538124849165) (lf 7600977398250670227520) (lf 33538124849165) (lf 33538124849165)) (lf 114912858317001) (lf 13577312605488510992464) (lf 1135014319085289502)))) (node (node (node (node (lf 1204359) (lf 1144021519279570988) (lf 1204359) (lf 1204359)) (node (lf 16040583311) (lf 9298239987019668127816) (lf 16040583311) (lf 16040583311)) (lf 1744981) (lf 1126034063570387122)) (node (node (lf 43432789794827) (lf 7084306412609045069848) (lf 43432789794827) (lf 43432789794827)) (node (lf 137451571396778) (lf 7674701293364533772296) (lf 137451571396778) (lf 137451571396778)) (lf 6510321741) (lf 14093884496544902529118)) (node (node (lf 2080595987) (lf 113260972589096) (lf 2080595987) (lf 2080595987)) (node (lf 55531042054213) (lf 846766900637040676) (lf 55531042054213) (lf 55531042054213)) (lf 16443547813) (lf 3162419)) (node (node (lf 3825541159) (lf 116561655005256) (lf 3825541159) (lf 3825541159)) (lf 100344827885064449117683724) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (node (lf 1378131176212152338) (lf 140746615840776) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 974919) (lf 8523800679)) (node (node (lf 1543675923) (lf 112160387203096) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 140747017928716) (lf 16980091053) (lf 16980091053)) (lf 1585320401457348696) (lf 17249067233)) (node (node (lf 105014166282383) (lf 109962706092076) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 7010528450110397169700) (lf 5302198343) (lf 5302198343)) (lf 108807456308923179341512744) (lf 3440961)) (node (node (lf 1044936279962468488) (lf 138552693194836) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 100949364644900102929432590) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 127558315409512) (lf 101717107957911) (lf 101717107957911)) (lf 5973385289) (lf 2056315)) (node (node (lf 14295408773) (lf 7600977376260437671960) (lf 14295408773) (lf 14295408773)) (node (lf 1564855) (lf 1062942977795899404) (lf 1564855) (lf 1564855)) (lf 1925349) (lf 3252619)) (node (node (lf 1351843) (lf 9298059827641410191404) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 8707908145663846449220) (lf 114912455614661) (lf 114912455614661)) (lf 7449976939) (lf 3440975)) (node (node (lf 33538124898341) (lf 9298077847537477845046) (lf 33538124898341) (lf 33538124898341)) (lf 62128917192783) (lf 16040911055) (lf 774706000279396382))) (node (node (node (lf 900812294652502150) (lf 1144026468625399884) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416639145) (lf 140746615259144) (lf 12416639145) (lf 12416639145)) (lf 1007709) (lf 68727329366077)) (node (node (lf 10330428896601853558792) (lf 113260301500446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197744801) (lf 747685508603494414) (lf 141300197744801) (lf 141300197744801)) (lf 7315726437) (lf 3440927)) (node (node (lf 1368103) (lf 113261912113206) (lf 1368103) (lf 1368103)) (lf 8560262142083443753096) (lf 68726792233005) (lf 3539297)) (node (node (lf 103915460059301) (lf 9371864829330008408128) (lf 103915460059301) (lf 103915460059301)) (lf 132505178595529) (lf 141303419347177) (lf 900827139132686376))))) (node (node (node (node (node (lf 155655) (lf 11543273516) (lf 155655) (lf 155655)) (node (lf 1062952877763674276) (lf 8855392024062220468288) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 132506252353737) (lf 1153054011731837160)) (node (node (lf 2885804043) (lf 1144030866671910996) (lf 2885804043) (lf 2885804043)) (node (lf 864792845495894168) (lf 882793497022201864) (lf 864792845495894168) (lf 864792845495894168)) (lf 1007691) (lf 14020088509751603462204)) (node (node (lf 88520954929301) (lf 139648580960286) (lf 88520954929301) (lf 88520954929301)) (node (lf 1153027620231151800) (lf 1071944681774759950) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852564549) (lf 3195173)) (node (node (lf 12282306727) (lf 139650191573046) (lf 12282306727) (lf 12282306727)) (lf 13758980235) (lf 132507057873069) (lf 3342691))) (node (node (node (lf 1597579) (lf 12885450816) (lf 1597579) (lf 1597579)) (node (lf 130854635749518) (lf 9298113889528636407886) (lf 130854635749518) (lf 130854635749518)) (lf 119311307415701) (lf 1675403390463279188)) (node (node (lf 13892706439) (lf 7379472332187444281368) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656265465900) (lf 8707800026287440527368) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 794719) (lf 141304358985919)) (node (node (lf 12617777300) (lf 139649252048936) (lf 12617777300) (lf 12617777300)) (node (lf 117111747322053) (lf 855787294031331388) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 3506487)) (node (node (lf 31338833158153) (lf 116561923440716) (lf 31338833158153) (lf 31338833158153)) (lf 130305886871749) (lf 8855504637150434525356) (lf 3277173))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 17181597708) (lf 16308953267) (lf 16308953267)) (lf 1827033) (lf 16443580633)) (node (node (lf 12013723795) (lf 138548666662936) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 17181179916) (lf 69823216672799) (lf 69823216672799)) (lf 1153045214564909264) (lf 17249050849)) (node (node (lf 12953329823) (lf 131952938975276) (lf 12953329823) (lf 12953329823)) (node (lf 13490512007) (lf 8707709969688055742500) (lf 13490512007) (lf 13490512007)) (lf 15638257833) (lf 3260741)) (node (node (lf 1417387) (lf 138554572243056) (lf 1417387) (lf 1417387)) (lf 8191291231262545068174) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 1677795333) (lf 1008913531800387648) (lf 1677795333) (lf 1677795333)) (node (lf 828762948696850582) (lf 140752455139384) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101272277) (lf 8523833451)) (node (node (lf 3691241495) (lf 7084306415907579953182) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 140750239547404) (lf 17114325151) (lf 17114325151)) (lf 1990887) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 9371873825534146887724) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912455598217) (lf 8781695128555888640080) (lf 114912455598217) (lf 114912455598217)) (lf 15906726091) (lf 3359063)) (node (node (lf 59926403964941) (lf 9371900852629469298742) (lf 59926403964941) (lf 59926403964941)) (lf 62128917192781) (lf 62129856946257) (lf 819744752982736926)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841537910636588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040419495) (lf 9298239982621621616704) (lf 16040419495) (lf 16040419495)) (lf 1080987069898670280) (lf 1990771)) (node (node (lf 111062084075659) (lf 1144052856904466556) (lf 111062084075659) (lf 111062084075659)) (node (lf 16845873331) (lf 7674584199774221926408) (lf 16845873331) (lf 16845873331)) (lf 1827019) (lf 141304224653501)) (node (node (lf 101715094446217) (lf 9298023791147809767454) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620096901280) (lf 1153025967741452302) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 16443580645) (lf 3211559)) (node (node (lf 127005875314855) (lf 116561118134336) (lf 127005875314855) (lf 127005875314855)) (lf 8634004080183119200394) (lf 139104396091621) (lf 3178861))) (node (node (node (lf 1089541) (lf 13826023502) (lf 1089541) (lf 1089541)) (node (lf 7583834157) (lf 9372081009808703979598) (lf 7583834157) (lf 7583834157)) (lf 972894631594852500) (lf 16443662549)) (node (node (lf 122893) (lf 8264916047727113371672) (lf 122893) (lf 122893)) (node (lf 1581245) (lf 8707908112678497615880) (lf 1581245) (lf 1581245)) (lf 1843423) (lf 9445881521099197104318)) (node (node (lf 1302559) (lf 7600923341861002149928) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1062963872007028816) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863) (lf 3178813)) (node (node (lf 128104447402149) (lf 139651667968076) (lf 128104447402149) (lf 128104447402149)) (lf 129756332400842) (lf 1957999) (lf 3219847))) (node (node (node (lf 9597689991) (lf 954863187500105782) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 1004417075643023374) (lf 31339772796967) (lf 31339772796967)) (lf 1728663) (lf 17248755897)) (node (node (lf 1243006692703223812) (lf 7379562404179991855128) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953575583) (lf 1062939679260966924) (lf 12953575583) (lf 12953575583)) (lf 876645) (lf 17248952545)) (node (node (lf 15100813465) (lf 7527091331768779194412) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 8707664936990316838954) (lf 1646665) (lf 1646665)) (lf 15638241449) (lf 3424585)) (node (node (lf 1400971) (lf 7600923349557583544374) (lf 1400971) (lf 1400971)) (lf 1712209) (lf 17114734831) (lf 878301993096364056))) (node (node (node (lf 92919001325703) (lf 1144019869408149568) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737953558553) (lf 1044951125986181200) (lf 35737953558553) (lf 35737953558553)) (lf 15101272265) (lf 2072827)) (node (node (lf 12282175639) (lf 7822194193255813709854) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 140751447654412) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3375385)) (node (node (lf 10773348923200854310916) (lf 9298167914032467279916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311039013001) (lf 1153052360450097232) (lf 119311039013001) (lf 119311039013001)) (lf 16040943787) (lf 3318163)) (node (node (lf 4094009357) (lf 8855337980866691924032) (lf 4094009357) (lf 4094009357)) (lf 6510223433) (lf 7584194665) (lf 918841536971112478)))) (node (node (node (node (lf 1335429) (lf 1080971124496269356) (lf 1335429) (lf 1335429)) (node (lf 12819161231) (lf 9298086864632337252424) (lf 12819161231) (lf 12819161231)) (lf 1728707) (lf 16846332147)) (node (node (lf 2080497675) (lf 7600770210677578252312) (lf 2080497675) (lf 2080497675)) (node (lf 104466222563498) (lf 7674674271766769500168) (lf 104466222563498) (lf 104466222563498)) (lf 2056395) (lf 1139548161054703804)) (node (node (lf 7969822186296669536392) (lf 105564391079976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 1153035863346249742) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3326251)) (node (node (lf 8486322021408760414342) (lf 139650862661696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 59928551661581) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (node (lf 925761) (lf 950373879711924232) (lf 925761) (lf 925761)) (lf 974937) (lf 16443547861)) (node (node (lf 663565) (lf 100065759117336) (lf 663565) (lf 663565)) (node (lf 2072765) (lf 1153055654153191432) (lf 2072765) (lf 2072765)) (lf 1843297) (lf 141304359002337)) (node (node (lf 10551960982613777367054) (lf 8855392010868080934952) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 6567806592340562624548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071984270166769830) (lf 3211583)) (node (node (lf 128105521160357) (lf 138552290541646) (lf 128105521160357) (lf 128105521160357)) (lf 100949364644900102929465414) (lf 62129856897103) (lf 3441021))) (node (node (node (lf 10134610055) (lf 1135007172595253302) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407757334) (lf 122607895838776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 999917878626533526) (lf 140753864687800)) (node (node (lf 14295408787) (lf 9298023787849274884120) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117047) (lf 846770192460890124) (lf 140200686117047) (lf 140200686117047)) (lf 942187) (lf 3162371)) (node (node (lf 319523) (lf 8855256905078282829868) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1153035866433257532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638012073) (lf 3457357)) (node (node (lf 4094009387) (lf 9371810780636921724982) (lf 4094009387) (lf 4094009387)) (lf 5436465229) (lf 16040943823) (lf 1135014318682636312))) (node (node (node (lf 756688309476966532) (lf 1144024269602144328) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106115288719529) (lf 140753462091886) (lf 106115288719529) (lf 106115288719529)) (lf 14564270233) (lf 2056435)) (node (node (lf 12282224791) (lf 105563719991326) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702584) (lf 140753461166092) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1597603) (lf 3522841)) (node (node (lf 1026915284316102818) (lf 105565330604086) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560226109437932765320) (lf 1153052362060709992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930637) (lf 3473761)) (node (node (lf 59927477723173) (lf 8265060184905422045248) (lf 59927477723173) (lf 59927477723173)) (lf 123709085573325) (lf 141303419363565) (lf 1144021518340046878)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 104465014505614) (lf 8265069198701746569292) (lf 104465014505614) (lf 104465014505614)) (lf 64327135043605) (lf 2007157)) (node (node (lf 43432789794823) (lf 7527028270378879615000) (lf 43432789794823) (lf 43432789794823)) (node (lf 137451705614506) (lf 1153025967338799112) (lf 137451705614506) (lf 137451705614506)) (lf 8389402717) (lf 14093884496544902398014)) (node (node (lf 2080595979) (lf 116559507521576) (lf 2080595979) (lf 2080595979)) (node (lf 46734412128261) (lf 855777398426681386) (lf 46734412128261) (lf 46734412128261)) (lf 15369543845) (lf 3195187)) (node (node (lf 2751782921) (lf 131954818023496) (lf 2751782921) (lf 2751782921)) (lf 100344827939109294114947084) (lf 130307497500845) (lf 3506545))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (node (lf 1378164161762451490) (lf 140751649439752) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 581655) (lf 8523800631)) (node (node (lf 1812111379) (lf 113259898847256) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 90170691190796) (lf 1564735) (lf 1564735)) (lf 1585320401457348688) (lf 17249067201)) (node (node (lf 999903581619609750) (lf 112161729380396) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 6912811079) (lf 8707628904894762926116) (lf 6912811079) (lf 6912811079)) (lf 13282128667113555558440) (lf 3506497)) (node (node (lf 1342096881098178570) (lf 139652204838996) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 100949364644899552838074382) (lf 13503521126143666995278) (lf 3383707))) (node (node (node (lf 13356032135) (lf 918841539252813888) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091751) (lf 1004406082002976804) (lf 105015777091751) (lf 105015777091751)) (lf 5973385241) (lf 8523849851)) (node (node (lf 954846693886673028) (lf 9298077831044803428376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292319) (lf 140748897206284) (lf 12819292319) (lf 12819292319)) (lf 1990885) (lf 3260675)) (node (node (lf 1368227) (lf 9371846803936382615596) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 1153049061109858372) (lf 128106595147973) (lf 128106595147973)) (lf 7315742763) (lf 3457359)) (node (node (lf 24741897609229) (lf 7822347328837284118582) (lf 24741897609229) (lf 24741897609229)) (lf 6510223439) (lf 17114718415) (lf 774706001822973982))) (node (node (node (lf 900812294652502148) (lf 1135020368882270286) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416639129) (lf 720654014831771656) (lf 12416639129) (lf 12416639129)) (lf 761883) (lf 14020088513050675347548)) (node (node (lf 10330573011789929414664) (lf 116558836432926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197728441) (lf 828750301896310798) (lf 141300197728441) (lf 141300197728441)) (lf 7852597349) (lf 3473695)) (node (node (lf 10846928731713944436742) (lf 116560447045686) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1663051) (lf 110016824881924623630630956) (lf 3162467)) (node (node (lf 130303739125925) (lf 7822347334334842257472) (lf 130303739125925) (lf 130303739125925)) (lf 132506252353743) (lf 132507057856721) (lf 1135014319756378152))))) (node (node (node (node (node (lf 548871) (lf 13087637548) (lf 548871) (lf 548871)) (node (lf 129754989961380) (lf 9298113881832055013440) (lf 129754989961380) (lf 129754989961380)) (lf 8855446076609906966728) (lf 1085498367919587536)) (node (node (lf 11476787339) (lf 1080987068958376032) (lf 11476787339) (lf 11476787339)) (node (lf 12819341491) (lf 936836692550746120) (lf 12819341491) (lf 12819341491)) (lf 614427) (lf 141304224768237)) (node (node (lf 88520954912905) (lf 7600878300367170224158) (lf 88520954912905) (lf 88520954912905)) (node (lf 9445602264933595545760) (lf 140748226936846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7852564517) (lf 3227941)) (node (node (lf 11342766215) (lf 109964048269376) (lf 11342766215) (lf 11342766215)) (lf 15772278987) (lf 139104127639757) (lf 3178857))) (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (node (lf 368681) (lf 9371900865823608832078) (lf 368681) (lf 368681)) (lf 134704738771093) (lf 13724936101522781798484)) (node (node (lf 13892837519) (lf 7527046284777389129752) (lf 13892837519) (lf 13892837519)) (node (lf 173731159187500) (lf 8781587002582412951560) (lf 173731159187500) (lf 173731159187500)) (lf 778319) (lf 141304358887615)) (node (node (lf 1540256) (lf 7600878305864728363048) (lf 1540256) (lf 1540256)) (node (lf 125907840344261) (lf 936852087324147772) (lf 125907840344261) (lf 125907840344261)) (lf 7449927751) (lf 3178809)) (node (node (lf 57728185999397) (lf 123158993305676) (lf 57728185999397) (lf 57728185999397)) (lf 130306155323589) (lf 9298240007368015970476) (lf 3252619))) (node (node (node (lf 1006706695) (lf 878307492667850806) (lf 1006706695) (lf 1006706695)) (node (lf 1089971177395601554) (lf 17181696012) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1777863) (lf 16443580601)) (node (node (lf 945853788350218387) (lf 139648178307096) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1432213955031851062) (lf 765702099425329164) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 1013431976446263456) (lf 17249050817)) (node (node (lf 15100813471) (lf 138550008840236) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 1153024869706203172) (lf 15503843527) (lf 15503843527)) (lf 128108608430249) (lf 3293509)) (node (node (lf 11611234443) (lf 139654083887216) (lf 11611234443) (lf 11611234443)) (lf 8781650092566125297806) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 2751668233) (lf 1080971125838446656) (lf 2751668233) (lf 2751668233)) (node (lf 855785096552431766) (lf 1004407183125233724) (lf 855785096552431766) (lf 855785096552431766)) (lf 14564368585) (lf 17114833147)) (node (node (lf 10268893331) (lf 94568603549726) (lf 10268893331) (lf 10268893331)) (node (lf 12819292319) (lf 936856480001851404) (lf 12819292319) (lf 12819292319)) (lf 1892547) (lf 3522833)) (node (node (lf 10773348923201055662114) (lf 8265096202707324796972) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128107668906181) (lf 1153049061915164752) (lf 128107668906181) (lf 128107668906181)) (lf 15906726059) (lf 3424599)) (node (node (lf 4094009381) (lf 9298239977124063477814) (lf 4094009381) (lf 4094009381)) (lf 6510223437) (lf 7584211053) (lf 878301993499017246)))) (node (node (node (node (lf 1106053) (lf 927848737165393964) (lf 1106053) (lf 1106053)) (node (lf 12819193999) (lf 9372026958916594040896) (lf 12819193999) (lf 12819193999)) (lf 1080987069898653896) (lf 8255348851)) (node (node (lf 5167489029) (lf 6346391613663047041048) (lf 5167489029) (lf 5167489029)) (node (lf 16845873323) (lf 7674593206973476683784) (lf 16845873323) (lf 16845873323)) (lf 2056415) (lf 1153060609606975724)) (node (node (lf 101715631349897) (lf 9298113863140357341214) (lf 101715631349897) (lf 101715631349897)) (node (lf 565315) (lf 1153029266276384782) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3162411)) (node (node (lf 12282290311) (lf 123158187999296) (lf 12282290311) (lf 12282290311)) (lf 1679437) (lf 132507057823949) (lf 3244397))) (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (node (lf 925741) (lf 9298239993616737894484) (lf 925741) (lf 925741)) (lf 1098997070630109332) (lf 139104664576213)) (node (node (lf 122889) (lf 8855211858086892765208) (lf 122889) (lf 122889)) (node (lf 16980123837) (lf 1153049057083326472) (lf 16980123837) (lf 16980123837)) (lf 1827023) (lf 1153061708313116862)) (node (node (lf 10551960965571011592206) (lf 7822284270745919422504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 1098992669026058320) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 3195197)) (node (node (lf 101716168335497) (lf 116562057658446) (lf 101716168335497) (lf 101716168335497)) (lf 129756131049668) (lf 69826572574827) (lf 3375485))) (node (node (node (lf 10134560903) (lf 954870335600754742) (lf 10134560903) (lf 10134560903)) (node (lf 34638441930791) (lf 140751649488910) (lf 34638441930791) (lf 34638441930791)) (lf 1827015) (lf 15638143161)) (node (node (lf 1243039678052057092) (lf 7527136356769936703512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17114341567) (lf 140748494503948) (lf 17114341567) (lf 17114341567)) (lf 942181) (lf 17248952513)) (node (node (lf 15101075617) (lf 7600878308063751618604) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 8707691958588081111082) (lf 44535120437257) (lf 44535120437257)) (lf 16175145161) (lf 3490121)) (node (node (lf 1925291) (lf 7822284278442500816950) (lf 1925291) (lf 1925291)) (lf 44535523156041) (lf 16175194319) (lf 900827138058944536))) (node (node (node (lf 110512261111943) (lf 1144021520621748288) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339772715033) (lf 1062965524495695952) (lf 31339772715033) (lf 31339772715033)) (lf 1843417) (lf 17114816755)) (node (node (lf 10671546515) (lf 9297933719155262193694) (lf 10671546515) (lf 10671546515)) (node (lf 4362592317) (lf 1071984262045827084) (lf 4362592317) (lf 4362592317)) (lf 1925283) (lf 3408153)) (node (node (lf 95119098552453) (lf 9298239971626505338924) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 1153055658985029712) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 3375457)) (node (node (lf 7315365933) (lf 9298059838636526469184) (lf 7315365933) (lf 7315365933)) (lf 7583965257) (lf 7584194641) (lf 954870333990141982)))) (node (node (node (node (lf 1597573) (lf 1135014320024813612) (lf 1597573) (lf 1597573)) (node (lf 16040583335) (lf 8855392028460266979400) (lf 16040583335) (lf 16040583335)) (lf 1990867) (lf 16443662515)) (node (node (lf 2080497671) (lf 9297870665461944008728) (lf 2080497671) (lf 2080497671)) (node (lf 137451705696434) (lf 7674692286165279014920) (lf 137451705696434) (lf 137451705696434)) (lf 137453853360330) (lf 1153060609204256956)) (node (node (lf 7969822190145161576584) (lf 109962437656616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 1153049057485979662) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3178801)) (node (node (lf 1384489) (lf 112163608428616) (lf 1384489) (lf 1384489)) (lf 100344827939109294114947140) (lf 132507057627309) (lf 3375473))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667114024) (lf 936823495659749384) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 729111) (lf 1135041812513980628)) (node (node (lf 663561) (lf 105563317338136) (lf 663561) (lf 663561)) (node (lf 12953559213) (lf 936826793187459084) (lf 12953559213) (lf 12953559213)) (lf 12986944728738600517712) (lf 141304359002305)) (node (node (lf 88521357582479) (lf 100067101294636) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172895966150788) (lf 6789167521225479897124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 3350935)) (node (node (lf 128104447385737) (lf 139651802185806) (lf 128104447385737) (lf 128104447385737)) (lf 100948774286038799349235726) (lf 69826572574799) (lf 3473789))) (node (node (node (lf 11208351879) (lf 1135014320695902262) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730988573316399126) (lf 116012436684880) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1777753) (lf 134155989614776)) (node (node (lf 10268876933) (lf 9371810764144247308312) (lf 10268876933) (lf 10268876933)) (node (lf 12953575583) (lf 855777391849848844) (lf 12953575583) (lf 12953575583)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 352291) (lf 9297978762848117375020) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 1153049060572987452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8855486620552901755048) (lf 3359055)) (node (node (lf 3020251149) (lf 9298059833138968330294) (lf 3020251149) (lf 3020251149)) (lf 53331750412361) (lf 140203773452495) (lf 1144021517937393688))) (node (node (node (lf 900803497552822404) (lf 1080976073842098252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115288719513) (lf 639585914816921608) (lf 106115288719513) (lf 106115288719513)) (lf 1777817) (lf 2056427)) (node (node (lf 12282159239) (lf 109961766567966) (lf 12282159239) (lf 12282159239)) (node (lf 141300197744829) (lf 140753863868428) (lf 141300197744829) (lf 141300197744829)) (lf 8929278100447367282850) (lf 3359007)) (node (node (lf 1026913085091496068) (lf 109963377180726) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 1153055660595642472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930605) (lf 3490145)) (node (node (lf 59926403915789) (lf 8855355995265201438784) (lf 59926403915789) (lf 59926403915789)) (lf 132505178595533) (lf 132507192107217) (lf 13087604776)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 130854635782310) (lf 8855365009061525962828) (lf 130854635782310) (lf 130854635782310)) (lf 102762974726248130400632900) (lf 68727329415253)) (node (node (lf 10671480971) (lf 9297915701458217795608) (lf 10671480971) (lf 10671480971)) (node (lf 1548349) (lf 7674728314962298044424) (lf 1548349) (lf 1548349)) (lf 6241820749) (lf 14093884496544365527102)) (node (node (lf 12684894357) (lf 123156577386536) (lf 12684894357) (lf 12684894357)) (node (lf 97926681079912863791333380) (lf 1062942981286101034) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074085041038983332) (lf 3227955)) (node (node (lf 7046766631) (lf 138551887888456) (lf 7046766631) (lf 7046766631)) (lf 100344827939109294114897932) (lf 139104127393965) (lf 3391859))) (node (node (node (lf 11074183301) (lf 17046986878) (lf 11074183301) (lf 11074183301)) (node (lf 11289920813158002606098) (lf 140752454746120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 974871) (lf 17248985321)) (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211743) (lf 93469226123276) (lf 35738356211743) (lf 35738356211743)) (lf 1585320401457315920) (lf 141304358904033)) (node (node (lf 999903581619609742) (lf 113261241024556) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 6912860231) (lf 1153014974101405732) (lf 6912860231) (lf 6912860231)) (lf 16175145191) (lf 3547567)) (node (node (lf 1342130966025822242) (lf 131956428636256) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 131405666967751) (lf 140203907735787) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 927848738507571264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617327796375) (lf 140752454975524) (lf 100617327796375) (lf 100617327796375)) (lf 6510288969) (lf 8389615731)) (node (node (lf 1237015) (lf 9298086838244058185752) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 1062952873400696844) (lf 17114325175) (lf 17114325175)) (lf 1876163) (lf 3285391)) (node (node (lf 1400995) (lf 7600977387255553949740) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 1153051260133146692) (lf 110514274869385) (lf 110514274869385)) (lf 7449960491) (lf 3539279)) (node (node (lf 59926403964965) (lf 9298086854736732602422) (lf 59926403964965) (lf 59926403964965)) (lf 7583965263) (lf 9372026984762366017742) (lf 878296495940796446))) (node (node (node (lf 1138699) (lf 1135023665269669972) (lf 1138699) (lf 1138699)) (node (lf 12953526441) (lf 7674485120582419595272) (lf 12953526441) (lf 12953526441)) (lf 680011) (lf 14020088513050675347516)) (node (node (lf 10330573028832560988180) (lf 123155906297886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197728417) (lf 846764700405825550) (lf 141300197728417) (lf 141300197728417)) (lf 7047258149) (lf 3490079)) (node (node (lf 10847144912192706764834) (lf 123157516910646) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 5302231115) (lf 110016382146554406048989228) (lf 3195235)) (node (node (lf 130304812884133) (lf 8855365002464456196160) (lf 130304812884133) (lf 130304812884133)) (lf 123709085556937) (lf 141303419347153) (lf 1144021519011135528))))))
set_option maxRecDepth 524288 in
private def p21228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c0da8a9505e2093c4ba400782ae060400386e285f7157c553423d950e0bfc55541fb847a2a1a0c1c6d5001904860fd8121152a02fc016819705f606b42888a8f0b56084c1078a9b05e205d40c189390e1617845c186d70ace1cb42d18679017e0abc1528a96830700b417d81ad151e048454a80bf032e0bc40c142fb83f6048454a80bf005a2a8c0dd8209041a2a6c55382f10bd224e44a286cf0c1108f617d8aaa83f7048454a81fb152e0bcc0fe80bf005a065c2d582130416083c5c18a8f1536060e11b8be102e905de0ba804b153605dc0c041218b56083c54d81c5005a06d4551823d154e17a40c18a93017e056c4a2828b0c0e182454b851705de05e449c803f0602048211ec2130b55070e09d8a86830700b40d58a8f030609445de8a9a8307070c01681b5154606ac547852502aa02fc0cb815b047a2f5411d84cf09aa18445418005155200fc0c1851b02f21c2c0fe86d7154a29e43c685ed17d1070e016819703562a3c0da8aa30a4a1c7436c870d033705540bf818104a2012c54d820f14fd02fe5f580bf152e07b453c41778a52155a0bac155049e05fc0be852900962a9c1098a7e81a319e42d18aab0bc217d42fd8aa717722a8a05fca7903a202f4541802d032e075c5488bdd15260a240ac80bf153602b453f821304162a9c547852904a22f3a05ec15b16f902ee1d28496805b056c01681d102ea2fac016c1c315521d0454b819b02ee00b4021803f14f22a7c54180bb0cf62a9428b815b017a05d2067c7ab0e3502f60e18aa90e822a5c0cd8177005a29e40218a9f007e2a0c05d867b154a07f4548841d146a2fdc21840bb946e28cc153841d0a0a0c3c39886db0dd61d0c3d180cf01a20c841918627017602f423183930722183c245876b0353040437286f482ef070c5548741152e2fec552867b0a0206a4541815b0e8a13545f68177153e144420e8aa30bda15f43c786db0f4618a23a2c1c315521d0454b8bfb154a19ec28081a915062fb454f841d006a1d141ca8a788aaf084455342a9892a0eb212ec15b0a2205da0d4c741152e070c554815b02ee144428b8aa3154a19ec0d4860b0c0e1b0c491819f151e1b3c4c982ef177506a60e18aa90e822a5c552867b0bda2714490819f151e06a436386968353066c54a8741152e26441778a9b150e097408482848337070c554819b0a0a2fb454f419b8552070c5548a3515562ff4021803f153e2a0c20e81a9154617ec51a81c315522ff401f8a8300862a7c20e81a915461d0454b830f005a0aa428b82f317fe066c547852f0aae0d34190874318031b6c39882a297ff00fc0218430835300fc02181a9086310c448e4bfd85522fee28b8bf982b605da5edc21514fd1e9602c8454866f0c4419b46df80ba1152154cbed0e822a5c17981c315522a9433d86df14f2056c54f82a9150600fc0bb4745861e0c8c31387450f2a1e92154c39500620c3c33d8501083a0aa41918bc10e612eee10b8a9a8dbf2a942888aa30bda06a4490891512461b2c30546258e8a1b7c3d286248e83070c5548bed153e14143a085110a2e2a8c55285ed14f20ec41ca893d03f62a443c2c55d02ae2eea3a0c1c315522fb454f8505061e056c0ba817703f607fc016803f152229e45528a8302ae020c2ae8395083a0704191870f0f561d020e1c1c3038a146c0ad81748387146c0ad817515222f6c552855d0f0a055c5f68a79153e020c1ca850303852f6e53c81ff152e2a440ab8bd305e62f6c54a4bf794f207fc54b815704622f4a5facaa717e7086c53f4bf19522065c0d581b5151e2a8c292817f17ae07025f7c7ab0e152eee041839503872eec0e14bed82b6010c28e81768f0b2a942f68aa30c7e2aaa38ac5f515551b8e5f3855d0e2a135c371878497d729e428b81f115492fa62bf838f072a2ea454f4bbf977e2a425f3c55d037d2f962d08be38ac6159424b4be18e161eac38b419389ee00ac0c9802b17bf03dc1334bdd94f207b45df401382b6146c30b81790026091a5edc64315552f6653c808303ae06f25ebc70d0f5a1c425eac0bf04752f4e04181e1054606f45e4872c97a3056c0bc4bcf84761c7436c870d02fd2f3618880430a3a0cca5e5c3110086147419a4bc98f561c3a5e3caa50a2e05e25e2c70d0f5a1c7211fc005047d2f0e1c283ac97831e9c3a1417382b605ca5dfc28b152d1e0636d878109ad2ef610785aa977715fc38787ab0f192ee629185388b5729e40568a7e8b4f169c26d85aa976f055c0258180976b1ef437b4bb38116125a5d8c089092d2ebe256841308ca11525d6c4ad08de1b342644367895e2e621aec36706ba11525d5c29b06f719dc33a84f686eb0dec223837497530c442148519066d2e9e0ad851d02f115ae2b58569092d2e963b887618f661d825d1c7b30ee10e661bf8398974312c422a4439887e10e434e4b9f895e0d041c083f307892e760e28222973719b40e282b305312e661a083c8972f12b41ff84c4972b19b434a4b9387020ea25c8c27d08ee045a08cc69d0dfe1de43e2411182321124088459981de05022c3c5870b3213da2c4c5890b3613da5c7c07306ed2e360a1813c97170afc5c34b89894a116424c84ba970f03940984b8589360f9c1cc4b83954e179c5524b81894a0fc423084be96ff126c25283e7096f118425b4b7d807e05e25bdc0c3048d) (ReplayFast.packedGroup 6 0x5aa0d6caa7017f14a42af848a80071c3c3858007151a054c12480bf02fa1344294800300962a9c53f81c3038206b20e1c007151a074c0d6c213152105ae5478161000e2a340b5824709ba13ac30b8aa90386001c54685070e1e054c0ff8a9105220a2c54d8a9705de059c38287070f5a1e9c38c8731046e06b415285e1154a19e40e285a283ff1c3c38581bf037a13440018180835b001c546815317ce2a44148828b15362a5c177867b054905ae38780c302d606b20fdc045154506b60038a8d035a070e0f381d3177d06b60038a8d150600cc0a981bf15220a441458a9b152e0bbc0bc816482d7001c54680c3150600cc387870b151e054c26684d10302000c0908a9105220a2c54d8a9703ce0bbc0b5817998021c1a090c15303a606f205fc007151a054c1248259151e06640bf40458c962aaa016c46708a9004e0208ba8800f00b40cb80bf02422a440ab8007035606b454a8aa300262a5c1798bd90e1e1b5c38b82370bd20112068c21914fd004e0168013000e06b455181ab152a04845488157017e065c0ff8aa514f215742f6808303821c3c36b8717046e0bc40568bdb1535004e00381211522004c2af8045954e08642d54013805a001c0d58a95008a2a6c1788013152e02fc11e8938808b001c10a85aa8017070400584d6802700b400381ab152a0bcc14f8121017e24e400982cb0529004e016800703562a5417981ad154604845488157017e065c0df81850e1e004c36b8aa90e2e1cb43c384fd046e0a942f485ed154e2a9428b856101a1001e0e18a9702f22a1c1778a9b005a065c05f812115222a3c0fd81b51546149411f800702ae29e404181c10e221b64386879103022edc0228a7f0276093455385e90b7a0ecc054424d951e00b40fd81b5154614940cb81211522055c05f823f14f2020c0e087110db21c345db8a7f03862a5c0bc82ef060105e60e18a97005a065c05f812115222a3c0fd81b51546149411f848b0dae1c5c11b85e9154e29e4056824d02f1070e05f81fb050e070c17f8938850f00b40cb80bf02422a4454781fb036a2a8c292823f09161b5c3c6878703fe2a9453c85ed09f61e1429d857f153e0d341c78bcc8387070c14381fb024202fc11f8a9102ae00b454d821f05f60c8c5f842fb858225242e682c7846a251211fc121152215642ae855f154a2a9c28b82c705f629e454d823f152e2aac34683918bea168a17fc2fd15550b1e0908a910abe2a9c2ae8aa5151e00b40fd81b5154614940cb81ff152e29e41268a9b043629fc1638bb6849b0484548823f82ae0bbc5e941c3951e00b40fd81b5154614940908a9102ae065c549823f0e221b64386817f176e094453f8a9b049a2a4c547802d032e0484548815703f606d45518525047e1c4436c870d02fe094454d8bb714fe06040228791000e086c55385e90b7a0ecc0e180a8847f2a3c01681fb036a2a8c2928121152202fc0cb823e85f70484548855f0725093610d82fa847f055c0df81bd09aa000c0048181178a09020fdc121151e2a440ab802d032e2a5417f81fb15260934163817e83f700b40cb8a95151e07ec54d824f05e20484548815705fe05fc11f870a83f70e4454a80bf099e07ec49c448b82ae1c2c38781810863000c0e0439185fe2a540908a8f1522055c05f802d032e0e44553855f0862060400181c10e1e1b5c38b848b099f0bcc1438a9689170484548802d02ae02fc0cb8237170607fc54b8bd314f110c60908a91154e157c0ab80bf0e1a1b64388832303810e4e5538391843616aa191c08314f10c0610d8a9a85ff2a3c2948aa709a200b454a81211522055c05f819714f216ac041821b03822a6c38782f1049e08fe36b872704e505e65f98a9a800f0c0417f823f1526001c010801102422a3c5488157005a065c0ad81b5154605e429284dd02fe09241234301800e0044016815b037614440bc42ff800e01fc00881211522055c05f815b05fd08fe003807f002204845488157017e056c11f82ff8e1a1b6438881c10aba2f1a11fc07f047e001c0088121151e2a440ab80bf005a065c0ad817f03022edc128800514fe2a6c10d8aa70abe070438986db0e3e090430881790a362aa211fc121151e2a440ab80bf005a065c26884d30a4a070455187110e2606d436c86db152a1c3438f823e800f04845478a9102ae00b40cb800715260bfc38887130db21b6c386871f0602134c2928aa3036a2a5411fc24d047e05f2180c121000e2a4c17f87130db61c7c38886d90e1a1c3c36b8787151e2a440ab802d032e05fc0c08bb7049a09440028a7f152a2a6c0da821b15462a9c2f48241099e14e217fc1211522055c5ec4007800e00b40108121151e2a440ab819702b628d451c82c702fe2edc1248a7f048e022433a8496858f048454881570e1a1b643888bd8800f001c54b807f02422a3c5488157017e00b40cb84d10a4214a429281c1154e2a8c3878711036a1b5c36c8a950e2e1cd417982370bc20bfc552856114f202b453f80a10436177c54d8699049e0b1a17fc121000e15c41014007805a01fc0108121151e2a440ab80bf032e07fc552855d03821c3c38886d70db21c9c386800704922fc40bf817d152a14a40258aa714fe086c54d82f104e5001e0ff8aa5005a04845478a91017e065c0ad824705560a1c306861715362aa428080070a4a)) (q (ReplayFast.packedGroup 6 0x14b6296845486a70c641a9400389621acc00146e1801a1db437041fb895607ea389c0e101fd1c4625582c5170d1b9e39f86e68e1f09c4450470b8f7a1d5a081c06700d6229207dc103086e03ea383c6c90db510be209842e899f104c267400988260022347c5930d1d1c1629f86508e0312c435986aa885f18cc21746ff8416099a148c6c30521046625481188def12cc07a81408d971b2c18246d58702125a17dc4a5093a197417d4119823204c235bc4b10d6e1b5210ac4b30429000e16f80028deb104418c841e8de71ef439046f18f7a1d9422046eb8472094a372c48904751b6e256840508da131236cc7c30daf1e6c3ae46d58cce1aaa368c06902010bee34e82fb0975193e1bd864e8d1b0b2415683028ce3105c24b464f85b60a5c14c8245042d18a61f680690001189e04f802a8c1f107407e460d8cba08ea201c4030989140615785008b5710f407e457f80d203f22b5c4b30ad515f622f83ed097115ae166813c8abb1ef43dd828683f707ec070877b0262156639f87008aaf0b6c131453b84a614e63d487228a6703fc297c7730a471ea437841798f7a05e2290c66d056a1a42280c66d0d2113fe39c873d0f7a1de437b8777026211f425d44fb8f7a1c8412941c38582070c14344d5896603a41708b8c810712cc170808285a70b4c37b44d38ce219bc27b44d1882610ba267c325085513361798b228997104c215448b8ef21dda03ec4b105d61734357407b80f6003c03e44318a6e09ac32c43938ba6176427b438b80d20d52191c4a906450b4e3de876e82f312a40bc41ff89660b4c0ff432389761dbc3de81798dee1eec0bc432197120bd43bb87790e790486256814d02410c06239854f0cb10666256846f03310bfe32e8b8904760bee3b782cf8f7a1eea152c66d0523164c3494287895218f4160869c84a31dbc5c4423d8612190c181423b895218f4162869c842f073c27b421585ba07fe07a813c8333053c0cc41fb88c212ea0e1c7bb0f7a1ce417a417d858612ac24e808502fa1ec421a87b30ee212ea0dfc0d701a600aa0d6c4ad0241068e1a08378834305b4340419b8f661ec20ccc6d1099105fe208845908462e945c4417d89521974042869d0f621ecc3df4179826210fc34e417785c61aaa0bac67309621af416786aa824311bc090416d97461ec20b4c4130c6a15ac27b41678c5618c427b41658ef21bfa090c6c5099102fe0768262810b1974340408381d204f202bc38b092d011601b8168805f119c2164009864a10b2002c53308a9000e33986aa8003001c54681c300062a4c0038a8d02a6001454780011546068c0b287030f561c3c38d804504820024090802e808b001c54680011546068c0b287030f561c3c0028a8f02a613540df802e800302140418a95008a0002017c02f152100060018a93000e2a340a980570482000405f405780062a4c308823c808b015c54d8045152e0bbc600871e817f05b4283823c810b015c54d8045152e0bbc0bc408380ae2a6c0228a9705de000c5498007151a092c0d081650e0a1eb4394827280bb1de4379404580ae2a6c0018a93000e2a340a98045152a092c0d081650e061eac38d8bd500b900160038a8d0332000c5498057153609440a981650e061eac385871b02fa001411d405780ae001c54681a1034607ec54a4057800e2a340a98057151e082410b821515222a9c53f81d3010a1c4c3d3870702c9015e02b80831522001c546816502ce1c0c53f87ab043606b202bc0831522001c02b8a8c8107000c5498007151a0844553852903361c2c3d5870303860592001c007151a054c0018a95034207fc14387030f561c2c0418a8f02ea2a6c05f8a91041e05dc53f40bf82ea2a6c0418a8f03fe0a1c38187ab00062a540038a8d034202fc0b38bf482eb020c54781ff050e1c0c3d5870f0e16000c54a8007151a06840a9824f02ea05fc0be8a9109a210c2041c1ff050e1c0c3d5870f000e2a340a98a79015a29fc10c820b154e2a442af8082850f000c54a8007151a06840b240838106070211bc4770cad02162af808482cf012c0a982870302132c2688167046e0212143c1530e161c343d587ad0e061c440b384cd0109096602a8454849b1e543994085810a070211fc4730aaa195a11ec647155108de5e48702837b058430c824683631db43a3416b82a605b2068c34306f10176541811f150d016e292853c80af077453c4033868a00aa005c30f083a0c82001c007151a000c0cc8a8f032e09640b081a3154614bc0ca805b00ba28d451c864f08a9000e0b08007151a054c0018259046e2a440e98057047a06540d8816b154600cc30681bd0e061eac387877d0242002c04280d1154d06f60038a8d02a6059a019c007151a074c0b0815316f609345418aa7006608640b48a7f0e0602143d5870f037908f60038a8d09ca14c42978aa7154613fc126405780ae08fc53f8617047a2aa2126c161000e2a340a981d30abe06fc38987a70e0e05a40198b7b150508fe12c81610036091a11ec007151a141c0a981d3010a06f438987a70e0e059a005c55f0a46002a11bc003005f082c2d54003800e2a340a980030f561c0c0ff816b005e05a20b5c007151a141c0b58aa883ff001c54681c383d229e20b5c007151a13fc3238aa282cb001c546815302ca001c546802f805e29e2001ca8f0006) (q (ReplayFast.packedGroup 6 0x1eee30e87bb06b109ce119827292a705d449c400d88e6003249ec6e512e51c960ba894889431c9429c816501031f04372400d9272003404084a1127123b60c281b889431b1c250474792d6254437288ec89432f6c32c408184660202065c26b0e8e020613f8910801b25044a38939184a254c450894312722e241f8876f0ee22ed40a288e7185a03843b08801100a12841a68081083e108c09780350196024c04c800d127e2e7c49e41b18ed206c418f400d8ea6066c0064bdd81322f741dc4c2d8c3a2f6c32b45738aaa1962040c4890ae500362ba86850cfa1224242812f073a0a8c040809700191d1e03384b70e8e0384474c14511d123c60a288f09783073c14c457383361d84250841f08461a0433e8035054615d42b9873117820c7a614c2d10609309661288ab08c2259a612c45d08b222b24b6c5751279254e4a983f11285254e13f891104f209ac612896d094209ac0a28c29114623a44a98c2b80ce038425b4c29894230a4450496d92ae22c44b680e300ce1d12614c943184f019c3a347498e921c22612c8ab12d225444b38067093a1d1a611c5d70ba213da610c5150665307e04c8a96983b0c5c1d74be997d204ba60dc7810e6130661c283ae982f122c25d4c1581322c02609c6730d6130461a083c2981f12141ce4c0d891612f2605c49908b20f8418c8a3894ff29fc2114c098d861952603c141180b027c051802a9807024c547c3f707022a3a5d4c33b175130065de869497270fdc5c94bff85be1ac25fec6b30cce1aa25fbc2450c352fd631e8a3297e7153427b4bf18c3a14825f5c51d066d1dd636b877497d310f41db4be7862e0dda5f0c5b717bf0eec1dc843d17bb121c0974bdb8aaa2f6611989108bb317642e9816697ab0ba409e4bd3892a1a525e7c6190eed2f261da86d90d352f1e070809901fa1d6e291875a95470fec5514bc5867602643ad872906ad16ae394835486b30d641ab841d0b5509361ce84850cf90036126800c977f10f40804bbd892a0eba5ddc18d0a690ca623386350652132a5dcc5550a9a0cca5dbc0e11753026427f4ba78ce61aaa5d2c7c101c61b725d1c3b917331b5c37e4b978cba1a6a5c8c03d07612e361c184f68f3f0b9c3cf4b8b890a1a6a5c3c6ed0e232ed416786e58dca1c425c1c46509890e1e1c385c107852df601c80768eb71bec3ad84fe96f70b1454a823a964711a421786330192132c07e8317155310f41aa4aa7862e0ec2551c34107892a7e38287330d212a6e1c283aa952f0cec1db47898ece1e2207bc03d066103c607b80f0952b1f140b28134952711bc36684c4952311bc36284c4951f173c1e34a8d974a107a541c76f176a04ba53fc7610ee212ea3b1c3970eaa1d8a51cc4210ec228de3b8825a946b03bc0154a338cba1a723dec2eb0e011eee29b86568f670e041e147b186fe0eda3d6c487076d1eae15a81248f53096c5d284228f4f1b843b447a3830a08923cfc18504cd062e0c58bde8f3706140dd478f8f1e04023cac043174d1e3e291877303011e363b781808f170dfc1da4787830a09821d1c3a3092d1e0e2aa83748eff0d041b8474784de1d1a3bec61d0cf91de601c803d08591d3602984548e83144c32840f181e200aa371c397076a1c2c3a8457d8cf21d020b4c62d02d113fe253874c8857104c215415782ae1b8a25fc4a509fd05fe24c817e848312942be40458a120112099c4ab0265060625284be82b30564120415582aa06020e0c15703810c7e187831e876f129c1db44238822108a20fc411083d12f625284bc8d3b12a434e412f895604ba09ac4ab02691a7e254869e8d3712a434d46a389521a8a1dec4a707790eee25383ba876b129c1da43b9894e0ee23a7c7790e9d1cae3d3872a8ecf1eb43b3472f8f5a1cba3aac79b0ea91b763d486dc8c271ecc30947538f661d4a39bc7370f151d2639b874889af1eac26b41838f56060a309c79f0c25135e3be84d68ed31e0c26b47678efe135a220c76908811b763b38440801b1b740064131895604c225cc46104b7129425c40c58c2e031412d8246899f119c26746a189521a823c2c4ab17151c7e23b871e8e370fec38d402f882600ba11fc27b047d0cd618883348c37105c30d40c78832031a0cac15d0329132625684c8898f12b426344c5895a1312216c41308590e3618a838c86630c44198433386220cca1e2c4af07890d2e189834a878f12bc1e343c3895e0f0a1e4c4af07910f2e25783ca8d6312c435846a989621aa2123c161048d1dde0b08b7a8edb03b45c8413d896604f209fc4b3027d1aae25886aa8d5f12c435741ff828a07fa380c6670e011dae2368b968b3312cc2cc47658192048a3aec0f505ce050625981408eaf0f942ba8b6a8e9b04bc24383b68e97006c06e474781c612de23084a5020214bc25b474588c206a45c4468f8e661a3c19941a983521dea3a1c4730d86153c32847418d32197436986810a9e187432b4403895a100a39fc6b902ef12c433981768977129425d473589560384098471987ae1c62399c66b0cd213da394c7a90e991c9e29780fa8e4716342c084f68e37173c38d46ad89621734356472184d61952191c323086e10d408c471f84fa1962356c2eb0d591c76385874a8e3712cc0538b9888431044210442b8856133c19485a48e330cec1ab442f88d210ba38bc6331281) (ReplayFast.packedGroup 6 0x12da0b1c16303c207d40ed4b4f83a607ac5a74b8f88ea0c441898553171d324618a8415191f19b424b4c8d86223184417478986220c543c44c8b88f20ee259ec46b1679322618a8415092d321e18883150b260eba3a0c31106261d02642c4690859320e23b8415062603b422a48e991d204c2640c85d0632218a63fc87b10ea0c644424bf38d721aa23bfc3fb0efd299e0c282db04cd298e214833494bb18cc29046858a8a2fca2b4c52b0ad213da33fc67f08f61a120fdc47b091207ea2e4c14b0019170e2e485c309ed14a60b0815f0535095e31e825685e714a453382f314c5290e107829a9483297452181e7148129760f481ed14b931f627185a498f7123c4a94c7986fe197462c4c7780a201341104c758132292a639c03900f131c62478c40880f0d342034c6f896212b434586d294c3123c4a8415588be25a2024c04902a914a617782f114c10556294815498db178463145258b1613da025c04b0a4a0552635c76f067b116419e42d385a604d2238c4710991095e07282c50942095a634c33b07ae0eda633c2b5024d3196053875c98c715842d04c6188d218cc26545c78b8e0d1c1e14c5f87020fdc2c7832d07510dae1b5850f007a0cd262ec45f07ae096a09fc45f027d316e22f818098b30f6c2db8c570d3610d421d825b0eea0ed262bc7c30f8a1b5c24583b50866096a091c0d902452d362a68656968f00f4287836b06652cf606c842c9673145428c869683e707cc5a381e915c107ce0f381ed159d07860f081f315aa077c56441f383ca2ce20f0cadf168a07745a841db83b607840f98b3c83b72b6c0ed8acc8f5311643d448e988b223a25a0c3f509892ce60fb8b38966b2cd40ec81d316812cd65a681eb166931560a2812698a70ee4628c47904b523c62a988f0989f126c1f2825a92db00fc021842c92d322b425d4627893a126c4d544ab895615dc4b644ab935615e44a3447f92d21dc209fc49d04b504f637e86d70df612ac04c833b0dba11fc1db40f3890a0ed2077c0ef024604f409f80db01e6189a626c1890a6900262338008979f0a645e7829489a7134c3554bd987da2f62625c461097531261568308946f1d4c51b4c478892114c1bb4a7f8c7a0bea3a4c49914fd0c7e3a4831e81df03bc09e4c458b3e1a4a621c37f077131062ca8692987f071414a4c3d8cda0a5a61dc0e301c223ca51ac0f3146930e605780fa92ab0aac4aa4c37814e04fa61ac38d092d30ce1568124978f0cec5e34c318af61a0a617cc2f03a607a40f38ad4985f30bc56381ed167130be0eb81d515911d2e007874a985b00fc614c51b17a13096008802101b9306e020833697b301a425b4bc780d22f1a4b7c47b0975108e24c842292d31d4c1ce45338a662dfa07fc0e301fd243e4f18969121d25ae4818983058a27224b4c2c51461259e29784ba92bb0c64210495b8c2e1dda4abc47d08f604624aac2cb12a7071414c4951838a0a6a29dc63d0a761f0249ec29f024923c61a083fb06f10cae1f884bc805f0cac06d802e91df0f2422384c491d7164c5c947db84f21f6a474c2d306791e262c983a88e8311cc2a783708d97091431b453d814e0f2a065c7890a79003649c814f001a24e406587410572251413c82d10d9522c65c488ad8e221dba455c3f7078d1d0636385210c560ae4336861305960a5a309c77702510be62e686ae819724e40a2800d019622ac45688b1115e223c367817511660bfc30988a2819724e40068c2512a60be43a080ca8fbb1b3c3a3c27918511d064a286b78d9e184e13c87ba819724e40a288e70e82250c49c814509321adc30986cf07da032c3a347bb855a1caa17cc939001a1eec17c47db8d9e0c023ddc27908e60ab43dd86590602152c2a18813102a193a3ddc6cf12890be649c814511ce254c61282f90e8325a44b3895112d618f416282fa85f3254c4a1800d12721adc3dd83cd0d9e0ab4180854f0d9e11cc17c860b0e82194431b86150c2e0a5a3ddc9390d9e126406583008e8f24e415689390e570b2c18246b792e225bc17f8954867b126412d42498b960f0a006c939029e250c49c800d04920cf42d7c2790d8e0d6615c8c28867b309419e88a51156228c1f58499028a096c447876f176a0b3c16586b70dca22ca19ec14511ce2e043b78bb5059e1c94372893686370b6438042499286228449c8249063609e422482d104ce06145ec431b9272051418d8b810ede2ed416781750e8d0c6e49c8145001a1294612841109322e243b787710ee60b3c0cd87290a4605d41f8861300d21cac47787db0fba23a447880e30cba18f43a286f105f61a6c19e824b0b5e0c6c30f862106b2135c2f1872d05461a0a395cb890ede2ed4167893902ea1cac49e89568e5724e40ba893705fe2522309c8eb1296256c17f895c84e70b642ee86ae8493003461288a112a6184c4a08939028a239c5c487730a4630b449c827901c20fc45c487730a461ca43b8819b0932092449d80690e8a1eec13982a3010a251a309c939028a2e043b78bb5059e1d1c39588e6863710440cd8761083e1a04309831b18360a8a395c93907e21264065872a8e630e041d7472b81c212645c087730a461ca43b8819b0ede0b3c5da83f1185a1b944ab894b0cba01a43a287bb0d020a8c139c7310e5609ca616c939055a03844ae806917b703f44b9c0c90251)))) (q (q (ReplayFast.packedGroup 6 0x2ed438587610a4627244c289c7093a0fc4613892504fe2f6c4c283f1093a309c4928843107a2104030806500d2018c4d084730aaa06ec0c38009137a16c44db8b9f0432347a2d8c3f108c2038404c872f176e04bc2da85b10672047408d83770dc20c5c3b48d2c801334240048caf039a2f3a5c0c461170233f44e246e588c2038409684b502a20ab43b78773176a1c2c16785230dca26041f88b6b12f630ac4898c9380ce2f6a615c381095e207c16582ad1a9230ac030806912ee11cc6494d499a1215142a6837b178219c2649c34107e60de2639c26f02011da630f86210ed130ae07087730a462f6a11dc12d096a054415687dd04751cae28c83a8847704b425a8151055a0b2c6848c730d9e1cac135827f04761dbc61583dd136a350c45e4c2b830212f4230849d118908ee167823b136a25ec30689b684770b3c5da83dd01322fa461580e5047604bc463892508fa324a615c983116a244c24e8c2a9a8f02645bd45c18cee17042dd47ad8e162ed404c8135026610f43d64d4581c204d2639c5cf18e616ea6a1c46119f931ce24a83f70f66171c189837b0b1e0ea428786068b7712bc1c083f718e61eca04dc09b0b761e9a6a0cca9127134fe2bd839c811b0e140464d3d820e06ea69dc3f10301286e1f88a1a9a7320fc62f89b693db0fb41f889ec9a6f0fc4506424387ba27f2073c24301cd34d62b88d290d0534ce0c289309a63167c34a4bd387620eb42148bd287d733f41f589d69a5f05b43414d2d8932107a695c38118e60f2a345c68b02ed2a3e0498099151e277a694c29f02510f5e43489ef18be0f5c5004d27812622ae1c088aa98bf104c257838107ee171c62f46d5895e1b525f4c3dd01321c2c5da8489090a2fa25f0c3810fcd160e257838107ee171c5c9858f0b0619c212cc38107e609623c7c3ed00d21e3a5b5c09917c12d565aa867b16d5029605080a49a4b167c0948c1d8192307451c4d23832208925eecd230e5f0f745ee470d8e5e1c325efc09917bd348e21e83ba9a431674103851d075d347e1c083f31821314637e8bb50dae1dbc62883b69a3b12bc2e386709a2b12541d68401092a34540944ce58eea0ee262fcc5f19c90e1e1fb83810b8e12bc1a083870ce2163c1938b928ce313dc1bd86709a3711f412d4d19825e2f7423e870b0ede12e2629c6fd176a1b5c3b78c5284930e041fb8248818f090c06345ab87ae16ac62e4d178a6e17ca19bc515066d34561d78d138082298a1f5c3eb030134463b78c5a9a1f0b6c5ce4c17982e1cf22c3c5870d29343607282bf026909a60b0815d04d106760ce80489a17024c5cf4b2585de2c92684c16102be0a52683c03f197d341619d83cf06a9340e28a851309951d7e3af8559025d096619283aa80b3016412c46e981c2039446545cd8ce61732066c6e9019934061928b3c98e7112c24b439f864a002454d839e8227045c0898267031e31ca2d5c5ab0ee50e7e017839f195d33fe2cb83ac99fb127425d45cd8b9a2ffa67dc2c305f5303e2bd8091181e30c25f3c33917cd1ec61e887b099f30cec6734cf78632261a67ac37f19c133ce06c81288f470b6c3d14cf180e623c2673c09906fe339a677c2b1025133b616d8ca899d70ad40944c3189460a846184b95856a2e52674c46d07f21312673c135173233822b7c56f071933961bd84968307025c0c148b3856222ca671c5ad182533861ea83b6983f0f8c1bf8c1e8d7f1afc17cc2e305f1337e23284d080670c4c0194c418d923102126c753033609320e7c66d05322e6c0e785a499bb02445794cdb87d202442bc839c99b3154c30344fb847213ea1cfc0f1073d333e26c8cce8bf30f2c2fc83c497d7010c5f54331866201040954cd780d22a2a250c4a1058a094a3bcc34908a90cce1b2877906650e7e1a2802c87370e6c23c839e99ab09fc1814cd38a2a15942d04cd18ace1682667c4e30b41333601f80dc999719ec5b94cc981320eda663c04d00e911162228496998b137427585a0831b06340dd4cbf8a362fe2360c6c1197d020637d808099870d241e54cc1838a087a052c0a50055328604983fb194116162c284f6997f0b6417c4cbd85a20c0a65dc2d50d820be265cc57b01220e723f3c3fb0fcd14ce071853290a707fc4c0485190a2214c0154a8d87c20c64546825a878f12541e383cb0682103a651c46b194509d613a879a8857119c2154cb78a5e312a224c44914cd32d61588126996711b41fc81a2996308c4115891092a30aec3368950981f11ec6074caf81aa036c0154cad85b62e6a655c2e30ce632a61588952994f0c4c20a8454986b008420c8c3481cf039c063438987120232652c16102ba09923f3c5cf18211f963f287e70055328e06c84d09943173c1b3495d893e25725bdc0e516f51ea624c87a894c714645314bd58cba0a1a0a9c0f517a901160a980449473116424c8a38829303a40a4456b88ca10b2238c14d08e103ce2db80f30d3d0c8e32e82c3064505260a4856a805b104c0164c9f87ae0cec1da46e386fe1b8a647c4b3191d13361bf8c6885df0bbc2664c8d8836323240bcc9b102e21e42bc8888993b11a42654c9b993615d42bd8814993721dc2bb880c99331194265480f901e206c2db8814992f0c4418a83ae96cb12bc6484b6396c6179c5b24c9586220c4c23a8376826310fc0984c9380ce) (q (ReplayFast.packedGroup 6 0x32406b8583109e153c1c386570b6228922c1c583144a05fc30e8882909f298c19a85490cad1d2665384af10f90dae1b5803d066a146432b45c790d6171c500428d8012052c426828d1712281c1ee82c3030212f421b843512ad0a36004827d0ede0a343b7800901da052c03882bd04ce352c699872b844e24e20bcc2c302f10146028872b142228c44f484991712039415f876f12c62ed45168c0302691cae2fd872b0ede2e2443f8881144a0e1c1d98a188e572ed4167871113a62a3c1618681826604d424484388bf704b42dd876f1712278c4878c728b771c444e9828d87ba0b0c3d64051967a3404188850100a20a34388876f07ae0ecc43843d7942a0ece1f68c5a851b215462f89de80a3014416180710ede06e64b1847b01320f745bd8c5b13ad01c61ee87ac80a3274c4f783d70e223442007c00908ee127434080ed04fa329442681b9001e014422c8b890ee21d8414680c9084201c44db428d84fa03b416d826302520a342dd89b680a322142e38a26801f003c00486810372213413e849d08ee014406485fb058619740738cfd086e10d422f869d0f8a059409a80931a960456427838112b1039e6a5872a80a309f4076847701ce04541d980508e570b0c32e876f176a0b3c21c869f109e04d42d68d26801f00240a586810372213413e80ed194a127423b872b17121dc40cd8749001e26523a4cb890ee21d8422c849d02960324210898b00e30c5c1c083f70755003e32e847701da09f408a80e700a201c401e8d351726003a395c86313fa171e257838107ee17042e386710a92163c395865683730024426827d093a11dc0dc8b9100f203244de85fb88b22e243a487710c3a1d8432b84210c0217ec553407984fa03b46778a671961014616d826700a2098c65280790802153c3a0865700561b2c1938a9a97231274551c2c312c70f7425e87ad0edd0ece094829f02fa187432b86010bf62e420dcc009029621344ca8009029612741d98d530ee2066c3b0827d08ee263422c81b901921d24210861d062e220e32b86010bf60ec20dcc65d04fa03b424e8477096a04544418d290371220e1d9849d001f0b6c03c8267001e00f40c8834b1a6a21861d78491091a1152426c27d01da11dc197cb3d01b23404197811500f30b6c5338267031e01e2340c00902961a0432d84950cee1b84628886d109a21846a4859719de0eb41e68c1c90c3220c4428861144d213624e884d05fe25a43888b7b08be1dbc04984bd079a33fc4acc84f154608ac4ac484f8456258a426c2c3109a11645c48cfb0ede10fc5da82cf026a1a7c04985ad1156352c115894e909b213c426886113b921b60aa8a0310de21b4430c3f71a9d055624e89eb1aa20bfc4308863070e05526a8c3f7108a211c6a7cd1d0b1e0eb2628c00902961a0432d86e1092a2fa469c849d1a9231442cb8401075934e65f48d4b1a9d1b8659e80d91a020c446a386e10afa34e2370cd510dc212744b4845f130d35464228c5f1399351e24e8d470afa31464d08c511309351e4ca8d4712e91a06004814b0d0235424f5c9eb13f935565048711139d354e5c48243097935466a585bb17d235246a68d4f19f611644d74d4f8cba353467d84591a8e25f26a6c63d045624da4b2c22b12c927ae17f89cc82ab273c0aa89ea9a97165c0e282b104053526115894897d326544ba82ff13191a062dd800901b2052c3408be88b77173c2dd4be9931615f44db4681893a1a041ee84bc8d03328c30e80d91a521dc40cd876f093a2fa43404d2d8bb60f2a152c2b5054921c6438887318bd314607284ff87ba026422f824106761dbc628870b09fd25be1718c128e43154432c4131976a0b3c34f86a1091204c225fc17d0c3a0b0c25f872105e91cf630b87398a3618da25fc2c30e721cf425f82cf091625bc21c406584f601923fbc20317f608023bec77d0fed2b260f88ac899270b14639c09907ba2dec3d6847b18571dbc25e4c0d818633325dbc18903752e7e3638a5c970314bc07e4ab78a2618da3fbc6750cee1dde34286568ed30c4464e472f8cba1a0a372c66d05211b864368c5f1405175e0598ab68ba3106420b82468b6b17442eb816680072714001898082d305a403140f38d4210ec07945018a0227222d8c61d02fd15f60948063053e18740be454d8aa21e6a280c66d056a0a421acc3811985002600484b5025a05d40a8430180ce31ca12cc48b02ca312c23e87348477118407082c50c7a25a40fd847d02310026004812d096a054416586c70a0208ec13c8358847719b415a82970c2e1ddc67542198c7a04620dcc30108e615f2032c5510892195a031c46909a1002611d8009025a12d40a88063118a231c3e588c3093a0fc425e876f176a1c2c5b588bd00ca08cc44c4065870212bc13c82c9055a11240c2818b1a9209840dc81bb0cae091401d851b00ee096431b406397021dcc291876f0e162ed423080e1055a0b24684806307e201945ed806704322dac492421980c201a403387f71236245c2398d1f06820fcc2ed8373064e193a032c7730a4603841568bdb05923424030806904ea15142a685551052193a031c2ad00c6324c4904063855a2f6c030806904ea15544ce40098476002446288c7116a230c24e860d07e230343e24009825a12d40a882cb04760ab4070846117021dbc3b887730dca) (ReplayFast.packedGroup 6 0x9722e3c1eb03ce07a456f45c18b8207bc56445c1959a07b45a245bb8cce1ad434842558c7a09522d8c66d0b0f0ad434945838b8618122bec2ab0605122624d83e70979108e3cb879d0e16122c25e818108f210cc1da43bd88260ee620b863685a70eec1dc843b171501461ee84230ede01441694133826a04cc21e843f090e12241de86d90d4510e61ee807107d61dbc21c45318ce61aa2186c27f061914062db8b04897f0b0c25f44ff81da13fa15dc59f05761a52139c6bd04e513fe13e8ca4897f0b3c5da8680887304d409984371a3505a638f86550a1a05a2211c70b176a2f7a1f5c6fd18a61b5c21983ba85a712f40c0847905a50f5e24e84bc86b30b0c197c3dd05bf1eb43b782de865711642114323874a334a179c45b12b90a4624e8322827b0f6409e424387b22ea20e6c07b0001060e2a1865082d3185c31b4155812a060a007c4470cb100260078009056a19b435985210d161a4a004c00f0012055417981550486003c33682b50a5200241488115065612bc36a8c91082e176c2ea81670b0d05560078009029605540b4827d095e32440e64155848616b4007866d056a00240a58291022a05a41c0835902aa282450783f11a4a01e20aac1550ede2e2419789cf08fa11ec10cc0e50431055616781551aaa1a7c35083f1091210fc47443598cda1b5415a82bd0ba20a5a134c3dd00e231aa121c00f001209a412182f384fa0ad416d81cd05e63242121c115056a19b4148824306570d645c483d705be289c4ee8a230c7a03944ab832a87af0afc16189e486b31dbc1ac897b0e2226da1acc76f00e20afc1618984848712bc36a82431a550b7e04c83dd12c6060423e8479086604cc5cc8cc884d3003c15a866d0012052c0b484af0daa34ac648824304fa0732121c5d114860a5a0b4c115056a19b4148816904fa09a43b78b891aa6281450489fd048611f423c85b703020b4e21b843884d309a442f81cd81da19b415a852905b60a640e6826684d31c2c5da80ed0cda0ad429483dd00e20af414c826704d22dac43781cc84d303b415e8267056a19b414c852910ce07360e6818f037e33aa0b4c169171228244fe8c93139d05a63b7815502d2280c38889cc82d30fc43858bb516d626520aaca0f0e22274208ac0d9085d014623e84bc801f0144146800e80a30024007805102aa04544b785ad096219cc64482d301da0b7c13e826904ce14c41068299023e05a41ac83f107ae0cac0c08b8908fa11e421b843914490d665158a2f09320462169c96f0b5a19cc1ac83f107d60cac0c08b8908fa11e421b82d3087302643af83b887d70fc42d683d78ede1c2c4da8099191604621acc9e71456039415f809907ba046409a847917450b4e1eb8d01144904560aa80090296003c02881151402177433986d50826281c24c8bff13a6039416941159a6e19cc04c83590b5a046408a847919c90d6660982bd022a01c43b742d38ce612c460982bd0daa112c69587b301260f341694155801e0554146c5dd12dd05560078673093a055408c822b195624fa0aac49d001e00240a580510ce604640aa835917fd0556004814b001e01440aa828d096219cc24e80e507d6177468f8d2b13da024c169c2d309790a36339849d02320a321f5c00f0ce600240a58051093a046415e86b106b31774146c9ff195601e20aac00f0ce600240a58051093a04644e689d1108a1b5420989cf12de0fc433986d5082e0e042588c89184608bc49c8cef0b3a307208cc09907ba258c25e82bd0ede1ac45da870b0b5a2f72028c73f001f00240a5800f00a200240a58995046a271a03cc22f1271014625a86d300a211dc0aa828d00f204644c187110ede2e244dd4119882634041ac86d50cb60b0c21c83eb01ca18f408c847d097a090450d43eb93ce275c22f83ea88731dbc388898286b3277c45683d6851b283408a876f0e22274c076827d14ce08cc4984115971204546808a0682ab11dc25a86d300f20a341c382c30cba055422c8b8905fe33ec3b7843f176a0b3c09a869f012616b44bd838106b20f2c1898d4d103a33bc0e28389037d055632e849d02aa10e4195824113c2285c6858b7a88731dbc388897c82ab1274511815513b90e1e06c857c851b0a345f4432f940a35541f88c2a851b127468089ed097a1dbc0dcc71112e905561f880e78e2230aa028c4b50da611dc028815500f303b413e871f0caa143403c80e682ab16ec2fd876f1a02045416181b8822b34dc62d89ee80a3014425a86d30e3e09f423b86550a1a03b442680e680f303b41974051893a2a8c32e8be901b234046a3400f801211dc03c800f0296014442680ed04fa045438f4079801201e4076800f08ee09f438f884d022b19542a480e78d96155a03cc00f0012052c03c80e702aa0a346a589650b820fdc1c0822b1032206c68e85490b1e0452146ca0307021704436415588261b8432d86d5136d04562e7860281cf039c6a58d4881cf12744ea80e509fe27c46808be880f3003c004814b0cba01e423b86e102aa352c161865d01ce2e2467e8437086a117c34e87c502ca04d4049811481cf0b0c32e876f01ce2ed4167871108b21a7c21c84bf0b5a04d415080931156253a0aac9eb070217040aa40798cba1b8469c400f8012052c00780510a02002413e80ed194a11dc0a5884d051a171c3a4807908ee))) (q (ReplayFast.packedGroup 6 0x7c01284d50152292c23b8ca7003e009426a80a91496320c01480170fca037c551801f004a02a4524882d094e1fd431e823d0e821fac19d845f08821bc436b876f18d211e4120423d8fea20b427684e70fe2177c28041f588be29fa079c7cb105a0f74188846101e607d455186b50cb60fac23484cb190a1c64064823d03021dbc20a82cf10ea2124143885a847b0ab411e44158ee6148c2bf80e3103d0fae0798017005220a41f581ff01ea037467786a319621cac3fc43eb905a0cec07984a707662a8c23083eb103e1dcc291876f01c61b4420a826d0822218a20ac0e304da1bc431e886e87d70ab462a41f581e611cc3a0871907d60c5420a8c8f08c220b41ee84ed09be2a8c35a81450cb606043b78773059e148c4078cef03e9203e064880f14fa2a7c11a884694fb260407f8866901f216407f886e87d703cc3a08315082a323c27684df196a07d62d18c9681e7007c01280a9105a0f7425a8017154603cc03b81f5196a0fac2068c15157d0fae230880f01320fac63a8a7d0b5a324403487fb10e621d424e89690f462122407c7eb0fbe01a454586cf04561fa20fac0090fc503ce551801f004a02a4230882d096a13b427387410bbe07d400481510fea1fc41568d3b0ede0b3c07982bd101e31ec553480f954600243fa8017062a10540148025003e125c32d822f153e1f7c68787e483eb13b45518741003e0094054882d002e0c5420a84df196a2afc04c83eb18ea203c64884970b462c0c4f5828f15fe07d45e88af8957f1fc4553c22f0fbd2a7e2db863d0d351d06200874093c316dc4f047d7838a0b8c33984f100522a7a3e9c7d50fa61f343eb876f059e2f52551c673096232221f5c0e101320f741f58d18953f091c14e4a8d906e16dc421430b828a0c2a2b5c56b185a32623fdc06900ce1fea533c459151928963ea806910e50b6641684ed09ce17842db85df08162db20edc2d90609058e0b181da943301cc2aa8c9494071af435749718d9a11c23e9cc5d097a1f3c1e683db0e821f4a4afc4050e81100e23786cd0805153613d854c8f3f09ec3cf486d8622318441d481388de19521d4c311062a0ea203ec6b900f91cee2568c908e3b12b42378ca68bab06dc2ea423d859a051411e4719896603d465347078926123c22a46ef88be1c62364c2ad05291a3e0708a188b0b16442c245d9836632fa1dbc33b06320dfc682871d076d164e64685928b7733f421a8a328b2711a4501439d8b6e1e2a152c6c30d1d06b64a3886d035a053c47381ad14ce251c49c814d144a24dc15f80e5073a22bc38388a5054a229c54883fd19f222a2152c6c905490e7649c86c5073a2514383893a873b039413682bf151e1d6c36886ed0dde148c5da87530e7634343c282f5015a02c423e8487053e16c42b8839d12be164c40a881312e217642dd495f92be2a420d6c1ad128d2a3e070871104da28aa533c947035a299c0a78939148632c2533c14f14c70b1c49c4a57828e239a521c27b0e4128c62a88a2f84f61962516c5230da10946098825094571bb4368438b86320e2a390c46f0d9a1c82169c3df05a503ce167870b0b6e0f7c0794a27833224e2169c2c3026716dc16980990265289611a89388f3f03d43cf457f88c615fa511c33b12c91d6e04c83d9067603843ad86d094370f645e2496d92da30a250cc46300d22f1250bc2cb0615284629f8658941f03240954217842e088a3a1c4690cb11c161a18ceb021a004c1bb468f88d23184319842f0e0a1944287874301b61a3a504c4610603038c1804a0398c218cc59c8a9e93ff051462442d7828a0b5c077488f91460394447496187ce309a297c52f01fd257e4b083fd12bd27f60e8879493d715c44f549f1807605ca4f7c03d184127b61a6807693d727ac0f881d7163d27ae56181d9157d04c6161813085a715643e386fd0dae02642db82d28ae711cc13d857287770cec1ec83ba93d30dfc65c49e7893212744dd49e58462249248dc2311235278e118891e93c32e2c64f45ab8b3e16aa4eac09313a927762aa89cc93ab0b840a045d98bb22ff24e8c4d90a5618dc32849cf8b3e30024e6c47306f109860b0815d04c1259616180e119cd258e5598b7506a22d824aec50b0b4125662578d2a8d630bac05386b1092a255e1e58453028105a613e847702d1243e39384ba91d3102c267840c822703b408948ad894632e2455c0af020114b6296835d110b11a419a488399962dda3c5c70b059e1e2c21d869a9103118417d487f859a0514183430985ae0c2243ec3fd152505de35d817690e30b845cd486d88de1b14264485f8d9a132242ac46f0993051c264484f8d7611c20e1c26d0385189608280c101b916ae33682b30d250bbe22f833b0b5507e6285865283630c3c0d841e3964a0bbc1788b2080171074312800a83c32c1c0568ac483b707840ed81f903c62b1a07fc26d01fd1b4623186d0909b0b5c61b484581b2052c61944a18c7a128240cc5e90bda2de23cec0110f3915f6165857c8f3b021c3fb475f97da2fe4288837688ff0dfc1e8857508fe12f23a4c5eb0bd22d9a370c38107ee33fa36ac1450572049a2e3c3dd07ad17062e385c08d97295c52c84968d6b12cc64446a384f6299a345c70b059e0b4a333c5cb0cce2fca340c46f0989158e2b385630531180e23b86548bf7321431b45d58076) (q (ReplayFast.packedGroup 6 0x1774358411387b22f1a079c66d00530acc6204025804a044c3f14025804a209c0cc80f2804b00941128842804b03cc2568029105a0484012822319222222111c4ad1906257c201873b0faa21e45118872804b1974161869901e600a438e80df022620b4012801f0152026409a85590f8e1a7c16d8b0d0d9a2a32090c2d3105900a6079882d002e00a4012801f0242088c428822505a62162099c3df026508960bb80f28447088c35f88588447100c425895f10921b3419d896508e21f32090c0f302ee03cc4168223044a048441d42258e761f5413682350eb622244af88728447210c5ea87c502ca0afc072882d013204d2079c0f31065044e0798833028e044c11a8bad106d044e0898199032a219c0a3822f196a24e20cac46f10bd044e0798865028a03cc08982cd02ea13b427385df0d9e27fa089c2cd042a0654408822f110e0ab4089419589ce007c2be823d198103ce079882d004a007c0ca80a9055e0b6418482230b5a20b41ee82250d722e9c15e84390fda1fcc62187750b8d08962d6882d07ba01443f687f30fea197412d422387ba088c3f983eb111a1104112886b05860b7a111c30b04461fd41f5c6b90a61088e1f5849d07ba0cbc1eb87710ea6088a220c3dd057a0b7a1f5c73f10f5088e15e89e904460fac15f873f1036343c42c43eb927232ac43742238d82088c0e2881a8617127418483dd0cba0c2c16f83d716f60af4161876f0ee21c2c3a983eb173a307c4f4880b10121f6c49c43eb87ba0b7c161884b0d6e2172185c4ed09be1fb418587df0b5215ec0488ab886130f7404c87ed0fe61cfc24d87f50cba0c2412d85ad06161f7c4f4857b01221d5457987b70d9e30c43f4425b89360dfc62b878b0d361dbc21a825a861302643f983dd09da137c2d483090617071400b8029004a007c68782230fca0af45fa87c50916171a184c5f70bea02b457642d9855e007c01280a9105a005c26f86c305b2026415a8c9118e22f4452087de85b31b0c5288c90855f20b4157830905b212d4205801f004a02a441683dd149a324216cc2af096a102c00f8025015220b41ee84ed09be168416c867306122c4418587f110ee126c08c430b87ba0c2c16f8051057a338a185c7ed0aea1fca184c0990fe208d43f442d989be13b42d084b50816007c01280a9105a0f741f584790da61d5c58a80990fe10abe25a840b003e0094054882d09da139c15781750bbe0b6404c87ed0fe21fd40d387f285b3137c27685a107ba2c4458988170bce1fc444588890cba2dec6878980855f1b1c25a840b003e0094054882d07ba05d415780990fe20b643fa42af87ba2c520cac0f3105a0654220847f06120c2c33682cd055e0a6414b84f10052091c07a875d04f21bfa185c88d10f222241bf849b18b208bc32d8955128d0c260ca84a710f205240ca84a70faa1b3c166882d07ba126c25c876f0e160c2c42b896106121ff2253c2cd09e200a433682af052e1f74123447f81e60654259847f192221aa23fc4b3192203cc2208195105a0f7425a888d10f2126c25e876f0e160b3c23c830b10ae0a1c32d82e1045632a44a34479911a1b4c16c8888888306540ba807d0f7a222411a886a81d312cc23b80e9194d065633c84df09da06542d084b5081620b41ee8441042a2cb464d84790fae1b4c598447985562c9c33d857d1662190c5974441828a11040ca849d105a217443381a708fe21bc048867305d63502220c67909da065425a840b105a0f7427382ed0b8e1dc43a9819b0882303c23c85df0da62a345b64479995608d440a44418cf221dc1f58cab045e20321f5c8770da60b6443d4195849e209c33c882d093a0f7403e84bd0ede1c2c18587730a461dc43a982cf06220c4c22089e907d61f4c230819510b2038c13689610da204043ff887500c2154420ac47306ed06561ee849d097a1dc43a989e906fe1dbc167870b06220c4c273801f0cba2f543c588090b5a07141708223043e024c0ca84cd19c21544424843d087611cc440837700c20bc425b43eb80fa20b41ee84e7003e03a44ea84cd188616b4170841517aa20241f58848888321ec5ea884a882b139c00f881b10ea0fae0e28b8f032a087a185c4b3105a0f7425a801709e2137c00f87190eba320c23484730c6e024c204807700ca00043fd87d1099a1f3a184c27f0615093e15681450225089611286cf09ce007c15687bb0fba08f613f8194834f126c63c41138d9e0c22079c0f30226002426a87e28227135441683dd002e00a4012801f047a026408987e5082a1fac1f5845f08821fc43c487f3093a096c3b782cf0e7e1fd40d38bd5049e1fa2220c45f1a761dbc38582cf08822a8c3fa44418c7a278220ac82d047a026426a874114321fc411987d887d720b411e809909aa0f7425a87eb081a0fac39f87f487d7117c0148017003e009408987e50c7a069c12787e905820bec64387f2849f1b3c50b41a785020a0c3f482310fb1044e23b801709be320c13e80ed0eda1a8c16d811314aa29641b787d914b62fe40d38a52847b007c01284d5015220b45258c83047a2a8c12788591496320c1ee82df160e014416185b7108e1b3c4c0424f847a007c01284d50152292c641882d07ba2c0425a84e707d6103450c819515f60b7c16282bf049e21bc1408afc87d72c1c1ee86cf05be0b1415f886e847b) (ReplayFast.packedGroup 6 0xff436d846f099211c4081828f119a224c4688c1f0eb21d4c158822512710a3e03c868107fa1b6c238822b051e0b0c15888a50f8622a2147c07908de132423888908207225c46a88d911be0b0c19d8ce704621ba4521889e81ef1fc407b80790862040c0e9c2b11272169c2bc8cdc82071fcc07bc10301ee0ac46a44103820603de03c868107fa1b6c21884ad056224e40488a45051e2b7407b856b03a62b3a07bc98701ee26323c7c78f14f51fee118892283872a8453d83951561040e03c846f09920ac403c86db01f20a7c3fd865d038608ac47382c3126e290c16d807b1222040c54e47fb845606b23f8c43100f21fc423888ba8fe31fc403c843108de262434084c90ffe0ff43fd47ff932e23e41ec89a28fe301e421889890db61fc23fdc4310fe308d44d447c38676307c67386d7087e1f0c51940f792720244034831914f603dc574426581da09f4132443180f211c40cc8431116e08d42188403118510c603c846f0d020fd43fd84310ed6261c47a83d9131510c611a87f087b31d6c21883d88ffb02b458c47f188060ac43f889908ff701e442a47f98d76271a0e3c1c707111ad611a88c28b67176c6264053809e014c5d7426f939609bc49544d78b66135a03cc0790ff21b340cc899080f306643fc82b100f10a3e14786b48fe70ac43f947f985621b343f9c2350fe308ac4a241e585c6079205ac4a90c7a2e945ea40b1816202d453b43938bba00940af83928fcb1ccc30d85888fbf00ec5fc47db88d218b4328445388a614d20fcc51303f1103e1a6840e8e9b013c3a647d9977a1a4a062c0c508a91f5e08480dc8a67104c2994409868e10221c9c2110725191632284548fab13944e8413d827a02646a247d3946a05023e8c0f104c91e9605487a500aa02a2087c13b02a10436087810d02551f3e460826d12fd1b2636489550cea184a0b4ccf302d11f3621d896480d72334035889a860f0b4413c83068f2b187440945a588d214fa0f4c06908c61ca429187948177145405d417383d22c6a05dc0bb0b4904464f88173007e04422bcc7cd0aee15e44fc47cd941a15ec4fb47bb99ee26222d2cbe30b49086616282188f6f01a403389288f2b2aa42bf44ab89562512367c6cf06091c160848d3c8d63062423c468f8f2a1bf22e5c4c3000117162cb8d14801700d400541f182b61ac20f5c1f103d51076189841c853b19cc14e45bf8b8a16fc2e5802509ed027623a87048137027404d452d89b214b21ecc3d90d1d085e0eb8d23042d1ece1c286708f2b1b5c1e7478f815a2a023c4c067000115ae3ca856a8eeb02ec64c476d815a2c321e7c37f079d107626f84f108391bd618983150de90e4e1c986aa8eaf0c941d8475587ce039a10bc1d7042d0f3e1e78a9684e3019c13881008aaf1874328453f8826340c5f2453d8a7e182222dc15d02be08721dbc45b079e0eda1f0c47519e10d4e13e80ed0aad0a261f0835284c70a241458262883b075c18a853d00490bbe20e82ee8e87153c239877e8e83302c4d0455d8cb6157217ac26d05e90c9e29283b1075a0c9c5c6473b87ea1eca395c23112411c76170895282d303b413e816904c514962ce8524853b0b9414e471981c62f620d0c1a119f903ce33c80f30359045e075811683b71af40ed4713892a2552295c52b0cb10b362db82cc8c0709f430146ff892a0eaa37ac3cb00491bc62008cd88db3162c0e4820285eb0b0423082f50db2070a05bc461050e09b407187c10f8a148c2458101016e060236cc47b182d1b0667a86bf086628da35fccf517ce0e6235ac08b092d0e4627784e10721186625982470ba2186424b46b182be30bc10088028c5f059c34b45c388c2243a24fc66d053511e60eb821e87870c4c18a83c30049111e223865083df127c23c41d98cd218bc34841d78b9e00942e141d583b207bc0eb81d483df07645a881ed15b507660f781f103b22b5234dc4771422059c30145f7847624922fac79512da132a2ecc1d303d22b722ebcb4f166e07645a145b9959e075c59f45938a7e059a2bec62b0c6215442c14295816e02bc2eb41bd852a06f414c41f796fe038454141e58ce60a720efc2cf091616ea0eec1dd03be2cec0f28aca83bf07dc0ef8ad683bb2b8c5a481dd16a50d5623187290a462efc1aa456f89b231f22afc3bd0ca10d76287835d110a1152299c46908a914c632e8b7a89a7009426985de872719bc1c986ae8a0f11a428386350ca114260b6867c8a0f143c28684ca8a0318d466f44e78a3617ea266cb65004912f61708c06833f0d9407b404b833e012a25bca6f0cf629c20b5c50702d509760da825c866f00f419b44a7869a01ea222c443088907560ea8ade83d707640f58ac68943341c265447f8826125a23cc45b0de9070625f876e80e711d403981a28093157c0248bd703810a4e14984968883308c5fe443980d22a8211ec4630f1d00de01b823c844b128c11243eb8d86164a089c46302250eee24d896086970ab443f430d8d9e0c3218fc49b14cd0c2e01d85d88117022c2b7409b8b72026a184c4631645064e13081928607118429942df894634fa16cc0e509410b4e2308712859b1a6c36c83ba8567136427285450e8618da13bc14b04ee0c0a0c8c19104cd0abe33a8bf684b706d465f423d8a120c7c022400b8a0a002a112c3d513d1088e1a6834a8243))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc14881850c9e1a14229411d927202ec0d680f7196208ec49b8035128211a464e84d1047e0c5c0648047127503de49c88a10176025401a8941035a328c06c81150c3a251c49e817c812b025447380f7128e025401a8941035a12d408a8b9f02a103de0d686990cf2127432e811d1272052c091861d001203dc2308c4b0bb206843b8829f03361f74255867c81ef06b424e865d114e0ab41f3848901ce1dc4451819b0fba03dc33e4123806a250423484d1023e032464e83110bea047449c814b035a127434c88a11006118434d85d900ce0abc12a8910823b06b404a8035128212d4176838702a102ee4738095812a00d44a088a10286048a04ac095006a25044018097828a213401282d6812b00d44a08095128e18cc63084b3082629745ca866d0d8602ea04ac939035a118467e876f059e2f542e48936808f0fb40f483b2806b025401a8215008e15a449c81ad08b2126425d876f059e025c4518bd50869025e04a8035042a176a023c4d5006b239c0d68459093215a449c84bb0ee21d841288095006a19743328663128e1eac064817f0842187418785050a421b0c4008623128a135c3d04035835a116424c8969126e00d42b48939058606b422c849909761dbc167869d0c7218ec25f80930ee2066c12885ad012a20140238097053e0ad419089470c421a0c0ab82db0f462c74488826301da1c3a04bc569008e025a04dc2af08921dda04bc939012a0b6c0f140478ad224e413d8cb0806b15a449c82c3035a116424c84bb0ede0b3c34e86390c7610ec0bc811b023a1dcc394877103361d8425f8251012a0cac20f80c9006a1eac4a3867d1002156c281830f08b21e9c04d8767008e1e442de85e50bc614241ab81b0812b15a449c81ad08b2126425d876f0b7217ac04a8217012e094425f85ad04fa13fc23b86571812024c37a81ad00120ad45ca856f0a16193a148c2db0322193a10bc1ad08b2126425d87710ec2187419580c919d602560d68569127217ac2dc8459093212ec3b78699096a025404b8251097e16b404986f504fa11dc30182af05b6195c3698549042d025e2dc814311cd02564a385b90286187447381ad08b2126425d87710ec2107c32e819b0cfa140c187832b006a15a449c876f0586094425f829105f6156c04a8097023618ec31c88010f4d17ae2dc81430d3206b422c84990bb2239a2dcc8a10b72176e0d68569127224dc22c849909761dcc291876f059e1bcc160863d033a1a822dcc5b90ad224e42e4c79f196116e60d68569096a05422b4c41b05da172415681268a13116424c8508886b319c4a341ad928606b451342a78bb61cea0d6c943054e10d4163846f12e21b342018a9307fa1b6c0d68a31196106b6161812d035a223c45388a919f222920d6c1ad129a253c511894a835b06b432e826d0e222dec37680930e3601e403084cf92e603ea21ac94314ae250c182c079024d0a9e4a4817712850956164827905de1a14476419d88c229fc071826d05ea095408082a70e1a0672168c3dd08c21a2c3c64033805e00cc016427584ea09da15bc35f06d21152155c74916ea17c45b6427796c617ac2f78b7084eb17a42f88b6883cf2b040f38abc843b0f4c19985b70f2e17ca0c6c545031907fe2a28bb683b726cc674899c829f053c3638304831711ec10c414f8d92062c15582b7029e32f20c5c2ab03fe076c0c5890283b70aac0ff818b03b623fa0e6c0f9032e019c0e641db8556062c0ff87e3043a0aac24e846109761dc40cd86c905a20984654865b03b50876155818b03fe0adc16882771121076e16882b70d92071465482030d8215c4224877c8317062c2dc89c083171b2415b82ab05a21b3c2d082ab0b721ba40ed86c9056e0b441308cbd0e8e03e40e28713187e32a467786c104060804690824501921a8c0c2818b0ae200fc3128cc1043a16b4049843516fa09d431f87690ad110d626783250aaa187462380610cba03843ab867d08fa04bc37d85590a461f1c21a47578f5e1ee4167805d086b2e5c21a80fc8dd316e437445278c76149c5cb45b985560adc36482c90d6a16e42d0c1c505de080c360820102e21682374c75705560adc3744757829623020edc9c3056e076a38dc78f015e02cc55d45098aea142462741178a8a1962036c06d022d1bde20087568a4f149c36e43058d920c120edc6c903b51ba63648cbc8307060c2c445d1970e0c02062c5d101891b2613c82aa8d8304a43fb803f04010aae16582ab038a1b2235fc06701711836579867b15ed0b4e65b82d28a770394162853b0c191ad60048cb48353118407081a918951a6e23080e11702312a0f4c1e90ee515862b085de8cef271c3888980888311044d945d9926e25a44a445b985561b3a182c2cb0609169e2a9837685bb0b74684439d8e36262a182c2ab06090cce1e9839c833f0ccc0cf40bf84fa02fa20ec4f5083915fe24d86c088b70f5435f421788b6085a2bec6c30af915e601187b28ad71b0c34d455f8886157a218c0a7004a3012177c67717810ba62ec85b883bf1ebc0ef87b8851f12642bb8d2f1711068624e81a083a701a4177857e82db12240b6848907ce1dc43a98c0e82070ba437b407982ee01e207bc575115d01e60cc82b501ee1fc4081828f00f210c40e9428f80f211c435a410380f211c408188d7045622ca081c0790d02) (ReplayFast.packedGroup 6 0x26fc35d846f033213244c8890105c6013a0a4c0c9045603de677800c818b000c4df80c50d8a2712062c003137e1fe446189910d32197416d89c7130219dc1368b7b0dda30e2027c04f0137000c18289be809f000c4df814d01ee271c06289c50456003404d8cef11860b0c00189bf019205244d98ce9133a01a45478a9d130201ec5be804f0d4505261618003137e02640898d45133a15643b587c713521f34519414580f204a204dc0c501ee000c4df814d1186271c04d863f0c86130c115800d00f208c461f8921047205144c0826d05b105166548495187e16844768cef0e7a10a41d5409b845600346778017000626fc03c883504620714177892101362f3a062c003137e1b142d880c50a261482062c01701ee271c1618003137e053446180e100f220d4290868908de1a043158633079a26e422e82970ac613dc06286ed0f5a26cc5a081ce818b000c4df846f095a09c4490811704d609ec06286d10686267209fcca9001903de3398ca901ed04660018199137d0456001801f137d000e08c8991027e271c0018901022a230c23082e1028a260416082f501c602dc31e826d053e11ec32d84bb052e13ec3b741458006240408c89910f3e1caa09fc119132208ac0914119822a000c48081190daa271208cc0031202214c0a288c308c233f43b78773059e148c504892102321af44e38bf5057a0ab466a41199186000c480885308c233f43b985231412248413f834a822b13544808003802e000c156814f05da20d408a89c7023226040ab8279137211a42fa81491242095412282c90f0d046611d813e822b05d4001c115000626e208ac991022a271424e81630232271a0b1c49d096a0d644d9822b001a1ad44d483e70912039c3b78981097e04c416d80930b5a05e208ac12d096a04540a88c66800711644c884b50006271467e876f02c6271c33b835904a212fc4d9822b0b5a024c00682db0d6a05e61e38ca882c7126408cc6730231000e00b8991106a19e40b180030d660afc29082690c5618c422041639322271c4588981195a03da0abc9910b5e005c41a8991055a09e4164841b05de052449087870136091439e8254829326440a78227001904fe461813f138a055c4c8831b0292271c4808b9f116226e20abc017106a135448082bf02ae271c08a89b904d226cc3598bfd0b6a14820abc4d5120222c408a89b8827f230c24e8163132204fc4e384d50c7a0b0448082fb02ae22c422f83e71372267468089a882c705244808175138e0bfc42289b882af04fc07389c6827f19cc46184d51202213c4df849d02330a3408c89b2823b0ac407bc22b001903a6158800c812b038413688ab1a1901de1d980690e4d00963fe8af6803f051c1824017802e20cc08e887d0049005e08e841d023a05f407b809510b60fb40ab806902f2127425a80e9002e007c03b8025062205443f48a85150e1a6c1fb80c9190a320204ac13f01ee12d40748017003e04740be807702ae058c04a841d02a2335c3f5409582ae11840bc813f19fa058c3bd86e7023a05f407b80e9083a009418a83130bf2024c25a8017003e01dc18881510fd601a41f680950c5202e454287ed0bfe0e54544413f82f203dc551849d023a05f40ab8025062a0c4c43a886f00d20fb409f876f176a05fc2fc8093083a1fd40d482f11a8905fe07b8aa3023a05f443a8157096a03a400b801f00ee06b466b417982f212d408e817f01d2005c00f817d00ee055c01283110362318433386c318fe10e443a41b181d2005c00f811d02fa01dc0ab80f709e213d426f888d10e61ae42df8cd70dea043c357417f804a0c4418988eb049222320bcc0e9002e007c08e817d00ee0094188817911d60fdc4398a2507860ea41f6871482f321b44158179023a05fc20e87ee82ff055c25a80e9002e007c08e817d00ee03dc188817f00d20c6454281ad883a05420bfc11d105205f601283110e8505e60ab80f702c61334435416388c20b0c12c81fb0f8a1a7c2d683c30dea0f3404981c10301055e07487ca823b03dc4138235106d03de0a7801709be04741568bd101ed0476266814f09da137c2d480950b4503a6551884306222cf40ab811d01d200942578c83060a20cc41d881f105e0bfc3f1415798ce04760a1814b004a12bc641814d06222cf4266811d106620ec40f882f10561f8c41388b102da210c091ccab0019047626684ed09be053464b8025062a0c441d583f70b4620cc35a87e281ef170400640bb83aa080c0064095804a0fdc2e783c2806b08140b1800d806a252405d81ad001a0ad44a3849d0ce6025447340bb817601f400682ad14c5026e13d809a801b003407b84d5114103de00688a111ce06b405d8cf312821264339809582320a3449f400d812a03dc49c80bb01f2047400686bd060d047604a80f7127202ec65d82d50d7a11a413c8a0304e6141c29582610ba6134a07bc0bb012a1734163409581760b8c0d684b5012a03e407b8151127224dc2308701128e33f43b98523141e03fa07bc0bb0f7a24dc0d68461012a24e44a38cfd0ee6148c4b980fe817700d44a440958e4a00d604a80f7006a250442288a0812b02ec0d6823b01ee025449b82790d1903de05d8035128206b449c82c301ee08ec0fd82590f8a1a7c4018807126e16b4658827b023a187431a87170c5a251c0be829f05b6)) (q (ReplayFast.packedGroup 6 0x9ac14f85ad0c0a15c402e85570cf9017623180690f5e1ee43da82cf00ba1d3c1aa8bd501f60e2c18b80c9190a242214fc33b06fe2f243c5843f145502d603d8231147602d4471429994620a5611888e085171b3436d813508de21f432e847108060a64145829501262dec46482311462227214cc195080623e214ac65d05860a2c46d809916f62c3416d88c885172a3c1ec89d9146208c449942418b82081a114c02305322f3c10ac675030a07fc23c81d502e200d202bc16500ae055a09ac19508061b34238887d11ee22e416180e11332026409a86fd0ab21b5c3e3899719ea10ec51941ff89ca136435841ed84b20ec20f3c259040d01ae3db806a83a72a6455a867b156102c614a80b1000102f605e8128838b2df4094417383ce07b40b941a18a822eea08ec1d9076103a60588295000d032e0ff816681630a5405840bf94ea17a453940978d8628c2042c51906d60ef415b4079810a01e4156811d131d0216156811d0196265415a8993010a0bf404b81d2810b0ab408e82b51326127404282410912312c5c48987131222dc680898c810b047415680e9056a264c24e80cb132a0a7c3b787710e22066c4ba872f010a0b6c2bd85770c3a2624001800900ca27ac48a828b017e22dc03387650d35032e39f8003023a0ab407482b5132615dc24e8821104a0a7c4b7828d0b5a262c1ed83d708461dbc3b885f30e16066c11486830cfe1214330865f09fa327c1da833f0195047e26a88b7048212e44c383dd073903be01181c4812f008c04b84d5116e118414f865d0342187410a897514fe0af408f80ee842b187410a811f823e018a172c79f05fd0a3e1188898845b116423088be83a70bf418380e9045a08ac15681d3132a0b945d386b905f5074e15a82ad09aa264c32e89750c7a22dc0718821104a126422c8411094a0a7c5c4828f03421dbc3b887730006187c31082cf0336148c5cb85270e5e0c042d6855b0f0215c42bd89150f2626242de86f103a6261a116c29f12fa0ab426a80e9131a22fc17a89bd05ca08b2183c0e905fa03d411582ad0d460bfe1138914845b08b45d386b900050bf6156811d11e90bee117800285ef19b415a829884ef07ac1d7427585c230f20f8c2750bda09da0c1c21103e1013e362804e801b060c00641c7838e003200bc01700190bc661f800c83a31b04006411183a204420a7c14f0019080e101800c85d3343c00641eb83d60032171c71d00190b76622800c85af1b6400641d583aa003216ac5c500190b264e7800c858f16ac00642bb996a003215cc6e100190ac63ce800c854b3304006429d8576003214bcd4b00190a46690800c805300a4006428794c2003213ccc7b001909ce0e88c2c817b074405e426997360032131cb9d001905760ae800c84c3162c006416f82de00320fec1fd001907260e4800c84b3165c006425583a216a2103c207001909462ce800c8497166c006417182e20032124c59100190806100800c8397072c006423f9a6200320ecc59f0019060e33486890305013e5c1846500f210bc3198c6103b2013c34b80410cd60e9c6108183085508ee656800c843f33b4006421790e20032102c45f1171005e00b83268307005c0c140a5802e0292101c0170fc907ee00b87d083e3005c3e941ef802e15e20f5c0170a4907a600b862e83cb005c2c941e3802e15aa0efc0170af9077600b8c0683b7005c25e41d5802e16120e7c0170e45071600b82a48383005c51a41bf802e160a0d8c017073d06b600b86708327005c65740f1802e03c20bfc0170d0903be00b80ee82fb005c6114179802e1cca0bac017037d059e00b816682cb005c1bd4163802e2eaa0aec0170b11055e00b84f68057005c0154149838a003202ac01708a2113402a8bb1005504f627585fa8137046404d83d507ba288208cc3df07d20fc450e409b94520f9c50f404f80f21a42013c5950019008e0118823004e026c41f4027804e013c41c81190fc2057c0ad82c303e2077c24e829f05621cbc0f5800c8233013c41c802702be058414e84d5107e1f2432e846119fa1dbc1678287103a047416e41158d6a0032062c2350005026e0af816103c9013e15a809a804f20c403c81f08047013c06282f7029e0ae40af815d00460e4410f4023802e13bc013804f018a0bf400a802309c213cc17b8193029e00340af815b02c2175c59a81dd04962072062c15b029e00340af82e8813719b4294404f829e00340af815b185d000e00181151201000e00189bf009e230c0a6809a809f04f408c8991009e03e40a480c4827b04644c880e1000626fc0ab89c705861a041e68163138a05d409e899d19d205944d98433013208ac3d68d45001a1bb437d82710a7224842b9898112a209b4375413d82ea000c4df846f023226440708157138e0b0c231817913522d0409e89b282f301a40b189c5000626fc34083cd01c205e437c86fb0ec21ca429183090da226e4135879503dd05e60b189c50232264400189bf0d020f340ab89c705861cd42908a5d0b6211f4243861d137215c418c876303dd05d608c8991009e055c0ba89c682c704644c8804f02ae271c0b181758c7a0b6c4c04165823226440708003137e055c4e382c319d21dac4d98ce71351058e0ab89c7023226440278003137e0b0c51987c502ca0b6c6a2898101322a3c0ed41578006) (q (ReplayFast.packedGroup 6 0x1ce017876f097e04c404985ad05d1011e049875c806700cc135802f01ea01e411582e70eba1e7c133820b03a100ce0178c65005e03d426a84b30052008c3ae80a3013e011c22f8461045a22e40c980c70065011e017879f123600bc3cf84d5051e00a41ee81810ee6148c3b7870b005e1d74049879f046201cc034891708e6153c030802907ba08ac059804701022462039c079099d01961738023043e052410a81c4808f00a403c825903ce100409481ed0dee02ec064803f062e2fb40938a390de20024312814111f900be0238029005e01cc04e897912fa2e243b887610b9e01944bb84730a9e1dfc1fd81a3066e181a032c07912e60bca023c0290e7e01940178073013a25e41f38983045625f45c4876f130a19740238079004625ec1ac878b11e616b417082e3054a05940c4817a813b08ac14b408f84560ae2039c73f005200bc04780af09aa027422f8459137a23f44cd83590462153c20089af00e6247204ec0af09aa023c39f802900ca00bc4f3822b057202740cf40af80ca02da047c73f0052019401789e7011e08b405789c904560272057c065005200bc4f3873f011e08b425d87730a461dbc1678bd5137a231c0ea89ad04da038c18084730a9e1d14492806111e226dc03087710ea61dbc38580af0166116a047c73f005200bc26a80ff137a26b4482819f08b22e24115876f0ee21dcc1188bb50ea6148c492808f07c21d0207fc4d5005201940aa81bf034100be03281cf005e02de05b80c901f902de014873f033a272446280b708c203fc23d8966833b00a439f819d118e2f543e2848b0b8e122411588bd057222ea0cec4610a5e350a017c0fd019200ba07ec079025100be03289830052073c45a8d430ee6148c39f898508c211a40ce802f00f203540ed80fd04e2018448988f1045625ec1ac88f305c2052411441db8046076a0cec079004607540ce8977116a117c1d980690ee6148c09480c901aa036c07e81db81be076c61d419d833a267c462826d01c608f20eac98513922684463849d04da1c620e7c07919e506fe388876f09120ecc4cb822b02290686479890311ee0b040fa419f930a24144db82bf065d0556014862709aa05544d58755120505560148bd50f8a122c2e384890462268c1f08918808f00a439f806502aa0ca431a8ca300c632740648317033e06840ce8977008e22d20d0c9a1008e231a0cec2c10339067e4cf80471189067631e8a7f110208120aac0290e7e01940aa845f08b208b44cd89bd12fa26ec26a82c10cba23f41978b7b194226ba0aac06509ba05540cf819d0e7208ac03c8206833f055428e809580f20902047c841107a02543c28d0d011e04544d6409d89761dcc291876f059e1bcc04e896917aa1354481419d80ca00a44f384bb02aa1dbc16785490a3e08ac0b887fb0e7e05ec5ea89e482f708c44894155845609220a0c2130422050204ec63d058229fc350819d1189019603c80230d86019426c84db0b1a07a2032c6c3004601e401484b505da14843158613093e30f409382750d8616c42c0852103ca059c31586e502a2075c10480650c1214d404e8408805308ac014406588ee1b0c0f18a1109b613ac05a40298052055447f873f138601e401181c7138219740e7806512fe2dec0498099029226c42e7822102f6062412b8201047205c40b14065839e01940e7855104f623b40b8854d0076008c03c81c702aa00a417681bf0e72075c0cf81d503fa068463b8129068603645be41bf830a09ec316861704ca07ec0a88c250255067e0e7855104f623b40b8802300f2071c2a6802902aa0bb40df873903ae1904303821f05aa067c59e8151024d073e01489e282ab00a40aa89e2838f1b0c01386970d2618c4315866b03ca06fa0e2c14903a10556115802909aa230439f89c300f2008c3cf897f0f9e038c31e82c102aa27045ea87c10a72094c170823905e10556361802703be1a5a014c1950e7e00a4482897108de21f454986cd118e26dc20283d9134102f605e81f2819b01340e2408f890e046c066808f063a2e12066c1550199058667e85bb086e2a5209ec45f051104d626d813c81f713a40ff40a18142071a079cc2f0401025e0b0861702ad02061e8857e80f7092c101405d8d1e3512014c0810d9a1b6c0ca88f701021b34238819511220174040807b0052025a05ac1cf02f21a4a04bc19508de025c479402980d2118c071826d020208ac376855d0051017602e8081032a240a040c0b5010201ec02e86cd0db611c4201887d1486232c4ef89d71446276a040c2c300ba1b3436d8471080603940408457086613141fe80b501e6237467388de81e72a3c50989651429020604080b5845603ca040c0e50102017436686db08e221f405a88d90676237a05aca8f133d0206040848309020862040c4a90c7a1b74040407b80f61b34238828e80f7065414a823110fa246c36686db08de0f6448b405d8d9a1b6c238887d026a0a2c02e82c30f8602d40348a8f01f601ec1188a9d05b6249a07dc6cd0db604d402e80b5151e0a2c16187c310fa290c4bd40b58d9a1b6c09a828b00ba0b0c3e1887d08e222f202ec6cd032a11c444886cd0db604d4237887d032a0a6402e8907058209b45fa80e3145a1f0202ec6cd08e2065436d846f053204d423180690516128c54983cd0cba0cec05a85510e42) (ReplayFast.packedGroup 6 0x2ee03c80ba806b01e401a40ff869a344a07dc50d012d03ce011815681cf17b404f40e58be2027a06fc0790d2903360d987de819720645ba85e716e5031e01f825c817b139426e8179047d02e611a809e816f084c38d40b581ce11f40c540af8426060a051cbed0aaa2f2a04fc0090005027603c8ae0813719742ba821c8133181c0f88002811f190c35582110d51022e0d58d06801b1a5c006869081030b740ec8bbc80fb0534182407388261064666405d8926146c1de86430d25005e03c801700ba104c5f5849100e601f404081d907590206139812880fb005c02e84130a3a0ee2039c0170826017428e84170c6e104c02e8beb06ca01cc0ad89fd17da0b5c065407380ba010c2098beb0a3a124c22584430616096c1bc83bd0c860e9c349401780e6005a03bc5ed0be229ba039c05d0086104c20c81270fae04a200bc4430cae01741b1841317d6056c20b89fd17da151c00b407180e208c41198a0480e324bc11a893480bb03f42258443007e017420c8413007e0374035c10700cb01e4093405d86ee15543af4051829e011e00482fa806701e4079402f81361b2a014c5670a2e0952004c009033200a400482810012053c017802900f2052c1868110805f00a4004814f00f2052c0b94029801201e4014827f05961b3a014c02f0012053c014873f044e247c48988e10bee2262017c24f001100a635b8009805201444c48403131e01e4017800911e900be01480511312100c4c780331326127403c84d5023e22dc3b984610a4601744ba80e317b600a426a88b700a22624201898f0066264c24e811f0ee6148c02e89751412245401786b9132a1dbc167804700f20b8417784b300460184034898708021bc44ee87830b1e0d0c1d281ac80bb00a4028898905ca0a5a028c029005e0144366898e80a300a424487710ea6014447a805d0052135445b8975077624541f3802f05c201942e780a712ae098c361837d01220b7c4c9406580f20b8417784b3071e00a4011898b00ca264c11282e30292125410080fb02e206b2032c4b30cda0bdc61e8c350116186202ec02900a223d426a88b709121dec37387710ea61dbc385849b07ce0e3c03c8c6505ce1d744c58093013e0f3c3d8898706720194177822501220e344c980b907321afc3368061062e245422285a680a300a4035897500a2017404985cf05d21e8c17f406b8052014424d83e701ce0a344ca405d805e1b0c014899309121dc43a9876f07ce01c4456806b02460b6c02e40718052014424487730e521dbc5da8079090e0df40fb812f0fce22dc21e80e5130e33cc4ba898d063e04f413e861d0a6e08da035c0510b9e12243b887530ede0f9c0148079115a048c0a482a5132a1c444ba818503a1014609684890ee21d4c3b7802900f2262c02885ad0066264c112812300e601760dc899480671b0c017c02900f2008c017898f08060654238898911ea1b6c45b898701c201a41f184630066262c04c8a1b0eb6044c1db805d0a6e09ac064898d057a1f6c2378a110a020bbc0ab40338db611c41fe85cf00020334477402f805200bc17c8994805f00a40178993093a00cc47a807900d6262c1ee805107ae039c2d6877112ea1d4c039822513120026004812680d700a403583ed07ce261c5f0898880d700a401988f5005e264c24e865d00d601c4162897507ae1dc43a9807d131201dc3f3837d092a22b409f407d80120fdc59840778052261c4c9849d11ea01e403b807d19e6049445b80c900d21a6a03ec079131a0cc43dd8b2a80ef12d403c816902a101c60148993093a23d425a8079165200240a8898907ce039c0b4897480d700a415e82db065e25d44c580e716f6173c1e683ed01260d9c4c34033805200bc4c980710066127408f87710336135445b807900d615c42fe867d0c3a194c135807d130e25cc03b407d8bfa11cc328406b805200bc4c9849d023e1dcc29187290ede0b3c26a88b708c201f44ca80470c0a14dc2a8854f122a261c03583010dde25d4632898a808f00a402340718052196c32e86ad132900ce014802f1326127408f876f059e135445b802900fa26540198609008f16b42e78b97131618f4168804712e900ce01485510a9e24544c383ed039900be0178079004600cc3158631016a075c29e40338d2e009c2c680bc805f00a4011807907d626341e6812901922fc43d44029845600a403c8023038d00a601980710052027447c4029806601c4481802902da020401785cf05b60a940c28294810300a4244876f006601c4481816d07ce1cfc482865d005e01e447d878b0b5a01ce16d82e9054a06140c782b1015101c601780290e7e01e403989c901021dbc385808f135a05b405789b700e2307c0288099057a26842d68cf504f204fc1788473014502be014873f011e26b40b6802f0e7e173c16d82a5030a2792051c2a50672124c12f8454811f1cfc01480810ede1c2c5da802f015e268404783f7136e090c06f82310d462492047c0290e7e023c05140af8e7e00a42008be1014701e44db800907ba2c9c1508114810312241d98b891a8626b44d089bd1a02231a039c02f0052008c1ac8073136a12bc040848907662e244d5899f137610040d8408180e600bc3b784bf0262024c2d687a305d2089c491407380520b0c1158359005e01cc24481610126045417485cf1345)))) (q (q (ReplayFast.packedGroup 6 0x2421280ff0cae000c13780d901b6007c0bb815f0cb602bc5fd81b3000e06340748069116a060404988c70c7a2dec1668894815f037c2568047084a008c0c58413015e064a07fc4e309ca008c0bf823081bf3274058c4291536008c1d5848d0326104c21380af8e9a0a44058406d89ca1364016806d0c6e0ec421480fc80db0ec405784e500da008c271817e815f02544fe806d02de13640d086570366020605d8099042603a2036c297076100b601681d900460eb408e814d092212341c1819901be03f40b38641008203fc06882c908a900b611382c301020e84036802d005e323c088402d844e0204021802d0a3603fc217828080db00b4113851b0102010c09580af00d904ae129846b050102be02381cb058d01b607e8023044e02045f6802d01fe05d413982890c8601b40c387048103089c161802d03b2008c1d780fd18320204032848d0702341c26180af0216041c0ba810902e60a740dd8601050902be167808103b20194261822701fa00fc0168d07075e0e0c60c82c702a202bc09580d104ba3132095c02302cd04460a88064805b00b41138bed02a900b60ec812b005a01e62618064805b0b440ec80df075e0a1c335802300f200240bf8141065a0444016414185a233ac0ec80df008e0ebc020814105010b4667581d901be0ebc0208065050e030413782650c4a1c1a088c11105090b3e0ec80810d8a1b0c39882848597034412e823e8593189403242c783b202ea161c1d90922005c1d7426984d201ac16d895a85830f4c1bf83970dc61d4c19c87991a2e031215fc2e102c5037e24a80de8573084401a429d81d60a7215bc0d101890ad61f780548563000c11f83ef081e0152156c3f1134d0aae2f7809e854f01c4263418d84f60632150c4a70416331c03a83c509221d32119c233013d0a7e5f684a108590a2e29b828a853b03bc22a429b8aea027a14cc20b04fd0a5e5f68094852b082c1e442918826090a147c04f051b030410580c485170c5c0ce424d84160f12114c4a30499057e2568228815f057c057409d8c1a02720a6c1d90299089e0238226805300a40fe4079808e01e2040c04701010476023811c82ab011c0aa4269808e09a210bc047042d0a2602382c6850f011c14e41d9808e0762142c34d08190a061a68334818b0de4062427f86e2031213cc373018909d61f980c484e70d8c062427186ca0312137c325018909b61b080c484cf0d7c062426586b6031212fc553018909762a380c48477150c062417b8a9603120bcc36f018905c61b680c482bb0da4062412588ce0312077c345018903461a180c4818311cc0624089808e07640b8876b01fa344c095407b868e34b2037c047047501ae0a4811e80ab097c555404f8aaa031201ec33919e900be1ff80c4805b011c0bc807a801b2fac021806f04ba03bc0ad804f179a0034016844f095e102c4e6402d808e010c5f58633172a07f4336806f04ba056c077804f085e00bc5e6800d00d60d6c01680c100aa00f4633407b82ba037a037c06f00862ee45f6406f97d609945e6406b808e119c0ad80d106f201ec1a280c3005611fc04480e8807b23a40a88389038100be5f5842f01b22faa006c00d004f01ac07e400d801a099c04a400d93de0d7c1b2803d066e099c5a3863304ca008c023800d004e00bc016818b01e1003623384d10046104c023802702f600340378687005e14cc060802b17660492132c46704c9099e5a3851d17d62f3423380cd04cb18cc32b402f895a123424784af005e098e25984ad02a1097e5b3835116b1096e5b9825795620d445af422b95ce29e45758375045509561fc80c483930724019425388ea0312127caad069e2d6a125c41501890926065809e848711a402c819284830aac001414d829a03f211fc377018908f620080c48463027c119823503ad08b62ff81b884570d44062422988261dd2113c1d90129089604a8cd10065087e65980c4843b00240dc42158cbe187c284420b86820312038c46d01890146028807084130144137410f80a2043a103c05118dd0816028886882a301440a8420380a2274a100c05113f507fe028892a83f701444f941f780a226220fac051121507ce02889ca83e301444fa41ed80a2262a0f4c05111a1079e028892c83cb014450041e380a2282a0efc051140d076e02889f883af014448a41d580a223920e9c0511261074602888ce839b014446a41c780a2234a0e2c051132506fe028898c837b014445b41b980a21b4a0d8c051121906ae02888f4834701444ca414b82962dba0d0c4731109005e20980171795067e0e580ba833b0dd40624199892a161a0c7cc11018b0024062818e832b07ac5de418f80a2261a01dc03b0129062e0e5803280932b64577804915a10626028898e82c305240b0418380a225d20c0c347054d05ee028828482e703ac36f40bd984a03f2052c0d701a602840528cc302e901e603c80bc82e301e43ec405d80f20172006c0790019020603c8080821b01e4086416d80f2074a0b4c07905c5058e03c82f082c301e40e8415780f20bba0aac0790591053e03c81bc829b01e45e9414b80f22d520a0c079052104f603c8d08826301e4143412f80f22f3a096c07902c504ae03c8696825301e4534412780f204aa092c0790401047e03c829a822b01e45ab4113870a125a088c3470b65) (q (ReplayFast.packedGroup 6 0x440018047001a03f401f8131003500ae01380110006011c00680fd0dfe04c454d815b095a0064038819d0e9a064c606806a803727b400d802b08ca0372015c011095a1d32013c047016100460158047011a004404f80190006009c06f402b80560442008c02d013e004402381228057011c046804700061bfc0b44029821a129a00cc09f045e00a405882bb01ee000c0ad81fd003200fc1d581310dfe2a6c246811f0baa030c074802b0132016408580d5181900a6001802880f717842b040798bc2103a039c5e1080d017e2f0840a80a7178415840518bc20892026c5e100a101262f085a48087178429f40378bc22f92017c5e112b900862f08cce803b178419140158bc2177a008c5e1037100264418114800b007400a89ec8007001403c8005005e01f400183f5003e0024256814d03c203f426080390225002602689ed002202a2001c00500f2008c001800500fa007c1fa84ad006603f438d808705221d2c054400381fa001403284c30112130403e83f5095a011c0468009075e2ef4248838300061444063803f02b6195468382b302fe025c31686250e960472001c0090176019400284c30806000c05b80ca801300fc5fd8005003e0fd4004801b004202a4002805300c9002600284ad00ca01f402380730746065c0fe8261007e130c260815b0806000c017808d01ba326430a81eb022e05fc0c6808b029e1c6c121821b00fe00242f4896280132abc0598048800b019400480fd006e00140a8826301ea04e4087804302e209b4039845480871c6c016823d010100de0198065001203f4002823d02a2098c07a8139021e0bac1088037005a06e438d8179049100de0ec803705d608b201bc71b02e209b40a684548013008c01b800900c900de06b80fc801300141298047011a002407780eb10c2001412980270012011c04680ef047e010c1c78251009e08ec5fc81eb082e0a7407e8a3f14d6297c0848037034a2992021c047011a0014129802701de08fc129823d008e023401681b9047612c414e8417092209da004c005004e094c023808d167a09d411e80fd020a05d40168c1904a20984004822d096203441d1844b01e608fa004c047011a03f40ba8c1904c209441c28005004e094c0b082cb035a291c0598a3e800b0194023808d00120a141c083af0256008c128800501fa042c0828023095e010c1a48455082e05f40524043804602840ba40058012011c1428005078204ac1c080a501f90016023808d00120a141c083af03b208b41288005027a050403d80ae800b011c0468009050a0e041d781d9045a04ac1308251095e03dc0aa810b020e035c06981050712008c021802b035a0d24002805e82570024142813f02a203f407a813b007227b409c812a82ab0a4c0a6ca45015a293a095c349095e04aa09fc13b008e0234004828507020ebc0ec8127007227b41a4804d079604fc2ee822c827f04ec093803913da01340f0413b80ca011c0468009050a0e041d781d902a203f407a813b027e08b435286a712b104fe0a880fd01ea04ec38d4137830606240d180b5035504c624883aa825f01c413c402980520ec2095c5330e9504762a2817f009e186c111864481e7105c11d80f282271d344f640ff8c12090206cc00919890356232846b02a102f607a80fc8163052401940af857a059409f40a38a2a0212046c149001a00ca042c413183603f2021ca45147a02ac5274029801a025200bc3e905590036046806d001a0064014815b008614745f580ff17da005c00480850146019421881508147318c6628221030a091c0988be4811b01b428e8019001a005c00484ad17c9021606a80fc80db052405d4019803203f2029c4c30e350066032806d01fe1d2c137842500120064021801702b6098c0298147038202c409d80850ef20a12042c06d01fe1d2c21284290a3a2fb407481b7019a195a029c06d01fe1d2c1318425002e0544042805300b203a2042c0ff02a2098c036874b084a005c2618053022501b628e804302b603f403682810326021412c819e810b010c28e815b01fa01b4140819300ca03fc0428bc303fa023413080030132054425683ef015e07ba04cc137013102160ad80430a3a03f4036828103260e9c0cf408185d606e2036c065008603f407f800d002e09bc312806d010200bc132827102a2047404c871a8103010c07e806504de189407f806d0102021405e804301fa0194137862501d2026405480a30519026609d80d8810b2fb428e8017036e057413380cd0cae196410384548103010c07e806504de18945f68017075a1234040826702ba1152040c04f010101b607f826f181a1474021800d17da096411e825f0176182c04c83ad00da0aa4246861b0342190c1068085037503fe00480ff039e2faa07fc51d008603fc0e782808227016438d40ff80ca03f4137815b17da009c03e851d008604ac00680170212028c32c8237037606e439c84b10cde05cc089817480db01b41d6838301e50036016800c81eb036407a80ff025d05063b68ae481a3124c0dc866f02820a14068811c8283124c37f82a9008214540f58281034214b415b411d837203045d040d184ca03440ca40d981b203fe023814881b3036401f803281bf0ad40ce40db81662aca06cc13d03ba030c02382be8163035406d802303b902be058806d01be) (ReplayFast.packedGroup 6 0x7a2000c00101f201940068150800311bc000802d00ca03e400184a7000a130c0078007001607e403a8050800b000407c8003000a12b4016846f098a004c00a803b02250056012801900ee29b2009c025003218fc01d8113025212dc0e24005800203e400184a7000a00b4023803f002605fc0db81c88027004c2378657005a11bc2568088802700b400581c4800711bc0168065028e12b434c800f0026013c00e801500060a6401b8513169a002c13d801e803b004c027800f08de00b40328147095a1a642618255145e00740fc800b003f06c40f2896b009100762af8036802700b400780210ae211bc0008065095a1a6400984c304aa09c403d8043003a07b4012865d0946000403080650032051c015878b16c208cc02686ed0f5e075422e867d01c2183a00ec02d0466074a009c007004a00b4007801302f600d40178565031e14dc03f81ec802b011c046401388de003c00180390001000e225800304fd003e023806c80030094032800100d200642e5802508de0004034802d095a1314023808d1542003c18c829b1562010c0df400f804a28f4550831903be017431a803703850006012800100ca130c0038047011a0954038802d0032009c007804f0466079a007c23f088e00540074007805a0712000c025005a00640098001043e013c3c481d28003009401682050d32019400f8019028e0794024804700020af44b5800700ce055c12281d302fe09ec3cd4013804a00b40388019053600c400e800100ce079c027800b033a195c00980fc803b009403880190416087c13c804f003a2a9403381d680630094251802b010a0a2c03f402d808e1b1433680298a4209a407e4027804a1974251829b01820dfc03f80590a6e1d443d783970cfa0c5c30e8447047d009605c8026802f16640a7400d85c202f2005c679001302e40048015001a0874325864d04d6009c0c484a3003200940df808108b20cf43b787710ee61c2c2918017035600b40de8029001606a2016c2830461005e01384a3031209ac26a81bd0052002c08080e3030609ec11981d68017009c00c806100d2019c00581d7012202ac02f8017018a00f40f64029804e09ac2e1830300ce060c13d81d6804b009c6518063037a032418182d3030606ac0a980990205002e3a9829b0452002c1cd400d801a007e00f81aa801b05dc0d1865d004e128c14d826b001a060c29d82c517ea1efc3a9819b0e5e19f43088219090e046c0ac80cf0e5a0104151400d84f608c2004c047001200cc02a808d001a03fc01280e5169601141098b14804b00445b3400d80aa003457880ad00a62c5a006c009006600b40068acf15ea012c1098aba801b005402a8009011a003402e8233017200cc014805109f200c40568053004a2c24118816b035e1c2401381bf16161cdc18c805a80a700240068033042608c410781af054900a65ae8ae9005a02b45b08213161d003602a80090066014c016871b042600a2004c055002a00340048517019a014a006c01500aa01ac0068517006a0334016802981b62bd2006c00d01ca052c0398257036600a2039c09d00e602cc0b6407382e21942035c055002a15c4073800880bb132c64c80790249015602e8055012901760178567006601560da8230802b005432186470a2600d40358513077a00da00ac0950c86191c185801501ce014e55780b315e1005600a89fd0119005632186470616014c1248649085a04d4273825b0faa185411f820b002a023c05d405380ba0c2c28d86430c8e19240098d0700a601540ce80e50556093a029c249010e014c05d405f80f2017a029c24900e60efc02940738ada01cc16583930029021e256868110aa1c6c05d808707821e92044c043007e2ada03ac1b70cb1015602a819c8097011c0468045808e08cc0568ae9008a1c0c5f7804b041a2b4a01cc07d095a1d3403a80390289007628a801d006a063a02fc05f011a082c125407b80f6027a001c00301450216160809e80f3000c03c809e80e7027c001807280bf027c001805e80a7000c029809e8103085404f4051813e000c028404d809a027a03fc09b013d01de03b809e80d702fc04f40598666027a021c09f0006010a02bc1a7013d00de04f8003006d0126099809e805f000c017809e8043027c00180208083336c04f401d803a027a01fc00301b100d604f800318d9004e0018012805b17a404f402b8b6e027a013c00303ed006e1f2809e80330fa404f4015802a027a00bc06100d20a3a008c047013e000c1f483f1002201f411a81f08023027c0018017002200640bb8016803304640908150802f027c0018017013e000c008801900460fbc1ef83e9095a051c03e8071017207440fd820103ea006c0138003013e0fa40ff81db07be07ec1f783cd03e608242e8853105b211740498239134a0a540b1829f00920ae200dc003013e0fbc1ef83e9017207ec105801903b600440a381f504020f34038804f04fe003400d81f30a62024c0a4824d003a00d2013c1450006027c1f7820b00e201f425683cd004e04bc146850f0082004c042823b06ba0abc02b80f0804f00e4150401b800609ec32b801301f900661e68a91013e000c00b4011813e000c1e683f107de0fa415389a6800f0b6c0b14003802201f404f80470032000c013800d00560fbc00d8007016608aa00dc02b004e))) (q (ReplayFast.packedGroup 2 0x4b2000c0010379000e000800300fa06f2001c007000a1a6410e80110006002c34c8136801b02d4101400b81da0b6c13e83530c061c7c0ab819101f5001e0a88003800a050c1708003008e029c6328149002d001634c806f042e001436280250312006c09b40058cda011c0144003804a00040e681c700ae) (q (ReplayFast.packedGroup 1 0x874005802500060014000807d18ce078c00d800c800b009414d86790002000c34c807d00460874004800b008e2ccc0a48127004200fc0fc80d3048e) (ReplayFast.packedGroup 0 0x5c80470246068c00180010106001463381b1000201f4001869918ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21228 : (runProg 6 (evenMask 217) (s21228,get4 s21228 0) p21228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h87 h88 h90 h93 h110 h123 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s21228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4317 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5772,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,Z2087,Z2883⟩,⟨⟨(R u1 Z195 1),Z4688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u124 Z1458 124),(R Z6747 u64 64),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2307 45),(R Z3181 u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5243 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1670,(R Z7062 u16 16),Z1670,Z1670⟩,(R u49 Z2527 49),Z3467⟩,⟨⟨(R Z959 u23 23),(R (R Z5594 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 Z1918 109),Z2762,Z3769⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4429 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5828,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,Z2177,Z2963⟩,⟨⟨(R u87 Z342 87),(R (R Z4953 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1534,(R Z6868 u64 64),Z1534,Z1534⟩,(R u45 Z2335 45),(R Z3236 u64 64)⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R (R Z5348 u26 26) u90 90),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨Z1755,(R Z7353 u16 16),Z1755,Z1755⟩,Z2575,Z3572⟩,⟨⟨(R u24 Z1000 24),(R (R Z5624 u26 26) u90 90),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z1970,Z2781,Z3842⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4467 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z6044 u70 70),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u43 Z2225 43),(R u124 Z3090 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4986 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1579,(R (R Z6923 u16 16) u70 70),Z1579,Z1579⟩,Z2479,Z3299⟩,⟨⟨(R Z776 u77 77),(R (R Z5437 u26 26) u90 90),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u107 Z1815 107),Z7440,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2661,Z3632⟩,⟨⟨(R Z1065 u23 23),(R (R Z5645 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2032,Z2816,Z3883⟩⟩,⟨⟨⟨Z141,Z4566,Z141,Z141⟩,⟨(R Z1408 u123 123),Z6536,(R Z1408 u123 123),(R Z1408 u123 123)⟩,(R u43 Z2249 43),(R u45 Z3113 45)⟩,⟨⟨(R u43 Z519 43),(R (R Z5195 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z7008 u64 64) u70 70),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2510 113),Z3325⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5484,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,(R Z7831 u64 64),Z1870,Z1870⟩,(R u113 Z2708 113),Z3708⟩,⟨⟨Z1103,Z5694,Z1103,Z1103⟩,Z2060,Z2840,(R (R Z4202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4324,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1185 87),Z5778,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R Z2097 u72 72),(R Z2891 u88 88)⟩,⟨⟨(R u65 Z233 65),Z4716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1494 93),(R Z6775 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2311 45),Z3189⟩,⟨⟨Z603,Z5252,Z603,Z603⟩,⟨(R Z1675 u88 88),(R Z7081 u64 64),(R Z1675 u88 88),(R Z1675 u88 88)⟩,(R u49 Z2532 49),Z3496⟩,⟨⟨(R u87 Z969 87),(R (R Z5609 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u109 Z1931 109),Z2769,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4436 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1214 24),Z5843,(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z2201,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R Z348 u72 72),Z4959,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1545 u14 14) u26 26),Z6872,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R u45 (R u43 Z2394 43) 45),(R Z3258 u123 123)⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110),Z5373,(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110)⟩,⟨Z1771,(R (R Z7376 u16 16) u64 64),Z1771,Z1771⟩,(R u49 Z2588 49),Z3582⟩,⟨⟨(R u24 Z1007 24),(R (R Z5628 u26 26) u90 90),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R Z1990 u110 110),Z2785,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4480,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R Z6105 u16 16),Z1360,Z1360⟩,(R u107 Z2230 107),(R u124 Z3094 124)⟩,⟨⟨Z459,Z4994,Z459,Z459⟩,⟨(R u93 Z1599 93),(R Z6937 u70 70),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R Z2484 u110 110),Z3304⟩,⟨⟨Z809,(R (R Z5442 u26 26) u90 90),Z809,Z809⟩,⟨(R u107 Z1828 107),Z7464,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 Z2665 124),Z3641⟩,⟨⟨(R u87 Z1072 87),(R (R Z5652 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2047,(R u87 Z2820 87),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4582,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1412 u123 123),Z6578,(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u124 (R u107 Z2271 107) 124),(R u109 Z3137 109)⟩,⟨⟨(R u107 Z545 107),Z5210,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,(R (R Z7021 u64 64) u70 70),Z1617,Z1617⟩,(R u113 Z2514 113),Z3412⟩,⟨⟨Z906,Z5497,Z906,Z906⟩,⟨Z1878,Z7837,Z1878,Z1878⟩,(R u113 Z2718 113),Z3721⟩,⟨⟨(R u24 Z1107 24),Z5707,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u8 Z2065 8),(R u24 Z2847 24),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1189 87),Z5788,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u49 Z2902 49)⟩,⟨⟨(R u8 Z263 8),(R (R Z4924 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1503 93),Z6812,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u109 Z2322 109),(R Z3207 u110 110)⟩,⟨⟨Z612,(R (R Z5314 u26 26) u90 90),Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7159,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z3519⟩,⟨⟨(R u87 Z980 87),(R (R Z5613 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,Z1950,Z2773,Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4450 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5862,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R Z2206 u110 110),(R u124 Z2983 124)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4964,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z6880 u64 64),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,(R u109 (R u107 Z2420 107) 109),(R Z3263 u123 123)⟩,⟨⟨(R Z747 u16 16),Z5380,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1779,(R (R Z7387 u16 16) u64 64),Z1779,Z1779⟩,(R u113 Z2614 113),Z3601⟩,⟨⟨Z1024,(R (R Z5633 u26 26) u90 90),Z1024,Z1024⟩,(R (R Z1995 u70 70) u110 110),Z2790,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1371,(R Z6168 u64 64),Z1371,Z1371⟩,(R u107 Z2237 107),(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5014,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1603 87),(R Z6954 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2495 49),(R u124 Z3309 124)⟩,⟨⟨(R Z828 u72 72),Z5448,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1853,Z7601,Z1853,Z1853⟩,(R u124 Z2672 124),Z3671⟩,⟨⟨Z1095,Z5668,Z1095,Z1095⟩,Z2051,Z2827,Z4092⟩⟩,⟨⟨⟨Z182,Z4614,Z182,Z182⟩,⟨Z1430,Z6666,Z1430,Z1430⟩,(R u107 Z2275 107),(R u109 Z3145 109)⟩,⟨⟨(R u107 Z554 107),Z5221,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u24 Z1630 24),(R (R Z7030 u64 64) u70 70),(R u24 Z1630 24),(R u24 Z1630 24)⟩,(R u113 Z2518 113),Z3434⟩,⟨⟨Z922,Z5505,Z922,Z922⟩,⟨Z1884,Z7843,Z1884,Z1884⟩,Z2734,Z3759⟩,⟨⟨(R u24 Z1111 24),Z5760,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u8 Z2069 8),(R u24 Z2859 24),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4366,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1193 87),Z5805,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u113 Z2937 113)⟩,⟨⟨(R u8 Z309 8),(R (R Z4939 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z6855 u64 64),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,(R u45 Z2330 45),Z3211⟩,⟨⟨Z617,(R (R Z5344 u26 26) u90 90),Z617,Z617⟩,⟨Z1742,(R Z7172 u64 64),Z1742,Z1742⟩,(R u113 Z2556 113),Z3546⟩,⟨⟨(R u24 Z990 24),(R (R Z5618 u26 26) u90 90),(R u24 Z990 24),(R u24 Z990 24)⟩,Z1965,Z2777,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4462 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z6008,Z1254,Z1254⟩,(R u43 Z2221 43),(R u43 Z3011 43)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4982 u26 26) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u78 Z1561 78),(R Z6897 u70 70),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R Z2457 u16 16),(R u124 Z3295 124)⟩,⟨⟨Z756,(R (R Z5433 u26 26) u90 90),Z756,Z756⟩,⟨Z1784,Z7414,Z1784,Z1784⟩,(R Z2650 u60 60),Z3614⟩,⟨⟨(R Z1037 u88 88),(R (R Z5639 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2020,Z2801,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R Z6272 u16 16),Z1388,Z1388⟩,(R u43 Z2243 43),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u78 Z498 78),Z5027,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u87 Z1607 87),(R Z6966 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2506 113),Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5475,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z7822 u64 64),Z1863,Z1863⟩,Z2681,Z3682⟩,⟨⟨(R u24 Z1099 24),Z5680,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u8 Z2056 8),(R u87 Z2831 87),Z4192⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4644,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u124 Z1446 124),(R Z6725 u70 70),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2299 45),Z3158⟩,⟨⟨Z565,(R (R Z5239 u26 26) u90 90),Z565,Z565⟩,⟨Z1657,(R Z7053 u16 16),Z1657,Z1657⟩,Z2522,Z3462⟩,⟨⟨(R Z934 u90 90),(R (R Z5590 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1888,(R Z7850 u64 64),Z1888,Z1888⟩,Z2750,Z3763⟩,⟨⟨Z1115,Z5766,Z1115,Z1115⟩,Z2080,Z2874,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4318 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5773,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,Z2089,Z2887⟩,⟨⟨(R u1 Z200 1),Z4690,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u124 Z1459 124),Z6758,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u45 Z2308 45),(R Z3182 u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5245 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1672 u88 88),(R Z7064 u16 16),(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨Z960,(R (R Z5596 u26 26) u90 90),Z960,Z960⟩,(R u109 Z1924 109),Z2763,Z3773⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4430 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5839,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,Z2178,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u87 Z343 87),Z4954,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),Z6869,(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,(R u45 Z2337 45),Z3237⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u110 110),(R (R Z5350 u26 26) u90 90),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u110 110)⟩,⟨Z1756,(R Z7354 u16 16),Z1756,Z1756⟩,(R u49 Z2576 49),Z3575⟩,⟨⟨(R u24 Z1002 24),(R (R Z5625 u26 26) u90 90),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z1972,Z2782,Z3845⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4468 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R Z6068 u70 70),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 Z2226 107),(R u124 Z3091 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4987 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1582,(R (R Z6928 u16 16) u70 70),Z1582,Z1582⟩,Z2481,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z804 78),(R (R Z5438 u26 26) u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1818 107),Z7449,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2662 124),Z3635⟩,⟨⟨(R Z1067 u29 29),(R (R Z5646 u26 26) u90 90),(R Z1067 u29 29),(R Z1067 u29 29)⟩,Z2043,(R u87 Z2817 87),Z3884⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4568,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1409 u123 123),Z6540,(R Z1409 u123 123),(R Z1409 u123 123)⟩,(R u43 Z2251 43),(R u45 Z3117 45)⟩,⟨⟨(R u43 Z522 43),Z5196,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z7012 u70 70),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2511 113),Z3328⟩,⟨⟨Z883,Z5488,Z883,Z883⟩,⟨Z1875,Z7833,Z1875,Z1875⟩,(R u113 Z2712 113),Z3712⟩,⟨⟨Z1104,Z5696,Z1104,Z1104⟩,(R u8 Z2062 8),Z2841,(R (R Z4204 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4336,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1186 87),Z5781,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R Z2099 u72 72),(R Z2892 u88 88)⟩,⟨⟨(R u65 Z239 65),Z4720,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1497 93),(R (R Z6778 u16 16) u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2312 45),Z3195⟩,⟨⟨Z604,Z5269,Z604,Z604⟩,⟨(R Z1676 u88 88),(R Z7094 u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R u113 Z2549 113),Z3498⟩,⟨⟨Z970,(R (R Z5610 u26 26) u90 90),Z970,Z970⟩,(R u109 Z1936 109),Z2770,Z3800⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4440 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5848,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R Z2202 u110 110),(R u124 Z2973 124)⟩,⟨⟨(R u8 Z354 8),Z4960,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1547 93),(R Z6873 u64 64),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u45 (R u43 Z2395 43) 45),(R Z3260 u123 123)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),Z5374,(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨Z1772,(R (R Z7382 u16 16) u64 64),Z1772,Z1772⟩,(R u113 Z2602 113),Z3583⟩,⟨⟨Z1017,(R (R Z5630 u26 26) u90 90),Z1017,Z1017⟩,(R (R Z1991 u70 70) u110 110),Z2786,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4484,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1361,(R Z6108 u16 16),Z1361,Z1361⟩,(R u107 Z2232 107),(R u124 Z3096 124)⟩,⟨⟨Z463,Z5000,Z463,Z463⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6938 u70 70),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u49 Z2490 49),Z3305⟩,⟨⟨(R u78 Z815 78),Z5445,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1833,(R Z7478 u64 64),Z1833,Z1833⟩,(R u124 Z2668 124),Z3652⟩,⟨⟨(R u93 Z1076 93),Z5664,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2048,Z2821,(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4584,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1413,(R Z6652 u64 64),Z1413,Z1413⟩,(R u107 Z2272 107),(R u109 Z3139 109)⟩,⟨⟨(R u107 Z547 107),Z5213,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1618 87),(R Z7022 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2515 113),Z3415⟩,⟨⟨(R Z907 u26 26),Z5498,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1879,(R Z7839 u64 64),Z1879,Z1879⟩,(R u113 Z2719 113),Z3741⟩,⟨⟨(R u24 Z1108 24),Z5755,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2066,(R u24 Z2850 24),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4354,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1190 87),Z5794,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 (R u107 Z2129 107) 109),Z2916⟩,⟨⟨Z300,Z4927,Z300,Z300⟩,⟨(R u93 Z1507 93),Z6833,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u109 Z2323 109),(R Z3208 u110 110)⟩,⟨⟨Z614,(R (R Z5340 u26 26) u90 90),Z614,Z614⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7160,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),Z3521⟩,⟨⟨Z982,(R (R Z5615 u26 26) u90 90),Z982,Z982⟩,Z1961,Z2774,Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4452 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z6005,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,(R u43 Z2212 43),(R u124 Z2984 124)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4965,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1554 93),(R Z6882 u64 64),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u109 (R u107 Z2421 107) 109),(R u124 Z3291 124)⟩,⟨⟨(R Z748 u16 16),Z5390,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,(R (R Z7394 u16 16) u64 64),Z1780,Z1780⟩,(R u113 Z2617 113),Z3602⟩,⟨⟨Z1029,(R (R Z5634 u26 26) u90 90),Z1029,Z1029⟩,Z1996,Z2792,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1383,(R Z6236 u16 16),Z1383,Z1383⟩,(R u107 Z2239 107),(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨(R u78 Z486 78),Z5016,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1604,(R (R Z6958 u64 64) u70 70),Z1604,Z1604⟩,(R u49 Z2496 49),Z3314⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5449,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,Z7608,Z1858,Z1858⟩,Z2673,Z3672⟩,⟨⟨(R u24 Z1096 24),Z5670,(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2052,(R u87 Z2828 87),Z4108⟩⟩,⟨⟨⟨Z187,Z4616,Z187,Z187⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z6688 u64 64),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u124 (R u107 Z2276 107) 124),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5235 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u24 Z1636 24),(R (R Z7033 u64 64) u70 70),(R u24 Z1636 24),(R u24 Z1636 24)⟩,(R u113 Z2519 113),Z3437⟩,⟨⟨(R Z930 u90 90),Z5508,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1885,(R Z7845 u64 64),Z1885,Z1885⟩,Z2745,Z3760⟩,⟨⟨Z1112,Z5761,Z1112,Z1112⟩,Z2076,(R Z2861 u64 64),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4368,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1194 87),Z5812,(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2155,(R Z2942 u123 123)⟩,⟨⟨Z315,Z4942,Z315,Z315⟩,⟨(R u93 (R Z1517 u77 77) 93),Z6857,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,(R u45 Z2331 45),(R Z3232 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R Z5345 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1745,(R Z7298 u16 16),Z1745,Z1745⟩,(R u113 Z2557 113),Z3553⟩,⟨⟨(R u24 Z994 24),(R (R Z5619 u26 26) u90 90),(R u24 Z994 24),(R u24 Z994 24)⟩,Z1966,Z2778,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4464 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z6025 u64 64),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u43 Z2222 43),(R u43 Z3016 43)⟩,⟨⟨(R u1 Z408 1),(R (R Z4983 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u78 Z1565 78),(R (R Z6900 u64 64) u70 70),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R (R Z2458 u16 16) u64 64),(R u124 Z3296 124)⟩,⟨⟨Z758,(R (R Z5434 u26 26) u90 90),Z758,Z758⟩,⟨(R u43 Z1789 43),Z7415,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2651,Z3616⟩,⟨⟨(R Z1040 u88 88),(R (R Z5641 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2021,Z2804,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4556,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R Z6276 u16 16),Z1389,Z1389⟩,(R u43 Z2244 43),Z3105⟩,⟨⟨(R u78 Z503 78),Z5029,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z6967 u70 70),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R u113 Z2507 113),Z3322⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5479,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,Z7823,Z1864,Z1864⟩,(R u49 Z2682 49),Z3683⟩,⟨⟨Z1100,Z5685,Z1100,Z1100⟩,Z2057,(R u87 Z2832 87),Z4193⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4648,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u124 Z1448 124),(R (R Z6730 u64 64) u70 70),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 Z2300 45),Z3176⟩,⟨⟨(R Z586 u16 16),(R (R Z5240 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1661,(R Z7054 u16 16),Z1661,Z1661⟩,(R u49 Z2523 49),Z3463⟩,⟨⟨Z936,(R (R Z5591 u26 26) u90 90),Z936,Z936⟩,Z1889,Z2754,Z3764⟩,⟨⟨Z1126,Z5767,Z1126,Z1126⟩,Z2081,Z2877,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4319 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1146 u70 70),Z5775,(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2092,(R Z2888 u88 88)⟩,⟨⟨(R u1 Z206 1),Z4692,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1460 u90 90),(R Z6772 u16 16),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u45 Z2309 45),(R Z3184 u64 64)⟩,⟨⟨Z592,(R (R Z5246 u26 26) u90 90),Z592,Z592⟩,⟨(R Z1673 u88 88),(R Z7065 u16 16),(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R u49 Z2530 49),Z3489⟩,⟨⟨(R u87 Z967 87),(R (R Z5597 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,(R u109 Z1925 109),Z2764,Z3774⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4431 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5841,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2196,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u87 Z345 87),Z4957,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1541 u26 26) u29 29),Z6870,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,(R u45 (R u43 Z2383 43) 45),Z3241⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u110 110),(R (R Z5351 u26 26) u90 90),(R (R u78 (R Z720 u77 77) 78) u110 110),(R (R u78 (R Z720 u77 77) 78) u110 110)⟩,⟨Z1768,(R Z7362 u16 16),Z1768,Z1768⟩,(R u49 Z2579 49),Z3578⟩,⟨⟨Z1003,(R (R Z5626 u26 26) u90 90),Z1003,Z1003⟩,Z1975,Z2783,Z3847⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨(R u93 Z1293 93),(R (R Z6098 u64 64) u70 70),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u107 Z2227 107),(R u124 Z3092 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z4989 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1591,Z1591⟩,(R Z2482 u110 110),(R u124 Z3302 124)⟩,⟨⟨(R u78 Z806 78),(R (R Z5439 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1819 107),Z7457,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 Z2663 124),Z3637⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5648 u26 26) u90 90),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,Z2044,Z2818,Z3885⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4572,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1410 u123 123),(R Z6568 u64 64),(R Z1410 u123 123),(R Z1410 u123 123)⟩,(R u107 Z2269 107),(R u45 Z3119 45)⟩,⟨⟨(R u43 Z531 43),Z5198,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1614 93),(R (R Z7015 u64 64) u70 70),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2512 113),Z3339⟩,⟨⟨(R Z904 u26 26),Z5493,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1876,Z7834,Z1876,Z1876⟩,(R u113 Z2713 113),Z3716⟩,⟨⟨Z1105,Z5697,Z1105,Z1105⟩,Z2063,Z2843,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1187 87),Z5784,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R Z2100 u72 72),Z2893⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4732,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u93 Z1499 93),Z6787,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2319 109),Z3199⟩,⟨⟨Z605,Z5275,Z605,Z605⟩,⟨(R Z1677 u88 88),(R Z7151 u64 64),(R Z1677 u88 88),(R Z1677 u88 88)⟩,(R u113 Z2550 113),Z3500⟩,⟨⟨Z971,(R (R Z5611 u26 26) u90 90),Z971,Z971⟩,Z1939,Z2771,Z3810⟩⟩,⟨⟨⟨Z35,(R (R Z4444 u26 26) u90 90),Z35,Z35⟩,⟨(R u24 Z1216 24),Z5852,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R Z2203 u110 110),(R u124 Z2975 124)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4961,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z6874,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,(R u109 (R u107 Z2409 107) 109),Z3261⟩,⟨⟨Z724,Z5375,Z724,Z724⟩,⟨Z1774,(R Z7384 u16 16),Z1774,Z1774⟩,(R u113 Z2604 113),Z3598⟩,⟨⟨Z1019,(R (R Z5631 u26 26) u90 90),Z1019,Z1019⟩,(R (R Z1993 u70 70) u110 110),Z2787,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4490,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,Z6148,Z1362,Z1362⟩,(R u107 Z2234 107),(R u124 Z3097 124)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5012,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u93 Z1601 93),(R Z6942 u70 70),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2491 49),(R u124 Z3307 124)⟩,⟨⟨(R u78 Z816 78),Z5446,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1837,Z7584,Z1837,Z1837⟩,(R u124 Z2669 124),Z3654⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5665,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,Z2049,(R u87 Z2822 87),Z4076⟩⟩,⟨⟨⟨Z175,Z4586,Z175,Z175⟩,⟨Z1419,Z6654,Z1419,Z1419⟩,(R u107 Z2273 107),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u107 Z548 107),Z5216,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1625,(R (R Z7026 u64 64) u70 70),Z1625,Z1625⟩,(R u113 Z2516 113),Z3432⟩,⟨⟨(R Z908 u26 26),Z5501,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1881,(R Z7841 u64 64),Z1881,Z1881⟩,(R u113 Z2720 113),Z3756⟩,⟨⟨(R u24 Z1109 24),Z5757,(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R u8 Z2067 8),(R u24 Z2853 24),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4356,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1191 87),Z5800,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u113 Z2924 113)⟩,⟨⟨(R u8 Z302 8),Z4930,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z6842,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,(R u109 Z2325 109),(R Z3209 u110 110)⟩,⟨⟨Z615,(R (R Z5342 u26 26) u90 90),Z615,Z615⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7162 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),Z3525⟩,⟨⟨Z986,(R (R Z5616 u26 26) u90 90),Z986,Z986⟩,Z1962,Z2775,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4454 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z6006,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R u43 Z2213 43),(R u124 Z2986 124)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4979 u26 26) u90 90),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 (R u78 Z1555 78) 93),(R Z6883 u64 64),(R u93 (R u78 Z1555 78) 93),(R u93 (R u78 Z1555 78) 93)⟩,Z2435,Z3293⟩,⟨⟨(R Z749 u16 16),Z5404,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,Z7412,Z1781,Z1781⟩,(R Z2626 u123 123),Z3608⟩,⟨⟨Z1030,(R (R Z5636 u26 26) u90 90),Z1030,Z1030⟩,Z2017,Z2793,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1385,(R Z6256 u16 16),Z1385,Z1385⟩,(R (R u107 Z2241 107) u123 123),(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨(R u78 Z492 78),Z5019,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1605,(R Z6962 u70 70),Z1605,Z1605⟩,(R u49 Z2499 49),Z3317⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z7786 u64 64),Z1859,Z1859⟩,(R u124 Z2674 124),Z3675⟩,⟨⟨(R u24 Z1097 24),Z5671,(R u24 Z1097 24),(R u24 Z1097 24)⟩,(R u8 Z2053 8),(R u87 Z2829 87),Z4116⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4620,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1444,(R Z6708 u64 64),Z1444,Z1444⟩,(R u107 Z2277 107),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5237 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7035 u64 64) u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2520 113),Z3439⟩,⟨⟨(R Z931 u90 90),(R (R Z5588 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1886,(R Z7847 u64 64),Z1886,Z1886⟩,Z2748,Z3761⟩,⟨⟨Z1113,Z5763,Z1113,Z1113⟩,Z2077,Z2868,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4422 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5818,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,Z2175,Z2946⟩,⟨⟨Z318,Z4944,Z318,Z318⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z6862 u64 64),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,(R u45 Z2332 45),(R Z3234 u64 64)⟩,⟨⟨(R u45 Z633 45),(R (R Z5346 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1749,(R Z7324 u16 16),Z1749,Z1749⟩,(R u113 Z2558 113),Z3555⟩,⟨⟨(R u24 Z995 24),(R (R Z5621 u26 26) u90 90),(R u24 Z995 24),(R u24 Z995 24)⟩,Z1967,Z2779,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4465 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6026 u64 64),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u43 Z2223 43),(R u43 Z3018 43)⟩,⟨⟨(R u1 Z411 1),(R (R Z4984 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1572,(R (R Z6917 u16 16) u70 70),Z1572,Z1572⟩,(R (R Z2459 u16 16) u64 64),(R u124 Z3297 124)⟩,⟨⟨(R Z773 u77 77),(R (R Z5435 u26 26) u90 90),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u43 Z1792 43),Z7419,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R Z2652 u60 60),Z3618⟩,⟨⟨(R (R Z1063 u23 23) u29 29),(R (R Z5642 u26 26) u90 90),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,Z2022,(R Z2810 u23 23),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1391,Z6316,Z1391,Z1391⟩,(R u43 Z2246 43),(R u45 Z3108 45)⟩,⟨⟨(R Z509 u90 90),Z5034,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1610 93),(R (R Z6970 u64 64) u70 70),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2508 113),Z3323⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5480,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z7826 u64 64),Z1866,Z1866⟩,(R u49 Z2688 49),Z3684⟩,⟨⟨Z1101,Z5687,Z1101,Z1101⟩,(R u8 Z2058 8),(R u87 Z2833 87),Z4195⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4668,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u124 Z1449 124),(R Z6732 u16 16),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2301 45),(R Z3179 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5241 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1664,(R Z7058 u16 16),Z1664,Z1664⟩,(R u49 Z2524 49),Z3464⟩,⟨⟨(R Z957 u23 23),(R (R Z5592 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,Z1890,Z2756,Z3765⟩,⟨⟨Z1128,Z5768,Z1128,Z1128⟩,Z2083,Z2878,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4320 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5777,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,Z2096,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z232 65),Z4696,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1493 93),(R Z6773 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2310 45),Z3186⟩,⟨⟨Z602,Z5251,Z602,Z602⟩,⟨Z1674,(R (R Z7067 u16 16) u64 64),Z1674,Z1674⟩,(R u49 Z2531 49),Z3491⟩,⟨⟨(R u87 Z968 87),(R (R Z5608 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,(R u109 Z1930 109),Z2768,Z3793⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4432 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5842,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,Z2197,(R Z2971 u26 26)⟩,⟨⟨(R u87 Z346 87),Z4958,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u29 29),Z6871,(R (R (R Z1544 u14 14) u26 26) u29 29),(R (R (R Z1544 u14 14) u26 26) u29 29)⟩,(R u45 (R u43 Z2393 43) 45),Z3246⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u110 110),Z5356,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u110 110)⟩,⟨Z1769,(R Z7364 u16 16),Z1769,Z1769⟩,(R u49 Z2587 49),Z3581⟩,⟨⟨Z1004,(R (R Z5627 u26 26) u90 90),Z1004,Z1004⟩,Z1981,Z2784,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4476,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1304 u90 90),(R (R Z6100 u64 64) u70 70),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2228 107),(R u124 Z3093 124)⟩,⟨⟨(R Z455 u77 77),(R (R Z4990 u26 26) u90 90),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1594 u23 23) u29 29),(R Z6933 u70 70),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,(R Z2483 u110 110),(R u124 Z3303 124)⟩,⟨⟨(R u78 Z807 78),(R (R Z5441 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1827 107),(R Z7460 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664,Z3639⟩,⟨⟨(R u87 Z1071 87),(R (R Z5649 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2046,Z2819,Z3886⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4576,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1411 u123 123),Z6572,(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u107 Z2270 107),(R u109 Z3134 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z5209 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1615 87),(R Z7016 u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2513 113),Z3399⟩,⟨⟨(R Z905 u26 26),Z5494,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1877,(R Z7836 u64 64),Z1877,Z1877⟩,(R u113 Z2714 113),Z3719⟩,⟨⟨(R u24 Z1106 24),Z5703,(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u8 Z2064 8),(R u24 Z2844 24),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1188 87),Z5785,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R Z2101 u72 72),(R u49 Z2898 49)⟩,⟨⟨(R u8 Z260 8),Z4922,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1501 93),Z6800,(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u109 Z2320 109),(R Z3205 u110 110)⟩,⟨⟨Z608,Z5301,Z608,Z608⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7157 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),Z3517⟩,⟨⟨(R u87 Z979 87),(R (R Z5612 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,Z1943,Z2772,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4448 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5858,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R Z2204 u110 110),Z2978⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4962,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1549 93),(R Z6877 u64 64),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u109 (R u107 Z2419 107) 109),(R Z3262 u123 123)⟩,⟨⟨(R Z746 u16 16),Z5376,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R Z7386 u16 16),Z1775,Z1775⟩,(R u113 Z2605 113),Z3599⟩,⟨⟨Z1023,(R (R Z5632 u26 26) u90 90),Z1023,Z1023⟩,(R (R Z1994 u70 70) u110 110),Z2789,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4492,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1365,(R Z6166 u64 64),Z1365,Z1365⟩,(R u107 Z2235 107),(R u124 Z3098 124)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5013,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u93 Z1602 93),(R (R Z6945 u64 64) u70 70),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2492 49),(R u124 Z3308 124)⟩,⟨⟨(R u78 Z819 78),Z5447,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1850,Z7593,Z1850,Z1850⟩,(R u124 Z2671 124),Z3658⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z5666,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,Z2050,(R u87 Z2823 87),Z4088⟩⟩,⟨⟨⟨Z177,Z4588,Z177,Z177⟩,⟨Z1421,Z6658,Z1421,Z1421⟩,(R u124 (R u107 Z2274 107) 124),(R u109 Z3143 109)⟩,⟨⟨(R u107 Z551 107),Z5220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u24 Z1627 24),(R Z7028 u70 70),(R u24 Z1627 24),(R u24 Z1627 24)⟩,(R u113 Z2517 113),Z3433⟩,⟨⟨Z921,Z5504,Z921,Z921⟩,⟨Z1882,(R Z7842 u64 64),Z1882,Z1882⟩,(R u113 Z2726 113),Z3758⟩,⟨⟨(R u24 Z1110 24),Z5759,(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R u8 Z2068 8),(R u24 Z2856 24),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1192 87),Z5803,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u113 Z2928 113)⟩,⟨⟨(R u8 Z305 8),Z4935,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z6850,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z3210 u110 110)⟩,⟨⟨Z616,(R (R Z5343 u26 26) u90 90),Z616,Z616⟩,⟨Z1731,(R Z7166 u64 64),Z1731,Z1731⟩,(R u113 Z2555 113),Z3545⟩,⟨⟨Z989,(R (R Z5617 u26 26) u90 90),Z989,Z989⟩,Z1964,Z2776,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4456 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z6007,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,(R u43 Z2214 43),(R Z2997 u90 90)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4981 u26 26) u90 90),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u78 Z1559 78),(R Z6895 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R Z2456 u64 64),Z3294⟩,⟨⟨Z755,(R (R Z5431 u26 26) u90 90),Z755,Z755⟩,⟨Z1782,Z7413,Z1782,Z1782⟩,Z2628,Z3613⟩,⟨⟨Z1031,(R (R Z5637 u26 26) u90 90),Z1031,Z1031⟩,Z2018,Z2795,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1386,(R Z6270 u16 16),Z1386,Z1386⟩,Z2242,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u78 Z496 78),Z5020,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u87 Z1606 87),(R Z6963 u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2505 49),Z3318⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5452,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z7790 u64 64),Z1862,Z1862⟩,Z2677,Z3680⟩,⟨⟨(R u24 Z1098 24),Z5678,(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2054,Z2830,Z4120⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4636,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1445,(R Z6713 u70 70),Z1445,Z1445⟩,(R u124 (R u107 Z2278 107) 124),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z558 107),(R (R Z5238 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1655,(R (R Z7036 u64 64) u70 70),Z1655,Z1655⟩,(R u113 Z2521 113),Z3460⟩,⟨⟨(R Z933 u90 90),(R (R Z5589 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1887,(R Z7848 u64 64),Z1887,Z1887⟩,Z2749,Z3762⟩,⟨⟨Z1114,Z5764,Z1114,Z1114⟩,Z2078,Z2869,(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4424 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5819,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,Z2176,Z2952⟩,⟨⟨(R u87 Z340 87),Z4950,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1519,Z6863,Z1519,Z1519⟩,(R u45 Z2334 45),(R Z3235 u64 64)⟩,⟨⟨(R u78 Z709 78),(R (R Z5347 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1754,(R Z7328 u16 16),Z1754,Z1754⟩,Z2574,Z3557⟩,⟨⟨(R u24 Z996 24),(R (R Z5623 u26 26) u90 90),(R u24 Z996 24),(R u24 Z996 24)⟩,Z1969,Z2780,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4466 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1278 u26 26),(R Z6028 u64 64),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u43 Z2224 43),(R u124 Z3089 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4985 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1578,(R (R Z6919 u16 16) u70 70),Z1578,Z1578⟩,(R (R Z2460 u16 16) u64 64),Z3298⟩,⟨⟨(R Z774 u77 77),(R (R Z5436 u26 26) u90 90),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u43 Z1801 43),(R Z7422 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u124 Z2659 124),Z3620⟩,⟨⟨(R (R Z1064 u23 23) u29 29),(R (R Z5643 u26 26) u90 90),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,Z2028,Z2815,Z3882⟩⟩,⟨⟨⟨Z139,Z4564,Z139,Z139⟩,⟨Z1400,(R Z6348 u64 64),Z1400,Z1400⟩,(R u43 Z2247 43),(R u45 Z3111 45)⟩,⟨⟨Z512,Z5040,Z512,Z512⟩,⟨(R u93 Z1611 93),(R Z7005 u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2509 113),Z3324⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5481,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R Z7829 u64 64),Z1867,Z1867⟩,(R u49 Z2694 49),Z3688⟩,⟨⟨Z1102,Z5691,Z1102,Z1102⟩,(R u8 Z2059 8),Z2834,Z4196⟩⟩,⟨⟨⟨Z194,Z4686,Z194,Z194⟩,⟨(R u124 Z1457 124),Z6742,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 Z2306 45),(R Z3180 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5242 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1667,(R Z7059 u16 16),Z1667,Z1667⟩,(R u49 Z2526 49),Z3465⟩,⟨⟨(R Z958 u23 23),(R (R Z5593 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u45 Z1892 45),Z2757,Z3767⟩,⟨⟨Z1139,Z5770,Z1139,Z1139⟩,Z2086,Z2880,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21228 ok21228)
