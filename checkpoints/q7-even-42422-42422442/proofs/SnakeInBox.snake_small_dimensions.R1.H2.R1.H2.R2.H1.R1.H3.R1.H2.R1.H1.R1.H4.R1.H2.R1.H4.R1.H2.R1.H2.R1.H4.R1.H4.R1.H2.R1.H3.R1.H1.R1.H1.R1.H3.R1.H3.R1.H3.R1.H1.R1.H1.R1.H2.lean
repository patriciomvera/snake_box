import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 927853683088670796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100948774286038799349235726) (lf 139651667968076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 15570567272) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92918464454791) (lf 109964250185800) (lf 92918464454791) (lf 92918464454791)) (node (lf 319503) (lf 8265096191712208519192) (lf 319503) (lf 319503)) (node (lf 2023623) (lf 9298239993616737894484) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 127556100358206) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394321764490) (lf 139649520787582) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 68723839311901) (lf 927853678659469340) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353229) (lf 1826876) (lf 16980353229) (lf 16980353229)) (lf 17114833147)) (node (node (lf 7969714099905612644488) (lf 1144030866671910996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503777927) (lf 116559507521576) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 927825091356753944) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192783) (lf 136355548954736) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 11006345252) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7379454313395251101828) (lf 1134996726496591896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466515) (lf 954849988058529820) (lf 1466515) (lf 1466515)) (node (lf 14564368585) (lf 14966390792) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 130857722298476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (node (lf 4362592317) (lf 1080987063388209180) (lf 4362592317) (lf 4362592317)) (node (lf 123709890961569) (lf 765699906710355976) (lf 123709890961569) (lf 123709890961569)) (lf 14020088509751603462204)) (node (node (lf 33537051025429) (lf 86871082516508) (lf 33537051025429) (lf 33537051025429)) (node (lf 128106595147913) (lf 9371873823335123632168) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 10738630676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3228021) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 7527028270378879615000) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 8855365002464456196160) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090831) (lf 1071947978161913894) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1206980094170578948) (lf 116561319460892) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134152365310100) (lf 1409052) (lf 134152365310100) (lf 134152365310100)) (node (lf 614427) (lf 1004392886789505044) (lf 614427) (lf 614427)) (lf 8523800691)) (node (node (lf 14295441557) (lf 17046986878) (lf 14295441557) (lf 14295441557)) (node (lf 1663171) (lf 105563719991326) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (lf 1148555360443547838)) (node (node (lf 105014166282383) (lf 1080950781652107294) (lf 105014166282383) (lf 105014166282383)) (node (lf 15772278987) (lf 16107536496) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 828753601639153702) (lf 136905372803273) (lf 136905372803273)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 7379562404179991855128) (lf 15772000427) (lf 15772000427)) (node (lf 778311) (lf 8265069196502723313736) (lf 778311) (lf 778311)) (node (lf 7584211049) (lf 1062950674377605176) (lf 7584211049) (lf 7584211049))) (node (node (lf 918828891648401540) (lf 11274616867) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 136902151184553) (lf 900825483422728220) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 1004410480049553444) (lf 1810525) (lf 1810525)) (lf 13872496543862660726840)) (node (node (lf 31337759301641) (lf 1144021520621748288) (lf 31337759301641) (lf 31337759301641)) (node (lf 125907840311429) (lf 9150449838557864919070) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 1071944681640542220) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 864779649745617040) (lf 14228258900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 130305886871693) (lf 131954281152576) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 107762877497404) (lf 16040960235) (lf 16040960235)) (lf 3408207)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1135023663994601556) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405532717199) (lf 136353267253326) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 1099009161700474990) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110512261111943) (lf 138549405024380) (lf 110512261111943) (lf 110512261111943)) (node (lf 909327) (lf 9298167903037351002136) (lf 909327) (lf 909327)) (node (lf 1777753) (lf 9298276029010826690656) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 13087801408) (lf 88520417992845) (lf 88520417992845)) (node (lf 1564735) (lf 1135019264605519900) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 129757338239056) (lf 1040479) (lf 1040479)) (lf 17114816755)) (node (node (lf 7969822190145161560200) (lf 1135039060579942512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259986953) (lf 138549740404776) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 7010591488410552565774) (lf 15638257863) (lf 15638257863)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 1116976278524887064) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 139654620758136) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 130852890460196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 13087637532) (lf 1006739467) (lf 1006739467)) (node (lf 12416606357) (lf 1134993975837704220) (lf 12416606357) (lf 12416606357)) (node (lf 16711950553) (lf 1071979316256817164) (lf 16711950553) (lf 16711950553)) (lf 139104933028053)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 106115691389089) (lf 1135039055815114780) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958095008) (lf 87970057682952) (lf 123709958095008) (lf 123709958095008)) (lf 139105000063196)) (node (node (lf 10478164980977407000588) (lf 105562780467228) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1044953874296258756) (lf 8855446054063609479208) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803303) (lf 1062930883168305172) (lf 136905372803303) (lf 136905372803303)) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 11543969816) (lf 128105521160359) (lf 128105521160359)) (node (lf 134704470204565) (lf 8855392024062220468288) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485263) (lf 104465013653546) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1207006483456303108) (lf 139651063988252) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 66524816023593) (lf 116559775957020) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 122606553661476) (lf 1810635) (lf 1810635)) (lf 17114800375)) (node (node (lf 1677910035) (lf 900827140743299136) (lf 1677910035) (lf 1677910035)) (node (lf 55531042086981) (lf 116558836432926) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 8191210140627843072142) (lf 11275468840) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551710789) (lf 918844286689706056) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 1062940782262845478) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 8265006119719660945432) (lf 130303739125901) (lf 130303739125901)) (node (lf 974871) (lf 9372062992111659581512) (lf 974871) (lf 974871)) (node (lf 7584194641) (lf 13153894460) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080497671) (lf 878307491728326696) (lf 2080497671) (lf 2080497671)) (node (lf 12819259563) (lf 1080969471201902620) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 14966620196) (lf 6510321693) (lf 6510321693)) (lf 1121531563521933528)) (node (node (lf 84628054252196339615170568) (lf 1135017070347386952) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8412634141899923931268) (lf 8265060166213724373022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 828739302619283468) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 8265006124671624741008) (lf 16912613500) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 130306960629901) (lf 112163608428616) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 1098982773421408318) (lf 16846282987) (lf 16846282987)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 1144050654458658936) (lf 15369347237) (lf 15369347237)) (node (lf 1071978770998050958) (lf 131955623329876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057627309) (lf 747687703466000420) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 92919001325701) (lf 107213927677976) (lf 92919001325701) (lf 92919001325701)) (node (lf 925737) (lf 9372062965723380514840) (lf 925737) (lf 925737)) (node (lf 5973385241) (lf 1004379691844468744) (lf 5973385241) (lf 5973385241)) (node (lf 66528306045013) (lf 1071984262045827152) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 720655664502898824) (lf 13691543628) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8523341855) (lf 1080977167783411740) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 15571083368) (lf 2089183) (lf 2089183)) (lf 2056427)) (node (node (lf 1946378251) (lf 10201727000) (lf 1946378251) (lf 1946378251)) (node (lf 57729796874249) (lf 8265006128515753967656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1062927584633421838) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 7084261376612771282968) (lf 31338833174537) (lf 31338833174537)) (node (lf 696403) (lf 9298059838636526469184) (lf 696403) (lf 696403)) (node (lf 69826438324303) (lf 828753594928267302) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9597722763) (lf 1597468) (lf 9597722763) (lf 9597722763)) (node (lf 12416491669) (lf 900812289282998300) (lf 12416491669) (lf 12416491669)) (node (lf 16711884953) (lf 1004393985898496014) (lf 16711884953) (lf 16711884953)) (lf 16712114389)) (node (node (lf 46731190509573) (lf 16644333688) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953567392) (lf 1144052852273938460) (lf 12953567392) (lf 12953567392)) (node (lf 942187) (lf 10738532360) (lf 942187) (lf 942187)) (lf 69827243729007)) (node (node (lf 1302559) (lf 123154966773788) (lf 1302559) (lf 1302559)) (node (lf 1044953874296258696) (lf 9298275998224501112872) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835915945) (lf 747687708834709540) (lf 136904835915945) (lf 136904835915945)) (lf 3195197))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 112160387203096) (lf 128104447385737) (lf 128104447385737)) (node (lf 9002984002601856041108) (lf 9150666030031676768320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796814) (lf 855785088431390776) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743109) (lf 10940039198) (lf 95117487743109) (lf 95117487743109)) (node (lf 1405189058262794264) (lf 13690830876) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2056415) (lf 116011228725310) (lf 2056415) (lf 2056415)) (lf 1144050661371822310)) (node (node (lf 2080563207) (lf 954868685058244672) (lf 2080563207) (lf 2080563207)) (node (lf 97926681115943859833552900) (lf 138549069316126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 107761266884616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443)) (node (node (lf 123705863954585) (lf 1134999474738790440) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388872717) (lf 1008918478260535372) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 1044928582776586282) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408201))) (node (node (node (lf 22541666164743) (lf 10939924508) (lf 22541666164743) (lf 22541666164743)) (node (lf 129753983303820) (lf 7822320290746845429784) (lf 129753983303820) (lf 129753983303820)) (node (lf 1777863) (lf 8855446073854818779212) (lf 1777863) (lf 1777863)) (node (lf 132507124990184) (lf 15972810812) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 113809185431691) (lf 1008913530189774888) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845889707) (lf 918844280247222300) (lf 16845889707) (lf 16845889707)) (node (lf 8389369933) (lf 14966636582) (lf 8389369933) (lf 8389369933)) (lf 1121531562716496056)) (node (node (lf 88520954929289) (lf 1008918479804039244) (lf 88520954929289) (lf 88520954929289)) (node (lf 5302198343) (lf 9371954882630858309662) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 107761535320076) (lf 16443613413) (lf 16443613413)) (lf 3424531)) (node (node (lf 417827) (lf 927847086018904128) (lf 417827) (lf 417827)) (node (lf 1062970472097464460) (lf 136352864600136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 1098986071956291652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 92370185240710) (lf 10200776728) (lf 92370185240710) (lf 92370185240710)) (node (lf 53331750412365) (lf 131956428636256) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 8560090981101837107236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110512261177481) (lf 878307490654584856) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 864777994168942620) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 1004393985495842824) (lf 8120901705) (lf 8120901705)) (node (lf 13724936101522781798484) (lf 15972810832) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 87970662154376) (lf 14228414548) (lf 87970662154376) (lf 87970662154376)) (node (lf 17114325151) (lf 1080980466318344220) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 15973736558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347548)) (node (node (lf 10671579275) (lf 927825095786348568) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 7822320299542938452008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 747685509006147604) (lf 66528037642313) (lf 66528037642313)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 9297870665461944008728) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 9298077853035035983936) (lf 1728707) (lf 1728707)) (node (lf 8523735143) (lf 11140562982) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 112161125400604) (lf 13624270987) (lf 13624270987)) (node (lf 101167016476820) (lf 1080956277062172700) (lf 101167016476820) (lf 101167016476820)) (node (lf 761883) (lf 122605076611086) (lf 761883) (lf 761883)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 16912769148) (lf 117108257235091) (lf 117108257235091)) (node (lf 581699) (lf 8264898036627138740254) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 9002749773083725561864) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550)) (node (node (lf 10551960982613777367054) (lf 139647641436188) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99740291179273090748661770) (lf 13691617356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388457) (lf 1098968479770247204) (lf 132506789388457) (lf 132506789388457)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 1044928033423917192) (lf 131951596797976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 729111) (lf 7600977402648716738632) (lf 729111) (lf 729111)) (node (lf 1974385) (lf 8707718987882426777656) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 918841536971112478) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416524441) (lf 16107044892) (lf 12416524441) (lf 12416524441)) (node (lf 2056395) (lf 1310803) (lf 2056395) (lf 2056395)) (lf 13872496543863466164312)) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 7600923336363444011038) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 106113677861009) (lf 12886081600) (lf 106113677861009) (lf 106113677861009)) (node (lf 100344237589254090412032012) (lf 112163071557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 855785095008075832) (lf 7315742763) (lf 7315742763)) (lf 3375437))) (node (node (node (lf 9740205152082650513412) (lf 1179715) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516139) (lf 8265060162915189489688) (lf 516139) (lf 516139)) (node (lf 2023635) (lf 9298167932724164952142) (lf 2023635) (lf 2023635)) (node (lf 16175169768) (lf 107764890763326) (lf 16175169768) (lf 16175169768))) (node (node (lf 113810124955783) (lf 112163273670732) (lf 113810124955783) (lf 113810124955783)) (node (lf 137451705614490) (lf 1080973869248479260) (lf 137451705614490) (lf 137451705614490)) (node (lf 15101305037) (lf 14966669354) (lf 15101305037) (lf 15101305037)) (lf 8389615723)) (node (node (lf 119307817394313) (lf 954876381639639118) (lf 119307817394313) (lf 119307817394313)) (node (lf 15503794375) (lf 105564391079976) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 747685508603494414) (lf 15369543845) (lf 15369543845)) (lf 3375385)) (node (node (lf 1466531) (lf 918844284810657864) (lf 1466531) (lf 1466531)) (node (lf 61028331806735) (lf 123158993305676) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314408036) (lf 1310800) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539285))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1080976070419546188) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 116562057658446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1071986464424575084) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110510650499207) (lf 112163273441356) (lf 110510650499207) (lf 110510650499207)) (node (lf 909351) (lf 9150539907251877609496) (lf 909351) (lf 909351)) (node (lf 1630359) (lf 9372026969911710318676) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 129755123646526) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764486) (lf 12885426211) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 173727132655644) (lf 1008918473160097820) (lf 173727132655644) (lf 173727132655644)) (node (lf 1135030266232471756) (lf 1071979319612260414) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16980599027)) (node (node (lf 7969822190145161576596) (lf 1080987068958376032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486430125394151096454) (lf 123156577386536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986864231) (lf 747675607495917582) (lf 7986864231) (lf 7986864231)) (lf 3391773))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 954846689523630104) (lf 1384489) (lf 1384489)) (node (lf 53331750395977) (lf 138554572243056) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 104464611000356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7379454317793297612932) (lf 1135014318682636312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1990835) (lf 1008893184392282140) (lf 1990835) (lf 1990835)) (node (lf 16711885013) (lf 1004380791624548364) (lf 16711885013) (lf 16711885013)) (node (lf 16980549875) (lf 134156257230956) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 4362592313) (lf 1135030259721961500) (lf 4362592313) (lf 4362592313)) (node (lf 123709958095064) (lf 828750301493657608) (lf 123709958095064) (lf 123709958095064)) (lf 1139548161054703836)) (node (node (lf 33537051025421) (lf 92368640737308) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107668906181) (lf 8265096200508301541416) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 9932603412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 102762974726248130400632900) (lf 9298086860234290741312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735783) (lf 11140726822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797112474035109892) (lf 123158389325852) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134152767963284) (lf 109962706092060) (lf 134152767963284) (lf 134152767963284)) (node (lf 1007643) (lf 1004396185324437524) (lf 1007643) (lf 1007643)) (lf 8523800679)) (node (node (lf 14295408773) (lf 17046683715) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 109961766567966) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547)) (lf 1148555359906676926)) (node (node (lf 8191075032088930599054) (lf 1116979578671136798) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893197963) (lf 16644407416) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 91270203015206) (lf 136905372803241) (lf 136905372803241)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 7527136356769936703512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 778263) (lf 8855365006862502707272) (lf 778263) (lf 778263)) (node (lf 7584211025) (lf 104458973855804) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171471) (lf 11274838056) (lf 1171471) (lf 1171471)) (node (lf 136902151184537) (lf 918839882200645660) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321749) (lf 122606553006116) (lf 6510321749) (lf 6510321749)) (lf 13872496542763149099064)) (node (node (lf 10330428896601853558792) (lf 918844288233209928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377182341) (lf 9298023791147809767454) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 10738565132) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 1008894837821472912) (lf 15033565280) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 130306960629957) (lf 136352327729216) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 10738073660) (lf 16846266603) (lf 16846266603)) (lf 3440975)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 11342749829) (lf 1080987065535823968) (lf 11342749829) (lf 11342749829)) (node (lf 131405532684431) (lf 138552290541646) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 15973220462) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84122371432581) (lf 138551552508028) (lf 84122371432581) (lf 84122371432581)) (node (lf 2886000655) (lf 9371954879332323426328) (lf 2886000655) (lf 2886000655)) (node (lf 6510288981) (lf 9372063005305799114848) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 129755526299716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88520417992841) (lf 13423108168) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362592287) (lf 1144026463994478620) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 130856849883216) (lf 778271) (lf 778271)) (lf 17114816747)) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 139649252048936) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 101164599672846) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 3825541159) (lf 1134990677302804504) (lf 3825541159) (lf 3825541159)) (node (lf 101553901350691461298487368) (lf 139654889193596) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574799) (lf 765703200144965670) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2885787659) (lf 286748) (lf 2885787659) (lf 2885787659)) (node (lf 16443187379) (lf 1144001175226662940) (lf 16443187379) (lf 16443187379)) (node (lf 15101272217) (lf 14966423564) (lf 15101272217) (lf 15101272217)) (lf 16980582645)) (node (node (lf 46730922074131) (lf 16107044931) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115624272032) (lf 1144046255204073500) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709958062240) (lf 1044923083607834632) (lf 123709958062240) (lf 123709958062240)) (lf 1139548161054703836)) (node (node (lf 10478164998020038606868) (lf 109960827043868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 972888033719779464) (lf 9150593959243499175976) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 9003056024455457079316) (lf 132506789404873) (lf 132506789404873)) (lf 3309875))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 1116987275789402136) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002018649834406084) (lf 9298113881832055013440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 11409162282) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95117487743115) (lf 756694358199435294) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023577) (lf 131952938975260) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 122606687879206) (lf 2056413) (lf 2056413)) (lf 16712130791)) (node (node (lf 2080579607) (lf 918839888039215168) (lf 2080579607) (lf 2080579607)) (node (lf 46734412128261) (lf 123155906297886) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 864783497096069160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336231399437) (lf 927851485944463432) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 1098969579281874982) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 9150449835259330035736) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038938879508502) (lf 8265069198701746569292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7584161873) (lf 655420) (lf 7584161873) (lf 7584161873))) (node (node (lf 43432789794823) (lf 900827139132686376) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819259547) (lf 1116998268757737500) (lf 12819259547) (lf 12819259547)) (node (lf 6241820749) (lf 1004396186532397094) (lf 6241820749) (lf 6241820749)) (lf 1121531563521933496)) (node (node (lf 10330573028832560988168) (lf 1144024269602144328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670170696942895236) (lf 9298113863140357341214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8707691942095406694412) (lf 16443580645) (lf 16443580645)) (lf 3293453)) (node (node (lf 1008911880453030032) (lf 17046831230) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1062970472097464516) (lf 116561655005256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 12751994942) (lf 16040943819) (lf 16040943819)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 711652306021744664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1071978770998018190) (lf 136353669906516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590605) (lf 8560036937906308562980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261111941) (lf 10939990040) (lf 110512261111941) (lf 110512261111941)) (node (lf 925761) (lf 9372080980121890029592) (lf 925761) (lf 925761)) (node (lf 6510288969) (lf 1004380791356112904) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 15570108496) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 79724123619464) (lf 13691805772) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575583) (lf 1117005965339246620) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1071986468652433516) (lf 1826975) (lf 1826975)) (lf 2072701)) (node (node (lf 2080595987) (lf 864774701003046936) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485877828) (lf 8855301938875533361192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 1071934784022380558) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 3825541157) (lf 7379409281792660979736) (lf 3825541157) (lf 3825541157)) (node (lf 942163) (lf 7600977398250670227520) (lf 942163) (lf 942163)) (node (lf 8523735147) (lf 8560118003799113007142) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403029131) (lf 107215269134364) (lf 10403029131) (lf 10403029131)) (node (lf 16443187365) (lf 918826688060915740) (lf 16443187365) (lf 16443187365)) (node (lf 9150593986187708924056) (lf 1004396184921784334) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 139104664461525)) (node (node (lf 10182981044251920580612) (lf 16643981379) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115624272032) (lf 92369580261406) (lf 106115624272032) (lf 106115624272032)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 10551960965571011592206) (lf 131951059927068) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044953874296242312) (lf 9372062974519473537064) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108608430249) (lf 90170691387428) (lf 128108608430249) (lf 128108608430249)) (lf 3244349))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 113259898847256) (lf 128105521160329) (lf 128105521160329)) (node (lf 9003002017000365523092) (lf 9298239982621621616704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374734) (lf 12348522552) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112709673787525) (lf 10603749406) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953526441) (lf 13825064988) (lf 12953526441) (lf 12953526441)) (node (lf 1826971) (lf 122608298491966) (lf 1826971) (lf 1826971)) (lf 2039929)) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 117111747322053) (lf 139648580960286) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 9127460872) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 106113677910161) (lf 1144006673993547816) (lf 106113677910161) (lf 106113677910161)) (node (lf 59928820162573) (lf 1008919577772163150) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 11409817642) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 13087408156) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062944631225090188) (lf 8265042148516679974936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023641) (lf 9298167931624653324364) (lf 2023641) (lf 2023641)) (node (lf 132507124990184) (lf 16375513148) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87420906365063) (lf 1597612) (lf 87420906365063) (lf 87420906365063)) (node (lf 12013887643) (lf 927851479636181020) (lf 12013887643) (lf 12013887643)) (node (lf 6241755165) (lf 1004410480452206634) (lf 6241755165) (lf 6241755165)) (lf 1121530463204868280)) (node (node (lf 101715631349911) (lf 1080976073842098252) (lf 101715631349911) (lf 101715631349911)) (node (lf 6912860231) (lf 9372062969021915398174) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 9395896332) (lf 15906676933) (lf 15906676933)) (lf 3178773)) (node (node (lf 1351843) (lf 1008911879311720512) (lf 1351843) (lf 1351843)) (node (lf 8707854107422429315212) (lf 138551887888456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 13154648132) (lf 1941613) (lf 1941613)) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 126455112851618) (lf 864774695634042904) (lf 126455112851618) (lf 126455112851618)) (node (lf 62127843434573) (lf 136354475212896) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 97867541135396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110512261243017) (lf 900827138058944536) (lf 110512261243017) (lf 110512261243017)) (node (lf 168228701880338) (lf 900806791724777500) (lf 168228701880338) (lf 168228701880338)) (node (lf 5973286937) (lf 1004396184519131144) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 8781713156148537688168) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (node (lf 139650863194270) (lf 1117009263874179100) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348696) (lf 16376389748) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347516)) (node (node (lf 1302683) (lf 1008889889079164952) (lf 1302683) (lf 1302683)) (node (lf 99135754527527676485861384) (lf 8855355982071061905448) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 882793497827508244) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 9371657641756916432920) (lf 3825541129) (lf 3825541129)) (node (lf 1990867) (lf 9371864829330008408128) (lf 1990867) (lf 1990867)) (node (lf 7449927759) (lf 104464745218086) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624500363) (lf 112163272884252) (lf 13624500363) (lf 13624500363)) (node (lf 134152768077988) (lf 1116985074618007580) (lf 134152768077988) (lf 134152768077988)) (node (lf 1007699) (lf 1071979316391034894) (lf 1007699) (lf 1007699)) (lf 9298276040563618513108)) (node (node (lf 14295408787) (lf 16912449603) (lf 14295408787) (lf 14295408787)) (node (lf 614467) (lf 9150341752166807830558) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718)) (node (node (lf 86441664369572064459407374) (lf 756691608480841758) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893214411) (lf 13825835086) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 11007164452) (lf 136904835899593) (lf 136904835899593)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 136349643374616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 680007) (lf 7822338331533634011208) (lf 680007) (lf 680007)) (node (lf 62129856946281) (lf 104465953177656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 954852741804097566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622825) (lf 16643981340) (lf 16711622825) (lf 16711622825)) (node (lf 1663131) (lf 1826976) (lf 1663131) (lf 1663131)) (lf 13872496543863466164280)) (node (node (lf 10671546503) (lf 1116998271643877440) (lf 10671546503) (lf 10671546503)) (node (lf 125907571875973) (lf 7822284265248361283614) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 123705863905425) (lf 13422952520) (lf 123705863905425) (lf 123705863905425)) (node (lf 100344827939109294114947084) (lf 113262583201856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255299691) (lf 1044936279357980728) (lf 8255299691) (lf 8255299691)) (lf 3391821))) (node (node (node (lf 9740205152083657170950) (lf 1597584) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 352271) (lf 9298077831044803428376) (lf 352271) (lf 352271)) (node (lf 1728663) (lf 8855446078252865290324) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 1062953972912488510) (lf 8255348851) (lf 8255348851))) (node (node (lf 711647915559436422) (lf 113261241720910) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 137451705548954) (lf 1117002666804314140) (lf 137451705548954) (lf 137451705548954)) (node (lf 16980386013) (lf 14161477688) (lf 16980386013) (lf 16980386013)) (lf 8523833459)) (node (node (lf 119309428072601) (lf 1008922877850550356) (lf 119309428072601) (lf 119309428072601)) (node (lf 13490512007) (lf 109962437656616) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 87970460172302) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153)) (node (node (lf 1351717) (lf 927851484065415240) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 131955086458956) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144652) (lf 1062977066146562152) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 11611218085) (lf 1135019265948090444) (lf 11611218085) (lf 11611218085)) (node (lf 100949364644900102929432590) (lf 123159127523406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 1099008062188847212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 92919001325703) (lf 123158389719136) (lf 92919001325703) (lf 92919001325703)) (node (lf 516111) (lf 9298113859841822457880) (lf 516111) (lf 516111)) (node (lf 2023575) (lf 9372062998708729348180) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 130854635290686) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394254614662) (lf 12886237248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 173731159212093) (lf 1080976068271767580) (lf 173731159212093) (lf 173731159212093)) (node (lf 794719) (lf 14966833214) (lf 794719) (lf 794719)) (lf 16980599019)) (node (node (lf 7969822186296669536392) (lf 1135030264486920288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1646665) (lf 131952670539816) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 765690006005432334) (lf 16040927463) (lf 16040927463)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1008889885857382424) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418185) (lf 139654083887216) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 1044925280483409956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7379454317793767399558) (lf 1144021517937393688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16308920467) (lf 1080950779503951900) (lf 16308920467) (lf 16308920467)) (node (lf 14564368537) (lf 122606285062156) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 134156391448686) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 4362575929) (lf 1144037459110920220) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714764448) (lf 87970057519112) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139105000128748)) (node (node (lf 33537050976269) (lf 11543904284) (lf 33537050976269) (lf 33537050976269)) (node (lf 128106595131529) (lf 9298113868637915480104) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 104463537258516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260721))) (node (node (node (lf 10000375941) (lf 3211639) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762089264516544363790356) (lf 9371873836529263165504) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058063) (lf 101166478721066) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006482449645572) (lf 131954482479132) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1515577) (lf 112161729380380) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1062972117538930708) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13798732086666477846630)) (node (node (lf 954846693886673028) (lf 17047249022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 46734412161093) (lf 112160789856286) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 8560090965708674318344) (lf 1892515) (lf 1892515)) (lf 1148553160883421374)) (node (node (lf 8191210140627843104918) (lf 1134993977180651550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634004080183119200394) (lf 16912842876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 855775199403425830) (lf 132506789159081) (lf 132506789159081)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7600923333064909127704) (lf 95119232770189) (lf 95119232770189)) (node (lf 974919) (lf 8265096218100487585864) (lf 974919) (lf 974919)) (node (lf 62129722695761) (lf 12751192124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080497675) (lf 13087604776) (lf 2080497675) (lf 2080497675)) (node (lf 136901614182553) (lf 927847081589604380) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510321741) (lf 1044957720103157796) (lf 6510321741) (lf 6510321741)) (lf 136905775456441)) (node (node (lf 10330573011789929414664) (lf 927851487487967304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172896167502018) (lf 9371810767442782191646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 93467883945996) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 1008911880453079192) (lf 16107307120) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 121509793800333) (lf 138551351017536) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 127554087092284) (lf 15906726091) (lf 15906726091)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 15369314469) (lf 1135030261064368224) (lf 15369314469) (lf 15369314469)) (node (lf 1071978770998051014) (lf 139651802185806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091597) (lf 16375873652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 92918464454789) (lf 139651064135806) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449436199) (lf 9298239960631389061144) (lf 7449436199) (lf 7449436199)) (node (lf 5973385289) (lf 9372081019704308629600) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 130855037943876) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88520417976457) (lf 13423370312) (lf 88520417976457) (lf 88520417976457)) (node (lf 8523358271) (lf 954876376337989660) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1826896) (lf 1843423) (lf 1843423)) (lf 2089211)) (node (node (lf 2080612379) (lf 83572547616792) (lf 2080612379) (lf 2080612379)) (node (lf 44535120437257) (lf 7527136365566029725736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 9529950222) (lf 16577847527) (lf 16577847527)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3260781) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 1143997876691763224) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078771788) (lf 7600959383852160712768) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8523751535) (lf 93469628776486) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033271307) (lf 1335324) (lf 5033271307) (lf 5033271307)) (node (lf 12013838485) (lf 11274616860) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 122606285078542) (lf 16711885001) (lf 16711885001)) (lf 136905641205973)) (node (node (lf 46731190509587) (lf 16107724912) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953567416) (lf 1135043453861691420) (lf 12953567416) (lf 12953567416)) (node (lf 843877) (lf 1062937482117349384) (lf 843877) (lf 843877)) (lf 139104597410012)) (node (node (lf 10478164998020038606860) (lf 112159850332188) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1044945627757707400) (lf 9298167911833444024360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404841) (lf 127553281785876) (lf 132506789404841) (lf 132506789404841)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 105563317338136) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117540287063797563540) (lf 9371900858127027437632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 11945869362) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112709673787531) (lf 107213927727134) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279021593) (lf 12885426204) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 122606956314666) (lf 1810587) (lf 1810587)) (lf 17114783987)) (node (node (lf 1677910023) (lf 918841539252813888) (lf 1677910023) (lf 1677910023)) (node (lf 97926681079912863791333380) (lf 131951999451166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 9127297032) (lf 1990851) (lf 1990851)) (lf 3227907)) (node (node (lf 88521357598865) (lf 1008898685172187176) (lf 88521357598865) (lf 88521357598865)) (node (lf 59928551710733) (lf 1008916279237279816) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 11141382182) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119165653132) (lf 9298023787849274884120) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777875) (lf 8855365009061525962828) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510992464) (lf 15570108476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301854223) (lf 954855490918711336) (lf 5301854223) (lf 5301854223)) (node (lf 16845889715) (lf 1135012667535654940) (lf 16845889715) (lf 16845889715)) (node (lf 8389369941) (lf 1004407181648838694) (lf 8389369941) (lf 8389369941)) (lf 1121531563521802424)) (node (node (lf 10330573028832560971784) (lf 927853686511222860) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172895966150788) (lf 8855446048566051340318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9395732492) (lf 15638241477) (lf 15638241477)) (lf 3326221)) (node (node (lf 303139) (lf 900825488254632000) (lf 303139) (lf 303139)) (node (lf 990904631520952460) (lf 123158724870216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943787) (lf 1062957274937262148) (lf 16040943787) (lf 16040943787)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 756688302966538264) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 138552693194836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 91270471270436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583834153) (lf 756691601501437980) (lf 7583834153) (lf 7583834153)) (node (lf 8120967257) (lf 122606285029384) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250681444) (lf 1071986461069115472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662170764) (lf 13826023502) (lf 87970662170764) (lf 87970662170764)) (node (lf 17114341567) (lf 1135020364117164060) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1099008066416705644) (lf 1843297) (lf 1843297)) (lf 68727732084797)) (node (node (lf 2080595979) (lf 900803498022076440) (lf 2080595979) (lf 2080595979)) (node (lf 99135164195684672269221896) (lf 9298023796645367906344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 130851414065166) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 2751766537) (lf 8855148807692109463576) (lf 2751766537) (lf 2751766537)) (node (lf 679955) (lf 8265060184905422045248) (lf 679955) (lf 679955)) (node (lf 7449960527) (lf 101166210285606) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 109955994902556) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 954855485616750620) (lf 16443187349) (lf 16443187349)) (node (lf 761931) (lf 1004400582968360974) (lf 761931) (lf 761931)) (lf 16980549861)) (node (node (lf 10182981046450943836164) (lf 16644595832) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953518240) (lf 7084306415907579953182) (lf 12953518240) (lf 12953518240)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399830) (lf 136349106503708) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 12886310976) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 855774099891798052) (lf 136905372803301) (lf 136905372803301)) (lf 3277117))) (node (node (node (lf 1006706695) (lf 3195259) (lf 1006706695) (lf 1006706695)) (node (lf 828755251310133384) (lf 116558433779736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 729159) (lf 9298276011418640646208) (lf 729159) (lf 729159)) (node (lf 1144046262788341966) (lf 7231979461982978293816) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112711552868493) (lf 13087522846) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953526425) (lf 14227767324) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 127558315409512) (lf 1728715) (lf 1728715)) (lf 66528440393785)) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 112713432342661) (lf 7379562407478526738462) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 123705863954577) (lf 1409168) (lf 123705863954577) (lf 123705863954577)) (node (lf 59928551661581) (lf 1144050656337707128) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 11946688562) (lf 7449976939) (lf 7449976939)) (lf 3457353))) (node (node (node (lf 9740061028098481635332) (lf 107213659177000) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129753983254668) (lf 9298059816646293913624) (lf 129753983254668) (lf 129753983254668)) (node (lf 1777815) (lf 8265096221399022469198) (lf 1777815) (lf 1777815)) (node (lf 16175186156) (lf 882809985938522174) (lf 16175186156) (lf 16175186156))) (node (node (lf 113809185431687) (lf 109962706837576) (lf 113809185431687) (lf 113809185431687)) (node (lf 104465551409306) (lf 954873077803057180) (lf 104465551409306) (lf 104465551409306)) (node (lf 8389369885) (lf 1071979318270083114) (lf 8389369885) (lf 8389369885)) (lf 2056315)) (node (node (lf 101715094462601) (lf 1135019269370642508) (lf 101715094462601) (lf 101715094462601)) (node (lf 5302181895) (lf 9372080983420424912926) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3227925)) (node (node (lf 1368227) (lf 1080969473349779520) (lf 1368227) (lf 1368227)) (node (lf 1062970472097415308) (lf 139651399532616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930667) (lf 127554087092304) (lf 68727060930667) (lf 68727060930667)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 900803493189877784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412361) (lf 138553498501216) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 8560118002699601379364) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6198790635083801870468) (lf 918841536568459288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 168232929878050) (lf 918821190502694940) (lf 168232929878050) (lf 168232929878050)) (node (lf 8120901657) (lf 1062972116733624328) (lf 8120901657) (lf 8120901657)) (node (lf 136905641320661) (lf 130857453863016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1135023662652096540) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 81372987424776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675216444)) (node (node (lf 1269907) (lf 1116976280136253464) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 8855364989270316662824) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1044923084413141012) (lf 62129453998121) (lf 62129453998121)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 92369177608216) (lf 7046897705) (lf 7046897705)) (node (lf 1728659) (lf 7822347334334842257472) (lf 1728659) (lf 1728659)) (node (lf 8523735119) (lf 107763280150566) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 113260637044764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152768077972) (lf 1134999473395925020) (lf 134152768077972) (lf 134152768077972)) (node (lf 679963) (lf 14966439950) (lf 679963) (lf 679963)) (lf 2023543)) (node (node (lf 10268876933) (lf 16913031292) (lf 10268876933) (lf 10268876933)) (node (lf 1614019) (lf 9371702681051725103134) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 6567788562548890320904) (lf 1876131) (lf 1876131)) (lf 140204310388927)) (node (node (lf 88521357615247) (lf 10604380190) (lf 88521357615247) (lf 88521357615247)) (node (lf 15772262603) (lf 14228488276) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 765703206855852070) (lf 136904835899561) (lf 136904835899561)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 138548666662936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 974931) (lf 8265060189303468556360) (lf 974931) (lf 974931)) (node (lf 62129856946257) (lf 882806687403638840) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891648401546) (lf 1135014319085289502) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622809) (lf 16912449564) (lf 16711622809) (lf 16711622809)) (node (lf 2056347) (lf 1004393987374891044) (lf 2056347) (lf 2056347)) (lf 13872496543863466033208)) (node (node (lf 711652314142883974) (lf 1135012670153392192) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 125908377247941) (lf 8265006123018195828766) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 738678309214519308) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 123708011454617) (lf 13691387980) (lf 123708011454617) (lf 123708011454617)) (node (lf 130305886871749) (lf 116561118134336) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960523) (lf 12349341752) (lf 7449960523) (lf 7449960523)) (lf 3457357))) (node (node (node (lf 9740205152083657170948) (lf 105564056191040) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 909355) (lf 9150512885654113337368) (lf 909355) (lf 909355)) (node (lf 2023647) (lf 9150593983432754987092) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 1071961172301447230) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600770206283894702214) (lf 123156846370912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 137450900242586) (lf 1135017065582231580) (lf 137450900242586) (lf 137450900242586)) (node (lf 14832804045) (lf 14966784056) (lf 14832804045) (lf 14832804045)) (lf 8523833451)) (node (node (lf 119309428007049) (lf 1080980471888609364) (lf 119309428007049) (lf 119309428007049)) (node (lf 15503843527) (lf 112161460944936) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1071944681774759950) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 1315073083908046852) (lf 1080973871396290632) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 61028197523471) (lf 136353133035596) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 1071984265401319528) (lf 139104396091627) (lf 139104396091627)) (lf 3424599))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 1080977169931173966) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644899552838074382) (lf 131955220676686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 15839002732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110511187370119) (lf 131954482741360) (lf 110511187370119) (lf 110511187370119)) (node (lf 909375) (lf 9150593950447406153752) (lf 909375) (lf 909375)) (node (lf 9076798002143725928598) (lf 9298240000213807661152) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 13153992772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 12885450816) (lf 79724190736521) (lf 79724190736521)) (node (lf 173731159187484) (lf 1117004865827602460) (lf 173731159187484) (lf 173731159187484)) (node (lf 778319) (lf 1062972120760156228) (lf 778319) (lf 778319)) (lf 2072827)) (node (node (lf 7969822190145161576584) (lf 1144037463741677664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 40136939708425) (lf 136350717116456) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 765690007347609614) (lf 16577798375) (lf 16577798375)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1080947480969052184) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 138555109113976) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399556) (lf 89620801110044) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416606373) (lf 1116979577059786780) (lf 12416606373) (lf 12416606373)) (node (lf 15101272265) (lf 1004393985764278284) (lf 15101272265) (lf 15101272265)) (lf 139104933028069)) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047702584) (lf 1117024657037197340) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764448) (lf 882793497022201864) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139105000128732)) (node (node (lf 10478020865789331144716) (lf 1179676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128107668906121) (lf 9371900844932887904296) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 9002893894868871446548) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 9150341748868272947224) (lf 101716168335497) (lf 101716168335497)) (node (lf 102762974726248130400632852) (lf 8265096213702441074752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735759) (lf 11408998442) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1207006483456303114) (lf 138551552344092) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 35737953443865) (lf 113261241024540) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 14966489108) (lf 1810643) (lf 1810643)) (lf 16712130803)) (node (node (lf 1237015) (lf 900825489529700416) (lf 1237015) (lf 1237015)) (node (lf 46734143692805) (lf 113260301500446) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 7010591485112017682440) (lf 1990891) (lf 1990891)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104910) (lf 1144001176435408926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 17047060606) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 1044926383753330726) (lf 136904835670185) (lf 136904835670185)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 7822284261949826400280) (lf 130303739125925) (lf 130303739125925)) (node (lf 581655) (lf 8855446071655795523656) (lf 581655) (lf 581655)) (node (lf 7584194665) (lf 107757508788284) (lf 7584194665) (lf 7584194665))) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 43432789794827) (lf 43432789794827)) (node (lf 1116998273120665752) (lf 954868679756480540) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8389402717) (lf 1071979317867429924) (lf 8389402717) (lf 8389402717)) (lf 136904835801273)) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7822338331541218279556) (lf 8265042151815214858270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 7231952416195958210572) (lf 6778560549) (lf 6778560549)) (lf 3195149)) (node (node (lf 1008911880453079184) (lf 16644178040) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130305886822541) (lf 139650862661696) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1310780) (lf 15906726059) (lf 15906726059)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 1135043455203901560) (lf 11611185285) (lf 11611185285)) (node (lf 999912930287337614) (lf 123159530176596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091565) (lf 6789149506826970382372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 110510650499205) (lf 89620398440472) (lf 110510650499205) (lf 110510650499205)) (node (lf 532521) (lf 9298275989428408090648) (lf 532521) (lf 532521)) (node (lf 8120901717) (lf 9372081032898448162936) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 1062977062656868432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 13690830883) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 69823350956063) (lf 1008919572671741980) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 1062977070374420584) (lf 1827023) (lf 1827023)) (lf 2056435)) (node (node (lf 1946378259) (lf 756688309945958424) (lf 1946378259) (lf 1946378259)) (node (lf 57729259970569) (lf 7600923341861002149928) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 104463134605326) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 86871619387416) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078755400) (lf 8855337980866691924032) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211023) (lf 8560090982201348735014) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812062219) (lf 548892) (lf 1812062219) (lf 1812062219)) (node (lf 16443138213) (lf 864783491727163420) (lf 16443138213) (lf 16443138213)) (node (lf 14564270233) (lf 1004392886386851854) (lf 14564270233) (lf 14564270233)) (lf 16712114405)) (node (node (lf 46731190542357) (lf 16643981347) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115624272032) (lf 1144050653250650140) (lf 106115624272032) (lf 106115624272032)) (node (lf 876647) (lf 1098966279136378888) (lf 876647) (lf 876647)) (lf 2089087)) (node (node (lf 10478164998020038557708) (lf 113259361976348) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8560262138234951729288) (lf 9371954888128416448552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 130851816718356) (lf 136904835915977) (lf 136904835915977)) (lf 3211577))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (node (lf 9003002018649834406036) (lf 8855446067257749012544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 127555295051826) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835723) (lf 10603487262) (lf 112711552835723) (lf 112711552835723)) (node (lf 1405189058732695592) (lf 13422362652) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827019) (lf 14966587452) (lf 1827019) (lf 1827019)) (lf 17114783975)) (node (node (lf 2080563219) (lf 927847087293972544) (lf 2080563219) (lf 2080563219)) (node (lf 97926681115941660810297348) (lf 136350046027806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 104462731952136) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 106113677910169) (lf 1080956279210246184) (lf 106113677910169) (lf 106113677910169)) (node (lf 59928820162629) (lf 927853684967718988) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 855777398426681386) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661))) (node (node (node (lf 1122313) (lf 107212585435160) (lf 1122313) (lf 1122313)) (node (lf 129753983303844) (lf 9371810764144247308312) (lf 129753983303844) (lf 129753983303844)) (node (lf 1827033) (lf 9298086866831360507980) (lf 1827033) (lf 1827033)) (node (lf 132507192107241) (lf 15838576700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365067) (lf 1008898686447255592) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819194011) (lf 1144019866924613660) (lf 12819194011) (lf 12819194011)) (node (lf 6241820701) (lf 1044957720237375526) (lf 6241820701) (lf 6241820701)) (lf 9187586568371679461560)) (node (node (lf 84122774184073) (lf 954875284275494988) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 9150593953745941037086) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 104463000387596) (lf 15638241445) (lf 15638241445)) (lf 3391763)) (node (node (lf 319523) (lf 918839886764146752) (lf 319523) (lf 319523)) (node (lf 1062962225558880396) (lf 131954818023496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15772246187) (lf 1071964474192019524) (lf 15772246187) (lf 15772246187)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 94568200765464) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535523156041) (lf 139652204838996) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 93469494558756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110511187435657) (lf 864780748853870616) (lf 110511187435657) (lf 110511187435657)) (node (lf 167133284139048) (lf 10603446300) (lf 167133284139048) (lf 167133284139048)) (node (lf 6510288921) (lf 1004392885984198664) (lf 6510288921) (lf 6510288921)) (node (lf 13724918087124272316500) (lf 15838576720) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 87970662170760) (lf 14227767331) (lf 87970662170760) (lf 87970662170760)) (node (lf 140200686117023) (lf 1144027563506122780) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 15839518828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 68727329366077)) (node (node (lf 10671579283) (lf 918817896531591192) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527523827993837576) (lf 9371810772940340330536) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 738678309751390228) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 7046766629) (lf 9150296712871999160344) (lf 7046766629) (lf 7046766629)) (node (lf 1745107) (lf 8855355995265201438784) (lf 1745107) (lf 1745107)) (node (lf 69826438291535) (lf 1071947978161750054) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476787339) (lf 109964249595932) (lf 11476787339) (lf 11476787339)) (node (lf 16443023509) (lf 1008898681950502940) (lf 16443023509) (lf 16443023509)) (node (lf 1007709) (lf 1004407180038225934) (lf 1007709) (lf 1007709)) (lf 16980549845)) (node (node (lf 10268876947) (lf 16912449571) (lf 10268876947) (lf 10268876947)) (node (lf 565315) (lf 7822176178857304195102) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399822) (lf 138548129792028) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 13423181896) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 882795697656070180) (lf 132506789388489) (lf 132506789388489)) (lf 3309885))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 123155503644696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 974937) (lf 9372081002112122585152) (lf 974937) (lf 974937)) (node (lf 1144045712696983758) (lf 855785089639366712) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552835717) (lf 900827138461597726) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711688377) (lf 15033171996) (lf 16711688377) (lf 16711688377)) (node (lf 1728667) (lf 130856850292846) (lf 1728667) (lf 1728667)) (lf 66528306077753)) (node (node (lf 10268893319) (lf 1080969474624847936) (lf 10268893319) (lf 10268893319)) (node (lf 125908377215173) (lf 7527136360068471586846) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 130851011411976) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 123708011454623) (lf 113261241565262) (lf 123708011454623) (lf 123708011454623)) (node (lf 100344827939109294114947140) (lf 109964048269376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 101165807665208) (lf 7315742795) (lf 7315742795)) (lf 3162443))) (node (node (node (lf 9740205143286557491204) (lf 1179683) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 352295) (lf 7822338305145354944536) (lf 352295) (lf 352295)) (node (lf 1728711) (lf 8855446074954330406990) (lf 1728711) (lf 1728711)) (node (lf 16175186152) (lf 8560172060188781084734) (lf 16175186152) (lf 16175186152))) (node (node (lf 113810124972175) (lf 109964250415176) (lf 113810124972175) (lf 113810124972175)) (node (lf 137451705614506) (lf 1008916274136809500) (lf 137451705614506) (lf 137451705614506)) (node (lf 15101305045) (lf 1099000916034355242) (lf 15101305045) (lf 15101305045)) (lf 8523849851)) (node (node (lf 101715631349897) (lf 1144026468625399884) (lf 101715631349897) (lf 101715631349897)) (node (lf 13893181639) (lf 11544100904) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 130851279847436) (lf 16443547845) (lf 16443547845)) (lf 3277077)) (node (node (lf 1400995) (lf 1116998270368809024) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 116561923440716) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 130852622024784) (lf 68727060930637) (lf 68727060930637)) (lf 3490133)))) (node (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 918817891967795224) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 139653010145376) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 101166076067876) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379382255801213173892) (lf 1080971123154092056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1378164161560985618) (lf 927828389891653660) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272277) (lf 1071979315988381704) (lf 15101272277) (lf 15101272277)) (node (lf 16712114419) (lf 134155988795496) (lf 16712114419) (lf 16712114419))) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356260921) (lf 1144030862041055260) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457315920) (lf 747685508200841224) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050138345532)) (node (node (lf 1269899) (lf 1134990678645768216) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 9298086847040151207976) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1098966279941685268) (lf 66527500509225) (lf 66527500509225)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 7379454317788934766616) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 8265069192104676802624) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 1044926379995037734) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 116559171977244) (lf 1155085) (lf 1155085)) (node (lf 1098979476094877844) (lf 1144006672784883740) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1007691) (lf 122606285127700) (lf 1007691) (lf 1007691)) (lf 8523817079)) (node (node (lf 117108257235077) (lf 17046683683) (lf 117108257235077) (lf 117108257235077)) (node (lf 1630403) (lf 11544018974) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (lf 1148555360443678942)) (node (node (lf 105014166282391) (lf 864777999537930270) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758980235) (lf 15033794656) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 801732003874881574) (lf 128108474212521) (lf 128108474212521)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 139648178307096) (lf 11611234443) (lf 11611234443)) (node (lf 679959) (lf 8855355999663247949896) (lf 679959) (lf 679959)) (node (lf 7584211053) (lf 8707746009480191049784) (lf 7584211053) (lf 7584211053))) (node (node (lf 918828891447050372) (lf 1144021518340046878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288604825) (lf 17046683676) (lf 106115288604825) (lf 106115288604825)) (node (lf 9224371956932425629850) (lf 122606552842276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 113643491687329514818043960)) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 8855301933377975222302) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 747685508469276684) (lf 7315693637) (lf 7315693637)) (lf 3227913)) (node (node (lf 123708011454609) (lf 13825605710) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261412394) (lf 104464342564924) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 107215269789760) (lf 84122371432583) (lf 84122371432583)) (node (lf 516135) (lf 9298086838244058185752) (lf 516135) (lf 516135)) (node (lf 1826967) (lf 9371954912317672259668) (lf 1826967) (lf 1826967)) (node (lf 111830139851395719213236274) (lf 12751339582) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 927820697673220230) (lf 123158389948512) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1126004372394033306) (lf 1144024264971190300) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353237) (lf 1728572) (lf 16980353237) (lf 16980353237)) (lf 13946306041455445950570)) (node (node (lf 6789122479188201341064) (lf 1135023667417153620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13893165191) (lf 113260972589096) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 10738581518) (lf 7449944167) (lf 7449944167)) (lf 3522841)) (node (node (lf 1315106069458231330) (lf 1135017066924834888) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100949364644900102929465414) (lf 138552156323916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1099005863165591656) (lf 132507057873101) (lf 132507057873101)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f143e14ffd90d21f9641c87e49ff704bc3478f6c9ff31c043a04ff78d6e13fc3934ff5825e059a7f9c2d502fd3fc624a84e90a353fbe39a8f910a353fb628983191d5d113e0a0844e9fd712647f4c5990dc13f9e28483111efd145e24984290a2d3f9621d84de9fc7119c0b24fe188ea3f6e2898fda9fbf065c0134fdd88fa12147edc3131d5d3f6627f844e9f4f13a47c147c18f761f0443188110f0e203c7d381b49e6310dc7984fd79f06052c40981b50f231f143c84fd589f214927e9c4e9092e3e0c0b38fd190163f3e427877c9d4717dc7514fcd8d961b1c2a84f519ea206d27e5c4fb1f931c1c3934841908e21027d6c50909d23eb27e3c64708193f162888317038a13743a04f9b9f361e1a7e1c70b0e1215427e0c01d01bd3efe21d87090d0d3ef6288870d06321d1a7ddc0f7081d3ee621b84fd089d3ede21b844e88970d4c2254dd9864a37627dac0bf021d3ece21b844a9f6320444074faf86e2124c20e850709ce146c72188070502218c3ef84049e6f17843378f369f5b125c7cb851a9f571e0c3bd4f4b831a052c7a581b49d6f3adc0b340a782b60dec24340a5814a002c0534fa989f61c9a7adc5b51eb53b6e2c285691db53e9e22c851a9f4b1a7c35785509f4704bc7aec4311eb93e861808de69f3f18fc32185509f3b12c40c14f678a123d9a7cdc863100d3d9e28d880710c61e1c4308f669efb14247be4f6989ea3da20ccc19901de070a7b6c49108623db27ccceab1f2f0c9c40788110f813e5609482b89f2712b42e086f09edf3dbc3f84f91900e3e3e43188609f1b1c1c7c5c5010c1a1ca27c4c3011e993e1e4038eaa9ed30c3c7b44f858b8219da7c1c4970a353e0639a886110c61eec1934f7f8c5a1cda7bec4e71e9a3dc442c845710b6202428d4f5f8a1a3d7a7bdc37707613de642d88589eef20247554f7587361f463f8885b0fa11fce42787f29ee710c424584471daa3aaa7b8c5090dee3d3439a88591edf216c4324f6d888e059c7b5c7f110b61dea7b4c5090dee3d3442c885b0f1221947b3c1b508d21cd27b2c70d0d923d8e28883150e813d863f8885b0f113d7e2548f569ebb111c3f9884f0f0a06aa7adc6c90a2216a42a8870b0c7e1cfa7acc6890e391a9e34d86a70aa11e3e408878e8f07216c3c14f5789f6149a7aac4850dd93d4e407881110a13d46193878710c61eea7a7c5110d921d027a6c6f70e393d2e0d5878710c61e027a4c1551d5d189628686249e8f1b247a2c6b109461bb2100c03b04013d0e27e835308993d06165849d02d5165605a89fa8b2716542c984869e7f17b4327421f83ea165410f4f3d8f521e4a79dc5690b953ce62b585ca9e6f15a430f483190621e52790c58b1e4103862c8864e81bb037400680e09e2b0c0c3cbcf150f2d0fd62c885ed07ea088279ac5e104e53bae23884731dd51ed641987b49e6716143274f3189ee113a797c4ad0b8e1bba796c0b704c51f3600580fa87d320143e643e187c20fa426f4f2b86f6009a1a7c33708820d3a794c1ed0aca07fa793c0a901813c9625084869db719bc2e6421f80d6087a379c04d1db51bae37584730de52076423881c9e47067c0ce80269e430194110476790ae1d9a78fc5470c9d1d263a480089e3b0194131853f04413c6e0ce82f89e3307bc14e474b8e96002278bc5750c393c5642387b286db0cf41f3836c8eeb1dd442387689e2712842274f1187c60f7426f47a990a61ea23bfc16b0eb31d643bf47258e4a132c3964f0f867a0db2786c5850b993c2e2c285ca9e131f2c421c83310853c1e032821c9063215c3d047558eaa20c23cec8530f391e7e41385fa8e9f1d3c3cf4067867e019c205858f07053c1630d8f038bc6179426f4f018bc2193a77fc5e704c53bf608e829a9df70cf4027857906d13be619e804f0af20daa1fac01504c50fbe1fa84c907dd3bde417876b900a1daa77ac7690f93211c3e44ef383e6013c2bc8212940f211c3cb49fb8bda098a312c4f7093e1492310c6210a6e1892081c8630f0d04060808015020527e64fd89f9084a105c50349fb93f227f420d89fa94070b241658a3c94030b3452649f99402280c20f89f89de302ec26f4eef8d0215ac35d4eed8b22178432b4eeb8a1a1cfc26c840c8fab20e43ea4ee98a1a129c29245d38036002c2bb836a8ba3174c29a85d09dcf143421b849f090d34de11782251a6d3b1628684a90a4d0e8e2878ec4873b0e8c1ce84869dcb17b43284ee385fa3b86388870f0aa13b7e75a81cb1dbb066401343b386f20dec11043ad876611c41d64edb867a11242bb836c8bd717ac2f484de9db312bc0c24ed7895e061a76ac8090b4f216c3f845a58b4e14b42d24ed3833202f2768c4ef088a3b3e0d487f3109e1e12766c78310b62022765c3b707b11f9e1e184148eaf1d5c3f34ec3894e143476184c90a453b260a0818488c711a423187349d8f143c1bb83bb081d3b161bb84129d870ddc286840e9d831c343a14ebf8a1a13e42914ebd8e0e1caa32ac3bb07d5194e32a853f0ca53aee285849d02960b2c0dc8eb982d63ade3c388630ef11f1e39a81898f1e2044435417f831211d40bf42f78f8e215c3f542f585ee137417a4eb582b2065c0e54eb38ad61722758c6030c2a1542757c19b03893ab619b8429084e0d32755c5050916138c28d4ea983da0802753c04501b5) (ReplayFast.packedGroup 6 0x14147e9483d8a163d2a41cc4ef1f451f0628287c09067144c76f482988623b42412c4af212d208e2718f7290330c047b442018ace080240bc4f51f1120562828ff0814f144c053480583ee3c721fac1f707e9200e1648a00900308b469b41f183e23bf20dbc50b036d147e282851e853b07c414e429f83e20a7a14dc1f105350d3619b834c86a30cdc1a841ff83da07fa101c1ed040510062838400888f10c422344438862110a28ec5050a391cd628487348377142c0dd41b38a1606ca0dcc50b03711cde28487368e671424399473b8a121cea203c507080d1016283840487ff141c1ff44038a0e100a0fec1ed03f9085642382148ebf211c3af46ff90ae1bfa3b8c8570ee11d2e42b874a8f63215c3d8479590ae1e523ffc85710511f7641c87dc88d7213c235411f909e047a3fec84f109919fe42d867e8ea7216c3a9474d90b61d323edc85b0fb5177e43185de8edf218c3b747b98f72208a3f6c7b90fd91f3e3dc87ce8ec320143b0477790661dda299c8530a650ee642983b88e93214c3a446ff90aa1bfa362c8450d8919fe41e867e8bbf20942ef4533902a14ca3ebc8190a651dc640b8532898b200c262476f8ffe13123a9c801098911ae3fe846a87731f5c1dc411f8ee2047a3a6c76f023d00263a98008842b1d3400441ef83de085228bc5050a2d06d628581b4a187125c28cc5050a31112e25084fd08951ce62848738a0f712bc83d50c183be40327a4c5131e913d5e2888f569e4307d47904f2d83ee3cb2783c1f51e0d16560fb8594876707d41d950bf8b223b92760c5111d811f9e28787e686cb0cf41b2436b867a0daa343c43b0d0d049e21e8126842707cc109422183ea0882292c50d0a4908760fa821c843707d410d421983ea0862229c43708a5113621b844c88a310dc22843c586820f121b3c33d06cd0da619e8368881f143c207452b8a1a14aa1c1c33f0705098e0fb82628823143c208440d8a1e1032209c50f0825105628784148e8f14443a3473f8a221cfa3a1c5110e85072628981c88387144c0e14eaf8a263aba0e2c5130389071e28981c68e8314443a047458a221d1285ec4a71fa942ee3808f4e9f7f1b347df50b9894e3afa75ac5131d6942de0a98180a16b12b42e086eea1671c2c38486431eb63e9437541cb8a26072a858c4270bee3a5a857c3b707ad42b61dd83f08eff1dfc40950ab8b821ba2854d0010db9429e2fe8ffea14b181c396c6b50e59428e2878377090d42860c18187027240220ccc5130331427e2f983ee9fab14347ea4f838ade1732408c6c905ba1bb4378869f1eb5203e3e883928efb14147c1880f1016204442788510efa41fa7d3c5051f4d427624e868f202a1b7e80586dea13703bc0798026a02b127427a9014a0ff127416680730b3e41fa84cc1551fd9146e282851aa12f025c0c0909589060ec2849c3110f8d42461738ddca11f14340e88f48a11b142c0a581b4a11704a40c150898b3e1b82382c7050e0615423e9c84f0fa5417682e86eaa10f3f440b1507d8c0e41f2842c49b02d5420e0768ebaa10313ec294507fa0d605aa83ec5fd0aa141ee0aa81cd012e060283cc4fb0f892f4620b8bd0a0ef1b84424886190c614244308734a0eb14347ab507385920c9a838cf530dc13dfe2848f7e9ecf3d9c22c84570f8d41be35582dd0dd514a628681d50a513eee28983771f75113e252844ea0db034c013444588621112291c50d0a4541ae23486e09fb3128c7ec506989fe05b27aec4ef1eb9419e35586eca0cb1b24376503b868a0e4a3c3c30f0d7e0b24285814b093a40ec3c34751801220143a8506389d206347ebc50b1fad113e35b844e93f707dc4fd50618296059a82fc0bf022541763378724a0b710c409484469f8f0ddc7e35059895e025c08c81170162037c02480450756415e24181808fef20443fb50558ba238023efc8630fbd414e1868bc69dff07dc77f505189f605b638386ab0e4d058e0b6845902c5413e27d85278a1a0744293504d898612dc0d5504b82ce3f3c3df4fd9886e3f62225c43708953d0e21b8f42906f20e441b4f5588ea3d52824c5010c1a1c8a823c6cb0b521ba2822c4870dd217041c1436186c20142789c43709fe1adc789504385ba1aac39290430dd93f663548fd89feb12447fa444f886e13fc227504182aa144c0e681c3030e060c0779040a087181c2fe8fcca08304dc804503f96ee0a3c5da503d80de0ec281dc86310921de43709039847e05aa81bc12f035540d60a5830b1ea3142c7a85033886e113a818c6bf0dee0c347c0501f8dba216680f88588f8f14243e3502f893a13d4218812f0d1e111c816d00b0db93e062848f80a0571a243935015886204bc80a5029828604ec01350278b320e62812c4ff0e55408e1dd84dea0430c347f7c50509ce1bdc7f747878f0e21840da84c30e691fc627687f0a03f216c42547f18dee1afc218848f0d1e1fc280ec4ef025e052c7b647c78f8e06d280dc4a503053fe62888ff8a033132c26682f8a02f10c480ac68f088d404e28685278956149a808c30b064d403e04b8ed6a01b143429447f1888e1fc43fb885b1022212c432885f0db21ccc32d8718a017169c4255009811601fc01350078d7e3dc2802c431068a110a801c84b0db940067c788488ff7218c3fd846a9fff1b3436785508f8b143425385228f87)) (q (ReplayFast.packedGroup 6 0x1afc8175259868a37ca816d02d088547ee07691fb0375495e3858746a4ab17141d652538d7e30aa928c60f04e9491624a9244a49f183c1374eb782963adc846524d809a3c3a925c73920021b82924c4b70a35491e39c8f910a314916247849d1501490e2c48587090d4906271844698fb122c248848d14e52a0e541849718f91f7627583db0fba111a902c56b240921864308518a47f1afc4f5523d868a1112854c6f721521cd291dc6bf182d48e636e92379ea6146291ac6bf14bd48ce35f8c1ea4630034131522f82962d3a8dfc345237d3bfe1348efea3b302d48ec522d84c21542915c48f0d1e13b48b4522989d2205476691a8a39347245de52278dd6120435783b123e747cc1d452258e821d0c36690a71f3e483635a8724a28b41e427d860d228a3e2a8e4cbb5241a4722430c861100d488e1db80ed22a548863c18f76a43f140430683eaa43b0c4c196521b825e211290cd181080947265608bb52392292290bc68f0db9480e25685c1075147265df9203239142ce364874121661d1290acf5b0dd5484e2c58220a4231afc869c31121a543f624690fca41f1e0c0d5520d83be2752004c34d0f9e0022905c04701b1482605b8026900b02dc40252078d561baa902c5690e49480e097814b20c62114900c309058a0cb278bc5e71e2d47fe1888f66a3fb3b347d351fba2a210128fcc4c90a4547de1518550a3eb471420651f380863c3a8f8c34109bd47be169825aa3db03b40d951eb9f623aaa8f4c34307d9479e2718518a3cb191c20651e38b7a1baa733c3451ccd47862c28fc2a3bf3f0c39f51dd8bde02ec13151db8d7e1b728ecc53704c5475e0448093004d16ce2d985bf0aa147562b891d38bc215423ebc7d707d20d328e8c70d05f1473e77a834ca39b0b342cd86e29ee71bdc7b951cb8bee2b128e4c9d503a62cfa8e3c7cf0f35471632586490aa1470e2b983688fd31cfc3a0862706121fa420251c1831a06d28dfc4eb1d961f7422151bd8886402e80586d88fd31fa43c881b6a37711ac43351b9a2fa06ca8dbc57706c946d62e283b0a3673b3428d51b190a23ec428d51af8ffa1b728d6c377081943ce3c18f7921e546ae25f83daa35306340d550a78c0e429a8d3c3b70edd46963638686a34711cc2428180a343183433c436780920d9a8cfc4850305467626d83f0a3370dc484b42e58962170c17286f09077138c2458423068a20ea8ccc0f5004d44068808446a32f0dac2b983f0a32b0194110515ba2b61caa3cfc5330f3d464e084840ea3233e6c28c518f812a05fa8c6c70123171b2439f518988e2120c0c251878b7a15428c2c1470365460e25882e50309439e1b890e68af315e47874eef85723bbc16151818fca20328bfc155030d45f62338400a2f7106484b517980be095a8bbc4a70a5545d61a186891f6545ce3c181a8a2e313e4762516f9fa23fc28b6c5c30dd545ae2c286509eeb0d142758f75088945a68168446a2cf01241b4516587fe3ff4399516390b609728b0c4850389457e2e182db0dd545763e983949fc70e6c1cc84411fc5456e26c83f2a2931afc8a45159863245528abc6b105b61bb28aac70d0e81454e3a0873f0612189c0dc840322a31f943c6514f8e0e137a82dc68920b5453637b8732a29711a436e51498c561cca8a3c043007a0fba8a2c4d907e20fac024836aa28713ec291514189e61e0c3ed81a9227f13041ec513d9ed6058a89dc4bf0e6544e62618734a26f154489ac3c10c82103240dc5d50aaa168c2fd87ff103544ce37b91318d7e1cca897c03f013d44b62a086ba8fa31f4422149fb816e27ea895c6bf0e6944a631e8738a24f17ac20483c4a24b0ddc2075123868a4422890c3bf07d9447e35f8feea23b0dc4200511b8b421dc440d511980860d9a88bc3bd09bd445605880dea2271e3c0dc51118952148a767c4f5025e3b3c80a510f8622418a886c14b031a06ca885c19b03954426271868f1d563b5676a8442a20f13a428d818d220b201c08181b2a207026425685c71ef544062d390ff9012146a87ec345088a0f5c3eec7dd0fe920ee22285a710121462407c4eb068a203c222475787fe19b43ab883aa1f7056401350f98d7e43de37b8734a1eb066c0e150f3a09a1c727e9c4ad0b8e0ebe7e983aea1e3217438e50ef80de0592876c57706d143ae1dd840ca1d313ec80650e78c5e1012801c4910d1e13b42238f6d0b4e11a480150e5895214aa871cea9106320c414b50e1876e100286fc159024d43762c88220a1b717ac32850d988a6435e77d82c2a1ab1c043a147518ea21f5a869d08d21a31e3c43590cf8c5a1ce2835cfcf0ffa12748358ff4a19b127409790151ed60592865c10b011a20ca861d0c30db1432627b849f0a45431e2fb866c8ee71d243b950c59ea6147a861c46507254286380873ea12f0edc1ff4ff189d2430a7e9c4810ddd3e8e24086f09f1301341b44f738c5a1cca10ac21501893da61dd840e9e9717cc1f84f1d81521d243d64efd8c560ffa76fc6f71fcd3b462b68364841b08341058f0e842b08543b4474b8f321dac064412b805604ac03c874b0eb934de1bb83a894033f447d3485589fa128c42a48638d62114242dc03f0086113242bc061090d21563588fb290a70d747d9484f82521142426c41b0bee1f661eb83ff0fbe1f62423c4a5214120462588810908b) (ReplayFast.packedGroup 6 0x4c1a64eccf504f632ea648c50f0a263312003c553000e09a46548c910a1e14442898eed194e0a0465180b719ed001e2a99311195609d405a8c9d0f261e543ce87a90f42001c64f8d131a1232ec1428d03192a0a5c3348d0a992b14442898c93863a0c6a003c0b50a1e144c980800719320a04649810102123252003c5ed0a1e144432b857d26023424678828104fe32dc1748cb503de001c14d4d098a1e144c67bc05b0209330e28785110ca5154e9888d150aa6330a64ec1ed040207f40ff8f29006e156c2b08c9c8aa709a42a9828305120a1c6848cf7052d34262888513063a342418d8cb69a13143c289810102124bec6654cf78cc6197c6844cc399863452679c66119d715fc2d14cc38a1e144c13e8283051233ac6598065016204122a9c1ed0f46281c10081fd03fe00b401b85530ab615942b08c9d04d209f46798cc319ee0f9c224924c993b32746874d15995609b41418289194e4bec6514d078a22144c18d4cc5820e040264ecc9d198a3454683844925a94c4e28785110cde194a988ccab19d14c363028550a603143c2889300a6130a0466e53018bda4c2265cc50f0a2217b42c28656995732e41328caa99f3063427481a8997332ac980820519f232e4986530f855e0bf265cc50f13922dfc06a810916fa106465c530d840a14345c1530b8de21bb42d48fa4a3cf122c8f34cf984f633e2984c5910cad4c1e1408ceaa60b1d7c3d1530380b603f2980c205194a0994666827d19ae09ec13b8cad19964bfe2c88f06a5fb00cc0fe52fb8a1e144c97cc0b700ca041297bc4b10de14bd625684b10145030e01a834d1dea030a979c02d1d514a362bf855b251a4bc60198ea8a5df3bec1b4804304b914be296852f0bf54bb625581db1fa94bae31e8736a5d30dc420e8400a56f10842014c6d890a437439f4c63807a041c95b4c5f98c6317c20e8c6c98b3109c62c4c5d8836107c62e4c59884210a462c4c638832108c63152e78bc2186a0b7c05d02de4b7a972c4a309fe1aa47d952dd8c8a0df4206435d89fa0eec304835d07d54b561d2856d00860daa1d7c4ad075d209604b8825030216dc2418f0f07554b462b485710dd14b1e249841d0a313fa6249851e9c9f01949554e1b88aa119c28c8f9b03693866434886b0fca3ec41ff84550a3137f6252808b027e060269ec0430ada0e941b4461f8bce15d4133861e91d7380c3338dfc8dbf099402380de833f1c040cf87290e4a0cb41559018833f0a640cf84ff063a0cc48e4819f25521b7c27d84e11ff21af485d860f065a0b1416992d11249067e0cf829985aa0cb20cfc7010e4e067c95486df053224b20cfd2a90dbe1524380860f25c2067a14cd0bb25521b7c7fc87010e4e0a64367865925aa4b3c9638935065a006c10e833d0d7a0b1415583311a7a077c96e89251fd2386c727823711d534f6009801b013a21d46998d3d1c314b8e41b880ca5c30aac19652db870a1722717c5730aee1c92699c237045e08fc69946dfa5b63fe436686cf1a8a1ad43928eb10dbd1f363e680da9a8b1c047fb4d3d9a8a08e41148d3c9a8b38bc1138d44a5bf00fc05152dd890211cc1d452db9ff21c043a18fff0bc217b49508728a5b3003400e8144802f002c00b8144a5af19bc79d46df863a0cc419682d523910a6614c87010dbe4b4e80c87288dbf1c043a185e105321b7c0cf52cd8aea084a36fcff90d9e1b3435e870121764b4c39487270c32183c34486b7259e4b340fb8eb1065a0b1416a88e5125a247449a8913112a166c27586df025e22c296ac2b306594b4e14c9018a5a32394496907112694b3e169832ca59b0a6417a52cb89d241c2964c1dd20e94b1e90285caa58b46440d952378c8e300a8cad2370dc141c624a859b20e2146a0d7c5912329069e0d384b9035d4b0e0268026a583125428d46b389fe181c3598722896b100c25a8518a57f17147bd52bd89ca146295dc3171db94ae602492b78162036a95ac68908954ace05a80daa563012c027844ca55f150c2a48650a55b14dc32852ab84421b3c2c88746a18b074c7ed419381da06e209ac02b211a06e425e818d032a064c02a846b026a0ce43b94fe9892a10a48628fe8833f0bd417c819f04c54aa60fc81f705e945ce8b98788a54f12740b352a5897e0ffa951c19b03c54a8626584cd05f54a7e2c982209d6b3ad494e81cb1066136c1bf840ea53b120c0ad840f25370f0c013529989b6072a7a1c4a11e854a5e25083b0a52b098c2f685e70ce94a4e022804908993b7693e8edca1371c143944edda136072693e81c9038e056c76e5291811a0204013516fa2de3fd2947c4970a353d8e3868f62a51b168c945c7b90f3549fe0e9927ea513171433b52878626066c17c52858336071a941c14b24354a061bf80f5081d49fe18983308c631bf43188732a4ab026492a527d832e05640e2510189c644028e3d1c70699437e0cb90dea4f70b1442252798a02186439448218b4601e43b08820a4ef00f406d5275883249ce1db8402a4e3183c394526f894e46d2936c62b0e7143ee0ad90fa9dfb10941db83711df949ae247849914e149a60a58a96a2c31afc56f4fc5a2c2149423984751f89499e1628166a2c31334265831722c20c5c3a052658c4e1cfa816c68f2059498e27c900ca4c3026492fc4a707611b7e24786df088d49760c6908ca4b7))) (q (q (ReplayFast.packedGroup 6 0x150432886850e8d1fc628487f0839f05540e74cbd893e32f2748c4ab25913a3e0eb8fc49ccf1c1c7fb4dd985463efa699c4f51ff5346e37b830f1ecd345e209841106fe4a6a0e7c1cf1fb5345636786cd1f863e7c3a14d13886e3c921ffc41d06e20ffa688c4df017302e489347d9876e1f62426c3b709e22132687c2c305721a0435d4d0b8336144c383850109bd34260e68155030e06648044d07876e4ba2682c439067e12c436484869a070c846ec4cfd8d561c9267bc8651ef21c6267ac49f09ee3eca678c33d068213e41f54cef867a0cfc2a1853b094e0ea41d580990b9533b6747865f1d2133a6071806f021d339e26e8728900334cc4008e13046a3502672c4690369338e2e1825a99c3004c0108cdf01bd0bbe17784de92db1c1c394496592da1064211896492db25b420e896299bf0cf41a0921e99bb0cf419f8097095e0eaa66dc4171ccd2096257882499af0d0419f91e499ab183c3924cd3867a0cfc9014ccf840a0972666c15d090d332e35584b105ba4192664c94d068a254a663c2cb254d331610282ba998303c41e1840e997f4b9c30d85e30e7d19c631385970ce132f627b844c889311241b548398b62461a390c491107117a62c285e90aa11c6e38d84b70e4132ae0c68c9a994b14747cd81b699471e444369128994312dc2618fd686db01242b9836c8f4b002c006810483d307a43d248cd83f207dc17e4831816a3bfa269c6870aa113464548891119a418c47f41e9863a14340f482d90a26328a181c2a1024d07a6655830305ba329426881e919d208d4650803d00be0274086883086071344655831d06060b9a268c1e9000e134c2688047054e084c8ec82fc9957001c5bb4ca5800e2ddc6788225045a08bc6748ca11976344264cc01101bd325602392cc972f15bc023821283d31e946558cbd1982325400384d309a20bec17c92fb055207a46528ccf198a32fa0f4c31d000e07a45cb8c98998b06945604c9999322dda660cc9509a6134465941e98a1a144c0bb810b03d132ae18e8d071a0a0c7465548f191e223bc8044cbb8ade094402082129973092c23f4ca9812a079264bc7990ec201d259ec07911cb1d843cc4831844633241128237199611fc66a47a591ca3402181ccdb19d205dc11a8ca0800f001c41882a70a22144c18184d309a20be2181cb3d0635001e00383030f4a325c1128ca8992f001c67887a58446086c10c858b00be1e94672823f192d1e961118237046a1e9265bcc570c7a310a65ac591043532ce15382f899630a8c3434caf8b16086a656c0650431326664c8225045a325a64ccc99046a33722eac5d50bf532ae2898cab061a0c445a04cab8a22144c5a9850f0a220c2c0768c4483e33cf40f84ca7807e028264fc05f04392e8602f82189063001c1118cfd047608f41158ca11a2211fc67847a59942017c10e858b1a2111fe02f846f8b160872181c46f04de32e4980830288df143c28893131dda0c0e1818cdd046e33ba181c22f044a3392003c46f193e0c7428785111a02001c3da87a51741001e237831d060611bc23f831d000e0ab415b8d1b060a11fc26984d10e2e20c468b4007800e0694663483184ce0bf223fcc9f08fe11bc18e8007017e143c288851304da20c405b81051a120ba46538ba1852e19643298d190a1e14445d04ca999ba0a0c6734ca780a60c743d187a1140e1d7c3d892fd19be325c181802900ea01e40d2815f1992330419480170576338c224838d19c120c600380bf04da327c237831d0a1e14446538ca91a32194c9808659261220c497e4ca98512329e18e8caf25fa1e543d0850f0a220a5c32c865319762e863178ba0993f11bc00380bf040a09d4169826d1952327c65e82891a31327e97d80b71a12095223fc46f000e02fc653820504ea0b4c136832b1952327c05b847e994f14442898d05172b2e2c1888b32967b0ca466d457d940e4bf223fc50f0a264bec12a810b260511be2be8ca708de001c05f826d05d211fc59e8d048afb2e5423fcca708de001c05f850f0a2609d4136857d172e11fc654801b004204141748c9e8afb0ba4669857d04fe0a1466b8ccb035e32b223fc5e703f21434289847f172e079404a825504ba15a42c591f6993f15f464f4ca9a6264c0412b457d850e15f264fccbb050a340a5cbc50d0a260b640f24b9588de001c05f82750a1a2e442878b8f0a222e5c2898b35062218f464f92510c222e545c686f709ce0edc20c8e190e6d327e2878b8f0a222e5c31e850d17222e4c32984211a15324685f8258974318b45d048e5864a33f223fc50d0a26079a237c4d309a21444289846f054e3242237c4d309a211bc68382fa88df327c102820f03e6097c65382ad05420ba4654846f11ca009a237c50d08fe144c23781e503ce01fc0c24ca9999e0c846694ca789a6134428885131921328e0f28cda993f08145bc4c9b8dee3d9a648c31b05f115f61448283196e4bec676455380be164410e40078aa6001c988802d03fa1e4c3ce8cab1922143c2888c9b0bda4c0432b857d19e207be02b81ee993b0e442d14b3d8a22144c186830b1679326e2a98d18992309bc136850f0a2632740588105020201940848ccb04ee3332003c5531956143c289800704de09b464e80b11922041464d806504ee326264ec50f0a2232747768c9f196609dc6584c9f84f6) (ReplayFast.packedGroup 6 0x4a43c187c3035a02fc9fd93d9058a280c524820504da0ae419182e91bbd4fee1859062a7f304d456b8a19092a4f2440588070206052c7e782cb02d601bc18589a703724fde0718116a7e71de47a053ef8d4a1a1a9dcc31b1bd5378e2fb8bc0826b04d453bc4ab0a5504d69dc93a510d61e3c1878a77026a42340c688aa94ef498c9dc93ef274a21947bc87830dee189453b4a17942e081450a4a7794ee13c4511818d060206b438f83d31bc54fbe347881914314ee693193ef14be4ee456f53ef9f422b447d093ef22ee1c342958df908e61cfc32393f2a7eb2bd420b8b0ca7e72b3c20b8ad2a7e317cc31291771bf219e41e785b906ca37ca9f7cfa127db0a4c56c53eb80ca03ea9bac34526ea4f8a949d29301b54fa61ac885b25264ac402853e7851e2ae29f2ceeb0c8e1324265840d09021cfa9f1c41723354f8624a830f0d7e052c91e8ca12797201c9e587c6a7bf12549e453dd82524f6e2769342a7b30c0480853d788ee137a9eac0d507dd4f4e1a984a11e56020c1d553d185963ada9e7c18d060206d40d58147211545768ae880aa79b02c408c53cb8972146a9e4c4e70a3548e624a9238a78f13e4809514b88b2452a3dfc7bf1ea14f1616590609a0f03b468353c3861606da9e0c4f10e3e12fc1eb53a39a6208d46dd47bf8f7e11649d151758b3212643fe917508ca3faa9dfc41b16294ef60c693bb861606d23eac4250fa94ee60c68301206b0b2c81a53b786860eb29dac2cb14b9438620c90e0a75f0b245c05375a6ea4eba9d9c345275d1f5627583450b321f529d8c2d926a14ebe24784eb08854eb677884dea7570b245c151af858a46ba9d4c57306c91f5624c87d4872f0e5c037817ea72f0ddc89451bd8d6a1a8c2a850c3891e46f23facefb272e0da23eac4430fea169c3ea884b21853bc63868ef105f617be2f783c4a74f3b8426f53a5861e43e29d1c7fd22954e861a18392a73f1a3c99b4f31893e3cc29cec465212d4e6e253837707553cae19f8f2aa7330e2423553978ae609ba81ec16b0b2e40f29cac49f252643b28f9c377094e47cc96453938ece1d728bac7fd0fa61b8c8ba8392a2730b2c24e86bf061e44e2775c6471dd6148a9c8cf9f0e7d4e3e3448cf4a71b15a42e4538b861e307a9c4c28f05262ea29c3c20524a14e1692a8beca7070b0c2b88d0ea7031a3c38e537f86360bea9bec6cf0e8d4dee18890f8826b0b2c0a5849d0a161afc18786f70e6a487c433886b10921de43c786dd1e82059c3478134a43f040c7c7921ea6f31c049385377883603b496b41bb883603b40dd915125ad4dd63f287f4a6e7191c208537184420df42c88414a6df164c10e536d8a76150c2e5453f8a6a14fa9b5c5430a9a1b448cf53698a76150c2e45367a48617229b2c2551e4209729b1c53d0a8a172a8b4c48f22d14d86058935f80b603ea9aec09702314d6e1698334a6b33e3c39c4579809e15e29abc34500e635429aace2f06c944e636e884902063e3c89c908ca6a704a49a8c20505854d3e05880fa811345e4044825ca69b086410d80690b2543b624f8f3121da32f29a5c1f303ee09b29a4c6b721b13ace12e82550b163aca9a3c2e904dd4d161028274a687123c80b53418ae6179430d533f84da4cf62f3861a8a7f14fc30d533b80b6027299bc6f7266d4ce629b85470d754c0e12b930304b94cde67b90f8a66b0edc20c863d1c321ce295ec419257946660789198a5f71afc18892faa667097c17d533181f6016c7bd532f81c6043a996c3291bcd4cae3808728a6530c547605179a2f20972993c3c910ca43e2992c6010aa14c8e667820522f345e404f53218ada19e298fc68919a94c7618a832ea6370b4c1955319862a0cb298bc41918814c5635f8c24a62324a44968026a6130ddc6605307868a3a1a1e4cf790b4e13c4247868f08860f244604ed588460d1476a8518a4af4b9c92b861a9de314443868ef105f5436686c8fb687930f2438c50d989424362981c05f04414c060f982b8a5f7328439a4fd1a0c23f4494752d78c5e49ca966c00b001a03ea964c4a71ef5499635e9264a5374544200526b82521a24161523d82063e3c91e51ab896e46aa926c5f70e3548f6187921fa256130c846520382063e3c0db84c3225547de24e82cb0dc1476636c88590e3147362d685b91f8546a635f8be6a33f0cfc21c8486a30f032c0688026a16f129409c90b6841b083412e41278542054c093515788e6467a744c3450b3e3a2211ccd4f1d0208e4711505788e2415a894c3b1075615b4787512780b600f405048c1886213ac3a948bf917e230401347d1916222b4013407d893213c41a2868f0fa20e4a03dc1412245000603d800100f91b6e36d84570dc5448e16c918ea213234446a80269ff7055c04381809f8f1afc1878f708eaf17dc2cc8425076e0dc43ab4fc593d243e44f54f9b8a4a11c423a840f09b6070a7bac4eb24793cf624991229e4b12748e640b9899202e2671c48d1ee9203e246880e85c30b846714ccf85a6333a62fcc5918bd31762108c5c95074914541474d8916442233fc4a322ad10d627491a8823f10d408f4433886a1d321dcc4330cfd0cee19d83b89033063440c4d058a223412224c57708913bfe2c292d698db01a463646df816a1b7a776c49d24d51a162549064840314447e341ed83da0802341c6830a8e)) (q (ReplayFast.packedGroup 6 0x34c46dd82271b99049e09b81268f631ec40f88a4f1eae12bc5df818785b2061a7abc7b103e2293c03d8707089e4eac412938898f70b649a447b183e2293c3d88815100e040c4048783031a025c63d812919f202fc185932f036d31ee0c684af1f4206023d8c1f1149e01ec63d87b094e349542e2811906da19e23d8c495095e025c3d882c5201e05fc56a84830252138c75588090b4e11141a183aa8f63025c383815f0e2620947ab8d231bae29c411180010eba1ec41834f578e0e209416c8a71851e0a4c55c4825895e025c6ee8825027a415c1d5804926b920967c58825056a29c26eac4af027e4fa2527ca4f17d92fa67c78fb12491293e0f88a4f012a0a3c5bd4a4f949e2b3c40a88071f1e2fd435f830f0e720a249014a4f83e201ec63d8a4f05262fba527c4950e0e3e2c5279355101237cc3c18dd502522b3c67c8be9176e0f543078e069bab34c489191a30e7e32d46e6822d16f531ee0f8844f00f5316e3ca8ea8949f3aac527851a8f7b1ef43c1904c94e3335482c4a4f89ca316a0f8c07b14e213ec7748a4f00f60b2c53886d30e0e13ec774862524c6377439382e726aa0ad415582b3044637cc6d08dd51b7600e42b381f11d5131967ab84731ff129c68128a5700f64094165849d14e21b4c632830b05262c840c68eb7025204bc7898c7aa77b04c43a85185841e09b2812d025230a29c29d0c103240606dc0c68a2ca30b01ec8c2880702064e841858a03143202640c693f7036d4e8603d86d318ca0a4c52c53499a06375a8c2c495102a3aac28d8a2309ca1adc2258a1ea13f340c6ef502594e201ec16586d318ca0a4c80bc30b20c62b62632c7071cce37747c582e724aa026408c80491c5e3c3a57bc6b7204929ce27f934894e3405c5388c6514e62bdc165818d025e0c2c75b4c65949e3aac4058fcf02960b2c7fa8ace94e301ec5388e6718c929c66b18a7127f62bd2824c7012091405e24a849d14e53b3e0a593bc9ac7399c03dca8500f62f920c1c129017e33e203dca8503063b3c9768bdf0306502c03d848f0d1e13b45428eab0e9a20241a185a71ef2505480b8d63034a427c38d4ecf8306498c9d04397858a1b8203dca8528122f74542818325da3b3c5eb84fd094a01ec0a08fb7089a0d0c5ef868909322a149e4880b072e167c5bc43978fa61ff424c86db0db20b1423283969d9f05047a14cd98c2209d2534c311036d061e10281868307060c53b940883072a145ef8183150a50245ec8495159a4f2453488090b4e139c24a84af230a04a480b8bdc94d312542738bdd0d1e3b545eb46e38e7e37647cf41838dc61b4c0c18ecf150a33645348c3500f617dc5c88e070b3614fca064cd99d9e060c5428cd9058a293403d814102fe025ca028bd68ae315cc2b88fb299b3502c0c186e309ea2a146ee93a105b233648d4907128262e3266cca8517b22de42fb859b20e2381c70086bd0ad232fa371c183150a2f820c1d40b1d9e2a1428586e3058a2f7c24a93c92822202c8d48cd9149a12940a08127030605fc8c2814709062f5c2358371120a24245ed8cc120115046a0586e3058a063454284952792201c08187df281212940a0818322ae46140a38bd7036a0c243a286270c8e2f649f18bdaa8133b3ca0846e3a8162a143718bdea7433b3c542940914d11b8e24a93c910161f4c3fe8ecf150a29345ec84a500f605045bc918517ae108c2cf86e30dc21a2423293a108a146164038103031a025c08b818101c64612767ca851d9e2f92a03c7df26ed476637b86bf23b13b3ea05818d02962a14a03862517ba3b3c86680bf00de0462a03d407150a2f7aa0bcf43056a112aa03ca85280e2f92a0ac0d51769501ea03940aa8272e4c2138df8a8232a14526540f883203b4939540d9e763802a05ca85159950265428acd149a501e24a93c9100e040c0c6814b20c60a140d954058da6174470094038b32167c5c953f9a7f22142a00c7fd0db14ffe04a8118a7fb43e47b793daa7f33ec49ef53f186be0fb275cc14b1d7206ca9e7c35307d9083604c85c5041a49527ebc4e71fad3f462738fd0a42f123c90b47d58d1e1f529dac14b14b928260c68828940b2c7457e8345161127fe50489ff068a2812924d2492255049e0ce8126a75f0a2439c5197a32e0fb2542d3af026a2a1416282c9276a2e242558bc5040a27a40c3c095030e4d0e12e825502ae484a776c091027a05fa542d3af268629dc09a8a850526308a542c13506160c7436991770c4a498c6ee8eed05ce4f3c53a8a8514f60d149f88df32752381a9e7c18d1d6e04bc60a483f8a6620fa9d7d3af277704d460e53b982523ed67da8cf8a75f4d0c40a88070206063418581b701c64ebc09a828f171227a404a8116a75f04d49a193fb14b94d0e09a8adca06b03340884fa1828e4eea3dfc72f061e4ee23bac1330eea031237cc7bf064d04d67d086f9026a2b5a37cd035092a4f244048f790f06201c08184e7268606341809229035a04a401893f9279e4ebc347874d0e3a1c6c37c855f07aa0c2c0db80a90526031477b85faa75f4ebc89189e0a79f0b14252830b279d4fe69a1830127f14d0e24a93c91012169c27393fd025205049a18ad4a7fb269c147912315594fe624a93c910261f0c8085035826a4fe40c6830127fa40d452b53fda7f213d4180818d092a4f2491488091026) (q (ReplayFast.packedGroup 6 0x425616c9094a47b163436851f18b6e47c2901c30b037147c62d58550a3cb10e48f851bb8c220fc28dcd359100d46c68d889eca367166433651b1885227d28d7c4e71e99468e0fc93009db3021c76c515d8c321caa891c2051d660b0a3e5c14b198d1dde3bb87caa1df138c221509581363b622e9c5d3180541de2e283a8a0af0eec208435d886e143c1dd92dd06b9408e28790228cab1f7c08184c3097e46e21afc35f089917fe28783bb25ba195430485ff1049415618890cea06b02942e88800a0230c24967500b859a41c27fdc68f0db13f961dd91ac9beb143c96e88249ac71cfc3a08627061212d40db84b9098214648c0840286bb0d749d348258aa23b847f2472d8972146225ac78d02061f9440384b48ba70eec8f2459b8b8a3bca118c37d082507c65c4859b1845044620e915d258d01ee3de823125da07c45ef87bd0222025403d8231104a0e140f886d30ba61744a018be1085237d22e9c08b089e0e14280860d0ba60fbc396836a8ba7337c0668127120a4022088c7bd04624bb40f88bdf00f6209411881f10222358c83b411180f61ef4118844f104a0e1428081b10c1a3fec08883ef07e20eec1df81050ba63af27fdc1f100f61ef41188fb52352183441284990a0202fc80884e919a2146c75e812910161a248d7817e99a313a48d98cf8888f402c223482584621ef497681f117be40440c687bd20aa025c118909503e21b4c24a84e90a36201c40481030f0620940948cf9017e044407181b3028e11a48078cd117c1209604b84af104a33748918ffb0302415c0a383b1075606cc9b1835501c640d401350958f7a415403d82310c1a4bb40f890111f6a2f7c0f891a90f7a12bc04b807b0462140424a84e90a363af440586890ffa1b7436c82c50b2e42548074eed85b23bb2118c7bd046212ac83a807aa123490c2e54a8189ca4cd21cdc427262d0e5ea038806846307c45ef901109d208c424c851b10161f4c3fe83850f7a01ec22781f117ba2f6441d8345084604a48918b790b3e0e6c540806f08ca0e5c0bf423183e208c45ef4a718b2e19b2118d011046229c482a4cd1858a0b648388b7894e307c43de8097095e2f9c27484950a36201c081818d00f6113c0d8909106220c6c9018cd1036a03b40a390a317b508c680881f120aa2f7c118818d09d229c424a851b100e040c03d87bd012e12bc22781f121de2de416c8eed201e4e5c0a391ed17b543be0f887bd012e12bc4828909092a146c403810300f620943808bb521de41c4162900f02fe051c0ab813d036a3c8c0138309266543be23493f7036529c60f88be0904b054c09b818084631ef404b807b0e02113c53890910e7e32d403d87bd089e025c538870103e234c44128dcd04622de2848c4af0902468c09e9128a0ab07c45eb4fb58e023e2a789c12f088d311e05f81a68f7b07c403d8c470f7a358e5da8ce98c3203549a24c47988e43a403d4c4783e2293424e814b202206340f88f131ac63ed461a8c47025e0d147ba88290fde1fe405f81030eb206cc67481649f6b07c424e818d02963e9c40381030366038c4058fcf10121e0c7da909121dd1ace38086b31a293c4e82a901103e23c4c5ef814b202206340f88fa7100e202408187830366038c5eb80991f6b3ed4848c12f17b93c4e0f88bdf03e22f5c0c6814b1f4e201c08181b310121e0c03d809901c64ee47895077870a501282ac1f10f7940ee1e588c08f7b1b4c17387bd1bb940967db845309423bea808c1f11599345668a87409c5f0eec9404c7ba6ee30f2636c5731e1d2a065eb903b17b91ef64018b788f6336ec1128dcc8a5b1ef419341f183e21ec416c83218f2a37720f8c07b21d20c840d881f1058a0b2c52f830f0636427a0f8c3210a5a07c41858a8114ae48d440a88071f1e4e849d78a5e9503418c6368c1e94f315840ff4321852601ec874832118322a0403d87010a5a07c41858a7895030b2c52b4a7989320e147c58e6726aa37cc63d8a79068a2a0263dc18d1d6e04bc60743218a5a0c849fd8a58864314b403d8795102a201c08188130f86202c3fe818d0642418c0da8a49263e452a190c32120211126026844898db052c24c850b0d7e0c3c91e84bb10921de425e84c320aa1b825bec42916f92fa61658a188a5b14b49f6451f8852147a296c7950a591e5e238840e8f2b0c946f3452d80f61e5c3d881f1036214b43ca48518dba1e764248be910a11e5618d8c7a8a5b1c1c04a815f070a34c42968597071e46846f98efb04b231b49aa8e2f1bfa0da2296cddd0446380412782491b763734016805700ea1d6c3ae879d0f2a3aa429681ee8f2f01ec87481f10932142c3cb9025164a4e2c5129233029648f425d88490ef212f426191f720ab3d048958389237540963cb8adf27c228625bec8071fd11ed63da882c8f2f1ec40f8838500f61c4c3808ddd1f16399c9aa8de71be61e5c700838b1bf11e5e1118253049e34c46dd802f0ace3aa43cb83068f631ec414781f116fa16645c24b7d83e20e1436990550f630a3c3d881f100f61c1c1c2844f1f162e049aa925916f93fe61b88fe9100e1f7c8bd4fa18d7e3d5c37084b723613d5e35f9076949f140406a8619215912ee165814b0932142c35f923d061e1f1c4248779211a12ec3708f4127321e2a3d8ca030da642420f8c07b03e21ec42559074844f) (ReplayFast.packedGroup 6 0x2794999807aa95b0c3454054ab8c7a301aa54cfd31709529e22c93c8a94712b485153d3a946136c2668f43279e048406693d32051528e26d84cd06aa034c1f650ff89c6125c87f84410f06528c5a68cf9017e052c24b8861220e202c0718fcf02ca52960378112a947074c1898fdb0656051c93d5201831a42349009060a2b7140430c915aa94333e4a4fd0c5169952761dd8ec706ee0fb408383aaa93712b41d850918ade4242a4cc19b0e1a0c6417d54978d7e1ce2925c30d0c7a1afc925537d843632d49be54958ad2186aa49c4fd06a60faa803c4ed0d1e401a7f3c3111fce06248e04ed785b2026c76b513d858e04bc039913ca10f421c28d4f979f2e3e9aa48c30922a902ce05980daa91f07e40fb82fe8f9f2a144de40778f9e1d8c03b548d861e063437b83011f023d462348f50a917161c921839d06d6128c2e846d79ce61b5c7365333862a067a955cccf04ae017c955520d804e3c8c99946078c0e48328d2c641235942660e69098a14f140430c8ebc82f715442e58ee10d3e0a8c8d2417382f605cc24350a58e0213ec7d48729214a1a8c8539390a9131f7c7c7909708ca1ccaa43c4971fdd521612f8026a9070c4488f548186224922a3fc50102d951f6213851ca3f70dc48fd4f7f8dee3dfa821c4b1208551ee18c90baa8f3183c67e54778d7e508288fc495223d20fe18686978dee139c24b91450a363fbc40388090d861b047c78f790e6e1c7c38e86330aba20fc34b547588ca101aa39c0ed03ce35faa38c1d1213151be88b8550843b01ac10e546d8d924562a35c6c928393e7616e8f9ca8d3507c40354679f1e3dfaa32c62d28154d8e39386eb0dda161c382408782ae021c76b51458d7e0b2c7c0509f8c1a13ec3948725228a13649b14dd789f6183c4b6411189260dc4088485b89ee216c87640cf819e035c01347d7866e1f5a681d09f1a060c8c6eb54638d921d12a30c58b1e0d517e2b6836a9e130f3c1c6834c869f11041a78f090d2d517630883eea8b7087c10e8069090d51661d291649af30a241418d78a8af005400680a09b67099c65d4d979aba365c1128d989abb515c6d981a51ab9515ea2b81a5044a357aa2bc2251b85515600a800d0139514e32f85d486a300e41a854518cba1752a27c17d074e02922b2c565006e3aa2472c02f11ca01e295cd2b918c60eaaa26c30f1079512e0ea9176a3bf191c7ff91dea2cb15b42e7501383b6404a77ec4af1e56009c04383aa87b70c5c0cf41a38bee0edc27a862b0dee14241b88efd22ca1f8422e87db1ef21d4c1ed81a30e3d51260ee9012a27b44f47ba529b81da0c2c0db8e1b253544860ab81cd01e6070a3bbc097095e13f41a98f431baa0eac09c8f2b019a44821a8c1330eee0d422bbc57722cd511e8e2941d09023ffc1e0841493fb19ac1c889fca20b0634882851c91cb23940f64c7389e613d46395195892a4652a22c4e919f21e0c404851ca8870b54a2052c5831a125427492c4a883076419a543f892a441a652c18d19493fce0ec80971fe5499e0e983131fb60cac0a39266a87b0754774543b8632066c8aa8ec1090a27ec0e54f53892a166428b8f530db150e633186611d2550de02a9435805201e262dc56718b550ce8148f30a75b0c640cd870d0a224eb2a18d2ab1c9e056c0e541618936119c0b08398a0671294819542f83ba4722a0fc7df1f1e507aa16c4ed06025052a15c49d05961b72980cf8f0fbe18f498087328bc7179c2f182fa81f71034208837f01f550a625886eca84f00c40d280c0a84b08dc97854238152031270ec05f0486028a6dcce1d045e383a6dbcdb91b2e11046db4fa98e023ea28d3c50709ca469aa10c30d219d116e0e8815521e90fee22d83fb0ea5507e202840308ca44ea7cdc0f71f36075426484cd081e120c0e14ffd8ad2173a39dc1b9036e119c23484c10986101c7fe873aa83b1c3439f541b84820862820c2dd1a1341040cb8d08a8031b241724f2d8bce3cb299bc12f1d6d2186274851a8ccb139c24a86bf21f2218499b88670cca5002a0ac12f10794d061879340a81b16ec2d78fc2a6833e3c08194148e5b06e40db84590e5912d63c684b50fca1154202531789ce1472429c6ad0946214a96bc41b25ad3e6e0ea8f9a8173136c05c524189164902877c48b21dd4a761ee93409eeb12347ba5127820e449a822d04720893f8e24d8fe29a37139c68d48f1812a23c20acc15925393e8e2388fa28e570c44316940c8bff0eec38388cd0c1a4c5c2ff872b0aee37d2a0cc30f182d4fae05b93eaa82b06dc0dc84c308c5504e2d783790751358e0768d628c13182433c54118b861bc2a06c8072817040c7c787370e72130c67254098d961bc2a03c8070a3950162d786f0a8071c3c38888391dc21b2c37743f386820cf41f953f78dee1c7a9ebc31127ad4fb60768c06a7d320fc34a53e18206480e0769202a7af1bdc975911310d611647d893c8a2274bac43580ed22254f2e37b8736a773460420053af86fa103a9d3c5eb0c9d3286188862d19421cdc43593a19f621e3c94784b921194e762518fb8a733125c7e853638aee0faa9acc31125d54c5e3888641262d4d2600d8021067e03ec2075335829606e2997c49727914c7e16b832ca62f143c1dd93d721d54c0620c939ca4b331b41d6479d892a1e72924cca10296125435f921f2795))))) (q (q (q (ReplayFast.packedGroup 6 0x40e45c282cd0db6452c81e503986ee2794494892d01323dec2cb85b30db20f048fa9314873b0d0c3448ad900ea29646118c191842125c9e4880b1f9e1ff44048f790fb61e0c40387df17f613d44f28bc1000e40e491c8b851bc60c045f082d3066a0ae40e982a125de165c69e86d91d66095435e839d00d20572977c25d01324bba91ccbfb00ea296424b907f059a2fbc91c86db2296119498a859702d601bc7bd8c07275a0edc20094d1a7da2d3281cc68900ea296424b8205170a0b3436d914b207144fe03a8a591846306493d8c21092e4f244058fcf0ffa12845f7907f170a44fc1028bc0a27f01d452c8c191846125c9e4880b1f9e49ec61087fd09422fbc83f8b851e962fec211847110123de43ed8783227e30645fd8bef08462b6461194d117c20c0473554d180ea296456c8c191846125c9e4880b1f9e30843fe8bef20fe2e144f28929125a0b4c19a82b91d66074c150808d01022d34013814b220e33049f6513f88a60d0c5fd8ad91bc60c0486c82d317c1378e27a93c10be6378c13a80bf227e06b293dc4a300ea296456c8c191846125c93d8b4d20c61ac47db81291fa20b148328311184949ee03a8a5915b23064611843f13ca24a4496819b299a128c3588fb70252534c07781cb028e49ec7aa54cd80ea296456c892b124e0c4c18c8be1184a511e180883ea40301d452c8fa715b13d2e7a58c1900ea296456c8c23092e4f2440387df0776301c1df84db076a13d44f28929125a48045a694cd29a22f84a238c2105963e5c18494d31e862fbc97480e3039611d41af90faa9a7050c81490fb01e6072aa23c3bb180e0efc4f28929125a128c35894c31f66112c814834307be2fbc07994a50221480603a8a5915b2125c1dd814b27da441a7a5c07514b2306424b8ad9184627949e488071016040c3fe8fcf1e960c04a668be117822d3406a906324024f3c184812917de4b3ca618b8520fe30827a5c07514b22b6460c8497279220243c18f4b29a62d3421a91070252530c61094471f6e11cc03a8a5915b2418c18484972792201c7c7915526f63092a23c0e300ea296424b93c910123de4494892d0d121a9435c91af184a511c9f654d380ea296460c94d117c2144c21b843f1256249c0cd84df0e1a20fc61254d193ca074c6f34f4b80ea296460c814b169a53347a554cf85ae41927a5c437028e11a403a8a5902962d34289807514b2125c56c84f513ca066c26f86f50e1a30949e48fef10120c247bc81c522161c7c0848f4aa99b279456c830124fe2f82a65c63d184953262778f12a98f43e4184832aa98b0b2c8a58cc6a1e31fcc26190f0a9871ac49ce54c1807a027ca5fc01501b552f6277812f035152ee2e3949a801313bc3c185a7035211140c781910ac60022797c6c91e5d52e68148fb6a96f13fc26f54b5831a346aa59c653180e52be31e8e0aa957066c0aa81cd0389529e7588cfca7b312c416e8184a1eb05540e690f4a37f1af4a14515b8a0218644b65095a2b62f0203ac07513c91ca6313873680eb2b6484a8c1900ea3094494892d0e522d340aa81cd2082308440a88071f1e3d2487a830901ee52aca4b504189624102394d09518322b647648075184a063468d8c23237e140418784e91ece1bd439492ab8c322f028dfc075184a3b2484a8c19061e2b640c68d1b1846113c6088eab100e502c313934101c62f048df808b027a083c068805126aa0e8c9f651bf95b206347649095183201d46128d1b1846113c6088eab061e201ca0586272682038c0938929125a345c9f6512385ba12c4045813d030942563d689e48f0306341878301035a1e040818f8f238211a487b508989321a3c8df4ec997c2510c4f24d398622470203ac9e5213201d23e0c4c7090d01d64f2807518321eb60ed8a768dc3077416a931c80eb1b847b180748ee708149554075969a2f8403a812915b213a40c6830b0ee6308c18081ab0f021e0c0818809294e47023b9c12919960c2c56c818d1842125440a880719a2040c14780bf036e2e1407189e5012a044a03acbe115b22d3403a8c230616332c6108815100e040c14791c1170a051c4f282d9212a02548918bc082670a3c5c2407597c22d34099830b17c22b641808eab100e040c274818d10121e0c0d689e5035604b4098815f1256249c7cc91c1036e0b140a3815101521d243c9875b0f5a0a3c5c282d100ea2f0497e8095212a0814369868f1d6634e2099cbe1169a27941858c11094a2b6418084e9031a24a43e08327058a04cc3c481030f06201c0d68861262e02fc2498bef0eee025c5fd9189030a044c20c83ab02ae054c603835901e24c42099cad9060213a40c6815f1256249c8e081b708b2053c0a893c910121e0c0d581ad006202a43b981328dc32d343708c1113ca050423984850d7a1b246108ec917c2076416a91569d93125456c88151016204c3fe87c321123b2436e868902823edc27f93d918453b261628ec88dc31b2461084950d7a121423986e118461a3c9ef9101101604a43fe9217058a455c0c289e503b242245f046e1969a52bc3648c21092a1b3436786bd090212142398ad913ca07645f0881510161ff484494b3030a0b1416c86e1170a165c2cf83b117dd52ce6108495125224b409491010d122f047588724a113025c04a8bef170a0b2484454b1812a0612a57c6c91842) (ReplayFast.packedGroup 6 0x52c0c6830f036a1e2c7e78cc720a230821a3c72f001230644f28f9b03aa52ca0a4c30f20c500260998009023f399c60840d384fe38c2004c07514b22b64500807514b22b64004880b1f4d002603a8a59092e2b6427489e50fe611141a18009180e047c0b2806f01a62fbc1bb83ab08ea12b46108cc71f4e2f844048783294202fc8628113169a038c88340d395b213a403a8a59092e11141a1813313ca24a44968f75071a2fec7f885010776202494083ed0f0602fc06980cd19f2009c5a6843d1a15047e2878ad909d201d452c8497088a0d0c09989e5125224b40a58b4d01ee047c5f78f7517f614041dd8411081e4a041f683eb0b1e11dc06980cd0c261c147ef84de823f279403a8a5902962d3407b8469028e2b641d1819b0c4e072c18480af06323092057d1b91f4d002603a8a5913ca00245f080af028e052ca4f40af8292309408f8bef0fe6490456c84e900ea296424b84450ac60d0c34484310a0a24ac4938ff502ca01bc01780af18421a2c36a92c1059a11ac403837306ea3e3c03c875b0c6214ca057c2c5026624a449684ad075e1bb42d786c7294e2f02004c149184a047c5f78ad909d201d452c84970fe611141a192410d1200247fa8165198e0b14163806f29523082004c07514b22b647d388090f06201c7c784e9092e1fcc2228009005e00d484394bd034e130c18f8462801301d452c814d10121fcc9208ad909d2125c2228343068e158c099892b124e02bc5fd8009017e4aac1f74149823e2fbc3f992410d122b64274807514b2125c22283432402201c3ef81330e020d1c1fb85630862160c5fd8419069602bc8b782c502920ff493983db17c20b2c1638c211e5e2e121edc13307b653421fec07514b22b6427481330c4e0ff48c6910518422d3466383db17c10526282917b24ca11aa057c41910121e0c40387df00ea296456c8467029205348bd8401015e18d22c1c1330e021404393434780ea296456c813309820ed41db8bfb0a020fb405f91fd2979047e56c84e900ea296424b87f3088a0d0c920868902663dd420e8bfb1fe220243c1811f098206a405f9094823f01d452c8ad9083a3fc44048783100e1f7c1b884e9092e1fcc22283472482158c218850502661c4c1ff92e91aba02bc31a818f0292047c3b7916f08d619f439885db0daa160c37f86c4815f02a405794bc8c6b189c099892b124e18ec31a87510d1630848c694ca826701d452c8ad9184613d40998c11025e12443ac8c1910962f8418093c910121e0c2d38f79209a069c222871f017e0d0c2f983d507de2fea6aec055029a0592425cad900ea29640998c11025e308c27a84910eb230649e488090b4e111442590ff13c9212e0998c1115b201d452c812f09221d648808c188ff31a3c880475995b201d452c8133182204bc61189e51aba308434790150ff2169c3ac884b298a2f840ef8d5d1842405c611813318222b6403a8a590d1e3a3c5a6901d058a4c7280bcc230266304456c807514b240543f9885d0fde3e3c3478c25262a205c8178be1058a531a6aecd5d21c93f463f787df27c5357656c807514b204cc608812f184613d44f281df03aa2f845a68301285a513461283090e531b248aa4133a19204ca379c14b031a0c3c3e3439d83be1892099c43f184630641ce84fd17f604cc3798c2517822b6403a8a591846306461084972792202c7e787fd099a132c26489e5125224b46ae8b4d0296418c88387290612038c5f082f925424fb41508261224a2fbc83f8b8505a61dcca4a93452502461a6aec31915b201d452c8c231832125c9e4880b1f9e133426589e5125224b4a1882f91fa20b14153901703a60b4c93392bb170a03446ae501780ea296456c8c1918462f841808f9704fe38e27e8cad900ea29646118c2113ca3d2c5f083010596394a7a5c1d30669378e0e9832a826713f45fd843f09461ac43798c25299e2f843948b4d1bc60b6c0994de389461ac45e086c90dde0c6426589e5125224b43a385851bb21334950826104be1544a69856d08a11ca603a901714b11bce03a8a5915b2125c9e48807099a132437b86f317c21ca48878b4c8e533e3c4f281d32602301c07b81c3038e120c184872908291bce03a8a5915b224ac4939446873b3d2c5fd807514b2306424b8ad9184627949e4880910161e0c3ed8f790ffa3f3c93d8c21073a04a4379903d20723ecc23a84a117de41fc5c28bc1040a378c1808be105a63f44a508535017e09d49c693029bc713d40d3904d1bc60f5438f503998461bcc094807514b2125c9e4880b1f9e1ff434486b9298a2f845e08fd195b201d452c8c23092e4f244058fcf13ca499c5a68fd1288a02fc81c503d98461bcc56c807514b2050c0948497279220245fd834322822f0405f903d22973bec89fd1c304e940f656c807514b2308c5fd8497279220243798343178204a48a080bf10163f3c21f89e5125224b41ab9039108a41840a38b4d033653340e580ef29a540e603a8a59059a2e141028cc1a67e09d2379c07514b204ec0a184972792201c7c78bfb13ca24a4496842308322fbc60384a106ee33048148083250203d41d58f7b0782345c37983570c4e161489985511bb230921cec07514b2308c60c927b18423d2c5fd84972792202c7e787fd086e44fc7db844d0d121a9435c839d084610645f78c0706ee)) (q (ReplayFast.packedGroup 6 0x24542a4854312f61cbc32b497b92ee1b243868d62916f334c4b289150a92150c45b8f650cad22de3138ff909ca0edc66988b712f6252245bcff9116d446e24993e30fbe47f270cc63d09ca0edc70c94890e66201c22b8518a213156488d4faf8b8e0272682c0ed0c7a0c4425a873a92f7063494d4863926a218c43d4631867a13f47d9863123a91c5638a904c91ef0c248e048dd81da29a2448d1ed1149218e431947f1279218e4318891122a4f5c4a2486390c622a600980250042006c884431f90121e0c18f4855867a215218fd21b063e40da448c5430a921c348c5865119be0cf493d8cd30042218c00d81050c4e1ca418482210a2a25ec48a88911a0a051c5e2921311523ebc45b48a9a382040c40392c711ed224666f833d24f6334c386918b0c4e1ca4184801b0a861b241108f650a221454009843903ca479408a811725ea40f41f0818b112222a446e92139f5e235a454d0631fae231a431c9150a92150c431946d0cae52bc4a248638a92150c43188a90d9219447de48a990c6074c48a85490a86193448483410872342c49e8013004a008400d87d1128a1bdc0e6851512f6484c18088091ef21c7c2f98895128a0d0421c8d0b115202fc9e848a9839a004c01283f309fa051448e8009025e4cda431c33d24f6074c5da946d067a49ec0e6851512f60d0421c8d0b122a4fa41f785f31152484c40487831ef224f418093ed0e3e2294431904ca7db0c049fb52139f4e484a9f4c1cd068210e46858013004a008400d80bf112a1f449e8cfa710121e0c9e88129025e530c48e53d1834e0c0449e53ad867a0d0427c83eca3db052c0c691eca67f077c931503789d240da422c2cd10894cde3158daea64b1a3c0ee8e0c9b2b03b46ca461d81aa187298ac33d068213f41f652ef883222ea6cdc12f1b354ba64c0868f13154b4e4be868f131125a63478968a5871a3c75252af8842221a955c1cd02aa403a42cc859242d49ce19e86b719e936b60978daca0eb49cc83a52a583aa498a93dc0d528b949ce23992af2141499e0ea8624a4cb14540f25077867a0cfc253907681b30cf40098341004213e475f90b9093e465c1f5861101b1490607f81ca9dab122c76a4863867a04a40978863130148e62a1801b044147f640392bc86eb10741ba5191a32247024bdd1fd118613d4277897aa3fb139c8fe5227929a077c4415213a58e147444d842119a6227a8fec4e909c647f2900c013004a008400d87d0a3ff12a475f4985867a2604972898a92f70cf44c292e512f547f619e8013004a008400d88bf25ca231a8fac689058a1a128f3c33d23cd47ae38391d4a3cf1ac467a4a8583ca2a12431c4a310c547968ac8bd0a3c31ac47ef51d58a26066c8f247f9892a1fe27efc4a51fbd46e60c691fe99570c446554cdd99ba25928cfc08f023145ee1178dcc99cf1334673516f8e0e4b4a8a0c62f188944ee3059324a26f12a4374513186e20d14426484589d241c42348844a20b0cb419a810b03824d7a7fdc48d0b323fea0b4c48d02d23dd2414c12f1051406e0a0901aa1ff18ac70550c58c2219d2854c2552426097284ac4210c560dd2842c5470cad40f62e18678a07347ac4354cdb90d21f949f14a0189762f1484089d489772f1481c84bb1d22077c66d44bb897640e44ea81db149112ee5e28b3f176a13ec56090790a4643240c68bb708e612242548bbd178604bc16584bb140252445e35039978a275459f90391ebe2f0a81cc4fb218201ea80bc3b1075a0d54795500386e2107c31592a52261336e8648cda9fe3158c9f44df78ca637da3e5c1290f953f862bc82589d9b3b340d34fdf828211427c3c5831f0d3f46144940a9f830504a614fab895250427acc30117893cbe8bb8bb69dd701147e081449d6f0b2c31a4e8f861e2d3269ac12f0fe1338e7f09074897b0754872446b897a11aa66dc1e1063a4722663c4a90f8a17047c984f7244d31961858b4c988f13e4a244c2585962d32611c4810d8e44da610c18d0e41306636585a90de1304636586c7180f19e48ea867697f734fc1128d3497df02c47534087812e403c043817f02a64b0a3f4cfab1fe906ee0dd841b08ce1fa25f0c63f0be118262db860897a3006c012815d233d2f3611b8e3297931b24a3191e10e812f060399084970b076c8724b4d831a124499b435d89fa0d720e4c21b195a08642a1800b03912b66039812f19c505a67b5816894b313bca0a4a01831a3ada4f2ceeb0c8e132c8c5492b925610745e8492b979a10645e44929870a4ea466d40fb81f60402493c56d22cd01de02a802f0abe0e3403b8f08909701740ba809c8f7b11046f947598086470a398c0bf04e91bfe0ed807a8d8b0c2c9e8463ba2423bb40134635825e400a318c6f51eb1184e9fc92168b070c3ca054463894e47e48d6443d8252311a1ffcfd11ee90ff60f581e702aa442a1edd0fb090d0ebe04a810e86eb51a48f34373897e51d21a5c48f068f1a3c35f90a882674b1c31e88070fbe3e3c89d83fe823f04bc222407583ca1ef2004c07514b22b640048133025e047a004c13313ca002460c84fb068e43045f043478266002460c89e5068e30941a58b4d03aa0c64632434b86162b640c6807514b2002460c813309f60d1c61287c517de126c75b93d1058a30843558684868f2b6403a8a59001230640998347169a) (ReplayFast.packedGroup 6 0xb8403d81bf122a22142018872915303f42a485431151224607e85490a862244454c64d125a245487f8944912341d407ec1bf05c203f4448892510f622c449686d30026009467786ff26d224349398895028a16646d6891c9123002407e81bf122a10844848347116103f60df82e1122a03f44488963115223124b1c495031a2184403810311b9224617081bf01fa1254999891511922184403810312c60764448496381fa06fc9998963122903f62a48543266619344b480fd130e077c44649699306077c44340fd922a004c012862b01fa3a440ef9273028a36bc4378873025e278207ec9150c560cf474681bf0362008400d8d9501fa04246bb8e9907a225c48ad88fe92c722349578d0491af052c076943e91531084682440388420d1e27480ed061632920dfc40305c222a446b8347037e258623a852a91bf32f415a8cf48fc312148ac41bf890a066c4b181bf11be455444a893d128a0b2c24e833d00260094010801b0fa23adc3f0938f12390d1e454802100360d1c18c8fed2216075407f4959859622521a3c8a9068e237c7ed890891bf075c484434785c21b4c454851326d6127c253834703aa235c009801b013e0c74454819b12c60b844b4854d0da614ec35d8915067a15242a186570c7a355c7528e991d1a0e344a4434785c21b4c454851326d6127c244819b12c6235c7578309127a247444a894505960d1a46bc8a90a260b84369815511ae100c255936a8807100c49248d791be22a2452c7e310ce400a201c8a9114a100a463c2c5211511367d982b7089922fe31e941e914b49fc43d489992de1a3c4ba48138832220a318c12f2201100e45482e10a261b4c48a88d7117e100c4b0897b1132254c4598fa7100e3e3c31e89588807235c17088bf12a624542a48543118e262c4648301102a204c3e18981114a0b2c1938403094225ac32b841d050e3a62201c8c9102a254c4c58301114a0b2c4048f7909ce18c44bb83b70832100a4c0c2e10a261b4c4bdc155094a4daa463c8bf12a60b8448a897b100e4f7c40a88c692f73e3c43a893c92a713fc8f54913861a447a45fc8d705c21b4c48a80130a92153401280210a8614ec00d89130d7625ec4a98cc9118e260445f4cc98d7e20544038f8f0e7318f4186873892a7245417088d7122625ec2a686d30a761aec2a4854312a6257c4c0c68f0cae18f4752491392120d0421c8d0b11ae251448982e10d7e52b448a497b8a9a1b4c29d86bb25d225a470681cd111925a64b089811316232475b88a492b31afc8998739061a257a4a4c96912cd0ff61fe928491af22c44a489590e1a475427082e1092a146c46b8915123a13f4484891305960edc20c893d0807201c3ef83011f2e0a1c142840292b31c348ea84e105c2125428d88090b4e235c4a490151279252644a88df8632066c010801b02aa4264920471b86021a3c38d48d78e1a4754270831903360b8424a891522b21d0c24286270396038c28d88070fbe49d41a084391a16244a460c4191c3121d631e913290b30e3c84347e18d7e407c40b461d861a401a283c68f0d7e216440b40d989f2430406c44c5894e0cf4009833f003645dc83b83ab03be077404e42e191ae0b84454439799e218749d642e1926a0e5c254850d11be0b8426289610d9247945c2887e898b0b8449a8f6512890b8646f839711ae24d448a85490042150c00d872f1a0e13e42628507118203f4170864d0c7a03b46c942e1926a341c26289490fc22304009801b072e077404f84f9122a237c283854304420b846a9887510de01cc44049498042230400d88d701fa1cbc48a863d122a25240768d7c929315242a1865691830e5c49a84c503be43923f0c397098a1f840ef91768fc30e5c68384fb0a76152427c893519a6186c39785430c9a131448a80130042036c3f088c10c56221a460c33d1c0637bc6b083d511051f86254833d00260cfc00d81dd0fc1141e254833d00260cfc00d90e503be077428387e187523ebc1d54507a44e105c44044c5872e341c27c88df126a24544a684c50836105c4ac8cd31291131646f83971a0e13dc4a9843109c222cc0c689150a0e13ec4af86f709f225341db84c50fe6230443287e1126a358c4ac8cd312f625245c28cc9091a047c44c4d638c56425c232914c9a0f24d4888839692f7237c43f4965892213bc3c4878b0b4e3f3c78991f51fe9258e2868341087213ec8a748df926a0e5c25488d7122a004c2a480250042150c00d88df2622258c4a2864d061e14344b2889517a2052c35e926d10d61e3c8e088b092cb18ac70581db10f5258e49a85490a861b24328941c91bf47fc4898cd3121a105c669890d23fe244c19e91e7260e247246cc18d036d235e43d8935097a0e5e1cb892490c713e40ea8ec4872f24d41cb886328da2512431c86310f60e5c48989150832139431e88b7295a2a0418488d701c6507ca0348d7a50a074c48448b78832139422b84650a32460484b439790c6244c45b8009122a106427288a9072e147245bc863126a24546698965116e235c46c946b0c7a237a46cc915126a218c6698965116e51ac66988d90926258c95e88070fbe341a4b1cd0512ed235e46b896309263fe4682897a92c7334ca3588d99a0a25aa46bccd311ad22de6698965122a189c45b88d791b23fe446b48b799a622dc4b1849312ca))) (q (q (ReplayFast.packedGroup 6 0x48a43c18f771825383e6d68a03058e296a704cd110395381625686c92155380e23c85eb1f9937c6189832e9bdf13d48794ddd99ea3e247984db983a205547ce4db189620b748334989863226222eac65b0ba936be2af80350699206e32d881a81ff02dc07f4dad96f2280c5c34dab8ebe50d234dc69b0d0d134e0fb82e909a5369e27e90229b3f13f48564d9b895a0eaa6cac24525fd2a0e5419245091612445434d9384fa374a66eccdd0ba135f61408e389aeb184406a83f09ae7488481b4d718ada15ac7d94d6b83ca379a6b4d0090301359e2c783829ac706bc71c4d61861e339667290f69aaf472419a4d4984462e826a0c43708ee11b463693a900860ec269fc25704ba342e02f90dc9a0f07040f24d05806608cc0fe4cf182164cea677c04318d9338e2ad82290b02168a21cc585087133762b683aa887310ec21c856923a533662f0865099af015403c4cd384220aea664c3011ee112362469004994b12bc04d8f7a8e7b120439e840c992b1b3c366913a98e713242064c5b98b635c474383d31d15316e62d8e9707a235d262dc3cf07aa35ca5fdc7fd1f9e41fa5f0d3e506352d866b48b611ad52f36618834518952d861e78d66950b193c79f8f3485e313e427d92e685df0bc41774123824605124c5c38b113d26260cd91d0930f3e4489944618d1e4eca1fdc46107f5260e0e992ba930300dc62d46658dee19922ffc5010bfd25fe24a8fa0922b13b448a489f8076227a318c48b0c6125f627a93ec92f706c4932470b8e162f821d7c1d9075d047e248811e90b7127c42d49778abe3c224b9c4e51da925c61338f1692df075c671496b8d9244da4b4c10726c1259e24894c892c70f048d2495f84a6513a4acc0411c3925562748c7291d70d0447540b989aa02e24a6c26b192917be05d85ee90a713f4429494999ae004a4a2c01320891b8e38686e2925b132477845ff99be17fa223c48f088d02260058088922b123c816490d89d643f247fc0d519b123ae9a480128a3f124c28f48d7813246d2464c4fd279d231627d9270918713dc9ca48b38496327a458cddd04563732454c4e92321227e2b391c703d92276024836d07ce4a5c8e1489b8ac23aa2445c899111636c244cc22d04562fea448c35906aa140a1afc4fd06bd22364468225045e3892446ce3f046e3842445c2331b810d3e2b1834e910f221c445823d04763502445c8871a7e08fc7194887845608b41178d48910b2214112822b1b712216442823317992216707823d1c2511ee28984df08f60712441c56125e52206475865f0cc237ea32ece0b1bf21974703486f96c62d6c3478b60902713a465247859fda12147de46c5862603dc94246bb86162d22326c30d1efd0b8604a918281d702a40758214837f081416c825481fb334401a844480270b849008915037e004c07e8815100e040c0c689090a9b03b49e1434785b252c207ec2e1037e03f49008013031a0d1c2a6864d12be228c16586bb18ca25fa35dc8a3093a0cf465e81290d891936009890905c248041a3864d12b2225431a891c8c9b0b840df9201060213d407e8013068e15340c6833d197a33d4094868903561e143fe8fcf298a22522a6c1b1150a25521a3c92505c206fc00986ff10f5004e009892501fa24f41a38945037e4f5c48a434790f60c541a3853b83b20cce16a833289771bdc1cbc31122250d1e48a82e1037e4804009889511ae249206cc2051ddd004e2a680fd0a760b84369801321921aea012c14b1fcd004e07e893d05c203f400980250da61314677853b0d1e036499490b925ce221c751888281b30b8448a81bf01fa004c012868f03621b4c2628cef094e14342a4854d0a8614ec368864d17a2077485e8e09068e186c70285f7110d009619e8cf51239004e19e8cf5123a03f449e82e1037e03f49008915264a0cf467a8013004a051406c889b1292259c0978d9f03be220206cc33d19ea12ec409839701b222621cbc013004a051436992d326d21664437896f13c2152429d839690df1a3c451812f1b3a077c445481380260cf467a8025028a0c74369886f110a03649b488131146262409785991b552216009833d19ea00940a2889d025e489c6cf481380260cf467a8025028a1b4c9b48813113e052c09790cd1b4e0e3c6d5486f867a33d4369896f01b225f49b488138b323a7a25dc33d19ea12ec48e8013067a33d40128145068a37c46d381df025e21ba25dc013004a051419e84bb0d1e0d1444588a303be366a25dc41713c2077c6fc434792e618ac4bb40fd837e245407e83470976204c45988c31f1a4ccc46492ef1a09204e25d834701fa06fc17089150a92150c4429333102623fc30786570ce9204e48a82e1037e03f41a384bb102622149998cdf111a106466e897729022272446c4e9092a4ccc66f818d0a32201c0768d05258a19544bb845f234d221666f8955129a12541db8419257a201c3ef80ed22fa4b12409c34710fe06fc07e8915110a3e3440993331a0a2232442c885097703f438981bf036212ea1a3c0fd0e2606fc0d883470977375c25d4873895607823e8c18d076e106494d440391ba062439c4347804206fc0d8801b01fa041418e82e1122a100c03d8cdf03ca24940df891500260094010801b19ba0d1c3e84403863a06c4a3940fd801222a4999890911524ccc44881bf01fa) (ReplayFast.packedGroup 6 0x312a659c415002514ee5fb853b038d32063048c808a773604659853a9c5b165c667453b982e0c5429d89e09967073c6598b489c3f3be447f4cb399661cbc18e8f8d1d92304c91d8815100e3e3c82a4d819eca360460b4e1781ae4612608cc110dd536060e78b4928fe32ce274818d06223d9c37b8c1485c70b8ca204cab8c7a1084a0f4ba58dee43dc14387328c572cdc5d2860989d232aa0e3cbf7038e18245fb8bdd1d1a0a3c5de862b17010336066906c97d7096c65982588c13295424b8c152792202c7e787fd1b02305c18a92cf1eca304c48c891d170241fc5f586091b170a440044609862a182468a4d8189ce2b5437b91b916920c4c6c0847b13c1360656a84e70dee46e45a48313092e4f244058fcf0ffa201c7c78b811b02304c16b8de313c13606899907f0c4e18f45f58fe5180518ae4f0820511fd11ee0e9931a838f2fdc0e38ad514aa14047d3880b0ffa11ec60b8fb5001205b46098bbd214e1a247928b81096f33a44f0447b8e0e2f747d3880b0ffa140423d8c130d7e40aca15447b8d56429c5de41c7a666360460b870717ee140428a816d15063e3452a81c703a627820e3c3130336071c23d80e3076a0eec70b8b1916362c3431584211b16507c3f2880710d2146425b91489c2f038c7d388070fbe00246018d8b8c564ada6c0d333182e295456a910f16913596a1d94989ab70c44a3247e18fc23fb26abc315259d352e04b8e8a948301ec4f04a3f948228fa682c27504da15c499e444d9df61132670d2b122c529ce25581d102aa060244ec4f9204522264448871060221f2118c645046120862118fe88e0b03dc87a423384662212362ccb5043e104a353c3d316c117a624b90868b13074c36244538e0e0a347e4401fa886007a16fc23316ed04860ec82df231d007e00f86a70c1e1c94673924f0e0e4c3a025ccad1742043a00fc01f2342012c09080470c0e084c1698335021a011c33b82d301be096c00a90dc857b22741d642ad80ae1604410404b8096048600f8e67063a472419a82d316ee02f66dd82371c01012e0258453063a0b4c35b8d5680971a9c05e82ad0096399c0a2812105171c1c17e40bd88a61c940f9801f05a602f491c82bd042e0a2a15ed0dd0ced0496092815c817b0cd422981f3003e096c08582bd017a13461a08f8a817b0cd408586a705424a447e484c9099a02f2229c6070426002c10c801f0c0e084c02580411de60c745bb888705663c7c8e4917b1c010a3626682fc85170af4151907c803f007c14581d303e6481418e871314024724350828d065a0c2426885e9051a07cc9028ff714e6050c38285ad04250a3627f824f05623bcc1598452851732ec19a8e4b0231007e00f8b77051a007c14586a7065232bc2c4401f85161a9c00f824904a6046419485898b1238ec13c8e2c8b1309dc13f8e4885171a9c00f871314020c7419a832d03a6472418484d109fe1a841198b770b12042c65c8ce11a0a385c6c0828b1c29341618e8659052e1e8c5038d4b04f634146b24d4b9a0a356a670ce451b160a2c71a423399c2352c65c8233044a38d2670ce1f047608ac69d8cb91c29007e18e801f066a338408691c909fe1a842c48b771e37352c70f823b1a75352e11a82331a95162690285ad04aa07d483e909a803f0c741698b77003e1a848e4828d8f6232e49d1401f9e3618343898a010bfa19bc169801f16ee3e4490286a70aa216242c587b10212104c1464f91867e0d0420680129e371c9433a82d3063a2ddc35b91c9196a1ec2725c24f172d226644c8e349c870a8478d4d3999de0ea2553c2d7240d064e553819316252f4e91882128d4f399c3534bcf8b5a1542353c6a7179e17f418e8bd304c602dc8e4811497a720c45e7c6a703ee25b439284c90cea24ac2f689fb1f1646f25e5d1c906611a9e0fb860f0e4a49fc6eb933312da098427f8bcf17962f4c39286890d4e305c47b8b528d4f1c9434486a70c622d22353c7250d1223dc188891d2492304c353867891ef052c80e8967058a1fbc196810311ed2f4e307872517962b7c54b8311249251e456d4bcb912a2f2a5e7cc1f14ae2d2c3448ad7029634e43c485a712ce303a5e5c92b23791236275848c925719d42c286788d4313fc38186a10e4d0a3600991f11256392c74c828d1c8524ae4958bd3179e108c5e54f8b867e103c00945e99f16468430685e89eff4d540284c998022008c0a291a28fd306340a587e92979007e00f8c988bd317a433a4f6192ce3d8492e4f77884622a27b8c4d925ba1c126bfcdd304f635fa715c2811c553d7e2b785750cf13cd621b94b69e6703dc2084f1f89fe114a78bc5e10cde3cca789d2430b9d3c262c9924311091a9e2d486a69de30124a2f4ed98a6a44b276ac3150661172e7b283150b963c2c36787449d53052c24b88a89d4b150478f4baf8a024572521cb3906222eba520ca41068a290a751c2d505a60292045c1d9011605fa74fc1571db1358627e84a31f651e7e2ae879e88bb0c3c87b86c10d86117437b850909ea063440c8d610f021e247bc875312fa175c2ae83cd0f3d35860c68d609d1b0a4c0044d158e1a3452745c4af1ef5082e00582d3041642a271fc427218d38ce16d80991fa538960ea8f5e9c3b1c3417f4215834e06ac0b180290322063c03882149c33306c7558c129c27048c15d4e11886a)) (q (ReplayFast.packedGroup 6 0x401652d8f6b98360c7c5a74c0389de3fd4544cf6b023d05660cd83190e1a2a240a2831d2862056480e90050f0a300c0f5810b04b6221c5c3501d85ce09345f55005863a0c6480281eb1a054016a4c8c7522b2400607b84dd8d9e3b920acc31903361c3418e8145151250c480282e717d6056426e87850216300a0acca890632066c386831d028a50c480282e717d65264a479001011a056477286cf22a9056607b910b126a0562802c88504ae2e1a26ec31d03d61d1424281c509ba1d0a800c31d1fc12a2618e8a891fc307ac3f04c0398063ef27b4d0a10c063ffa673c06d230d2a265448c7d86323b02544ca8901ee31d68ac8c038632121488542ff8632066c17f4a898b0a29fe7729498948300f4a2b80da93cb339c4664145828a0b7c7464547860227a216fc6c905ba4bdca00946b0cde252440881f303ee09bc16f41459d1a151c0a248a187663f82445cb33168644f45a2454793ca004c254946b0e1a18fc3218523098e13342a388cd1f49151e364915913ca004c254851112d637647ad8019004605744a241459d1a151c0a286ab0d121b2421f946b22aa18fc321894906123e9464c82c5203a290418088a0828b381463e86c9087e51ac8aa888b1bb2191c4a48309028a0b145a68a4106024ed45448a7514fe10744544a419f32295a0a2c1452429151e2a38e8c9227191c00942bf83ea07cc12b414583f2004401181f3028a0afa2a3c6c922b2222c2a3885986022d422a3c6c922b245541848547058a2162445d46b0c8e004c38686c90d5605b430384cd119a1b8a42ccf991695151ea35864700261b2418e915903ca190c31f85470dd623447d245478d923e4ca3586470026190c31f91590b6a170c65a85471f4a1b8a2a3c019002207cc46580a3111515062a085468e6317cc39848439f86462a416c4d70385207e1808c1c8f3b24846844723a85a30722a3c5470ca11c2e07b8f688dbb1c5438f45038a06344218fc14b031a418c18f8fa6837703b40dd469989f6463438086ab0d0a25ac39182db1db50f5e60983d714a9168e7ff82610e150f5e1eb8b370b4607945208b488b473fe41eb90030d32168a35dc60b0b7219e234cd3e50d7631341658699174e0c9a34ccc030f75168e62682cb200a30521ebcc1307ae29522abc09924de0ecc12c43d783360f5c3868319291e400c2ab90d522b2191c31f86430d9a004c7ff907d240a19e22abc3d720063fe42ab81c7102a201c3ef83190e1a0b2c0cd8c1528620c047cb8285050e09fc93a92371c6d155e8018ff92056303a1ebc91320063fe48159003182e1c4c24e82cb0336196435f830d18ea13cc60788151f2e1e744bf80af100e202414786dd0aae18cc31c8f8f0fb644ac25f86fb0d32210c416881f0bf2168c21191ab07ae069442c4c758d7e2fdc0e385010c1a17fc75e8c750d121ce480091da9227400c7fc902b1226303a815d06520561f82832cc4d182e305418686f70602451282ac7ad13c1411627c8526a06f03cc036502d86320ff2815c1d513c1400e8018008a00b305ca468b48a0070a4c7fccb3717b93bc60d881e102693ae69bb915123d917c61e085f0966f2cdca2189e09d1712bc04b93969a53170c10293028137026c8544d27a56609ba68fd3cd022d022e09e808a966f2b5452a8ef1166e25860cd831303ae25840e24c4d8e26375c5004c038206300a59bc9e120063bc4745852b08e243042648ff9081e038c206928121ba12248bb8c4d17ee0cd416282d31a3e318c96f80a30082365c59b818d1d71347e08c8d291a3e0d9c13b8d271a420f3c4188d2ca00731347788e8b22ee01bc08c83670a5611c486084c91ff2103494090dd066a0b4c8014ff99ff20c247788e8b0a5612248bb8b49029649743c58fcf200a05ac80fc2c506694016626806f022e04641b380b1020a4d6c03290039bf237346f9838d045a2e627fcce8b06613fa67d790a89fcb0ea47e9c3790cad3a2e7458ef09f67182c2db86789f5f002ca5f4fa189f643020d1c41b03453e2e0ef8334997f1b249688cbe9de32b54778927f13c13c7e88f828722653bc67788a549de7136426d82f898072d248f68c029de3303c24b8b4920c6052c764c285220d38d626484d90e4d313671a8ec924c50fc6495867507e20eec6264ec99c6a3a2e0ef89e09c9706348694e498b0a1bc21d7c0e3075d38d61e381c7181d0fc633c83eb1de20fc2708c41f2365320e07b80128e6308143984c81841e4942626c3bd0cad24762a580268a771afc80541c7838e2b5225bc0ed21cd071e0e38bf70a7612dc48e8bdd189a244c8ad8bbc989b2d2484c89e09227305c60a89131825312e0428091290924764f0862b923a24648208b48896f14ec0e384b717ed174e60b94b5182912de3158bdd096e312c746818d036214546098c15102a0a3c1808135100e2e0470881e702060b6404a81290a9a46242e94c4ba832305c609911f182912de5ee828f170212dc5de462b8c562f7474682dd09625004a3586470c8618fc83280131f4a0a3c476462b8c5631345de8c4b05263202625c6ab214d18ae0d8831b05ba14547c68c4b28322e9c6ef81e7051e18ac2e1809504ba08145de4ba786023052315c1b10c562e9a640cc81190531360c68c49189a0c44316940b100e218422c845721a206d26c0c5ed0b1e195a625cc4d0c12) (q (ReplayFast.packedGroup 6 0x39c60591231a2d039e75588090fb613bc20c863701ce111409881a50ea20d2476540eb8e4219640758f6b0bfa3072075c30f031a14242778431296a206437b86930f02247c491845d10ca21ac3c18f790ea61e3c0d593f7015a175c46c8131025a0f342fd80eb0676209a390c5fd10b20c342fe8b5105ba2d2c2458f7d1fde1a248df46c78c2223fc93d86730b823be2168c12300223a340a282d10bfb1c1c35582dd1b6241bc0b685b520ba1c9426685fd119a3e447e642d185a22e144f544359f9a4c2a168cc2b16a60b4418fc28f17150b46180831d183e3aac403880902061e0c21a812905a2051c82091c085a312c41a381e71f3908560f38d02834f1b2c363913a8247243c0918011028a069c52f8a2f058a523452e41a782460b140088145042a3a3c74681a723fe048c00882d10d122a2416d831e85a32d441808720834f048c0088b4b05b6069a10ac2c518ca2d4a091ce8d0f3e3a34008814502460b4439181a79d56202c7e788091ef2169c3c184ef057e2d4451788cf11a62ccc18093f7025e047c16381a707aa0852391c1451d1a004409182d10e4647fc663831f061e1cd41478a3c8e6b50b45a682c717110c7e4458a2e85a31cd45a982d123fe331c52f8b8b180244f45fa42bfa96a052452e4123857e051474680110e6a145418f81231c3228ba091c43f029218c43448123167d1cd628a8fb0857f051474687351d1a170c00884ef0e4612a48b68fab18320afc344869f0d7a34a44f2830d19921fcc6108b508fe7170c4518c068e471fcc5a5872314ad1fce1878b4a8e6b307c8b6869f0d5e170c25491ff18320afc694903d0c46152460342d1a7162dc4646942d1515004674682d100220b743558707033641744668f91208500461688e8d002205540e88527099a070c8bb84bd09620b746dc8c1922fe016c6538de71a52279229eceab100e3e3c27784c303421cdc39a86330c721b04222401180220b44746814513d6278c2458eab10123de44f488170d1214f43cec28f139114f616e84b10b861bbc35e902086eb1b2c694401185a20044382853d002607340aa84b105ba34247ce8375255604a441d890a8a7b004c25882dd122234221bac01309620b743ce40119d1a0b4438290f5028a004c07184b1087e0b7468492ab0a7a00441b5927b11f623d448088fd0c7a0dd2168c2d120a21fcc16884bd13211fce16884bd028a419434489670fe621744f5881713d1419674682d1097a47fc5448e8d22be27744ed913d13912a2609791ff095213bc66385c1058a1ba4240949b075201bc1a18a8902c534de2e084ad1a6d0b46168890f9d1a1e7e18e86ab28f2457c81f4373861a18f41b9873885a33a340a29065121e27a4832890f06020b444c8868d0dee0c0432c84ef025e12444f193c9100e20247c787830b4e3de40d3811f12fa0cdc1ea830d1fde1cdc43b879e921f10fc4878a5d14ae0c341808f7d0d120a3c51e81231491243e21f890f183a18c4344828f1712048c5e2490f892204bc32c84ef06021bdc390868d20da4f2440388091f1e1e0c2d38f79034e047c4be80bf07aa0cdc1a185f307de243c1868fef0e6e1e7e36186330f3d41b618087210d1210fc5df812320cf0a3c5c141238b860b6c091506589de30ac60f8a5f0602122c9e4812f10121e0c2d38f79209a069c08f871f017e0f541a185f307de3002091c205198a0974161808d0245416e144858286e70dcc39b504186162d4a641d0f519064102824c6ab05b608149a88e13002e3fc604690a89f633ec452f469b8e0e1b1c151869a863f26444de831f13c53ec660f831f16a5164e82d82b8843b121c2c9821c8e4313bc3904defa4d63dd2411c2051ef21e0c6f7904d034e1a2438f80bf198a17cc17482728e431c848788966888b3aac40485a70916208c7f884449f3f07d40f982549ed73e1c75588071e3b0a249a04e19a96a297242fc30d16a51fde0e68de685a313bc1688e1910be130c3fb4e1989de1c841688a5d14be217c7a647f78e3a30743188a5c85a33ec43fb8eab12ce295a0ddc741061206ea0acc647074505160ac82d1028a1eb44f34a838c2e4c324f2c3011401168e489870112924de43078607099227947cf85a328390b4616883011ed60514541815909de10fc49889351c322d3c6138809031a244c3c189e71e3a3e561478b86835309d413780bf05d23e540d44f1d85b2081404a81bf2152085c758827504de02fc13081a9237a4d4a489c6a31bb10b465418145087e306c70c8b4f100e202418581030f063e64147815902be0514277818d086a470446c81ad025a04c4499892f05a2054478e425b84b6244c86a502b8a6a16e4981500586e2105c40743239cca0c8c7294f6b828a2f0a541c14502b242644f34159828a056452d44b7883e12da0acca8302b205145a7830b1d9e50b43c48c270b4e3ea43448966950705640a287e103aa279a26ed15909ba31f20acc14514b605640a28f6a8dbb15cc1d6425b8e1a48920acc31902b2051452d4159825e05640a2843f15060c74277870d0336523ca188c1b0a3618c4403880910161f7c3c185a71ef23f3c08f83430dba059490d806f126a0b14707825b0b72345236ec689063a051c2338fed221607ac08480e301ee30248708bfd20920fbc61385f306021b720acc159028a401280ec30b169d) (ReplayFast.packedGroup 6 0x19fc82380a528b6089c371417f93c20b7425886b102823f048f0817f22ae1ad234bc4a30d5a16d4374431fa0b64d020e3c4172239039e0e386b11d1a0c7c0a082dd1f82478486b80970b82462407345d385ba1ac42e9431f838e0444746879f00221f0c34b87210d62128ca5a831e8d2f21645a8879f0fa22d4c51788d3119e1a5a3e8c79f10bd1f0e08881c71d1a1e7c5a5881f06af1f0c3e886bd0cfe0d5a3e8d38b031a3d443e1435786ae295a3e1cc1d183e295c37b86f28f3f25243648511094610dc3588f470dd20b742da86e30032008c0ae89450e6b191ca35422783e6089c465413f827e0d7a391cf23004e097c70e472194ba1c2e0a48c2a8ba73d54385453d86ee366a0e3c01102223a3418e853d28d625243238c0f038e20440f28ba71bcd071e0e384e911b61f444bc453d981e174c5a441118022044429e871da192278229ec111002214f405d89e08a7b044400889e10a7a0554385453d822227a4088853d0022278c180887710f220fc4c8470b8d6205048f082dd1f824f6469e86ea8d8f191c8c546b59a7a1bba29ec11128da27aa296c43710a613f422bcee128dd0dd63658fcd1dc2445a1aec4190d6a49d21acc35908a1044625e811100220d7422b8374888b0c0452e437589461ac42228293051e002451e83751491115e008811106ba115c29680bb06023d647d388071f1e193435884a306ea19fc35e853c8c9b0a3c5c4452d86ba14b405dc953017514b61ae86b1094614b41868fad058e0a4c5c4800906ea2f12296cfa710123de44038f8f06ba25f42f9852d051e238c470883e8a5b1bdc35884a305b614b42e186ef0d7a1ccc31386728a5b193400443838b520e0a193c52d064d115e00884570221175e7dc82b111fd02ee358819b086e144c38380bb09fe175a22bc35d0d62128c1498009177e0dd483343279f020c9c234845720951aa631e8cdb25d51a6e3138f328c5718f445b94ac86bb0d74383819b119a320c5de9049051e2e021aec1b1122e18ac60a8c0f1236511c52a41118222499c1ae4637886e15c4782435d802251b460b411182220044a36835d0e26261405d8c16878b05540e681990a26066c38387052242137c48e83c481771c1c0cd88cd0a2613fc0cd84370e0e137c7ec92e5009a1aa4251869b1d7a04ec8e18f030ae23f342a880a70b5e009c37780bb05520a2a1aed46d002218dc1ae46b5a302147231bcc1709461ac418fcbc7063e0dd62e182db06ea1bba1aec01128da04444aa8c170946111431b8c0114be30ac0048fa70602109c40487830fb63de41ae4637a8da307a222c155039a05047ce435da49a1a242fb871f278241341a1884e86af0b1c5c141a986ae1142088c863002211141e3946d03523f0442a819b0a261ac46b0844b0686307c274894106ba18dc52f8bf5181a2e2c03981108c6f1ac427e8853094610dc2e182db28061bbc26f83bd1f99111600884450a020f1c289947b03361c1c0d484370d52175e9728f111d7911161e3801128da06a40cd843709fa11142eb85db860230aa2ebc653181a00243178e70888b144c07b870b20ae163c9d340ef81aa03bc1df825f1da506a60e38c7e828b49ec85e8e1e826313e48dd4011802204c2079c0f3035100460a289e5060205140088e8d1bae309a098c0110262279c0a284ab00224bb40ed84451f2914f6a108008888b061c04a8eed27fe445408b41a983b605540cc8f9b002606a2168c2d9012a45fa098c2d102620c3c52c801114b50b460988145002213bc1688a37133a0c340ea8f9b210229f4547863d0dee1cdc147886510da291c5258f790f86081438e93f7064e1a242f982c5198a4d1c6ef42d1888a00445a78131025e051400884ef03aa3e6c8408c09184e18f437b830d0e6e0a3c432886d170e2f0c3e183271bbe0b14411420d812a235c92a85c5114106a68048027027a29ca0a2c14502623aac4038011035211745a741a985a2176c2eb8011041a14f42fe89e682f3183c0aa81270e0e066c4668205035209bc9288f490396097c9b28179007a016c9b580268bfb1c1c0cd88cd0e0a004c091453d841a04c416881450bb60c342eb87071d56201c7c7801124f200245fe862d219e22dc604870513cd083609882d1028a175c2ed830d1d5620243c1830100220c74746820d05ce081492880bf126624bc52d853d2979083609882d1028a176c2eb8e8d0c1e0c3475588090b4e1e0c180801109de10fc18e8933125e296c29e812f0c6252f408f8689214e2ff44f38f7507a20f545f8820d1c1e39822edc0111785175e1808011184d06a610281a88b27164c15d45478d6a334a22ecf1d1f0d0b4616884458022279a168c14502623aac40485a7002210fc1868f9905260a3c1628009170e2f0c10288ff041a2ff45f881519bde25ca0a2c011183504c600881451851048e09381cd033605540cc9121230e320401340eb84c209ba073c0972935004609182d100223a3407380eb170a17f42a391ff05ba331c5c285fd13d20c3c0c682dd09de10fc40c86890dd650a42da86bd06ca43dc73488650882483a075cb851379039e1688e8d0022048c2fe80eb060227a474681230bfa004416880eb1eb20c04390830f031a049c277843f183a3e1c7558f670c4e176c49e8937127224ec40386fb0d8e040c9a08bff2382038c0a38151029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ec2d18a3480cf0024383819b119a019c52f40d3888a1b4452f80d3146a1be663a915918fa526407b86cf04c21942069ca2f0e1a006418e819b063250c4359878105ce034c72846d180220c740f58de68c3b40b47f6878502b6191c07f45578e2628046eb800889e713bc2798bf688b70a8c66240119d1a313400843279c264d42168c4ef103e0442106c96d25523ac2033c31904b500460088067061e00c408890c900320c7416886ff04190b460088067006227a2106c3d701e62972033c0670f5a0832033ce8d041a019c1688a5d051e2d4400890c900320f5c08882cb13ca123c35f8f9b03aa05145c48c0b17fe492c2f8859717e608142ab42d180220c34864801907ae019c52e8111025e0b2c193420d93d2019e088801121920c0439880670c3a400a033c6f9060213d408890c90032187437b830d21f221947bc93f70be62d2425581db0a4a133426392ed0a1a3e6c22d91210e5e05549b5828f00ce083482c935d11da049c8c3406785a20554186872f00ce1b42168c2c905a22e02368c28f0ce6165c7ab849905a22e62033c067090e163484286d08e63004418090c9022218744f046f98602044486480190c3a0f5a079cc250221004608886f901e60c7437f801113d11be6079818d0022206418593b5036a1e2c7e78a5d0222123c09793c481e7004461589e9107a2d42008c0f31032206c0088111063a1bfc74681b106024f9408089df01da3632008c0f31032206c7468019031a0444347830106161be43c086f309de4f94529854d0f121e0c7bc81ad00221cc4524481b9036044418e86ff13d503ce07988190de620fc3d686f3107e51c44de483f932228bc41ec1d50fc103ce40c86f314be27ac5a9894121ea049c07948238b66475c80b481f825e0b2c7b6846922d1206e3798a5e9033432400c905507ad1836306878c869f48b417d403980720d3a38dc4db0e35205e7c88d1685a3073416845d58aaa17523c0c31d1c1d141e283811085ff1c3417f408b85aa022a3bac3d51b5d1c3e3878cb08e3f47fc66346f39d6e044208fc4ef023d142e0178976899f0194a0d445f8ab650921e6cb3715cd04fe252813e8173133c05c41ab902a044200cc6d30031046e321863f0c8e004c2a8403186021bdc27a8111061e43e44328f790e3e1e04285818d0d7e1f1c22f8753079a21ac3c781b70f0606ac01880a90de6046c80387748ee70b4c3b94811878e24a23f9c53529151f4616993228f8702dc882479f8d96308a043c33d010d1e0627a87808e37135449640118e3600420e4c1f503911c8620b90888e1715fc40d46b589ee127c13a826f016a4a4a34bc30d208118363f281c689bf0a046c6411182221a5a179c2f309bd17c631e8cdb0e710446864811087fb35c42e4435f82860d7a0cec4f7086e0eec44e9281033a03349f88f22868318341a09492877f07340aa8199108e12940a090330d6a0aac86f435d8c8209842f843478c7a0d721a0c3bf1e860d4c09c8efc844f191ca0e8c950ce9071e1db81c682231a5c11383470222113c00c83411835089e08886970032089c1fe828f17aa0afc5d943fd80322842113c70b068e0c74088869707fa1c840f38e8d1292050416c820522ae468c81582b90546089a390c3fd02220afc385c0191f290afe0a084a505b20afa1abc49327910d1e08883470d2e006439781e906ae279a371cd8d0d5b09ec7234357894a066c0aa8127039a06648908dfd26d624c4013434782220064008834706021ab41ab8c848d5b0c040cd81111d1a006438683192132523c12d8a0e868f00641a386ad18511ad60aa81cd033235a2356c3191cc90d1e088830929560d1a34bc0190022304a088c01914b60444746801100320f5c27f86b71d7a183c1fec019178504461fe81110032309c00c8011060230a4499892f107d0ff6088801907fa407434b43fd9d1a0c7435686b503d61c3418c819b07fa1e147f694310c8e056c6e280ff04ee373a35ace8d051e1c3418c819b286200645c38bc30d670c64386819b291e2524a4c898904be098415082a3252219fa356ce8d063a3f8400c830900220f5c49a89310d66309c180870d033650c4147828504fe2e1c5e1819b0e1a52644c48d831b860984151810b0cfd1a5e00c8a5b0032418c5a7467fa91e2fac2dc8bce86af113c64743478032279a1a0c019169e52d4613433f867e0d0465942bf868e081404a934282ff3ac457b4149a2b231d463e86cf01ee29fa088cc1b0033004408880191d1a05242e9817e844f1c349c8417f82922e144f0414982fe43248288b4902921a2440c8c148293052460a417fa192305c0bf84a90a46132c8648949231618fc32189191f4905fe8648c17095243244a489190d921ba42da86e28293523452a915f058e2e02073c1db0c49008e36484a925a20bc200cc90f02220c7407381e700223a340bf80190602008c42c881f0292267a011c01906020c740f3802313c2089c549870b1919089e35884a303d20c743648bd10d2e2224371402396ea089c5b54019803226f44f082bf0e5e0d5a00cc67f13c21ab427489eb0d62128c21b81e90d922f4434b86e30032008c0ae89450c8e462ca3184cb06123edc094883d11251ab660f86b1094607a43648bd10d2e2484371467f863a079c5a48b53044f1ac4251843703d21b247028bd10d2e) (ReplayFast.packedGroup 6 0x3fdc34482d107ad02be06980f3035620242d388071f1e202c274803102220b2c0af80190e0e02bc00492791cce51dc1eb8c01025e41ac08f883b0bd2165c1a18bf500de0eb2057c707006206ac40485a7101613a408882cb02be00643078af707ae486c09782d10d2241ac08f8469029a17a42cb8343071e00bc03780af061a0eb45fa40af80620a3c03c87630f7233cc05789eb17ea49545c540f381a600c4088815f002200649198c1f061a0a4c38380090c1e2bdc1eb812f01e60b445a58689214e070c5fc84c9051e2e0c4f1818310ca169c08f8f7506864e120c1c739292e1a6c6024123840a0c9a075c2092055034e022803102221274165815f00220c7409181ab100e202c0818fcf03060c0449e8ecf0e1a2d4418c94990336034c4c4826128620a8c32680eb0cfe07ac0378eaf028e05aa0c1c123006204441658f97061201140af8011063a0a1413f82930012065c0c1408180de0234040816b1dba051c86541ad8b2e0efc35e91f6832f1c340cb81e51af6393c6e141978e1a066c075943103d6370a0c1c123006204441658f9704fe0c24022815f00320c74173870d26fa38c2091c04500620444165815f0022006418e8c1d0602060c4f1812301d6034a091c31d03ca048a0c1c31d05ce394a075c70d0632066ca1886b2808b00c408880450602494c2ed81ab10161ff48fb859718560a4c1868009015e189c33b40458062044416580451f2e0a1c142827f00ef39c4033cd631b190116008803102220b2c60f9031183900c6746804503ce0b6401881ab100e040c03b830b11b2038c0c681b508d21534404878301d6019c5dd89d5012a060c31386470b062f1a033c04505b200c40d5880b0ffa20243c18111092a019c008831d040a4e1c92780bf19f204a49d882b90d121b642cb825d05d2025410a40eb83ce00c40d58807020601dc18588d901c606340da811110121e0c2748067008a00440cb809509a203ac7ac905f035903ae022809505b23e7c23480310356202c3fe8111092a08140df90a92056097410b85970db21a241028cc5054644ec075855083cf00c40d5807706160a3c5bb880702062364071818d0a9a01145bf86c503ce2e242278b810b4611745c541e7806206ac1478807020606342a68b7f0616236468d830117160a2414086471c6d01de746811106e600c40d588071f1e019c18694970c4e01dc15f86bf0e5e01140088739167e0c7418d92a9024e08146f5860f04ea079c0688109102e2d1a1b9c37300ed0efe8e685b902361d1a1b9c2bf00ce2d4c2d18b3e857f011416c8031035620242d3811100ce004400c8b51167e065c10282bf2056343c9ee8b488307104c08981832311065e18e81e70f9d01de033828f166500c60228077032e0dcc1df803102220634008840300222efa201c09505b21afc397820504aa3e7c12e858b088a249475890a926ca09bc201806b04c2301420985510b723cfa222c6a308b50efe0338011063a079c03b87bf032d00c60188506859332b4362407785920c94008819713c60b2422283bf008a0c2c2ed8913177e025416c8205037e3e7c12e90a926ca162c00d8eb104de09842a885470ada0ba472a8d471b12396403b8e568bb70c04283c01118390efe22282c90602004418e8c1d207e168c008938885930b242228e8d0022168c5df43738022419a164c067008a00440888197059230740c68011022200641478bbf1706081416c8095057e0974607848f0d1e3d740948eee85930c740f381351419065e0088067169505e6220900282474eec5a54067808a176c033830d0222048c16482c5035620243c188071f1e13a488f912b0986044435f872f00321ce4a108197001205e44ea8705177505e628981790bfa27220cbc9e90e0a302a091c19b022206ac40587fd092a476c34486bf10121e0c4038f8f09d21cbc186873928420a3c78f9497225609f426186f5119a0dcc093819b02aa006418e8123032e27540e68199030218ea0cbc2d90a26065a091d03f13921c140c0812317390dce5e2837305b2331472d82e91c890dce4e88705173d070e3078ebc80cf176c03380448303004c07b84d080cf049c0cd81550022044403381cd03321c14890801303864eac0c041c385b202547768f9f004d060618e903f00ce1c14009819b224207340aa8199024e06040e1844f0e0e23340139009027a41ec36841c3860200441478bac8303019c14981810bfa00220c0c11100ce43d4071870500260734008830d03861eec8398181175a141c5d141c38fbe3e3c1b990f918f21c14506419782f200220c0c4a502aa05040c0907b1bfa406c0cc88ef11e20efc0cb90df09fa070c15582a7224e44fc7ef45db808a176c3868319033650c4093819b0e1a0c64a479099051e272443d89d5037e312ca4c45db833601140aa831d024e176c383844f119a27ac0e68705224206640098027201204f4776907b207e1b468ad9187041e3dfa2edc5db0fee27aa222c011183d019e00889e2808b2924149844500ce0c3408880670356201c7c794970c4e44ac37a911f10161ff452e8009092a1afc3078af70da2165c4bf86d9058a280c3449351040a384c02292508da3183c33940678526019a222c01114ad034e3f08c7522b231f4a4c900103d5019e0338011063a06c40f2811100f62642033c0d300ce)) (q (ReplayFast.packedGroup 6 0x391c20187628f9f36543f547638f9e036a06ecd4d1cde3884016823511061e641f4876101ba1d8c1c283bf99ae0efa06ecd4d1cde388411a88830f320fa406e826f016a036c02487ed9cd2142c73547eb84ee38e23e7c0b103051efe11a866f0b8a39c45bb82690bd11eee1e7889e8ec739bc735842d0a16335c7348d8d124e379c7368679021227f232dc65b19d51d7613d82771b1a38e412192fe800b00a400240c180523c9c9c98cd6800b1dac3b080c1000a01e239ccd6d1cd6188c2ac8e6d0e6336cc371c6e31c8d0bc61c282f08c4700d41e891cf0191187e1c282f11cde15d40f98035068639ac1d683d101921da43e4834d0ac639cc3718e470bce187c13386230b5623e48de46e384ee38e413d858b048a3c1c6c642f1806a0f543ba8ef501910b4601a81010e621da43e482d11cda15641c5834c85a319bc6d982f0840738842b380350405030e05580c31cda1b8c1684731820203222a9c2430aa51b8e2c282511f05030e1c580c28dbb032477b945081870f442ac80c2885f15cc8b3442d87220e3473689271cd1100e13d83bf9b1a0d3e0848de68603099c03b4295851239c2080c3d307a239bc3ac8e6881bf2b5c080830122ee0d3c0848d8d0d5a04041809177069e04346a690c90f5a0a547758da3005604246c68385016a1b7c06f8e21009208d42018e68852b0c040809177069e0424761829509a2363408687c509961334466944b094e39ac8648fb301a2032c78791291cd20de4795842d05423b8a1a7c101060245dc1c282951cd6432432c8d6d077e042c1a78d8d085e02a43f58767018d0efe0808295077e044c03b80b725290efe6b68d4d0052040418087c50992512c1c282951cd6432432c8fb302260efc73483d1085e03243b387ea877f129c2bc8f0f04ea1e949f291ad1e2e3dea180c1010602353431d83be885b09a431083cf1cdd0efe6b683bf158a0a5486483011a9a44647348e6b1ada0efc578838b1cda22ec45c80350cb203243b4876d140e1fb421683f70dba391c138827d0cde39c236ec2610dba19bc1338e711c420a2414181ed1b1a38e411194608dbb09d433a892b04a215bc2a886570b9e1b34193c69f0e1d0c0673590c9060235b41b38e69071a2bc41e78e6f064e2b0a201c9810eba335a193ce6b071a09a41358e471c4208d4472805300ae09f471c90dd1ce10c0614a8e6b2192100c1df8af107220e347368e690b720d9214ac10106020c9c3e29177013213dc0ef810d1cd635b41a78b0515c60a545594327860204041938d6d0c7704346f343279cd60efc3798b051cde19ac3318e6d0dc639c2180c1010c76129c3e29177228613dc7358327060204240688d8d1d8644a41bc86ad04d23b947378e710cd2186e1fc8b10860339ac6b686f31cde186c180826104d9186e30d94950db91bce1e98669160918ee6a6863b1ada432473583671cd20e3457c866b0cc619a47368e711cde1b8e2b48585271a1784828861a8c7702fc0808119077e077c582829315c5188658080ed1539100e08087ad077e2bc450f807315650bc61688e46820326c44d28101135a0bc43e284f71cd60d3c6b68c6308061b8a1a7c73107a239bc6778e6885e30d3c1788d6c820326940808d6d1cd626b4201807780ee391a201c25f04d2036c73780490de50bc686483671cd226b44d5834513c104066a689ad05e20d3c25387c509ee39ac37a83d11cde39a430085791c4208d44d1926f0b8a4afc24083790cee04048ac8656869f0efc4d642f1935a02fc4d9863b05220d3c4d186210f8a13ec27b840305a609d412e85bf05e118864d986211cd50d3e7389329069d1b4605f8e6f04ea0f54368473187a639aa1dfd0c9077e39aa37ac3d31359188631089ac8de70f3c73446d19df639a21dfc3d307a20efa2a3c54714451b1606d80b50d591a6e1418e388cff13ec995463b852626a2310c42513551176316845c8bff3174630842518d517f603d8a288bd309f472345db95760d2c55e454d96120d2c5834547945228b41a58a2a820326840808d8d01da26ba283ca9d15360d14550445d965618bc58b445b96160d1457f407784ee09ec13e8076880715e473483d5060239ba193c621064e39ba1dfce6f275239a21d7c4f127ed0dce5ab85f716c50d3e31689b8864f2b2c8e58a008603187c2ba8e4725ce0b4613e8e70857f315403d8b62842b00f48bc41e9845a38520f3c01116f106d61888ca311b906ae0d58e52835b02fc1d741aba65a39920cbca4d17c61bfc4ec418384f63632088c62d0c7a3102069cee1069d02be00582071fe102060088bdc808b00445ec403180222f9a00cca4d002300c400c93fb0021006600c80af167d006600880450e1a0c640cd9431291e06ac40485a7101613a40f480af00620444165815f00320c74040903f04b6088ca4c800923ba3cd41eb812f023e41ac2f483430b2e1664069408183360c64386948f0356202c7e787fd015e00c4088849d0596057c00c8bc5051e1bcc479829316ee0f5c00489d501022fac0d686cd05464fba022c19b0356201c7c780af022201148298293178e00244ea86bf0e72525c5dd862704fa0a2407b83a30bfe10445db8bb923ba108c6c34011802202bc5df414d8a263822079c20504b1034e037819b28620eb45f58b7a815f034c0578e8d0e0200c40af801919aa) (ReplayFast.packedGroup 6 0x10d47d282a70d0d0bc677d8d9f1df10b464d4828f134509ee2b78f0a8497144c1ed41cba1f6072a10ac58d0cad084e32380130c8618fc7ff84d31a29080e1018d8504ee360a101c27b1c5505be2c2856f0b9d032610a825c818f43ac2388ebe8007031c00180c8813b0174425809d02e20cd20a9d0c90af103761c283688183042419a4067870a36aa01bccad1b19001600280c1006e019c06e85750082099c4fd815281bb1d7472340059c42037473682371cd600dc00283c702dd037671080670182080c71c8077018200dc0338005078e20c46b6803301921da450380dd1b1a35f4101c585116503760fb8cff1a02016c06e8f171c721c3411281ed1cd20cf40218f231e21030673885e91ce203041018677006e39ac33182671595080e01b873100cd03067358037000a0f1c71080c11cda08dc0b7c2031ada0f9c4c58e68818305bc6c680c11af905be738869b01ba019a0a9c2131b1a090c6be40dd8496518201bc067000a0f1c737803702de39b43338e6b0cf203746b681531ce2154c71c82811b1a26cc15ec10b1bcd054e2aa85d50dba20bc001876b018d037601b8067057a39bc7388f9102de19e4736866700ce00dc02081f301ba02c4083805b004e1a6c02d804119fe340412180a1267612bc0a9936e857b154c71c82771c8e07f6132859482df00dc0f98067000a15bc65d825103fa09c40b785850bda0fbc19e92d528b2154434e94c309463f3415886ec82df07f401b806704a215bc020800519fe340433a83ef25aa0e942e685d10fe605bca6141fd806e019c65d82651c8e094423f87ea806f00141e38e2103fa39b401b8d6d040700cc3a5845e806f07f433c8e6f1cd619a403380371c720a046c68107136500de71081fd0cf239bc0338005228e017c86e803683ff07044b4403780ce017c73682371cd619a42b08005078e39c406e94510e1615fc083882b070a0e2c0508a07103a39a4123889b0b42394c01b86d70892368a0fece6f1cd619a471080c11c7201dc00280df878e08942b081ff0ac21e4c3cd87a90eaa17ec13f85311cca0ba478c8e4c81bb39c473580051b1a415c30d40c19972019e06f80671a9a00141e38e6b01ba35b401480c90ed21dac40e875f0f4e080c0fe8e6d047e0e4433585a5052e50d406080010596015c6c68e531c72090497f41fd80ce1b8c06f800500ce0374101866f04ce27ec0fe42039ce217a47388e6b04ce3cb46c6811320ae0fe44eb40dd9a9a39ac00283e704d62534734838d01ba0eb456140dd848a38e414180dd1ce1037e0338d4d000a0f1c73780df1ada00a406487690eda20743aa8e6b0cd214bc1018e6d0aaa08fc64e42039ada00a400283c701921db43aa87690e9e39ac334852f040638e411681ee8407091465741fd9b1a35f42c2856f217e091476385cc820320146c640df9cde39ac3348101159619d433c80df00cd04067358e6f0cd2019c00280d504ca26cc72386750cf2060c3e7806681bf2e5c1228e3901bb165403bc2771c8d019e6a68005078e3884016823500ce01dc6b680c9018715f43b440779c4208d41e383e71cd639a41c6889e80cf35347108235005a00141e38e6f11361e643b58067019235b2033c005078e39bc71085611a9a00b411a889b0f361d54a298e710f320fa467f8d011cd619a428585fb21c639a42ec83e507be391c2ca82ef01aa399419189b3134609fc15e8678807b1fac7234005800a00f40338575008201dc061821301322692061c30100cd01de03b8d6d1cd6030c7368067000a3bec0808e6907162bc2061c067000a00f46d98cbb1a7a391c1358e691ada39ac39c838505a2030a033c005007a388473580771ada00cc06e8e691a7a1d6473683850cd6117c11b928d0f321e6c738876b0f723c9c671806681bb388401983d101921da45038202800b353406f800501ba35b473582f1064e0eb42bc84a11ef607f4180c30100790c9e735803d064e3cdc73886631a9a001406e8d6d05e2187c565859b1cd10c9e6a6800501ba35b473582f1007a15d40f982670c3e391c734833d0af209f4738866f0b0a4b9c3508eb085e33bec73483d1071a2bc20fecac508322b1a06ec0050dbe391c01e826b008e44540c140059a9a388411a82f1070a03746b680050f324bf206ecd4d01ba0bc41c28e21046a00b40fe87990ec20efa178c0dd1a9a388411a8e6b00ee35b408982f11cda0e4422f80050f310bc66b68e21046a00b417880050f3207f2178c03d0ad208d401680df08461074214838d117222ec55980c9158a2c045828e690ed21dac300860f01ee16b42e18f89140e1e9c8ef8b09153a2c1c6d18565052e2c2c2738fc680ef00f44188076857b092471c40dd9a9a388411a80df01ba35b44d689a3057a0e147358005084e1e644d9845f0b8a39b215ec0df135a26ac2118e6a81bb38846a6803d01be037473589ad0832109c4d789b306ee1efc15e40dd9a9a39ac21689aa807b00f46b68e6f01be39ac1e986f3117222ec56286750cf224ac13882750bda15bc2a880dd1a7a0944734855f0c460bc420e85cf16021e7c19340dd807a35b47378e6b07a62b1413a86f30cf215bc33a80dd1a9a044c0148d95019238e43b4822d0f922acc28582070b8a0da473440dd807a35b473786f51cd500f606e863b01ba318c6c6803d0d89037606e86df008e))) (q (q (ReplayFast.packedGroup 6 0x99c77282550816102478b827f1cca1cf46f381731a0d00b66c682951b1a006c00280110002137c71c8e6b0d5a42fc418811313ea27cc8d884271d8e27ba00dcd4d0002006c016823f047639b43378e71050e06aa016c079007a00dc03c801b1a9a0a5402a8659000a0044000866f1cd600b4736407983fa39c40c18223003619646a680050022000403c81ef1cd907f60c181af0079060e00d8d4d1b1a07f473682230cb2001400880011cd60e440c18e47106235b4a1b87610f4e0a5a0fec0010cde0a5202bc14b092e441a00dc03d00ae353400d8e6d000206bc7388661047e001400881ef84fa391c0fe805f80be388202bcd8d052a363401e80010bc2164414282430c9d006e01e858b0036015c7838079807a0914124936480af39c41448d8c8037000400d8249065a0c5478b403d9c72353401e80791cda08b432c8057000a00440008e6b07220a5c13b87a31c8e1d7c418824c80f3000433781ee807b38e40f78e39007a35341168057000a004403c8e6d1cd619ac016c391052e4c140164079800215a42e58f16805b0004a1a80791ada00b44a68e20849b50d46b6403d8446353471c8057000a00440008e6b050639c41268e6d04b219ac1c8803d052e35b46d587a2849b000478b827f04870c5473241fd84ce3cb2070c5e101c1006e237801b0b163cec2b485cd095a07d42f0843926263f34a2d41798bce099c2ba8bd2820310ec38480670e81037e6288011164d030662f8c6718e2105c63b40778bc2161476d86510816366a033c51105dd019662c85fe80bf156c21a40538bce07dc7ff941c807b47bc4a6402b8c2a3da2000c001000a39bc008803d0056019c1118245048639b46a6866700a607f46b682970f461e843af8767035e36341fa8029286e508c1c282bc80a739bc015800100ce091473685550cce090c6a68223000a004473882971cd61e8c1c8881d0cb500e60088bb4805700f40008067005600e42c880531aae3cfa029c0651c4100e60158067000239c40298275050e0a247328d8d00724d6a029c001007a39c414481008057019c1118e211cde00f400080770b22019479f90dd035e31d4029805f1a9a00ac0af8d6a80cb088c7378561000a004432c8d0b00c901de0028011176a09d40008e71050e0a247328d8d0072379a033c001196a39c4144803680cb10d46a64039821200e201ece47000209f473886ad035e363201cc06503824d3a000c001044639bc71c8077007a00e46b680df1cda155433382811b1a0304126806681bf39bc6b680050022088c1408d8d018209441278d4d065a0a0c73885850bda0c5479f86570cb2171414b8e6b05e21e8c73487c9071a1dd2060c27501bd00e671c80c1050236341568e3900720962060ce6f02f2088c1408d8d0182388413d8d4d04a61f0a060c1ff049e0302033c0671a990af61e386d0855b099406fc9fb03dd01de002801100ee00049a28bb480ef39bc00081791c720a046c680df00ee0d3c0ff40df9cde38e41408d8d000a00441118e21176a09bc13d8d4d01be318a13dc561000a004421a424d849a1f0a101c10d24ed07fe05a8265241502862498f76813b1c0493c402b805a325c44140019c7202840008e6d005608bc73786670502273c15e8d8c807309fc1408e651b1a0c4c4b4402b845e39bc33385551a9a00e40158d6d00cf00a415683911cd500ae117802a8073353473785550cce117a000ce39014239bc002801100722ddc04e80011a9a019c0bc8b9305ae07fc13887c309bd07fe0088b9305ae0cb419a8b7704ca07fc10141798cd239aa033c0011a9a39bc050803916ee388413a8e6b0a5e0e141d287bb1cd1000605080051cde05e40008e6a805711245bb400180ae00e4008866917520a0c14b8e710f460fe43af8067070a01e4000802b1d9a3e9a0bcce6f007238840bc8883070a1e641f482831ce23c342b687ec813b39bc002803916ee340467f80110ba20e1413d8d4d074a0e9c7358e690cd20f3c3dd8b93173638841f7914701aa0274848427b8ba20e1401c817904f607be1418e7082f3015c7378e21005a2cf44414039844a08b41158e211a9a394c15982b1054e39cc6d18e4d0cfa05e43698553070a0e9401c8e6882f3368c73985d1074a0e9c734845102f102861a886791cde001400885c10aa62ddc0f78d4d0a5e4d2c13a827100820a046c6805b016e028c050812705c623a4804452fa24e137a0f7c5c10aa6196473582970f461e84503874f0f921ffc441850b1c4239a477d83c70a5e07ba2a9cd0119fe0894116822b1c42353472982dd00821b9c3728531814611fe02e885686a30d4433c445f800a00447108435805a438a1a8ce6f000a00441a8845f1a9a19d41408d8d057a39ac2c294591cd211fc0208b77000a4cec21a82d5066a0cb43e181ff04e111fe5bb8e6f1c4209d43dd8385224d117e5bb865900ae0a0c73882970f46281c4418e2102de019c6b6844984ca01da1a8ce6f000a0894116822b1c42353472982b1054e15bc1598da31c9a39cc08e855d125639aca2c85cf1cd20e9c1e7844108a20d440af83d6886b00444e5442d899a4672201c4ad29363dec7e943f98ade3c321f2cfa329750f7e34f811a87b716042ad85a125164bc21e9c4cb0a450efe2f6916a86d3127c2264327a6723b6432b4323a7ce2ba2180c1f31f9a) (ReplayFast.packedGroup 6 0x486c0b282c500de1bb43758001095a165c38b8bd7071a19b2077c4a30d6210dc0cd851301de4e7442984fd06be115c81483750702092a2a9c18110fd115e358843709fa214c1ba870f08ad058e3588909120a2f642c894c308960b1416d812917ae058c0398b788a4b1a2435b8631200510f60088b79108a2f8a1edc4e90022154c0044019807e006207fc011176a00fe1ed803f01fe183c66a831325c245ba07fd27f01fe27a21edc0ff00222f141898e67179509061668b8881ff03fc01f824127be20242d39015166e0f6c21e927f13d611ee18992a90e1a2624a4c93191ec63b0415582a908e6084c228860b264110f66b28bc687b709041acd3df100e3e3c18bc6bf1749090693f8313263e279a07fc313255200fc008931f04820724386898929324c647b18c751d820a9c15582a928760b1423986bd0c8e084c07f860b04ea3ebc7dc803d0c262672120ca5f1322090491a889527be202c3fe86f706264c7c00881d31bc60c5c162921700790c5e7ed847506264aa42c48edd06be294c4608a5084830c4c98f8a5a83e34f7c40587fd10123de424a84e90a0a1a3c3fc87190db206841e485d483930c5c0e98330833f16948af40a7840a13a48d793f70d1217cc161843d268900fe01f800880c744bc854403f807e018c18b92ce80c700fc12085ff00c60c5c0cf83db13ce4aa4a4c898904be0a847d3880b0ffa20242d384e9139221ec4f4900b108a2fec79290150d7a04a44ed8689200612841ac8437014e43ec29240639f4e0c5c23d81d31bc60b140e4927d1012169c0cf81f1202a018a0e4c31703a611ec0e4861e80c7400c9549499131216243c28fed250a3f7412f82a700263b9423a806321f614d41af918724ae09d230fc31703a61ca46f1847b12622e1c49a898913060a9c15480d11b2d07c67d3880b0ffa0c5c0cf8b8903e224e449e884517f63c94835898302522fcc3448359200517fe6b2803e848300fc18b85ff0482264401f898905420c5c2f492a903a6378c2c48fed250a0a9c154801300c6461c6cb8a3c8483090401f45ff88f62642120c3170482074c4c842418f0a0904a4c43db862e1ca2088c659022108a611483da827f337c09f43e989a23ad213dc41707d10306163827a80cb0194060436989ee0da21aec71106b9134e2569412848707441214297966e0a5a217c3e7085d0f168f583c486eb11e41ba43478bda134a1a0c4e5068d04fe09f834088fb11f470145fb887e20420a2c6250289168618e8ef0870f1a2435b85a082c33e9c4058fcf0fa61ff440485a7100e125c28284290b323fac0b0838682b71c3c41c86ee807f00242ff85fb24fe056c30f86231cce00fa311c15b178e187e7d388071f1e1afc86790110c3d056e4f58fa7101a20dc4f3862d0d562a9c67e8e350b2e3c5c2f9866d084210a44ef91ad13b500fe59b86310c361a24169812326a200fc0ad461f89d21afc80589c88c3704bc4228b8a8bff00242ff927f13d117fe93f861b052217fc4e9461b8dee186c7d388071f1e0a4431687372022272230dc291131e17fe18992ce8bf749fc4c8415b86260814854936502b517a6656821902b7056c88545a58d121ac42d0c631166d166e0e982d71be10e1e218812f023e1fec1c38164885b184406a842c8b2b2f7c0088ad68b23128c21b819b0a2613f442983750e1e1bbc2d4852c8b032aac0088b648afb03448cf420b811a082a10dc21b046515965ae8011154515863958eaa8abf315c0088b308ab7004456f455583ca37aa2a9cb7917ce14ec5f1452f85b61abc8f142ff83f207dc17f452583ee482441944f180e610a42ce8fe289bf1ac425186e880eb06c403a435989420d620d4c4a1035111bea3681e088bf1fbc2304449960212dc57843e9868a13ac1f44435a36e3b4437543f59da24ea433c43e986e21f621f2cda10f7a38321d7c3d716350e9e596801118a90e7e58a801118850d865b1801115510d4675f84731ec50d3e0088ada813f43e45f1407989da01e202ec09f00ba018477342f180222b2215ec491025e0592156c50d197a216c1cf8d12852f2d6c0088aa0852b26fc00889a085072d540088a9a84ff27b400889aa84fb1264813427b82be200c5f1424da3d2047a122c0d706c1090e255917e822304448a0416980e605a2120c9fb250907f60088a9683df004456741ab8bee0eba0c1c1b514c9037e0088a1880f313c45fb407780222b0202fc87513e101564018dac807b0f5c1e6403789da4e02016c30b1d75006e209841108e213242924005884e27ba000c037003635340028011005a000471c92ff1ce200f4736823f0cc22e4a01ec02d006e0004a308e38800300dc00d8d4d000a00441168b93000239b43358e6a8003006c0028011006e353411688e717222e4c474802d000215a47358283084e10847388b8d171e17842c28eff0776154403b8fcd04ee3c5c1f181011c8d00de01e8e6b006e39b433582231a9a001400880550482017a02ac0371cd639b4335801b000a00446a68391185e0eb41a189f5189e00b400083e501be01546208419186e0d4c8018bb50e9a186462940559cd639b4335800500220e4461780f7194a2d7c4bd8de6807b000401b801b000a004471c8259176a09dc1338e46806f00b47908001005a006c00280111a0233fc71c82831ce216145da82771c8e)) (q (ReplayFast.packedGroup 6 0x4e60028f65166e007c171931f061204e209ecf930b82304209cc48b09d2146c40381031f1e04e40c6906314be339452e413980022d4c0008b51091613a428d880b1f9e0b5c0008a2f1fde04bc0cf85a50d7a11a40b28b33216a01cc5a14005800a3d9459b80a71d56201c03889ea814f00044de40719ab60022002c00500e200240ec84b1166e3aac4038f651ab6029c0c3813785222e2a053cb371d56201c6ad8f65178d01c60028009166e3d942b08eab10163f3c4048783100e040c0c6848b14be04bc0a5910d297a059407180bf294900161718004805f07e40f98592800b00140008a2f1f4e203441b8f6500122d445a98aa719fa05b431685970be6140433684271689001659b848b09d2146c40485a700023d94517811f066e1e0c09786310e2a1a34349880b1f9e201c7c782d70da600440048b53119e18b459f8737229a11a4361921b02ca00bc00284c10322063c053871700e209e42ef40718ee21d443d78071059d029e318868d0d26122c274851b1012169c08f880b1f9e1f4c7bc878300024fdc05381ab0bea2e5427887d6800b122c274851b100e3e3c4048783025e18c438a862d0e6e169c08f84310a0a35cca5e876f0e2e0f2c0028285212904b635f8f791f1e122c21884e90a0a1a3c3fc91330e9a1bdc7a686d9025a15fc2ac876f03e2177441387a90a660a6c1dc4133a0c62642077ca75014229ea054c05f0071027e59b812f00022d3c59f884516660206105812280733aac4058fcf1012169c3c1880702060634245812f0c62052c88694bd023e211401c405f8b3218c40b086d520d500e634581651aba02a4a1b80350eb61ea43a4829d086500c61a4869121dd001631886931d5620242d3811f025e1bdc406883710163f3c3c188071f1e122c21884e90a0a1dbca5e8035015a03143b487650f920cec756834d0c5245343368469071e0592000c0050002058c84c80ee800b058c00280308027185c8a38244800b00140098001026e058c008813900720f1c09989d8807300e409989ee807304fc09e887c800b004c21b8001026e066c0aa816309d2004402f870709fe375401c83c7010204cc4fa89f7000a18b424a86bf013e0c240a68e98826713fc6ea8437039a025c85b83c481030f1c27f843702663f6201cc0110aa600e44f7894b0101017e00981370e5e058c000801100be15142a5887d12ae193c382818102223a62009c13703361cbc000815502c6004400981f90a8a07dc2a5887d12a20734382907b201e253c32b82b50c7a0b74145895b2586257212dc5430a92193c7c84039a2b600e209cc16300221cbc482805e826f00040b18011026e00040b184e90022004c4a7894710fa107496390f5100e038c45f41378e0a21f4009413382720f144ec409f800a18b4923401382c60004008809f0002096c0b18011002604dc00884e902c62f8c35f8bd702662f6a02fc01102c6154c000805f13b202060cd8155039a06646fe9121024e009a02fc16304b600445f382ff02c600440408be502c60004008903900bd02060b1808085ff058c0088001013f1c144ec405f813e017c4fb409fa9560c2404f4137826e276212dc0110002058c64189d884970ffc338900482ff04b49de413d828241ea09bc09720f612bc0aa81cd03323b5c09e813702fd06062138421129e1ddc619417f82fe06020f5c1f903e60aea0e5cd2704e906060138f2b206d05fe2898cad105a4d320b1c1cf000103fe21b8da68177170433c4045a56a0f5a00cc4a30d6210dc21690c510a613f42eb847d0bd64c2a000c0ff007e14540cd801900021c1c46680bb0632096c29290a700120114213816303d637e20b1c00101fe00640cd8707119a02ec18c825b28f61494853949904c2097c4c482a12862244c01f8513002224240048bd902c60f5c79a817f0e361b3c3258fbc82c7004448488cd025e10f441d929117ae16cc5f540bb807e03bc07f8001017651e401f8e6707ae006409786310d12429c022883b038613240088be317ce2f5c35f8fbb17b60d041428a80817700fc07780ff000200647d38807007e004405d8e6707b614941eb8ce91c6a04bc004804510763e3c5f18be717ae1afc7dd90cf17b60a1465540bb81fe000400c803f0d56429c35580bb1f4e20242d3801100122f745ec812f023e20ec1a18bd71c660a445bc4001807e1454000949902c606040f5861c8303000401f816328da03fca4c826104be2624151870d03360c64a18801105fe006427486b312920b9c3f08be316f21df45eb91f1110a221c107810b0395058e000803f0a2a3f8407f86f9000300fc00080ef80222762000c03f000200640088be700222f947d388071f1e004478f8be2800303fc00080191f4e202c7e78807007e004407784a30d6206047c7890517ca2f9c0b186f726022f6c07b82310496189c799841309920f0c1bf94b884971ac40cd87330e6e1af4184870f07d2034c89d820f0b6a0d8c2bd40ef9f4e20242d3880700222f945f38bdd0dee04bc08f834324f62f64980883b17b634dc5eb4001803203fc01f8011000224140c08fa7101a20dc4038f8f002203bc5f28be700122f6437b862d1c7e1ccc2cb86bd09bd000600c803f0a2a3e9c406883710163f3c40485a7100e3e3c24b801117ca2f9c0048bdd0dee18b4318812f023e1ccc34486bd08d2) (q (ReplayFast.packedGroup 6 0x1204239927f13120b4c0e782a70552390ca189499166e0b1426e80f920460604009817f1002291455b902f175905fe751817f19e1004e7b2870d062a4db42e58013029906060008eab10161ff490b8adc82ff22441d4416d9b6e08dc11a8d2a82670b540994121966e0014755880b0ffa1b6c3478adc81ff0c540b0898905560aa415381c922aa11cc228847b2932097c386819b09ba03fc090416590023a8c2509417024211420b0c2d505a60c54162811b22aa1af40b08a97169600249658b3282c30b4c004829117062ab40368b88827f3d9418a813f0ba1053e52b8a1900da2972096d2931a090486090836300923302090c0db039615cc66040b3816618da054c9491a29029e002806d05aa174c98c80a9031a048418480a682430a6403640e98c1230a2054c2d5000a05040c684e903b23fcc80d8333028e0c2464d91c10206201c9ef93c9092631a201bc00500da02a438683150ba6001c16a8141094a10dc19a80e9006e4ec410287731d661ae40b8936681d307640048291139102a603694430151029e2748c9b13d501b603680e9025a0b5c0a780a72652191c52d93df100e040c090414f825a0b4c074806d00021454053811b862a1c344a4937d22aa4ca49548e430662121424086cf0d9a046c0f1913b042209d4084810d19cd04ce0f1833080db01b41698d8b01f901b603689910a2a000403681e3031a0cbc1848fd6815318244f5406d831a02a4096806d05a60b5c27482c500de04cc05380fd22aa1af40a78a5a829b4aa4906406d80da2924074c18d01d104e6142805680db04b416282d305ae4aa400284e90272029c3868e43029a4df42e880fd10020ac415982a7041e0bd480c826512e240947db83f308e211d4244872300da038c8838a5b08d2053e8388008829b12848aa813f09020ec209fc4a105ae0b4c2e585351ae204fc1549018827304b416282d305ae13a428a8057026604e407185d101fa044c06a814d043e32d42098065047e3a4a0a6c801054e1b7c17a4139800a0b4c25082d7058a4e64094813922aa120436783b1027f172c79c81a8827306347eb8001026f362c5ca4133892e052c3bf928e825b063419680a986120c540544121949247b45dd40fd831a28f4074c49702963b247eb40e58c122f1a054cfd7014f182452f409f8d4a376204dc3eb10620fb2045c4271c7e4b8c98b405f884e1cac28e401981aa001c9a588ff0c2249ec98a8019040a19e4495835322c900e62498497146500de16a82051d3e026a01ac6890e2e29c43774031834200da017c0711851001601a8005166e00e416a9319166e00bc01a805f011627ac755880b0ffa20242d388070206063424584e910ee21e409689e91f1a2774018831114d23d9ca0591c101d2039437e86fb0c72053c0bf80fd0ea1022e002803513cd017e01a80a68073029c75588090b4e00e4999805f13cd00e64f5910f132100d60178005003e2cdc01a8eab10161ff401c93191ec60b1416a86bd2506296c90b8a5c80732cdc01a8eab10161ff44038103031a007c245803901160b540ec809f06560c248e0814708d2403c0548b8b18562fd4347859f0db102a608181b701c63e3c672940b0c7a35e41648c0a811700e401a801f166e3aac40485a70116297c80a8c2a81173aac4038f8f26f6443c52e4039966e00d475588071f1e040c0c6801f01160b540ec832b061200e46728c26811700d4614910f14b500d659b80350e5e4c6416a808a806b007c000803501520b540ec832b06122d4c000911f16a102a601a8b37000204e43478631145d00d60008b4e805f00bc01a89eb062a00bc01a8b37000a27ac999870d024202a416a800913d21fe409489d50522272406c87728243001401789e681533aac40485a713ce27ac999805f932240544f44035801200bc59b8561014d00be0178005166e122c0908eab100e040c01a809f00be002204fc1d9031a027a02fc2d503b24c7409b4039862a30a201ac009000a00bc0998121006a2cdc75588090b4e202c0549333027e405402f8937127600e209fc3150e1a4c6c9998a5d166e1a3c755880b0ffa201c081848b002204fc23486d90b2e1dcc8e4413fa20e0a148e040a99d56202c52f893f128602a201ac005005e04cc1118b3702423aac40485a70f06201c081818d086213a428280111852296c999812f029618c4a5e910d023e486c6138715006a0b3c3b787af07961d9ca114133801204cc59b8121027e4ccc59b8eab1012169c0a6814b202a090490d414d852228f209fc61b14bd04ce0908b371d56202c7e7848b14b62e1c097814b20c208ec0b2412182420b5400081d9263a2d4a090cb37011700045a98b4f145e4ccc09787f916a100be045802e813f048498d8129061233440d681b6811704cc59b402f800a2cdc00084e9005e049c0ec808b091600244688b4f11aa1afc31682911666025498d8309248e108408b9199168d00be0028b37005e0b14169809f000213a490d922f001214ec599409f800228ba017c005005e04e40008a2f070e027c004413980022d42017c005166e00bc099c561001100be000802f05aa0764197830900122d3c3478664805f00040048b4f1a6a28ba002cb37000a04e47b289eb09d2122c16b80a71d5620242d3802f100e040c0c683110c1229a4a0580e30c4e0cfc099904313d1) (ReplayFast.packedGroup 6 0x86c1b48579166e27749ab89da8043012c07f89a70016075c0ee9319132214344de816319f6008459b849f09ee3afc9a687c506d208ca0b1c2cd13cd0096012899081ff058c07f416d8d9612b4a0240ff93c6012c4d380ff03c6174c00240ff81fe058e4d3816313c5058608183111fa229a207fc9e3134e04cc0748815100e3e3c07f40e9969e03a4613413380164c62096c14b0f163f3c15e411b9516029c51d402593d227ac37b8009004a26f2032cb4b223e2d4a025c00b066900fe88f8ade80274d1c15d400d841e003424f84f706be04b2005c04b05aa002c009803f0e0e4ccc16982c50d6e0aac9438fa10265012e16b8013007e3e84009803f05a6002c15582b30d46061c8ad801f0e0e4ccc19890191de60bd4721916f04b60834134806502ca32b4089400b85aa004c0058fc909fe13ec3928329062600fc99982d3058a04cc02582a704ce114a025cb370f622e8465782190096005c1b6816c80174c7c0054083881e10441be8f3e8017004c19887251f924a84133901909fe38d401f801f2666096c0ef81d903a64aa43838baf05a60b1472182a305523ac40998b3704b6077c00580659742042c04185d1111a4ebc032400b82ca32bc10c800b18da046c0cd4083811e020c0a641218522289a01fc2d705aa001c009870705a600fc27d915b1f923fdc15a82ab05662cdc09083291dd23a8c9aa93a31be636844d1812f147d04866eb896f266613ec4b6915b0e0e3bcc17a82f904d2062c26b8121172a05fc7328da5034a35ba090c121196a2e846578cad043e4d3420a84a713f23a4c11f8d52824341e481a403f85aa004c383933305a60b14090803f0d6e0aac943813382c22ab201fc12105aa004c383933305a60b1401f831313463fdc0b0403f80261c1c5d7812105aa4ccc1698133155a00fc4e6413385aa1c4c162831d03c62e544d18de91bbe058418284ff0f66281c7948db505624092090c2d302420acc099818786521ec409fcba1274504ce09082ab00260b5438382f925460cc2090c2d705aa001c009870705a62ebc7e487251fee131c0908ba1195e08649a6800b24b212ca090c01302421c94194813f054e1ec2090c01302660b5466a89a7007e04820c0cd99045e36720bfca951576285455f9211157105960c8823503d1058659b8005167229145218b4c827f114c13387b0802704fc4b08012827f0b5c009813f073a2cdc0b281df1daa0b140b0817f185606045a8417f82fe060492d8b4e83030c445a6417f96a6052c6998c2882c32b7456f8a97073a2cdc0b08ada82cb0b5c0b282d5145d05960b282d514b90596009813f03be3b541ce8b37058a0b5452f8a5b02c30c441a5413f85ae04fa010cb4d004227aa09fc013027e432459b413f827e0594009816103ba0b4c19482c5087e05fc0c78187054e40643e280a50301066e6ac8d51088234720c3c18f002605840b2813f087e05fc19482c5030e06020c8cd3b044a350a0c0c9a7137a052c0c88c0303024eda0c8c43f0296300c4ff8d3313cd063e009816103ba26420c3c17f03ba0ca41698ea328aa4d7c93b84a703023b0c13682750cee09846778fe483034aa43e284c50b5616dc26690190546034a0bfd0b90c2213e41f8413f82c2004c0ee817f166e05941628991027e269a0bfd0c9002504fe0978491027e41843bc8f8f01fe279a09fc13f13810596009816103ba0b4c19492a9058a1c348aa874326fa005423986cf0d9a269c0b2894927ca3afc68a863f2276084413a86b5017e49dc59b817f147a1fa4599417f900247c40bf87e9137905fe4cc8997133e2674390899482cb0584194801305a627248aa84730e1a1d0c36786cd090200549be92a90a4623ac26484cd20324a8406982a71dca103c9af8cdd1001058616b801302c20ac41598625166e45dc77c83e482c30b54009833105a60b140b08625166e0c5418481652746263c5a689ba82cb0c249d1814e82c3004c8bb8ea2829f176c55f41439ffe455209fc9c7138a1fc44e141218522282a08dc235047e389a07fc9eb1f8a008618889bc80270b5c07f8c1d05a6008407f801302420c4c2f4811b25520b145c18c1b124a1afc8178b3713c6074c76e820f01a2050c6cb4121839e295a009c0ff0026307a08dcad701ff0b5c010800115ba00840008adb06b20084000801315bd03f64c388148043004c16a802101fe0b5c07e40ff95ae008616b802105aa004c07f8c2b16a2443c0a740ff80420b5400980a716a628bc7d388071f1e0c5c5a7402185ae004c16a8021003903f65a58c1f029e052c60e80f9831a1bdc60d92332125008654b8adf29062b6a00ecb2d16622aa4a408a2a80270b4c18a870d1eca004c00a80f903362624010927f28620aac15482a7003a11ec09f816481f30c548aa86cd0d9e1204239870d0e86004c9548f6505a64df400e80f90662076408d813f01fe04844008bab16762ec407e8aba8243042c086826d04ea13447728a83081e132468240ff85620acc15390191f6d03e616a81e31da900760098f65003900865d580011575007607c8c1a802b008400a800d003a053207cc00515b5004e18a870d0a220b1407f8b3702c2073c0cd874322aa49fc63a84790d7a140c00986110cf2165c09089b113364274506401382c2066c18a915508f21c343a180ff0a2231d428187e10d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x9600e801900ba002c98c80250096024c60f404b803201740368a568053002c00382050b86012a00ec05d15ae0066012800d000e007c005801d263e0b8c184802900be00143588f45003207ac37585b50b8201945f98b511d52052c050841d12ea1e7c637406594724ed4077405f801a001c00f802915b9012e69f86768073001c005813c8053002c003800d003a4c7c18482e3003e00a400280a726321ac47a286eb0d7a17045a980391fdd00a654b801d263e002c98c84e706122b7c37b802924d24e84947886b100e1cdc081802f851206e2014c00d05c6286200ec00b001a001c98c8029003e012c0ec80c9003900a60059319005200bc02f800d000e007c0538b4e80bf447c14380fc805f03fc014c00d000e007c0bf8ade803b0094005800d000e4c6400f801c800f0034003800b0106510401486ab00ca0202014c00d0016001c041833503a65104038805d005e028c12d906922b62cdc2798cfd154e326430a860302f605b460f850914ae00a45b68b3916d200d45b3402980e204bc21880070016020c19683090da61c4c18e818d24ba296447b803f0f120c1401b85a70f661edc014811f10821dac2b186950cf6017c3a980ad0189028e9998006810701740178c1b005e01740128b4b00da00bc003933300ba48cc0388009183e392c52b4071805e020a032c00b0d6e07ac27f8cfd25ca128c30a833d26c500be003802501660014834806d00ca4ccc0178a5b1f4e201c0388b4e805f13a45b98a91251e00bc40340658166001400386b7214e13fc00590d902761c1c57b85f303d6028c35f84e9004a01b40068065145e3e9c403880d11aa3e3c41b8009168a433c29d862d084e0c24599866d002a4a4471640a3800e0094999806d01662d4c40a88070206028c52f8285221902ce059800701f241a456d40b3800e03e4074802500da1adc85380090d7e02cc25c84e5143e434c54e40f9966e138c074802500da02ce0598a9681d3001c9998ade80cb019440a40a3a0c6297a044c23317423c6a003c00d00163d2c003405f8b4e1e0ca5e903b023d00de0c6917324b9001e003800d0096077c60e804b006e3d940448007014500d6212859d15b1001e01a8b5101d2022401b804b001a07640ef800712aa00d4887805e81d300dc01a8f651855017e7b28a7b15262a3402f8a38806b00dc0448005000e003402581df12aa029c07480f9168a002437b8fa7101a20dc4048f79100e3e3c251800b084e17dc0d587190c5a453435e803481f3022401b8f6502fd03a6044800d009607640538a2e81130224041c00d0096077c56b4007800e003402581df183a00dc7b2804b000e020c051c00d03b2077c5a58a570296307c37b8fe70011001e041800d01aa012c0ec8037000a3d9421b84a30d62215427e88531ac2001c05180c982662972003c0072696002c1029345198a500c136929d05e5028e00681d9026e0322041c00d0096077c0ec803701122a8c512814b16462c8400680d51eca2c9437b83111dbe0e5c4358b0f0f1e0eec99a928101c63b1c041811304da385c10280a28113003402580e903b20224554811b14550226273800d009603a40ec803701f22b7c0448a9681f303e40908a14826730ac8878b50825b356c5be411b9662328459440f9942628b45138a2b1ab6139c9eb88071442145c8818a1c81d33d9401b40d986a6134a064c0a716a61bdc5178fa7100e519c00440b39432022694780658e56002201fc12d24b900de0368065007e04cc0068089166e0e740748036811301b4032803f026610fc002805d006f00dc6448b6f191648bc07c406da8860032032c05d001604cc1968309007e0034a21806524a629745a8818d20c6321c8698c8c80cb0034a21808900ca01b40a580f9183d024e5a5814b01f1022608d911f14ad00fe56d800d00163e2c56b8133001a002ca21832d061200fc00e4037950e2a3c01b8a3680c736441428e7a80bb00340058f8a80431b2c7244017a192427a006c00d0042414400b402180ba005c02581d71379005e00b89a70002278a00bc0170041017600b89e7001a4ccc02e8dd7001226444d389eb247e392a02ec1b10043078c0254017802e003474889e2802f00344d3844f0009004e1cc9109072900364f480130042002c006833509520774102805d1a5212a402e93030b8e47fc0c3801680bb16c4a044017a60616f4660400d8016004c010931902c6081400680eb00ba432400b8d0e80bb17140c7400d80420814005809300c6127c27b800d0fa20ff42c3858b00ba0952031c021040a002c0318ccf0112032489793832689018e10280d9002f005c0314093804208142538093001a42e427b850d0d6a02cc68240938042081400590b90126081406c85bf25b23a9c6604093999e024c98185351db2384c687418f8f8a129c85c84f7251219e48f98d3f0bc215e47f24187a9823fa2069cee11e46009c17c82a501a5058e005801303ba0cd2009c9e302c6269c010800b000a000421b8007040a174c35881e3198a457c161832b05d20bac176801304da0f847d7853f21524c0c2e3912e82ff029c5a94163804a269c0b1817f13c60c2405380e9223e271a0bfd2cf0041058e6ab802081ff2b6c88f8311152d0096005921c8043272402580ff03ae07744d3800b00423d942548991004a47fc38f8c19014a) (ReplayFast.packedGroup 6 0xc7409a81fd00f201ec1d3413580220c7418981fd029601ec0dc83a7160e2bec1d7878909360d142d38ded1bc21c5c22140cf989a0c14008831d27ca07dc123848309020dfc1bb869703da09242c08b2f166204d409d84f90776033a09dc011165e0c740fb89b90dfe28b4165821f053a04ec58f429d88b6458448a4249a7ca0c1434b81ed048e0ddc1b78c4d00220c74284829d055a1afc86481dd0c4e525c432886710d6169c3c7824915520394550846105050926864801105ca09243d689b7135a26ac23089e0855b4f94182869703da0d3a09dc13b11860ab408942e582961274235908c853b0c14123837f08e20c740fb84f907763f54067c29d0262078409380ce83db077431391110992091c1bb90c923fe0fd487286d306fe12046268305063a4f94286865905ca0c5c2e1903d06364dc4122883103d90c5e0088317051e2afa18bc48308e2120423b821d0022193437b873710d61e3c1478a1515662ad454a8ab1068a4cd41408e3c85cb004418e81db05ca0b4218ac2070469091e20784c9048e148a189c5fd1425091e255840f0992444418293e5201a0c740f086971926091a124c011145a284c5158a29143a288c50f858308bd053e0a78ab4848f0c747328d8f064a0a0472d8e3b05ce091c1248113106219e2183c34b118e4ff2182cf9b060300444d342f780222fa2171c54d180103e607c8afe835706ac17b850a81df03bc1e642bd8aea0af20eec413082211c48fc41ab879e0e3421540778b0a01da06cc0d905c606ac0ee42ff861a0d2a179cbdf00022b32178c103100e1e343f292bd08aa4382176c2ed0cc619a475042ed9d2e197c74c41ed9c4607b47404229826650720f6ce3b045235ba019c0330ace0f440f690e30f3200443b5800280d701ac94f42eb9b26382a16bc659084e108401482d685c71a7422542d78736108461942d5802228b2169c20109b21b1a125c3b7121a17cc12542cfa1ca45dc2e442c9860e0044182401d95ca0a4c58840198032199c00e42bd8ade19ca077caeb15da03bc57742b5822a32a408940af8d7e12544284005815e0012012c0250009034e069800481d703ac00242a5a7aa0012067c0cf00090a766ba80048397072c00241bf837e001200ac015000905360a680048537452c00242998afa001204ec09d00090a2e1ae80048247048c00240f381e600120e1c1c3000909e6222800483c7078c00242758b4600120d3c1a70009077e0ef8004828b0514002402b80560012098c131000909ce7d9800484e31aec002426f949e0012136ca850009074e0e9800484d749ec002426991fe0012133c8c5000909963fa8004830f061c0024263a4a20012130c6050009097e301800484b709ac0024207840e0012107c20f00090936132800481af035c002424584ce0012120c261000908161028004846f1804002423584ea0012119c617000908261048004844f182c002422584da0012065c0cb000903460688004843f097c002421b8c32001210cc7c10a4508466828004841b2c640088c488417169c12640d581aa001203bc5ed01fd009603b802481a701dc06940cf80ee033a0a1c0770285053603b814c80e301dc038405380ee014a0f8c077060107ae03b884283d301dc41141e380ee089a0cec0770339069e03b81a683bf01dc54141dd80ee14b2015c0770055033603b80cc83b301dc7b841d780ee0d1a0e9c0772275073e03b879e839301dc5e441ad80ee46620d5c07727a506a603b91bc834301dc852419f80ee50ca0cdc07723e1064603b940c831f01dc412418980ee37d20c3c077230d05fe03b883882f701dc791416d80ee3b720b1c0772165056e03b91c4827b01dc7d2413b80ee40a209bc0771eb504ce03b8ffe824301dc7e1411f80ee3b8208dc0771dc503fe03b8550804f01dc01340fda77e2c2207ccafb06962bf2077c4ed273d017e02f827504c503a60048be50bee2f62072cb5700222a72064c3850b99031692780048167004445640ada6960012053c26f0009028e29a92ac814301dc0fb9208812718440024089a2663dbc23040838c1e0012040d479000901de003920100222422036c2710009001e003800480bf09cc002404ba2be51ac29783de800b012c5df8ac100022cfc5608011176a017c0029069178a3d94072404ba1922b04008806d176a017c16b8f2f070a45c421a804b1be60d145dc405f9786017c5df8ac10102000440a88071f1e00445da800514922cfc03b8d4525f62f1a03bc01100ee2ed2040c05f158200445da8bbf0002001459f844f00ef029c5e2405f95822f0c03b8011176a0b5402f843f00da1b840e78bc7167e063450086f70a12017c623832f17720c24993407780222ed452480770d7a1afc7b18bc680ef280402f8011087e01b45da901f205d01c616d815a80db50bc5da4065a6b2062439d405f809601dc5da839d13a901769d2913910ce1a247e787cb1e61012e59b82f11769006600c801c807330d40088b0280530044580402583ee48b200fd4391d3a19ac74c401d99da198c3348e9a803319843358e94801b2bbc1888a98801708fc691400780320034003801f00ba307401280290016003498f83090b360b8c00e801900ba295c5c1808903e6012c37b8b4b031a052c49287c700721af45f68f4500e600fc59b404b80164c6400c805d183d)) (q (ReplayFast.packedGroup 6 0x7920f8c2910645046e59b8a670022288a07dc2af023501ce03980fa83d30d0c3a641d9883242ba0e8c2c7178106e61db8419061603b417881b90e5a119c9dc418b89ca51f2060c011063a062c06041cf8a9e08e2006c6970019071600386fe835704245f7407783ee01da0ccc237051506560fc868101fd064e29c81f0830707dc1094155894e07a2080c6cd020104ee22e800882574ea42bc8367046902ee0088ad280b3004402c89a680bf2fdc5868af527ea466a02cc059063a12a425e852300be00cc39784cd09964dfa02fc72f097a1a5c82887ad002e017c05d80f90dee0044569806581da18f403240f980220c745848a2b162a073c076824081771cbc25490c9002e170405d8677046e195c2c78d390805017e25e81fc80b3005c02c812b219204ec0fe852903aa3e6c266852b08ea512c0cc81c50612017c0c187950022281437b872f02aa03e4354818b868a2c3202fd3a90af20d9c1b2853700bd060e0ea8df282ab00441718bf682774324008831d002e420483c935501ca229c14185071d0e105c54f8607027504ae02c8011063a005c4d68295136a21c435f812b136e41e413f86070be226bc09dc1d904cd04ae008812b131a0b2c17f871c825712ac8278527211e05540e889b709ee0c2418389e080b30c040c18059061e06c400890c90f5a288c4478017143e1cbc18e812b09f641e48a1860726aa287423883451d0e105c510803303b244d439381a926fe136c96e412b8022288c09d8a2a80b31afc187921f109247dc2cb82cb02961de495381ab00de43243c38509002219dc313949710ce21ac3c782e5266a42341b7833900b20e240ca925f116a04ac57a418383621cbc008831d136a1eb4514814b03062bec83c87c5074e132c26686f726fe0e5c0198b12830700443d690c9075e005c583830f03161e243c885a710da1234344831d1f96060c1d3418b80221eb4514814b061e06c4397831d266a4234071818b03262c4c019937f09961364123c7970a45064e00883f70325090630693348357052c187921f27e5060e00890f915b50516265828c82770bdc1a5413180222b4200bc131002e017600389d8802f0c0409d855b030647fc00b814503aa07f40a5809309f203548568011063a01741d384bb1625017609d8183002e05140ea81fd04d200440af8787040a017455e41838356060c0088247048209a41478a1684830904123c1ab03064bb418042418356060c008898c835713e499f94491321060e120818325da06aa0c1c241012604ec27c91ff1462264c5378a6b01aa1afc50d90ad031a060a120c4f9208a14a44c940c1985a0044579405580aa1e040608dac83db2f9c5268be324b62f9206bc0d7062903060608a6a839f2bf40088c308397001c1cf41ab89f2148c255926302a7001c0f0414fa2a2101a09dc1311d7e11cc27c835122b204d2098c4f90f8a43241358ef904d1017602e92a50f3901768ff801703fa04c409d830f00222aec02e814e8277024c06a84f9215a47fc0fe814b0dee00443c38397162504c60fe80110b4226d207dcd4d1ab21c5c6aa40e7800e2f9a018c03127b5033e26487968137001c4ec803381f6033c18280e700664b3404d81cb02a6004462d89ac81f7033c05b830501ce00cc9f5831d26be091409880fb099204d62918873201904c6008831d27ca3c5c09d40e781360eec098403381ce04d48648ed101364f941828697019e038c0fb87ad03da042c01985b50b52073c0d585e703a608e609e870e8357444426585b503ee16a4254809b046a19d42f681f100ed00ce768809b060a4f940d5852309924b7401985cf1ffa3d7c11a4033840a1a5c32c8c93006506ae9f2830501361a5c067831d0cb211b42388521035602e433a8245063600ce73f8d6f1cf2388c147803283570fdc2868515081a0bbc78b8e831a9e39fc0d58e7883db43940f640e7a192039a0ffc17b0311039e07382450cf1039e073813501360c1406781f7048207fc11c852a83db004418e81ed0626127424d8afa847308d49f281db0472069c33b86e90c8a04f211cc26302161a5c0718011063a0a3c0a7825d058a0c6c2a381fd02964cd43c580f91f9e126c0b582391cee0e4473a40f981f22bd211cc31d0216097412c831b058a03d434b80e30022141c99a878b1f9e4184110812925ba014426c8e430359053e0088abb142a0b2c0a741ff8136033c073813527ca0c1434b80e30a1a19642368489095212ac0f6810b0a4219dc20482ef1c4639fc6b78239006639e20f6c011063a0464189806f03fa052c75d81b9160e2bec1d7878b068a3f3c6f0832502d5039e09a809b1df6039c11a849f2751039e09a8efb019e03d404d93e5060a004418e850d03ee0a6c11a800f044e4ea46a084f701ce3774888868903da1a940e9831b1de60aac0ae8ce11e122b7c55d8a95227228520f6d2dd0d4a074a09ac0cf01ea026c05b8305063a07dc09a810b22ed04d69f292c9273615b42d58135009e08d478b8462826b0c6c069409b819e0c144b4809b094e0ddc9cd804921724ae49cb81090c49026e067830512d20c7409a84f90776026c02480d503fe07b40f084ab0a4507b6067830507764fac27c809b00220c74312945f027709641684135819e0c1441893e50d2e02dc07181f70f9a042407a90e521d218941b38187024e) (ReplayFast.packedGroup 6 0x6a60d4805c84cf001c14e85808353089c00b90c919de17cc9f291f303de0a540f986770bc2191407f81a9054a004402c826916162cbc58f8e8904cd0a9633b86450c4e3e6c3d682a4835307cc38184fb03521c9a152c1f301fe432403793e5007e444425484cb03250a56864801723e63e6c3d68cef00de17cc9f282950216077411880ad044a189c2f08033010600fc0d384a9027a1ba201fc007007a06d401f8581054a0d8201fc007053a0a945768a6d062200fa152c6bf0d1e13b437b8cf722990a76003855f15de29bc14dc14b21990a5613f81ee819f0a54083810d0a56033c8064295a192005c8f98677052a29dc0bb8d3f14810a56864801723e65302146c2dd03690a2e04b81ee85070eb40f7427f9c0237e41c58df284d3016401082691f3626e2134c007004212a429184cd099600cc9bf404f809e3b0a133c205039d01ce0ac814880cb01942618072849742f40f741b5869e092a0d9c18d09d212d40d9845908ce486428c407381da019446e81b5097e1e34232807284c7044c97c8224849f1c340ce404f809e042c9cb404f894e0ddc04783ab009e01241aa835b099213ec8d692e70469092e0038be284070eec8d681ee834b22140e7407da19201f20d0c7ad00b901f602e820d004207bc3d683d7000e005c1018bd9000e1eb4010824b025e29ac44b807d034229b203ec41706e21a3c390807d26ea06942cb86270bf619ca125c4170495080e003820280f7001c03d4249883e0dc42cc8499096e18bc3f187df0fa620d41c98e11068617cc1524239800e0bdc179420f800e0bca106c007159905260a4805c84074f945ed414f841e08d20a4d46d18ea052418c92a90fc2053c084822704e200d411a41f1800e07c40e741f985b6073a0f7c1ef03f100c62d38f7900620f220fcc00717ad07ae2e182db040a09720f3c00717bd075e0038be4839f001c0f38aac8393001c65b41bb82d23c0482b41ab800e16520c8c64b0351053e63e8319029e52620c2ce5d1cc20f545b04019803203ea0bfc0bf046902d638680b482ab0ef40aa416987764eba0b2c7b505910176180805c804f049c013415782ae11fc0c2414f8bda050a0a2d4a309aa449209bc64303a5048613b8dd081fb2d841e886a71cbd03ee339800880d701ac24340f98aca109c07240c181a20c5205acec10e82178409940658622019201ac67902de19d2011c1330e7d0086010803503f204dc25480232222131c26584cd09f23d3c8c5869f0d5e056c06086c90a2208d405380b51f5e0ba4772946d01b63a9c15c858f001e0b7466640c18d920abc15986f1077e0bf2011c4a90a4604dc2658023231500860608007004103063588034804351b40fc80210952148c265918b0c9600d4324813c804312a409b8ebf047232fc01a81f90d92030480984cd283a150405182dd0de2008403b80fb014d030638680c1002212a409b8ebf047232fc01a868901f203945188b5f16b20a5c1b983b7083604bc24887dd1b5202fc15b823481f30044394830909523afc01a868901fa03e45fb8f6114c503f609b800881f30634008872906121b2407c925d02961e344b287e518f503e60dd8a6481831ca41848137018200241498a1a818312a409b8ebf047232fc01a86890d92439429184cb09c2462c0a28627018203f40728aa501f22aa207ec0a30a82189c65f86c9029605a407e820d16220484248920306de1e242d384430686366c1d4810d00ee01b207ec0f9073e03f491140f98bee3a5c20d801c8183053c07c80c1003a05940b4c293160905960b28371109a04820b2c29315f103060e793350f1a1f940b280c104824b5c57c416588922c120a7ca9f01ca2a6c5528aa922620a5a0a2ca9915c62ba450d8ae502960edc076841b22a504860088aa5160a2c440a5920301da0edc0a740738fca101a01ac6c9283a07e44b58685095204dc7d48ebf197e07ac01a80a707f21f141538144806b25ac2c281f90d0a12a409b8fa91d7e32fc0f586c9006a0fe42b7819103ae072201ac4a9006a0f4c7a7403592d607e425481371f5205fc75f8cbf046a02d409085bb017e001c2f6868503d632d42c290c9058a165c18482e90ca20c643d690e50a460b040d5820309921384094840f06de00d4008800902ca0924934816900e5092608d8249143905960088165156501ce58e8af500e62ad20b4c0110922059c3bd85a71eea2b3a01ac00902d20394141829714622cd401a8a9882d305a45fb8a630fd22b8a0b4c24f029600dc57083cd02d22aba127c11b14c20926212880e8243161436481c90242075a0f5c6c9049e16c42de870d0e52029c0eb81ea82ff1a144b581f904c6093c2d885bd03d605fc2f685e1014d05fe0fc896b04c616f40e48685049e3ea409b84a902fe3efc75f82e90491098e131896b026e12a43868f4f23163b6c1fc8235014e02d41748ebf1d4e0b02131c6c9026e25ac2dd85af03f206440e481eb03ae1a142548fa9217232fc0538263054e0514762426392d607e434285bb03920ca416e846e83f304dc25481f303ee07e485c8239049332fc05342398d563ea20fcc1f703e604dc2548699014e3afc65f41cf8022188428380ed018104de254813703f207dc0a28522826f1b24a3586430c7e04f40e7813712d50216403818a804f02140134237812619e2109c1e124c2))) (q (q (ReplayFast.packedGroup 6 0x4458740719a4a34846958d2f1a5a1764333805a80d3043c02e404f8f8a42e4253801b009d01161668f250c6a0112030c37703dd017e25381ee80b7157438b81650bf1014602d804301a501063ef841901da503c870865507f500fe0a483192552002413980a8806b057c8318075061242ec0da40338d921924325813d00e1003e00d800f08e201842958035007e00cc6b383a10cf100d600d80211b0219dc7c283828067003c238852b0f5a018423b84810906006c286803f1ace19bc04c81cf043a05e40898884801f00d400788310ce9003e01a800f006500f658b8011054100ce33a852b08e64034265873f09c211d48bb81ef14ee4394312801b002e091408a867700b602dc2cb81051d5e00cc17482bb0d1206d419080b10079003e01a81f70a1a076c0ea8041222212a47c284c70cea19dc0d385c300d211fc298800f02b9010601a803f83aa076c03781f7219219d433b85f30bce165c2b48083045206d400d8051007a00fc020868f039101460da801b002201640fe8697162e420c5164041802e006c0da8089007a00fc247826709d647640e4403580a2432401081b5008207540ed80350c4e01bc00d80170bde07dc286870d189a022404d81ef00fa004405085f3026e089c21d86cd0202060c2908689090e051c02f8f41023609ec510405f83de1de43bd87df0b4e123402f40a18cf208d4050816e813743240ed8017094e026404782730226015478783a90cde03f40c2408997ee0394044823103820a6c123408981ca0044310802d143d014600d85ed0cae085402081d50c4e005c864892b0be633bc62680cf00a101a6286821880a307540ed806f0a1a014426385212032121c23f812480a3432488887c5007e1a5c0524041a1ca189487480350bda006c2958a7708ea045402d80b7020a3fb47578657064e0c24174892b0be6091416082bb02520b14020803d03da03ba020c1b500220164598916124562c7a01ac5ed003620c408690e522ee19e453b892b0cae01f4190803384a6044a018c03110c9006e00b93e500a200d4020805d014e00cc11a81070036043431390e521d206d4034840f09920222034c1b50c4a3e6c1bb81ef057e01ec07282e3052e0b2c07c848c808302e40f790c9008200cc01a805127ca005c04d8489095212ac0da803d189a08d405f80c10b2e01747cd80db00d20b6c0de824703fe0b440c6882880d301e403440db832a077460082e3025e0d1450440698d1e1afc034409b8136148c265805d00a2010401a823506fe07dc9f28f9b030e033c721409b806a014411a809b0a4614ac26491928137026c02040b9a19200d4028801706ee129c9cd9129009208d2058c2c900d3430c2238345046204bc0e04047833e01a491e8ee6808300d402880a6806b081405c84c90082011c96e84cb00a201b433c8675006a15bc03b86410952064a050c2510cf101060238017017213dc2bc84c900a20ddc253912527360ea402d804104a214ac0368cf1024e0282023c017017213dc2bc84c9008e4494631939a808f011c00b86df01723e6c26684cb27ca0962023c017008e036c05880b90992103c24184710822190496e84cb098e07cc02886790ade03fc0c9856f0a1a081478940899f361894774807b03de039417182db01120a5a07ccf6f2265001e00380f881df001c0774213800e084a0f6c00703d901560038054856b001c15a40e5800e039200ec00700390b5e00382d681d3001c0744039800e00e2006c00700190b96003855485c7001c2c04075800e01d216dc00706c10b460038bcc8223001c08842bf800e0afa165c00710dd065e00381968593001c8d442c3800e253a0f2c00703c90ae60038906856f001c48142af800e2412156c00718750aae0038c328553001c5ec42a5800e2b92151c00718790a860038c44853b001c5ed4269800e30fa123c007187108c60038a6283ff001c53641e1800e29320eec00714dd07060038ae2837b001c5764195800e2bba09ac0071681044e00382e6819f001c18d40b98172030602886788173017405c824709b6136400b87c50ade44449f28f9b0462173c12881130dbe096205cc7c50ade44440f98051002e033c320816f017204d407a80c103fd04d606785230956403400b86450c8215bc2868007017207cc0f081bd031d033e33a8051800e0144067866f04d207740e08be0814b005c0088059163e116c73c4051819e19bc02884c9081a120496e84cd099615a417d85e7014a065480c40a58e1e0092028c0cf0cde09a423181dd0ad2148c23884ab226a014402d810b014a257c89785ad04a204d20c4ce79071a39fa09ac2c3032a0ae2028c0cf0cde148c238840d09b6136495482fb05f220c412282a10312001c06785230956444400b866f08c643249d481dd026a06b402882a91e4209540e78055113109a6295900d08e231ca067c007019e4f9418d81899f36017208fc11300b9033e33b8645019e4aa40e940cf819e19dc08f92a11062026c12282950225047e33b85e1201a148c2388475023e062494c840e8313153c29c8017017206f40c4411f800e148c238843b0a9e14e400b80cf0cee19142868135023e09a426d840f053a0a8c17a429d848a0a560d781a884d3344417d883102250966003937e8353200412c81ce8037041c086801a819f06a4113825b019d) (ReplayFast.packedGroup 6 0x99433985391b02011a019c2c50022237c0f683d6801f2564007402b840a03cc007c10d001e089200ac5c50132084c1d980f2800b004401a80e7000a06ac107802b01620aa46ad8084800b00d4002801509f60174019943d016100d6002801520f2001400a80110356083c27480b102360a741bb802b0552062c2138809101a1f6c41b805d006a078425780971a960eac2cb8343022200dc07183a3224a189c1da866d07b217cc0bf40378022005410780b1035600ac154805d006a07842138813061242ec022402b802206ac10780b102360a7400a826f00b9001602e8037000a02c400a8011055e013c27d809d1f5219fc15490130056097c0f08eb903220a72027c037000a02c400a8011035600d40f08ccb008b04940da4037800a02c40f7801101ce00cc09681aa8067005400880e7031a41440da81970592434a002c05d002200540a480e7041e07bc7128f9b036a0a7424c8599059222941488371083e1ff43e981cf04fa1b647f5839300de1a2416283430486001467a8122802b00440808015041e01740ea8f9b053a00dc0199263055100de0088015041e01747cd829d0c5e07541578659217a0aa420d8df71f36075418c898929323fb43c2816d0d06120c0518077011e497a019c01103de05240d180e6802b01740198037002a02c40808011009e078402281db0356046c304829d01ce1b2402b8807020623648e080e3028e051202bc2af1d56062c7fc87770551013e0c68011211a1e444368edf01ce008483181aa808b00cc01b80b100220abc04b87ad0356046c14e93090a7a0b740434033820206d401b801501620634008803303c2418c84681ab0f12169c80a8ff909ee1f12019c0b10022057c0198197035500ce01b84af036a02c408086590022046c24a829d00ba00cc1bb809701c60eac2078ec7253a42c41544037802a02c40c6810109ea00440f780370356418c249851f08520784454880b1c3611a43fe87d3008a06d42cc8ffb1ea60e4c7fc868906863f7a022c011016200dc0d5801520c607840f78429092622a40a3803301c6017414881cf05c204a466880bf056900de0f7805d002a02c40c68101002200dc14e862f096e107c8fd80450fca11a40da88691ee60084073403783de017400a80b10022013c1548425006e196407480cf01ce39ec316853f1e0239f201bc659002204040f782a9084a063427a802101ae06d40cb87d5211a3fe43c584f7093e11348ba82c500aa00148768211025202fc01b404f802a02c40c6810100220abc27c92ed07760784082908d1ff21e444368edf049e039a00ac0b100220c2418880e700ae005402e81ef020200840da870d00220abc03d81c5032e390c022829d009e13e41dd819d1c5e3fe40668635232e0b140028054809f1c340088021036a040472181ef055e196415480e90faa10941eb809f09ee127c226821101a2042440b80630ae2056a022c62f0eae092415440158202015c00880b10622039c01081b50e1a0c2415784a70116057c721804f09f242f40a980d3053a47b43c4878b0b4e1ff480a804507ae073c00a80d5013e055446440d39d8e52741aa81ac809f0044058805701160aa475c829d009e0172045c057002202c418880d301cd015e00880b10622039c18481ab1d820174045859700ae04e40f0405780ba004408d829d1a9607bc249805681af057c069c021032d022e32c8cc30c4e040400882af0356022c15480d3092a124c24581b503de03647fc40d38356015e142803389d2146c403810300ba0044080860901ce046c14e82af00ae23640f083091d82192c0198429084e07bc15484af012e0ddc9848d4b1c5e0eac1aa856d01a500ce32586270e1a13a428d880d106e00441578291039e0054019808b0cda0aa42f980d50776035c11a928101f100ce2cb8d4b03de16640da84b100650496008811b024a0a7208dc4210c5e046a092c815002220242d3844f0cb2400c13782a9024a0b64102800502a23a2c0f741258522073a08dc0ed0365026e04d80088223113c2bc410f810206d2014c029055501ae33c8008805f07bc0808357100e040c3ef802f053a10740768371080a10042608287036d00be017806b036a041e39a80e680d700bc073807b00d64dcc08480ad03c501ae323807b041a04040f78357100e040c1e0806b01c6042446c80ad06121d1436686cf0266074c15e823480d70eec26c84d50c8e083408081ef06ae201c081850f082611c424184810e8e0c2446c806b0552108c14482811c8100be0f7810109ce0c442498fef0a3611a44038103005e502a082c12f09de497401b8789017e082a027d0c9009e45da080cadd0022075a07ec1db00b903e610480d28097072c07c804b00b903e616182a520c60c2407e82c502c603e207ec2a5092e4f24831830910163f3c0a581671fea04a415184a30d623edc2658f4f01f3443c150404b892e4f244058fcf0296004445e804b039e0b1c0e8816b02ce07bc03781290b820a64a4d8d1f09060dec795817b0605012e24b93c9100e004445e831f009600f2077c07500b9036e25781ee81834aa406940b98312353a05bcdf90cd63802058ca97002204d2054cdf90cd2381a052c2570349001e004807b000d0246008800103cd009e04880268143349411f8de4813704ec008811081130b5c01c841b04d2)) (q (ReplayFast.packedGroup 6 0x3c5c03380c08017002c0f28029039d01de065806d00020194141808b1922029a036c0a30a82161403b8cd900d9020606d80cd0101030e26384d507d902f620f8429052609a2031c04b00c502de1bf80b5081d02ae04582348007030c00140a98cee002200fc677003d028674286631cfd00662b9856d0031027e17b8016811b34343318d18811708140e7828f002d022614781ce80170794005407b83ca001a03ac2050001007e00f8008800300040f8401d80020072001c001000501c60008ad480d301d406b405780be127c045404f890605c40434049813e053a021c3bb215a08cc1f680430115006e00d80088077013c04340398b0a0322014c06500b9001e003801780020832003c007001607e41904007802e001c0048df90016073c138807b005236ec01c8e07012601246f98567071a00ec69890e304a60c82024c0dd013e0232014cdf904a2081c698838d00ba00a46f940398be6005c00380090016073c03d82711bce37e40fd8235007237cc1c68d3104a60c8400080a080730124014c0cb01b9005e0038017046e002200bc0070012002c03481cf044e005c02e808d04fe019200bc00900d2089c00581cf0cee20c404f8dd3002e09dc0328dcd035e034200bc0dd04fd001e05b8df9000e198c7054007802e02a410d8df921d2022432c81b5000e48142c28f0b25b6019405980d0802f02a408080b70072196401492e7292a179400b4029820202dc6fc83c70016073c3318e0b0b0a00a40388dbb113e37cc1f3805700b901c6128825b00b9005e32e81b50202005c32c8df9011214fc206802900c100e66f385690ad601c2014c1b5002e19646fc8429084a4b6c01c85690ada036470340179bf21894806852b099213e4238805f0b32107c2128e0100522fdc206868f0b0a38342b58016814f029c1f3822481433c5453c408d80ba019404680dc80d302dc035405b80f60022005cd8b00d21ec4005805b0cde0284175405b8cb202846f38dd31c0e02ac159805b1c1902860508d3100d208b46e640a1814201a43d840a1814202ae03488b08143002c1598db30e4a04046f380719c0e1c5c706406980160284005858b04463c1c0348071049a35fa050c58b0446327a038c223027d002e05e800b015601c426780d280e302ac1118071196a2202038c0711a9202aa038c0ab0016088c0508071195a01a2038c24d056601c411f8dfb1bfe016c6e840ab801603d405582b301e603c407c822f01ee372202dc5d900b503e66fd80f78e2e1c9408040ab856603cc0788223129a0ac40c08245015608bc09040ab9b7e357c6de867d023a02ac14f87ab0ed6509a07ac2a7001503ce6e5822f1bfd03c66e1822f1bc90036000800c8017088c078823d001608bc5d08dc081e3376c11d822b1a562e846e340d384b6034a077c0750011018e031808481d3446c14481c68063525c9e5803081ab0eec06a40d98be60362073c0610825038e0f5800881bf03f49e340d981960fba042c04f0109035e0258061010d0356030840e80bb046402e40d3822a0172068c11700b90196032805c819b0a2c02e40cb81aa0172046c08d00b902ee0ea805c816b03d402e40b381ee017204fc0d100b901fe03f805c813b073402e409981e2017204bc10b00b9001e003805c812b4aa405a409189ca0762047d2a90285022e1c2836a810f0ec40f74085875207ba040c3ab03dd01f61aa81ee80f717140f740758b8207ba032c09903dd018e2d781ee80af0e940f7405586f607ba027c37903dd012e25681ee808f04c4154404581be0782020c0bb053900461568011161500fe16a81dc806f156c0734033856e0044455402f81660aba015c2b9002222ba00bc01b059d003e66190da800b42e474c841f03dd000600081a1007e001402e818d001e000400882af035613a401980e705be06d440a8807101201041548fb5020200bc3bb8ff903d209aa002c0050011003e0028009002e003c0154031821e0402015c011007e06340d580e709d218240808081036a00c4960400f802e003c0f7802b006e00fe008820f016100de0008201078613540ac80e305a606d44b184af002206c415781ab287e051c85186cd0336352c99840178022005a01ac09500b9003e0078035000a004400482af03c60a72013c141094a10dc16c80eb040a191c28881990266027c0ab80ff21520df404a8027007e4d3c3f3400f801e024401b403f840a009c10f8224806f02c40d5818d09262184018c161100d00ae008829c801f00440154001800a003c0008030806b00440734031802200fc0734001801e00441078011000200ae0028009002f006c14e4001800a0024284800f000200440d580170552313408086f700ba12f493381b507ae00c443a400f800a003c01580210012006c058801101ce0a74019c63d00c900ae00780050022079400a81e10356040400280111f4e201c0818009016218248f68107009500560408008801f06d400780ef0161003e00780050aad003e02e81b5001e01d4058400f816204040da8011001e01540f0863521923fe2007c1b500f6001400480170202004400a81ef00fa1264164800f0b2e16e401588490db21a243478ddd07ad00ae0da80111f1e4dec073400f800a0024008801500fa006c015800f040a09740198263002e04ac0fa801b01a210bc8b385770196) (q (ReplayFast.packedGroup 5 0x4a00ec01d010e00ec0458055044206a200ec0650111006e0008017035603f405d801d0162006c0168021007a03b488884cd219200fc008830b019e0904077806b015200d42f18656805b06d400b81ab0aae040407e80bb0162027c86480450002011c000807900e2052c00d802d08c21fbc9f08040805b1a3c24e814b003601040769203005a1e243c5806f0b4e1ff422186db0686165c14140358002012c0318cef007500c60528177035100260188008805301a40044027804e0022011c2df0011007e0398008803b0164004401983860022007c2750011002e0418008800b0314004400381d60022000c0cb001e008c00184f9201a02ac000865301c23c5c0dd808b012e06a2000c0010196000c055857300723afc86480c7003e015c96a800a8007000400780cb004600240568003000a0bb400c808d00a6017400f83e307ba415c05b90eb013201ec045848308ee0df411282ef00a24b6c06480c1009a460a002c023001e000406580ad0006194c7528cc30156022c0dd840b03be0f8c0708f1700be02940d4858d008601ec0be843702ea121a000c00f0196008c00183ef04c2001400e80290ca6193c0b480b3000200341728035017100a6011800f003a0014004805d001a028200ec005001e032c01184f900720fb400683bb0ca6026c74240058196030c0078023001200a411280670a1a13e417783bb0ca6026c002801c80cf00a400780cf00bf008c00780cb00ba194c13680b302d10176011800f0006014c059905680a7002404d80bd1d3100a60118074801f003c18c80cb005100e605d9262805302ac1198261011d003e01180cb015608cc00780948047032c04980aa801f032c055800f0046091403d8029003e00e401a800080730a5408f402980f6032c0558023048a02b411982610266000c01c803500a601b421c8028807300e4a0e40298a22047c02e840b035e07940b982548047032c03a8224801f032c007808b0449003e0018009004206d42cc8ebf08da032c27c800f00ce0eec0368e93083e0072007c0cb015a02ac11982610451002e3d2811e8007000c3868003019602ac005823304c202b401140038116002c10180cb0156024c1e3809b1aee38a400082230005002e06580ab0126002c27c805f0052030c1f684db0776003c03680848053002c02f80df019602ac049808b014e00a466c865300da42fc010803b014a01940894029819602ac1ee807d0016017c12584f90126330c1198261015a035403080b5012e021c0bd8585031d002e06580ab012608cc056807701aa0eec03080b50166026400580db019a0204043808b014e01f41f185850872) (ReplayFast.packedGroup 4 0xb8293000e005c00d8009036a000404e800f001a004488f810100161c1c06781270092053403f808905b208140df8003042e09e40128004802300dc007c001001e033406d8511051e073c02d804f010e11dc02a929f011600c2007c0010036008400481b5013a0a3c0e7802f016206e4020800f02023cf4013807080030004023801b0022208440387df01d2006c28a801303ca00dc02080b3003d004e00d851503ca00240da823900221afc01084e51042108c40391951f1e165c186801b223e525c0808627001603ea008c001008e006c00481b5002212542728419257a20243ed808900ca016c141834301223b2c2f980bf01550046020801b0a2a079400481b5047202cc030801f01ce103c31384c9006e004408080190d120c340574011930e4f7a004c009008a000400d801502021b4c04e8023001a033c00e8029002200f400984231cc60c941468e5680530274058801b0046027400a8101003a0084020801310420c7c40340218002011a00ec001003a18ac9eb80e4803b000417181b90021004e066802880130004023801b0a2a057c0f2946d0012012c077801c8013108c00a8101265e202c3e988071f1e125c3698037006600ac186828f290e00240e784650d861b0431980e300de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32563 : (runProg 6 (evenMask 217) (s32563,get4 s32563 0) p32563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h24 h27 h64 h78 h87 h88 h90 h91 h93 h94 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u22 22),(R Z4876 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2018,(R (R Z5686 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2764,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z173,(R Z4016 u8 8),Z173,Z173⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5042,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u107 Z2238 107),Z5858,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4366 u22 22),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1535,(R Z5165 u78 78),Z1535,Z1535⟩,⟨(R u109 Z2363 109),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z613,Z4692,Z613,Z613⟩,⟨(R u107 Z1830 107),(R (R Z5357 u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4914 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2057,(R (R Z5702 u27 27) u91 91),Z2057,Z2057⟩,⟨Z2784,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z190,Z4114,Z190,Z190⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5067 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2270 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,(R (R Z7850 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4494 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1627 24),(R Z5183 u78 78),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨Z2474,(R Z6766 u16 16),Z2474,Z2474⟩,(R Z3184 u64 64)⟩,⟨⟨Z677,(R (R Z4751 u8 8) u78 78),Z677,Z677⟩,⟨Z1873,Z5402,Z1873,Z1873⟩,⟨Z2650,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3845,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4944,Z1017,Z1017⟩,⟨Z2175,Z5770,Z2175,Z2175⟩,⟨Z2816,(R Z7554 u104 104),Z2816,Z2816⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4168 u78 78),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2310 45),Z6176,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u90 Z501 90),(R (R Z4510 u27 27) u91 91),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5248 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z758,(R Z4780 u8 8),Z758,Z758⟩,⟨(R u109 Z1930 109),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,(R Z7310 u16 16),Z2671,Z2671⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5012,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u43 Z2219 43),Z5797,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u24 Z2847 24),(R Z7755 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4265 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1457,(R Z5148 u78 78),Z1457,Z1457⟩,⟨Z2329,Z6324,Z2329,Z2329⟩,(R Z3077 u64 64)⟩,⟨⟨Z573,Z4588,Z573,Z573⟩,⟨Z1776,Z5274,Z1776,Z1776⟩,⟨(R u49 Z2529 49),(R Z6929 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨(R Z824 u78 78),(R (R (R Z4843 u8 8) u27 27) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1979,(R (R Z5668 u27 27) u91 91),Z1979,Z1979⟩,⟨(R u113 Z2708 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z4892 u8 8),Z922,Z922⟩,⟨Z2038,(R (R Z5690 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2772,(R Z7395 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z177,(R Z4042 u8 8),Z177,Z177⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5049,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2242,Z5866,Z2242,Z2242⟩,⟨Z2946,(R (R Z7826 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z381,(R (R Z4476 u27 27) u91 91),Z381,Z381⟩,⟨Z1572,(R Z5170 u78 78),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6660 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z617,Z4716,Z617,Z617⟩,⟨Z1847,(R (R Z5361 u27 27) u91 91),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7129,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R Z4918 u78 78),Z993,Z993⟩,⟨Z2066,(R (R Z5706 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2789,(R (R Z7487 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4132 u22 22) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1336 90),(R Z5071 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2274 107),Z6092,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2984⟩,⟨⟨Z459,(R (R Z4498 u27 27) u91 91),Z459,Z459⟩,⟨Z1657,(R Z5188 u78 78),Z1657,Z1657⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6773 u16 16) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4758 u8 8) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1884 u104 104),Z5408,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2659,(R Z7279 u104 104),Z2659,Z2659⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1024,Z1024⟩,⟨Z2201,Z5775,Z2201,Z2201⟩,⟨Z2827,(R (R Z7611 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z4188 u78 78),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1431,(R (R Z5096 u22 22) u78 78),Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R Z6236 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u43 Z516 43),Z4556,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1748,(R (R Z5252 u27 27) u91 91),Z1748,Z1748⟩,⟨(R u113 Z2516 113),Z6843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3317⟩,⟨⟨Z775,(R (R (R Z4787 u8 8) u27 27) u91 91),Z775,Z775⟩,⟨Z1949,(R Z5473 u22 22),Z1949,Z1949⟩,⟨Z2675,(R Z7316 u16 16),Z2675,Z2675⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,Z5016,Z1131,Z1131⟩,⟨(R u43 Z2224 43),Z5815,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u24 Z2856 24),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u23 Z317 23),Z4276,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u93 Z1503 93),(R Z5153 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z589,Z4616,Z589,Z589⟩,⟨Z1780,Z5287,Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R Z6995 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩,⟨⟨Z828,(R (R (R Z4847 u8 8) u27 27) u91 91),Z828,Z828⟩,⟨Z1989,(R (R Z5672 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R Z7375 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z927 90),(R Z4902 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z2046 u104 104),(R (R Z5694 u27 27) u91 91),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2776,(R Z7405 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z181,(R Z4064 u22 22),Z181,Z181⟩,⟨(R u24 (R u23 Z1208 23) 24),Z5055,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u43 Z2246 43),Z5956,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2960,(R Z7834 u104 104),Z2960,Z2960⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4482 u27 27) u91 91),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u23 Z1592 23),(R Z5174 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4739 u8 8) u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z7159 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5759,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2801,(R Z7522 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1347 90),(R Z5079 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2278 107),Z6116,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z477,(R (R Z4502 u27 27) u91 91),Z477,Z477⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R Z5192 u78 78),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2499 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3222⟩,⟨⟨Z724,(R (R Z4763 u8 8) u78 78),Z724,Z724⟩,⟨(R Z1888 u104 104),Z5415,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2663,(R Z7293 u16 16),Z2663,Z2663⟩,Z3599⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,⟨Z1031,(R (R Z4994 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2205,Z5783,Z2205,Z2205⟩,⟨(R Z2836 u87 87),(R Z7733 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z285,(R (R Z4206 u27 27) u91 91),Z285,Z285⟩,⟨(R (R Z1437 u26 26) u27 27),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2320 109),(R Z6262 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u43 Z530 43),Z4566,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1756,(R (R Z5256 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3325⟩,⟨⟨Z810,(R Z4797 u8 8),Z810,Z810⟩,⟨Z1956,(R Z5483 u22 22),Z1956,Z1956⟩,⟨Z2679,(R Z7327 u16 16),Z2679,Z2679⟩,Z3653⟩⟩,⟨⟨⟨Z149,(R (R Z3978 u8 8) u78 78),Z149,Z149⟩,⟨(R (R Z1145 u88 88) u94 94),Z5023,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2228 107),Z5828,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z7795 u64 64) u94 94) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z330,Z4296,Z330,Z330⟩,⟨(R u93 Z1507 93),(R Z5157 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2337 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z596,Z4632,Z596,Z596⟩,⟨(R u43 Z1789 43),Z5306,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3405⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4861 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1993 u104 104),(R (R Z5677 u27 27) u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2731,(R Z7381 u16 16),Z2731,Z2731⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R (R Z4909 u27 27) u78 78) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2051,(R (R Z5698 u27 27) u91 91),Z2051,Z2051⟩,⟨Z2780,Z7439,Z2780,Z2780⟩⟩,⟨⟨Z186,Z4084,Z186,Z186⟩,⟨Z1254,(R Z5063 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2250 43),Z5976,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2971 u26 26),(R (R (R Z7841 u64 64) u104 104) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4490 u27 27) u91 91),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 Z1614 93),(R Z5179 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2457 u16 16),(R (R Z6708 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z4744 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,Z5384,Z1862,Z1862⟩,⟨Z2645,(R Z7174 u16 16),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z4935,Z1005,Z1005⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5766,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u23 Z2805 23),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4158 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5084 u78 78),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2301 45),(R Z6148 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u90 Z2992 90)⟩,⟨⟨Z489,(R (R Z4506 u27 27) u91 91),Z489,Z489⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5203,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z6791,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z4767 u8 8) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1913,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1913,Z1913⟩,⟨Z2667,(R Z7305 u16 16),Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u88 88),(R (R Z4998 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z2214 43),Z5789,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2840,Z7744,Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z4224,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1453 90),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2325 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4576,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,Z5270,Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩,⟨⟨Z820,(R (R (R Z4839 u8 8) u27 27) u91 91),Z820,Z820⟩,⟨Z1965,(R (R Z5664 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7354 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3671⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4003 u8 8) u27 27) u91 91),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5031,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u107 Z2233 107),Z5845,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7802 u64 64) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z344,(R Z4340 u22 22),Z344,Z344⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5161 u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z609,Z4650,Z609,Z609⟩,⟨(R u107 Z1818 107),(R (R Z5353 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7054 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4868 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2006,(R (R Z5682 u27 27) u91 91),Z2006,Z2006⟩,⟨(R Z2756 u22 22),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4879 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2020,(R (R Z5687 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2769,(R Z7392 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z174,(R Z4020 u8 8),Z174,Z174⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5044,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u107 Z2239 107),Z5859,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4473 u27 27) u91 91),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R Z1540 u22 22) u26 26) u29 29),(R Z5167 u78 78),(R (R (R Z1540 u22 22) u26 26) u29 29),(R (R (R Z1540 u22 22) u26 26) u29 29)⟩,⟨(R Z2381 u78 78),Z6620,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3137 109)⟩,⟨⟨Z614,Z4696,Z614,Z614⟩,⟨Z1833,(R (R Z5358 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R Z7086 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z4915 u78 78),Z989,Z989⟩,⟨Z2060,(R (R Z5703 u27 27) u91 91),Z2060,Z2060⟩,⟨Z2785,(R (R Z7467 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z191,Z4116,Z191,Z191⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5068 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2271 107),Z6032,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2979 90),(R (R Z7851 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4495 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1630 24),(R Z5185 u78 78),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6769 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨Z679,(R (R Z4752 u8 8) u78 78),Z679,Z679⟩,⟨Z1877,Z5403,Z1877,Z1877⟩,⟨Z2651,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2651,Z2651⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z2176,Z5772,Z2176,Z2176⟩,⟨Z2818,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z269 u8 8),(R Z4172 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5093 u22 22) u78 78),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 Z2311 45),Z6184,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u90 Z505 90),(R (R Z4511 u27 27) u91 91),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1731,(R (R Z5249 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z772,(R Z4781 u8 8),Z772,Z772⟩,⟨(R u109 Z1931 109),(R (R (R Z5451 u22 22) u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2672,(R (R Z7311 u16 16) u94 94),Z2672,Z2672⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),Z5013,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2221 43),Z5798,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u24 Z2850 24),(R (R Z7770 u94 94) u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z300,(R (R Z4267 u27 27) u91 91),Z300,Z300⟩,⟨Z1458,(R Z5149 u78 78),Z1458,Z1458⟩,⟨(R u45 Z2330 45),(R Z6328 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z586 u16 16),Z4592,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1777,Z5275,Z1777,Z1777⟩,⟨(R u49 Z2530 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨(R Z825 u78 78),(R (R (R Z4844 u8 8) u27 27) u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1986,(R (R Z5669 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R (R (R Z7364 u16 16) u94 94) u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z923 90),(R Z4894 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2041,(R (R Z5691 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2773,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z178,(R Z4044 u8 8),Z178,Z178⟩,⟨(R u23 Z1160 23),Z5050,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2243 43),Z5867,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,(R (R Z7829 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z384,(R (R Z4478 u27 27) u91 91),Z384,Z384⟩,⟨(R u23 Z1580 23),(R Z5171 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6664 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨Z1849,(R (R Z5362 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z994 24),(R Z4919 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2070,(R (R Z5707 u27 27) u91 91),Z2070,Z2070⟩,⟨Z2795,(R Z7492 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1337 90),(R Z5072 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2275 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z463,(R (R Z4499 u27 27) u91 91),Z463,Z463⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5189 u78 78),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6774 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z694 u16 16),(R (R Z4759 u8 8) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1885 u104 104),Z5409,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2660,Z7285,Z2660,Z2660⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z4963 u22 22),Z1025,Z1025⟩,⟨Z2202,Z5777,Z2202,Z2202⟩,⟨Z2830,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z276,Z4190,Z276,Z276⟩,⟨Z1432,(R (R Z5098 u22 22) u78 78),Z1432,Z1432⟩,⟨(R u109 Z2316 109),(R Z6240 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u43 Z519 43),Z4558,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1749,(R (R Z5253 u27 27) u91 91),Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3319⟩,⟨⟨Z776,(R Z4789 u8 8),Z776,Z776⟩,⟨Z1950,(R Z5474 u22 22),Z1950,Z1950⟩,⟨Z2676,(R Z7318 u16 16),Z2676,Z2676⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z5018,Z1140,Z1140⟩,⟨(R u43 Z2225 43),Z5818,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u24 Z2859 24),(R (R (R (R Z7786 u64 64) u94 94) u104 104) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z318,Z4280,Z318,Z318⟩,⟨(R u93 Z1504 93),(R Z5154 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z590 u16 16),Z4620,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1781,Z5301,Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6997,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3378⟩,⟨⟨(R Z829 u78 78),(R (R (R Z4848 u8 8) u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1990 u104 104),(R (R Z5674 u27 27) u91 91),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z4904 u78 78),Z932,Z932⟩,⟨(R Z2047 u104 104),(R (R Z5695 u27 27) u91 91),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2777,Z7406,Z2777,Z2777⟩⟩,⟨⟨Z183,(R (R Z4074 u27 27) u91 91),Z183,Z183⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5056,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2247 43),Z5960,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4484 u27 27) u91 91),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1601 93),(R Z5175 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6692,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3158⟩,⟨⟨(R u45 Z631 45),(R Z4741 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1858,Z5378,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7160 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1000 24),Z4928,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5761,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u23 Z2802 23),Z7526,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4152 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1348 90),(R Z5080 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2294,Z6120,Z2294,Z2294⟩,Z2989⟩,⟨⟨(R Z483 u26 26),(R (R Z4503 u27 27) u91 91),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z5196 u27 27) u91 91),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z6779,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4764 u8 8) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1889 u104 104),Z5416,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2664,(R (R Z7298 u16 16) u94 94),Z2664,Z2664⟩,Z3601⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1035,(R (R Z4995 u27 27) u91 91),Z1035,Z1035⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨(R Z2837 u87 87),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z286,(R (R Z4207 u27 27) u91 91),Z286,Z286⟩,⟨(R u90 Z1450 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2321 109),(R Z6264 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3052⟩,⟨⟨(R u107 Z542 107),Z4568,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1768,(R (R Z5257 u27 27) u91 91),Z1768,Z1768⟩,⟨Z2522,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2522,Z2522⟩,Z3327⟩,⟨⟨Z811,(R Z4798 u8 8),Z811,Z811⟩,⟨Z1959,(R Z5489 u22 22),Z1959,Z1959⟩,⟨Z2680,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3654⟩⟩,⟨⟨⟨Z161,(R (R Z3980 u8 8) u78 78),Z161,Z161⟩,⟨(R Z1146 u94 94),Z5024,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2229 107),Z5830,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7796 u64 64) u94 94) u128 128),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z331,(R (R (R Z4324 u22 22) u27 27) u91 91),Z331,Z331⟩,⟨(R u93 Z1509 93),(R Z5158 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2338 45),Z6424,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z597,Z4636,Z597,Z597⟩,⟨(R u43 Z1801 43),Z5311,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4863 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1994,(R (R Z5678 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2734,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2734,Z2734⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z4911 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2052,(R (R Z5699 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2781,(R (R Z7443 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z187,Z4088,Z187,Z187⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5064 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2251 43),Z5980,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,Z7843,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4491 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5180 u78 78),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4746 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1863,Z5393,Z1863,Z1863⟩,⟨Z2646,(R Z7181 u16 16),Z2646,Z2646⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z4936,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5767,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u23 Z2806 23),(R (R Z7545 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4160 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5085 u78 78),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2307 45),Z6160,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2993⟩,⟨⟨(R u90 Z495 90),(R (R Z4507 u27 27) u91 91),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5205,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩,⟨⟨Z750,(R Z4768 u8 8),Z750,Z750⟩,⟨(R u109 Z1918 109),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),(R (R Z4999 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u43 Z2216 43),Z5790,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2841,(R (R Z7747 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z295 u78 78),Z4230,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1454 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2326 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z556 107),Z4578,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1773,Z5271,Z1773,Z1773⟩,⟨(R u49 Z2526 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨Z821,(R (R (R Z4840 u8 8) u27 27) u91 91),Z821,Z821⟩,⟨Z1967,(R (R Z5665 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u49 Z2692 49),(R Z7357 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3672⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4004 u8 8) u27 27) u91 91),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5034,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u107 Z2234 107),Z5853,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),(R Z7804 u104 104),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4342 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5162 u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 Z2358 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z610,Z4676,Z610,Z610⟩,⟨(R u107 Z1819 107),(R (R Z5354 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R (R Z7059 u16 16) u94 94),Z2574,Z2574⟩,Z3433⟩,⟨⟨Z883,(R Z4869 u8 8),Z883,Z883⟩,⟨Z2008,(R (R Z5683 u27 27) u91 91),Z2008,Z2008⟩,⟨(R Z2757 u22 22),(R Z7388 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z920 90),(R Z4881 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z2021,(R (R Z5688 u27 27) u91 91),Z2021,Z2021⟩,⟨Z2770,(R Z7393 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z175,(R Z4032 u8 8),Z175,Z175⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5045,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2240 107),Z5861,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4474 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5168 u78 78),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z615,Z4704,Z615,Z615⟩,⟨Z1837,(R (R Z5359 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z7098 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z990 24),(R Z4916 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2061,(R (R Z5704 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2786,(R Z7474 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z192,Z4120,Z192,Z192⟩,⟨(R u93 Z1299 93),(R Z5069 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2272 107),(R Z6040 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2982 90),(R (R Z7852 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4496 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1636 24),(R Z5186 u78 78),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2483 u104 104),(R (R Z6770 u16 16) u94 94),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z688,(R (R (R Z4753 u8 8) u22 22) u78 78),Z688,Z688⟩,⟨Z1879,Z5406,Z1879,Z1879⟩,⟨Z2653,(R (R Z7271 u64 64) u128 128),Z2653,Z2653⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨Z2177,Z5773,Z2177,Z2177⟩,⟨Z2819,(R (R Z7596 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4176 u78 78),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1413,(R (R Z5094 u22 22) u78 78),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6220,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3021 u27 27)⟩,⟨⟨(R Z507 u78 78),(R (R Z4512 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1742,(R (R Z5250 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u113 Z2514 113),Z6834,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z773,(R Z4782 u8 8),Z773,Z773⟩,⟨Z1939,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1939,Z1939⟩,⟨Z2673,(R Z7312 u16 16),Z2673,Z2673⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5014,Z1127,Z1127⟩,⟨(R u43 Z2222 43),Z5802,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2852,(R (R (R Z7775 u64 64) u94 94) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4268 u27 27) u91 91),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1459,(R Z5150 u78 78),Z1459,Z1459⟩,⟨(R u45 Z2331 45),Z6332,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3087⟩,⟨⟨(R Z587 u16 16),Z4596,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1778,Z5276,Z1778,Z1778⟩,⟨(R u49 Z2531 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3372⟩,⟨⟨(R Z826 u78 78),(R (R (R Z4845 u8 8) u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1987,(R (R Z5670 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z924 90),(R Z4896 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z2043 u104 104),(R (R Z5692 u27 27) u91 91),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2774,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z179,(R Z4048 u8 8),Z179,Z179⟩,⟨(R u23 Z1161 23),Z5052,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2244 43),Z5868,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,(R (R Z7831 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z390,(R (R Z4480 u27 27) u91 91),Z390,Z390⟩,⟨(R u23 Z1581 23),(R Z5172 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z4733 u8 8) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1850,Z5374,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z995 24),(R Z4920 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2073 u8 8),Z5754,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨(R u23 Z2796 23),(R (R Z7500 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1341 90),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2276 107),(R Z6108 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2986⟩,⟨⟨Z466,(R (R Z4500 u27 27) u91 91),Z466,Z466⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(R Z5190 u78 78),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2490 49),(R Z6775 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4760 u8 8) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1886 u104 104),Z5410,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2661,(R (R Z7286 u64 64) u128 128),Z2661,Z2661⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R (R Z4992 u27 27) u91 91),Z1029,Z1029⟩,⟨Z2203,Z5778,Z2203,Z2203⟩,⟨Z2834,(R (R (R Z7704 u64 64) u94 94) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z277,(R Z4196 u22 22),Z277,Z277⟩,⟨Z1433,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1433,Z1433⟩,⟨(R u109 Z2317 109),(R Z6244 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z521 43),Z4560,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1754,(R (R Z5254 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩,⟨⟨Z808,(R Z4794 u8 8),Z808,Z808⟩,⟨Z1953,(R Z5476 u22 22),Z1953,Z1953⟩,⟨Z2677,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2677,Z2677⟩,Z3639⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R (R Z1142 u88 88) u94 94),Z5019,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u107 Z2226 107),Z5819,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2861 u64 64),(R (R (R Z7790 u64 64) u94 94) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u23 Z320 23),Z4290,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1505 93),(R Z5155 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2335 45),Z6372,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z591 u16 16),Z4624,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1782,Z5303,Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4859 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1991 u104 104),(R (R Z5675 u27 27) u91 91),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7379 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z960 u27 27),(R Z4905 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2048,(R (R Z5696 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2778,(R (R Z7410 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z184,(R (R Z4076 u27 27) u91 91),Z184,Z184⟩,⟨(R u24 Z1219 24),(R Z5057 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u43 Z2248 43),(R Z5968 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2968 u26 26),(R Z7837 u104 104),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4488 u27 27) u91 91),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u93 Z1602 93),(R Z5176 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,Z3165⟩,⟨⟨(R u45 Z633 45),(R Z4742 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1859,Z5380,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1001 24),Z4933,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5763,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u23 Z2803 23),(R (R Z7530 u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4153 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1349 90),(R Z5082 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2299 45),Z6128,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u90 Z2990 90)⟩,⟨⟨(R Z484 u26 26),(R (R Z4504 u27 27) u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z5198,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2506 113),Z6783,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4765 u8 8) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1890,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1890,Z1890⟩,⟨Z2665,(R Z7299 u16 16),Z2665,Z2665⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3867,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),(R (R Z4996 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z2212 43),Z5786,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2838 u87 87),Z7741,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z289,(R (R Z4208 u27 27) u91 91),Z289,Z289⟩,⟨(R u90 Z1451 90),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2322 109),(R Z6276 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3056⟩,⟨⟨(R u107 Z545 107),Z4572,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1770,Z5268,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩,⟨⟨Z812,(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),Z812,Z812⟩,⟨Z1962,(R Z5507 u22 22),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3988 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5027,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2230 107),Z5838,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7797 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z333,(R Z4334 u22 22),Z333,Z333⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5159 u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2339 45),Z6440,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3105⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨(R u43 Z1802 43),Z5312,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3415⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4864 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1995 u104 104),(R (R Z5679 u27 27) u91 91),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2736,(R (R Z7383 u16 16) u104 104),Z2736,Z2736⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u87 87),(R Z4912 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2054,(R (R Z5700 u27 27) u91 91),Z2054,Z2054⟩,⟨Z2782,Z7448,Z2782,Z2782⟩⟩,⟨⟨Z188,Z4092,Z188,Z188⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5065 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2252 43),Z6016,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2975,(R (R Z7847 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4492 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,(R Z5181 u78 78),Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4748 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1866,Z5399,Z1866,Z1866⟩,⟨Z2647,(R Z7183 u16 16),Z2647,Z2647⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),(R (R Z4940 u27 27) u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5768,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2807 23),(R (R Z7551 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z244,(R Z4162 u78 78),Z244,Z244⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5086 u78 78),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2999⟩,⟨⟨(R u90 Z499 90),(R (R Z4508 u27 27) u91 91),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5207,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3255⟩,⟨⟨Z752,(R (R (R Z4772 u8 8) u27 27) u91 91),Z752,Z752⟩,⟨(R u109 Z1924 109),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2669,(R Z7307 u16 16),Z2669,Z2669⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R (R Z5000 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u43 Z2217 43),Z5791,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2843,(R Z7748 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z297 u78 78),Z4248,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1455 90),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2327 109),Z6296,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z559 u91 91),Z4582,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1774,Z5272,Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R Z6917 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩,⟨⟨Z822,(R (R (R Z4841 u8 8) u27 27) u91 91),Z822,Z822⟩,⟨Z1975,(R (R Z5666 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u49 Z2693 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3675⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4010 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5039,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u107 Z2236 107),Z5854,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),(R Z7805 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z348,(R Z4350 u22 22),Z348,Z348⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5163 u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z611,Z4680,Z611,Z611⟩,⟨(R u107 Z1827 107),(R (R Z5355 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R Z7065 u16 16),Z2575,Z2575⟩,Z3434⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4872 u8 8),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z2015,(R (R Z5684 u27 27) u91 91),Z2015,Z2015⟩,⟨Z2762,(R Z7389 u16 16),Z2762,Z2762⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,(R Z4885 u8 8),Z921,Z921⟩,⟨Z2022,(R (R Z5689 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2771,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z176,(R Z4036 u8 8),Z176,Z176⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5048,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u107 Z2241 107),Z5864,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z380,(R (R Z4475 u27 27) u91 91),Z380,Z380⟩,⟨(R (R (R Z1544 u22 22) u26 26) u29 29),(R Z5169 u78 78),(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R (R Z1544 u22 22) u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6640,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z616,Z4708,Z616,Z616⟩,⟨Z1841,(R (R Z5360 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z7101 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,(R Z4917 u78 78),Z992,Z992⟩,⟨Z2063,(R (R Z5705 u27 27) u91 91),Z2063,Z2063⟩,⟨Z2787,(R (R Z7482 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z193,(R Z4122 u78 78),Z193,Z193⟩,⟨(R u90 Z1335 90),(R Z5070 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2273 107),Z6048,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2983⟩,⟨⟨Z455,(R (R Z4497 u27 27) u91 91),Z455,Z455⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5187 u78 78),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),(R Z6772 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1883,Z5407,Z1883,Z1883⟩,⟨Z2654,Z7276,Z2654,Z2654⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z4949,Z1023,Z1023⟩,⟨Z2178,Z5774,Z2178,Z2178⟩,⟨Z2821,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z4184 u78 78),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1430,(R (R Z5095 u22 22) u78 78),Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z512,Z4554,Z512,Z512⟩,⟨Z1746,(R (R Z5251 u27 27) u91 91),Z1746,Z1746⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3263⟩,⟨⟨Z774,(R Z4783 u8 8),Z774,Z774⟩,⟨Z1943,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1943,Z1943⟩,⟨Z2674,(R Z7315 u16 16),Z2674,Z2674⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨(R u43 Z2223 43),Z5807,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u24 Z2853 24),(R (R Z7776 u94 94) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z315,Z4274,Z315,Z315⟩,⟨(R Z1464 u91 91),(R Z5151 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u45 Z2332 45),Z6340,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3098⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1779,Z5280,Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6994,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩,⟨⟨(R Z827 u78 78),(R (R (R Z4846 u8 8) u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1988,(R (R Z5671 u27 27) u91 91),Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z926 90),(R Z4901 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z2044 u104 104),(R (R Z5693 u27 27) u91 91),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2775,Z7401,Z2775,Z2775⟩⟩,⟨⟨Z180,(R Z4050 u78 78),Z180,Z180⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5054,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u43 Z2245 43),Z5872,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,(R Z7833 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4481 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1582,(R Z5173 u78 78),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6676,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 Z625 45),(R Z4735 u8 8),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1853,Z5375,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z996 24),(R (R Z4925 u27 27) u91 91),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2075 u8 8),Z5757,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R u23 Z2797 23),Z7517,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u90 Z1342 90),(R Z5078 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2277 107),Z6112,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z472,(R (R Z4501 u27 27) u91 91),Z472,Z472⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5191 u78 78),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2495 49),(R Z6777 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3211⟩,⟨⟨(R Z697 u16 16),(R (R Z4761 u8 8) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1887,Z5411,Z1887,Z1887⟩,⟨Z2662,(R (R Z7291 u64 64) u128 128),Z2662,Z2662⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R (R Z4993 u27 27) u91 91),Z1030,Z1030⟩,⟨Z2204,Z5779,Z2204,Z2204⟩,⟨(R Z2835 u87 87),(R (R Z7726 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z283,(R (R Z4205 u27 27) u91 91),Z283,Z283⟩,⟨(R (R Z1435 u26 26) u27 27),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u109 Z2319 109),(R (R Z6260 u16 16) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z525 43),Z4562,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1755,(R (R Z5255 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3322⟩,⟨⟨Z809,(R Z4795 u8 8),Z809,Z809⟩,⟨Z1955,(R Z5481 u22 22),Z1955,Z1955⟩,⟨Z2678,(R Z7324 u16 16),Z2678,Z2678⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R Z3976 u8 8),Z141,Z141⟩,⟨(R (R Z1143 u88 88) u94 94),Z5020,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u107 Z2227 107),Z5821,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2867,(R (R (R Z7793 u64 64) u94 94) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z328,Z4294,Z328,Z328⟩,⟨(R u93 Z1506 93),(R Z5156 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2336 45),Z6384,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3102⟩,⟨⟨Z593,Z4628,Z593,Z593⟩,⟨Z1784,Z5304,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3403⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4860 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1992 u104 104),(R (R Z5676 u27 27) u91 91),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7380 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R (R Z4906 u22 22) u78 78),Z972,Z972⟩,⟨Z2050,(R (R Z5697 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2779,(R (R Z7422 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z185,Z4082,Z185,Z185⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u43 Z2249 43),Z5972,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2970 u26 26),(R (R (R Z7839 u64 64) u104 104) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4489 u27 27) u91 91),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1608,(R Z5177 u78 78),Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R (R Z6700 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3176⟩,⟨⟨(R u109 Z657 109),(R Z4743 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1861,Z5381,Z1861,Z1861⟩,⟨Z2628,(R Z7173 u16 16),Z2628,Z2628⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1002 24),Z4934,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5764,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2804,(R Z7536 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1353 90),(R Z5083 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2300 45),Z6140,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u90 Z488 90),(R (R Z4505 u27 27) u91 91),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5202,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4766 u8 8) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1892 45),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R Z7300 u16 16),Z2666,Z2666⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),(R (R Z4997 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u43 Z2213 43),Z5788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2839 u87 87),(R Z7742 u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z292,Z4220,Z292,Z292⟩,⟨(R u90 Z1452 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2324 109),(R Z6284 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3067⟩,⟨⟨(R u107 Z547 107),Z4574,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1771,Z5269,Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩,⟨⟨Z813,(R (R Z4806 u8 8) u22 22),Z813,Z813⟩,⟨Z1964,(R (R Z5663 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3661⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4001 u8 8) u27 27) u91 91),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5030,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u107 Z2232 107),Z5843,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7798,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z335,(R Z4336 u22 22),Z335,Z335⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z5160 u78 78),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z608,Z4648,Z608,Z608⟩,⟨(R u107 Z1815 107),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4865 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,(R (R Z5681 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2748,(R (R Z7385 u16 16) u104 104),Z2748,Z2748⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z986 u91 91),(R Z4913 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2055,(R (R Z5701 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2783,(R (R Z7452 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z189,Z4108,Z189,Z189⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5066 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2269 107),Z6020,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2976 90),(R (R Z7848 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z429,(R (R Z4493 u27 27) u91 91),Z429,Z429⟩,⟨Z1626,(R Z5182 u78 78),Z1626,Z1626⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6765 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4749 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1867,Z5401,Z1867,Z1867⟩,⟨Z2648,(R Z7186 u16 16),Z2648,Z2648⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4943,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2155,Z5769,Z2155,Z2155⟩,⟨Z2815,(R Z7552 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨(R u90 Z1357 90),(R Z5087 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2309 45),(R Z6172 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z500,(R (R Z4509 u27 27) u91 91),Z500,Z500⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z756,(R Z4774 u8 8),Z756,Z756⟩,⟨(R u109 Z1925 109),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,(R Z7309 u16 16),Z2670,Z2670⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R (R Z5001 u27 27) u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u43 Z2218 43),Z5792,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u24 Z2844 24),Z7750,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z298 u78 78),Z4252,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1456,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1456,Z1456⟩,⟨(R u109 Z2328 109),(R Z6316 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3076⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨Z1775,Z5273,Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R Z6918 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3353⟩,⟨⟨Z823,(R (R (R Z4842 u8 8) u27 27) u91 91),Z823,Z823⟩,⟨Z1976,(R (R Z5667 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2705,(R (R Z7362 u16 16) u94 94),Z2705,Z2705⟩,Z3680⟩⟩,⟨⟨⟨Z172,(R Z4012 u8 8),Z172,Z172⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5040,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u107 Z2237 107),Z5856,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2916,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R Z349 u87 87),(R Z4352 u22 22),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1518 93),(R Z5164 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3127 u29 29)⟩,⟨⟨Z612,Z4688,Z612,Z612⟩,⟨(R u107 Z1828 107),(R (R Z5356 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3439⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4874 u8 8),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z2017,(R (R Z5685 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2763,(R Z7390 u16 16),Z2763,Z2763⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32563 ok32563)
