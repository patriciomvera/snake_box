import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s34446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 1153051259596275772) (lf 57349)) (node (lf 91276186993368266130636814) (lf 9297969747952281223198) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301325) (lf 9150539929242110165056) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016824881924623630630988) (lf 765693304271880212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 43433863536651) (lf 3539287) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702859460787) (lf 7379508369780556333096) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 122609505796104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1098968476816965668) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 16912982196) (lf 8855301942174068244526) (lf 16912982196) (lf 16912982196)) (node (lf 2056395) (lf 846766893925957640) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 855777391849963562) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 9298239976024551850036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 6936741460621285212172) (lf 7449927719) (lf 7449927719)) (node (lf 141304358953199) (lf 140753863868464) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 1153055660864077932) (lf 2483101701)) (node (lf 3288719401) (lf 864777996316704798) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 8855392028460266979400) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856929839) (lf 1062930883168108564) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96217938911371) (lf 3228009) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825623063) (lf 7379562412976084877352) (lf 3825623063) (lf 3825623063)) (node (lf 974919) (lf 122606552743972) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 1153051257985663012) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563215) (lf 927848737299611694) (lf 2080563215) (lf 2080563215)) (node (lf 34638576082975) (lf 9298113871936450363438) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353237) (lf 140748897206280) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410180968664) (lf 1153029268155433002) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 127554691580068) (lf 1080980471888609364) (lf 127554691580068) (lf 127554691580068)) (node (lf 1646665) (lf 1080973869248479290) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 140746883989516) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304358904001) (lf 1153025970157371442) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 12081062034) (lf 9298077834343338311710) (lf 12081062034) (lf 12081062034)) (node (lf 44535523156041) (lf 1117004865827766348) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 7674593222366639472676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023605) (lf 9371900844932887904296) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023575) (lf 103360468844592) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 936839987327336486) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1351717) (lf 109964249595962) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1116991671687921716) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1062952873400696840) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675216444) (lf 1071954575231434800) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4094042155) (lf 1144050657881211000) (lf 4094042155) (lf 4094042155)) (node (lf 1044949476249747652) (lf 131948912312378) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 7231979437793722482700) (lf 136905372803273) (lf 136905372803273)) (node (lf 3514795) (lf 1062953972912341048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 3408207) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 1144001175227203614) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948559) (lf 9372026969911710318676) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 882795691481890852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 3383707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570860085) (lf 9371756733043346669614) (lf 68723570860085) (lf 68723570860085)) (node (lf 761931) (lf 1062952873400983612) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 846770192460939306) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96218610196615) (lf 954870336271843392) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 9298059832039456702516) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 6936642381429482881036) (lf 7852564549) (lf 7852564549)) (node (lf 139104664395965) (lf 1071960072789655600) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7315365925) (lf 7084333437505344225310) (lf 7315365925) (lf 7315365925)) (node (lf 59928820162629) (lf 9298059838636526469184) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 846754799298150414) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 1153025970828460092) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 8707908142365311565886) (lf 1204357)) (node (lf 131403384971431) (lf 918821190502924318) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 1116998268757999680) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 81367618945044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593097067773902854) (lf 3490139) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915996881045) (lf 9150395800859894513704) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 116007872364556) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 8560136017098110894116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 483355) (lf 1135014319085289502) (lf 483355) (lf 483355)) (node (lf 35738356244527) (lf 7822320302841473335342) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 140748494503944) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 140748897321002) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786647049) (lf 112163273048140) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 900825483422728250) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9002776796880513089548) (lf 15638257831) (lf 15638257831)) (node (lf 140204578824383) (lf 1062947375842525234) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688745) (lf 9371810767442782191646) (lf 62125695688745) (lf 62125695688745)) (node (lf 100948774286038799349235726) (lf 1117002666804510792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 9002857866071852417044) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14026924173) (lf 3244397) (lf 14026924173) (lf 14026924173)) (node (lf 7986470969) (lf 864783493874843688) (lf 7986470969) (lf 7986470969)) (node (lf 1777875) (lf 1044957720103157796) (lf 1777875) (lf 1777875)) (node (lf 68727597867123) (lf 7674611237864660615206) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 999886538786652302) (lf 1135014320159031342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341871) (lf 1135002771931267118) (lf 8523341871) (lf 8523341871)) (node (lf 778319) (lf 127550328537096) (lf 778319) (lf 778319)) (node (lf 8523833403) (lf 8707908131370195288106) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959808043) (lf 131954482479200) (lf 3959808043) (lf 3959808043)) (node (lf 44535120437257) (lf 112156629106746) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 855760899175546892) (lf 136905372803303) (lf 136905372803303)) (node (lf 141303956250817) (lf 8781713126461723738162) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 16241811602) (lf 8855364983772758523934) (lf 16241811602) (lf 16241811602)) (node (lf 62127843434569) (lf 8855392031758801862734) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485231) (lf 765702100364902436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 1144006672785342504) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 129756532932656) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 8560136018197622521894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229469349) (lf 13087014970) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575929) (lf 7527136372163099492404) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 936856480001851400) (lf 1892547) (lf 1892547)) (node (lf 141304224768237) (lf 104457765847088) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2885984269) (lf 756691602709479454) (lf 2885984269) (lf 2885984269)) (node (lf 1663051) (lf 1117024657037197370) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 8707745985290935238668) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260681) (lf 1062977062656868408) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10403045515) (lf 3342673) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 9298275992726942973982) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1117024657037197408) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 1098968476816900132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 4362575925) (lf 927837185984905262) (lf 4362575925) (lf 4362575925)) (node (lf 1007691) (lf 1044957721847988286) (lf 1007691) (lf 1007691)) (node (lf 9298262528114529304756) (lf 1044928579018031146) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 126455515512999) (lf 1080971125838446656) (lf 126455515512999) (lf 126455515512999)) (node (lf 46734412128261) (lf 9150512901047276126260) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 738667307924226060) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345000124) (lf 1062953972912341040) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1433647) (lf 9150368773764572102686) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 918839883542921280) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1153024868229808142) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 8781532987974186729532) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1153035866970128452) (lf 1597575)) (node (lf 105015105872015) (lf 1080950779504181278) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 9298239982621621616704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 1071938082557001748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (node (lf 846776247694688404) (lf 900812289283145768) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9002984002601856041108) (lf 122604942196748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 8707718976887310499876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579275) (lf 92365419733032) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 918829987938271278) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 936839987327189000) (lf 794717) (lf 794717)) (node (lf 141303956300009) (lf 8560136020396645777450) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 105559559241786) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 846753699786522636) (lf 15503777959) (lf 15503777959)) (node (lf 9445881521099197104318) (lf 7010609522600271380530) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 7583834161) (lf 8855337962174994251806) (lf 7583834161) (lf 7583834161)) (node (lf 131405666967695) (lf 9372081006510169096264) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 1153049057888632852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13959807116) (lf 3408241) (lf 13959807116) (lf 13959807116)) (node (lf 11437512784544570687510) (lf 900812290893873192) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777815) (lf 846770194004541482) (lf 1777815) (lf 1777815)) (node (lf 68727597867093) (lf 855775192826642470) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140077751713934) (lf 900827139937992756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117039) (lf 9372080992216517935150) (lf 140200686117039) (lf 140200686117039)) (node (lf 2089183) (lf 103358120001544) (lf 2089183) (lf 2089183)) (node (lf 16980599027) (lf 1153051258388316202) (lf 16980599027) (lf 16980599027))) (node (node (lf 58827831894059) (lf 138546787385379) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485877828) (lf 1080977167783411770) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 7010609501709550452748) (lf 136904835915945) (lf 136904835915945)) (node (lf 1157564758855909568) (lf 855787287454646328) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 1188972292462395396) (lf 3457353) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339638579221) (lf 954849988864278558) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 1144027563506270286) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773255855) (lf 8560054952304818077732) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550600218) (lf 9372062974519473537064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 1062972119552196658) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 8560145025396877279270) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125355601207428) (lf 139651063988282) (lf 125355601207428) (lf 125355601207428)) (node (lf 141300197744829) (lf 8855301945472603127860) (lf 141300197744829) (lf 141300197744829)) (node (lf 1089999768121016514) (lf 1044949469739221000) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 141304224719085) (lf 130849266139184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7315218445) (lf 7822176178857304195102) (lf 7315218445) (lf 7315218445)) (node (lf 13893214411) (lf 1144050653250650170) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 9003074034455920082956) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244303) (lf 1099008059235991608) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 64325524299797) (lf 7084333443002902364200) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 1144050653250650208) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 8707664933691781955620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546515) (lf 878300893987373086) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 1116988373153038382) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 846753699786227720) (lf 1810643) (lf 1810643)) (node (lf 991351) (lf 140748897255466) (lf 991351) (lf 991351))) (node (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9150539922645040398388) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 7010501415318493364236) (lf 15906676933) (lf 15906676933)) (node (lf 2089087) (lf 140750642249776) (lf 2089087) (lf 2089087))) (node (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 9371864829330008408128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 8781587031169715273788) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 873778601320824964) (lf 3506485) (lf 1153049061915164752) (lf 873778601320824964)) (node (lf 855780147877691534) (lf 7379562407478526738462) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806795) (lf 9372081002112122585152) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135037413930598604) (lf 8707664924895688933396) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892706439) (lf 3514795) (lf 13892706439) (lf 13892706439)) (node (lf 9002857884217955877012) (lf 1080956277062320168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974937) (lf 1062972117136277518) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 1153035864822644772) (lf 7852679219) (lf 7852679219))) (node (node (lf 499725) (lf 878300895061114926) (lf 499725) (lf 499725)) (node (lf 69823350956063) (lf 9298086850338686091310) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 846770192460890120) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410315284712) (lf 1153024870108856362) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57728185999369) (lf 1117005970372755534) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 1144019866924613690) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 1044912086343614476) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304359002353) (lf 9002857882564526833714) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 882795696851353733) (lf 3440961) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3959857203) (lf 7600977379558972555294) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297806) (lf 9150539935839179931724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 1153055654958497812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422740499) (lf 3506545) (lf 3422740499) (lf 3422740499)) (node (lf 8120639541) (lf 927833888658145320) (lf 8120639541) (lf 8120639541)) (node (lf 1827015) (lf 14160429104) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 140748628820006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 794689) (lf 107214464090164) (lf 794689) (lf 794689)) (node (lf 139650863194286) (lf 927840484519788596) (lf 139650863194286) (lf 139650863194286)) (node (lf 843877) (lf 855787287454646280) (lf 843877) (lf 843877)) (node (lf 1144052860663513322) (lf 846774590507466800) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 128654538793098) (lf 1117024662070427760) (lf 128654538793098) (lf 128654538793098)) (node (lf 128107668906181) (lf 1080980466318344250) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 8707709956493916209164) (lf 132506789388457) (lf 132506789388457)) (node (lf 3252619) (lf 1062952873400696888) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 9371900839435329765406) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595533) (lf 1135023662652194900) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762365821102) (lf 801730896981262372) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12147925125) (lf 3473789) (lf 12147925125) (lf 12147925125)) (node (lf 4362575931) (lf 7379508373079091216430) (lf 4362575931) (lf 4362575931)) (node (lf 16711885001) (lf 129756532932664) (lf 16711885001) (lf 16711885001)) (node (lf 136905641074869) (lf 1153049059096592422) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3154452519) (lf 927847081589628992) (lf 3154452519) (lf 3154452519)) (node (lf 17181450428) (lf 7822320306140008218676) (lf 17181450428) (lf 17181450428)) (node (lf 7047258181) (lf 140751447654408) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653501) (lf 882808885621522480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4094042125) (lf 9297915704756752678942) (lf 4094042125) (lf 4094042125)) (node (lf 13893197963) (lf 7822320312737077985344) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 6936723447322287325198) (lf 7449960491) (lf 7449960491)) (node (lf 3424531) (lf 7674701321951836094524) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13758472331) (lf 3408215) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025196665124454420) (lf 9297942731852075089960) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 9372081028500401651824) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 855774093315080228) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14496743572) (lf 878307491057238046) (lf 14496743572) (lf 14496743572)) (node (lf 139101174472885) (lf 7527136368864564609070) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056415) (lf 936830091722391560) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 8707664936990316838954) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 1116991671688233012) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1153011673955860492) (lf 15369543845) (lf 15369543845)) (node (lf 14093884494345342271550) (lf 1062977062656868400) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 25841409253391) (lf 7822230222052832739358) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 9150512907644345892928) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389533805) (lf 9002749779680795328532) (lf 8389533805) (lf 8389533805)) (node (lf 3162407) (lf 8781695117560772362300) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 1153052359107919932) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 9371756724247253647390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 9298113881832055013440) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 8707628896098669903892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863536647) (lf 3359067) (lf 43433863536647) (lf 43433863536647)) (node (lf 99517816152213) (lf 7527082322370501181480) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 950349690724188172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 140748494667812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 107212987695134) (lf 253979) (lf 253979)) (node (lf 138551351550132) (lf 9150449847353957941294) (lf 138551351550132) (lf 138551351550132)) (node (lf 1663131) (lf 936838887815544840) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 936842186350592042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 9298276004821570879540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7010528436916257636364) (lf 16040927463) (lf 16040927463)) (node (lf 141304358953151) (lf 846774590507515954) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 4362477615) (lf 8855301933377975222302) (lf 4362477615) (lf 4362477615)) (node (lf 61028197556239) (lf 9150539933640156676168) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856897071) (lf 1098959680723943444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986421811) (lf 7527136365566029725736) (lf 7986421811) (lf 7986421811)) (node (lf 581655) (lf 122606552809508) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1153055656032239652) (lf 16846315699) (lf 16846315699))) (node (node (lf 4228112399) (lf 107214061436974) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 9371900848231422787630) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 3758489608) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 8560226092389193351210) (lf 2056315) (lf 2056315))) (node (node (lf 15570641062) (lf 1117009268907638868) (lf 15570641062) (lf 15570641062)) (node (lf 44535120453641) (lf 1135017065582231610) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 8707664920497642422284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224751857) (lf 8707908135768241799218) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 16241819827) (lf 9371864810638310735902) (lf 16241819827) (lf 16241819827)) (node (lf 53331750412365) (lf 1135019264605683788) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735727) (lf 8560036937906308562980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1080956277062631464) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002143725928598) (lf 122608163455024) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 1044926379994841126) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3557105701) (lf 112163272884282) (lf 3557105701) (lf 3557105701)) (node (lf 4362592317) (lf 1135006070465839156) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 1071960072789655560) (lf 1876163) (lf 1876163)) (node (lf 14020088513050138345532) (lf 1098976173398310960) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3288686605) (lf 1144052856904466556) (lf 3288686605) (lf 3288686605)) (node (lf 1044953874296258756) (lf 136347495694394) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803241) (lf 8707718963693170966540) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178761) (lf 1071961172301299768) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403029131) (lf 3440975) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 9150666011339979096094) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 9298276022413756923988) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 936838887815643172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 499771) (lf 864786790262194222) (lf 499771) (lf 499771)) (node (lf 1007709) (lf 1062972120223285308) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 855777391849898026) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127005338443943) (lf 105559559241763) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 918833286473154612) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 8707529812508821061644) (lf 7852564517) (lf 7852564517)) (node (lf 139104127525053) (lf 1098981670956531760) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7315169293) (lf 7822203200455068467230) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 6936777490517815869454) (lf 15906726059) (lf 15906726059)) (node (lf 3440925) (lf 7674728343549600366652) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 9003074061943710777406) (lf 1597573)) (node (lf 105015105904783) (lf 927828389891883038) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 1135012667535917120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 846758097833033748) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593105863866925062) (lf 3539291) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859460773) (lf 9297969753449839362088) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 122604942131212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347153) (lf 8707709969688055742500) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3959676955) (lf 1144021518340046878) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 900815589428756526) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 91262686642184) (lf 6510321749) (lf 6510321749)) (node (lf 113643491687329514818043960) (lf 7010609518202224869418) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727649128485) (lf 1080976073842098252) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 918839882200645690) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 1153014972490792972) (lf 16040911047) (lf 16040911047)) (node (lf 140204310388927) (lf 1071954575231483954) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 7527172388865490616350) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 1135017065582428232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 1153024868632461332) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1163404) (lf 3285391) (lf 1163404) (lf 1163404)) (node (lf 3825524759) (lf 8855301938875533361192) (lf 3825524759) (lf 3825524759)) (node (lf 1827033) (lf 1062965521542905892) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 1153014974235623462) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 999903581552459926) (lf 1144021519413788718) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 1144009971320225838) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 129749620228104) (lf 1040479) (lf 1040479)) (node (lf 8255332411) (lf 8781695107665167712298) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959775243) (lf 136347495694371) (lf 3959775243) (lf 3959775243)) (node (lf 57729259970569) (lf 1144026463994478650) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1062926485121597452) (lf 132506789404873) (lf 132506789404873)) (node (lf 1157564759124410608) (lf 9003074055346641010738) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 9150512888952648220702) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 9371900865823608832078) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411798191) (lf 6936741473815424745508) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 5704425491) (lf 3506553) (lf 5704425491) (lf 5704425491)) (node (lf 94902964506261946789871642) (lf 9150666016837537234984) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 129757338239024) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576181) (lf 8707709970787567370278) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905424130181) (lf 131954482479162) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575921) (lf 7600923348458071916596) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 1062957271447273480) (lf 1990891) (lf 1990891)) (node (lf 141304224768189) (lf 114354578456624) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 7315218469) (lf 7084306415907579953182) (lf 7315218469) (lf 7315218469)) (node (lf 5302231115) (lf 1135039055815114810) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 8707800028486463782924) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293449) (lf 1071984262045827128) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 9372062969021915398174) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080978823360118984) (lf 1135039055815114848) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856716849) (lf 140748494602276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237139) (lf 3539327) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 954858784151781422) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007643) (lf 1062953972912513086) (lf 1007643) (lf 1007643)) (node (lf 9298276040562678857908) (lf 1062942977795948586) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1035923583082487942) (lf 1116998268757737507) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681079912863791333380) (lf 9298086853637220974644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 6567779557548658819084) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513899808129212) (lf 1071961172301299760) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26941189349415) (lf 9297942726354516951070) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 8855355995265201438784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 1153052356020912142) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 1153029269363392572) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 1153049061109858372) (lf 1204363)) (node (lf 131404458746023) (lf 1116979577060016158) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 9372026958916594040896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399416036) (lf 140747420860436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 3440993) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574692) (lf 918826688061063208) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 950362884863918092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837136) (lf 8707745998485074772004) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86871821664394) (lf 107213658783784) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523358271) (lf 7822347324439237607470) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 1044926379994693640) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 8707709972986590625834) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31339370061833) (lf 954876383787122766) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181895) (lf 1080969471201902650) (lf 5302181895) (lf 5302181895)) (node (lf 1908841) (lf 855760899175481356) (lf 1908841) (lf 1908841)) (node (lf 9445881518900173848766) (lf 7674692309255023198258) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446953) (lf 9150485867354883948574) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532684431) (lf 7822347340931912024140) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834670) (lf 8781713109969049321492) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1704078) (lf 3441009) (lf 1704078) (lf 1704078)) (node (lf 11437512784544570589206) (lf 9150485872852442087464) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1728711) (lf 1004406082405629994) (lf 1728711) (lf 1728711)) (node (lf 68727597867061) (lf 936839987327270950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 532511) (lf 927848737702264884) (lf 532511) (lf 532511)) (node (lf 140200686117023) (lf 864790088797077556) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 114354578456584) (lf 1826975) (lf 1826975)) (node (lf 16980599019) (lf 1153052357899960362) (lf 16980599019) (lf 16980599019))) (node (node (lf 129204361715851) (lf 138546787385411) (lf 129204361715851) (lf 129204361715851)) (node (lf 99135754527527676485877768) (lf 1117005965339246650) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 7231970430594467725324) (lf 128108608430249) (lf 128108608430249)) (node (lf 1157563659344281792) (lf 882808885621522488) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9740205152082650513412) (lf 3375437) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864371) (lf 8855392005370522796062) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192777) (lf 9298276019115222040654) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 8707628904894762926116) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12147925139) (lf 3391869) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 9372080988917983051816) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 116011227922488) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028021) (lf 9002866883166711824422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1026919682362613892) (lf 900827140743299136) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953567420) (lf 9150449850652492824628) (lf 12953567420) (lf 12953567420)) (node (lf 1876069) (lf 1062963868517138440) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 134148203675696) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4094042149) (lf 756691605259616286) (lf 4094042149) (lf 4094042149)) (node (lf 15772262603) (lf 1144052852273938490) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 1153051256375050252) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260687) (lf 140753326932024) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 64324987297813) (lf 7527055300772736909352) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 1144052852273938528) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 9002812838871671652388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 107212987383838) (lf 10671546503) (lf 10671546503)) (node (lf 8389107765) (lf 1135002771930955822) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 936825693675814920) (lf 1810635) (lf 1810635)) (node (lf 1040503) (lf 801734195918815274) (lf 1040503) (lf 1040503))) (node (node (lf 26940786663461) (lf 1144021520621748288) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 9298113875234985246772) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8560027917512914272268) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529118) (lf 1044949469739221040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 61026184060967) (lf 7379508364282998194206) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 7822347334334842257472) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 738671706507608084) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490079) (lf 9002947960054632546364) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1089541) (lf 3359031) (lf 1153052360450097232) (lf 1089541)) (node (lf 1071952929991475342) (lf 7527136360068471586846) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523139599) (lf 7822338331533634011208) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135039063399366860) (lf 9002812830075578630164) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745353871) (lf 3228003) (lf 11745353871) (lf 11745353871)) (node (lf 1098981675319459988) (lf 1116985074618155048) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729111) (lf 140747018493966) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 8707908128071660404772) (lf 16577896691) (lf 16577896691))) (node (node (lf 4093812749) (lf 107214061125678) (lf 4093812749) (lf 4093812749)) (node (lf 4228341807) (lf 954858784957300782) (lf 4228341807) (lf 4228341807)) (node (lf 761933) (lf 882798990016725000) (lf 761933) (lf 761933)) (node (lf 1153058410315284696) (lf 8560145027595900534826) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 128104447402149) (lf 1135020368882270286) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 927851479636181050) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 1062926485121531916) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304359002305) (lf 1153024870645727282) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 3959840787) (lf 7822338308443889827870) (lf 3959840787) (lf 3959840787)) (node (lf 8781650092566125265038) (lf 9298113888429124780108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090799) (lf 6272640672762163413028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543145) (lf 9150512894450206359592) (lf 4362543145) (lf 4362543145)) (node (lf 1826967) (lf 14965735472) (lf 1826967) (lf 1826967)) (node (lf 64328208916533) (lf 801731996895559718) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 158336117375006) (lf 1080971125033140276) (lf 158336117375006) (lf 158336117375006)) (node (lf 139650863194270) (lf 954862082686664756) (lf 139650863194270) (lf 139650863194270)) (node (lf 106994141370981130044981282) (lf 882808885621522440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 855781789896425520) (lf 2072701) (lf 2072701))) (node (node (lf 15704875146) (lf 1135039060579942512) (lf 15704875146) (lf 15704875146)) (node (lf 128107668971721) (lf 1117009263874179130) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 8781496932788888633356) (lf 136904835899593) (lf 136904835899593)) (node (lf 3285391) (lf 1071960072789655608) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 1080950779504492574) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 1144030862041153620) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762097385646) (lf 90163711967268) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295408773) (lf 3506557) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 7600869301964008489006) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777865) (lf 129757338239032) (lf 1777865) (lf 1777865)) (node (lf 139104664461525) (lf 1153051258119880742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154436103) (lf 927848738507571264) (lf 3154436103) (lf 3154436103)) (node (lf 565315) (lf 900818887963639860) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 140753461166088) (lf 7047258149) (lf 7047258149)) (node (lf 141304224522429) (lf 936852081955274800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7315365937) (lf 9371702681051725103134) (lf 7315365937) (lf 7315365937)) (node (lf 1679437) (lf 900825485033406528) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 6936741461720796839950) (lf 7181262891) (lf 7181262891)) (node (lf 3195157) (lf 8560145037491505184828) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13758472325) (lf 3424599) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 9371729708147047514152) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 9372081032898448162936) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 936838887815708708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14496743572) (lf 900827138461597726) (lf 14496743572) (lf 14496743572)) (node (lf 12886450356) (lf 7600923345159537033262) (lf 12886450356) (lf 12886450356)) (node (lf 1826971) (lf 747687700647411720) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 9002812842170206535722) (lf 17114783987) (lf 17114783987))) (node (node (lf 31339370061863) (lf 109964249792584) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 1135006070466150452) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 765688905688498188) (lf 7449944167) (lf 7449944167)) (node (lf 115457101795695841518534718) (lf 1071984262045827120) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 61026049810471) (lf 810734800788160542) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 9298086860234290741312) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 1153011674492731412) (lf 7584194637) (lf 7584194637)) (node (lf 3211559) (lf 1153049060572987452) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 1153055657642852412) (lf 1106053)) (node (lf 105015105904807) (lf 864777994169171998) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 9371900858127027437632) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 9002776801278559600660) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863667727) (lf 3391835) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 810740298346299432) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 1004392886252634124) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363537) (lf 7231970443788607258660) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 221203) (lf 1080971123556745246) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 9298023799943902789678) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1044925280483049480) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 1062942977796014122) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 9372062981116543303732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8560054939110678544396) (lf 16577798375) (lf 16577798375)) (node (lf 141304358887615) (lf 855781789896474674) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 7583703087) (lf 9150449838557864919070) (lf 7583703087) (lf 7583703087)) (node (lf 61028197523471) (lf 9371900862525073948744) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 140747420925972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198828687) (lf 3342697) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228325415) (lf 7600923341861002149928) (lf 4228325415) (lf 4228325415)) (node (lf 974871) (lf 950362886474530852) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 765703199339659302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 1080971124630487086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 1080959575597514798) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 103358119936008) (lf 138553297895628) (lf 138553297895628)) (node (lf 8523849851) (lf 8707800044979138199594) (lf 8523849851) (lf 8523849851))) (node (node (lf 15570641060) (lf 1135023667417153620) (lf 15570641060) (lf 15570641060)) (node (lf 57729259986953) (lf 1144024264971190330) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 1153019370537369612) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304224751809) (lf 8781695112063214223410) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 133052988022930) (lf 7822347315643144585246) (lf 133052988022930) (lf 133052988022930)) (node (lf 62127843434573) (lf 1144026463994642508) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191861423) (lf 765702099828031524) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 1116985074618466344) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 122608297689136) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 7231970444888118886438) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414891845003001860) (lf 113262784528442) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592313) (lf 1144013269854797876) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 140750105313288) (lf 1925351) (lf 1925351)) (node (lf 114852565098911132447113276) (lf 140749434142768) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7315267627) (lf 6420223629252828135454) (lf 7315267627) (lf 7315267627)) (node (lf 1044953874766045382) (lf 138546787385402) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 132506789159081) (lf 9002866868873060663308) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211529) (lf 140750239547448) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 9298239963929923944478) (lf 64325524332597) (lf 64325524332597)) (node (lf 14027432137) (lf 9372062998708729348180) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946225) (lf 1044925280483147812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188435) (lf 3441023) (lf 188435) (lf 188435)) (node (lf 8389107771) (lf 900815587818029102) (lf 8389107771) (lf 8389107771)) (node (lf 761883) (lf 140750105501756) (lf 761883) (lf 761883)) (node (lf 9298276040563618382004) (lf 882798990016774186) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 127004935774343) (lf 105559559266368) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 7822347327737772490804) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1153002877862707212) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131228) (lf 140750105313328) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7315365901) (lf 783713203023888414) (lf 7315365901) (lf 7315365901)) (node (lf 59928551661581) (lf 7600977398250670227520) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 7231970431693979353102) (lf 16846282987) (lf 16846282987)) (node (lf 3473693) (lf 8560172059089269456956) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1153052359242137662) (lf 1138823)) (node (lf 131404458746027) (lf 954849988058759198) (lf 131404458746027) (lf 131404458746027)) (node (lf 8117504253868195217548) (lf 1144019866924875840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 1044916484390125588) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105864873598982) (lf 3318163) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702859460757) (lf 9371756729744811786280) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 76971384438796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 9002857874867945439268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959644179) (lf 878307491728326696) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956091) (lf 9150485876150976970798) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 91263223513096) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543862660726840) (lf 7231970447087142141994) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31338833158153) (lf 1117004870861127756) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912811079) (lf 927847081589604410) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 801717702841729036) (lf 16040911015) (lf 16040911015)) (node (lf 9445881521099734106334) (lf 1098976173398360114) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 7600959365160463040542) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 1144024264971386952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 8707908119275567382548) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13959807116) (lf 3342703) (lf 13959807116) (lf 13959807116)) (node (lf 11437260579666500304918) (lf 9150449844055423057960) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1777863) (lf 1062972118612672548) (lf 1777863) (lf 1777863)) (node (lf 68727329415221) (lf 91263223595046) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999903581552459918) (lf 107214463778868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 9298239972726016966702) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 17180262408) (lf 778271) (lf 778271)) (node (lf 8255266875) (lf 1153049059365027882) (lf 8255266875) (lf 8255266875))) (node (node (lf 7181131819) (lf 136347495694403) (lf 7181131819) (lf 7181131819)) (node (lf 57729796874249) (lf 954876376337989690) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1098955282677432332) (lf 132506789404841) (lf 132506789404841)) (node (lf 1157564759124410560) (lf 1153051258925187122) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13356032135) (lf 3408201) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286643) (lf 9298086841542593069086) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750395977) (lf 1117005965339394126) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 7010528450110397169700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704425477) (lf 3187075) (lf 5704425477) (lf 5704425477)) (node (lf 94905178124558541550665770) (lf 9372026945722454507560) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 17180549168) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 8781496947082539794470) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 98967322140804) (lf 136352529055802) (lf 98967322140804) (lf 98967322140804)) (node (lf 4362543153) (lf 7822284277342989189172) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 1098986069003108360) (lf 1925315) (lf 1925315)) (node (lf 139105067245757) (lf 127550328602672) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4093992973) (lf 7527028273677414498334) (lf 4093992973) (lf 4093992973)) (node (lf 5167996939) (lf 1144046255204073530) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 1153035863212032012) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326217) (lf 140753058463800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476885643) (lf 3391829) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 9372080983420424912926) (lf 33538661720085) (lf 33538661720085)) (node (lf 696403) (lf 1144046255204073568) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 801730897383931940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302679) (lf 878294296917508126) (lf 1302679) (lf 1302679)) (node (lf 532541) (lf 95663954542638) (lf 532541) (lf 532541)) (node (lf 104576584825608356753915930) (lf 765688905285599240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 1071950177184907306) (lf 2023543) (lf 2023543))) (node (node (lf 126455112851590) (lf 1116998268757762112) (lf 126455112851590) (lf 126455112851590)) (node (lf 97926681115941660810297348) (lf 954862083492184116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 738667308461096972) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 1098982770468175920) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26941189349391) (lf 9371729702649489375262) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 9150503900445091135552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 6272631656766815633428) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 8560226102284798001212) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 1153052359644790852) (lf 1597579)) (node (lf 131403384938639) (lf 1134993975837933598) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 9298276011418640646208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152652) (lf 801722101290909716) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 3473761) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319574676) (lf 927833887450021928) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729171) (lf 1004406080392364044) (lf 729171) (lf 729171)) (node (lf 1153054011731804368) (lf 8560226089090658467876) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 172045) (lf 1116999921246863400) (lf 172045) (lf 172045)) (node (lf 35738356146207) (lf 927837187193028654) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 93461709930504) (lf 8389369941) (lf 8389369941)) (node (lf 141303956185305) (lf 8781496949281563050026) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57728186064937) (lf 113262784675918) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 1116998268757737530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 882782497342357516) (lf 66528037642343) (lf 66528037642343)) (node (lf 9408965512754617893054) (lf 8707709977384637136946) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678120) (lf 9298059819944828796958) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8781650092566125297862) (lf 954875277631717452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 1153051256911921172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1704076) (lf 3457393) (lf 1704076) (lf 1704076)) (node (lf 4362543157) (lf 9371846801737359360040) (lf 4362543157) (lf 4362543157)) (node (lf 2023635) (lf 936842186552115242) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 1044926379994775590) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 794655) (lf 954862082686615587) (lf 794655) (lf 794655)) (node (lf 140200551768223) (lf 900818886352912436) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510288977) (lf 127550328602632) (lf 6510288977) (lf 6510288977)) (node (lf 17114816755) (lf 1153055656434892842) (lf 17114816755) (lf 17114816755))) (node (node (lf 11678343306) (lf 138551552344160) (lf 11678343306) (lf 11678343306)) (node (lf 128106595147973) (lf 1135020364117164090) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 7674692288364302270476) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162371) (lf 936852081955274808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989886728839174) (lf 3391821) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 33538661834789) (lf 9150539910550412492830) (lf 33538661834789) (lf 33538661834789)) (node (lf 12396716473473078771784) (lf 1080980466318442580) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9372026984762366017710) (lf 9002776810074652622884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026805) (lf 810743594331045934) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885013) (lf 122608297689144) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205973) (lf 8560226090190170095654) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125356406513796) (lf 918841539252813888) (lf 125356406513796) (lf 125356406513796)) (node (lf 140750441922748) (lf 9298023803242437673012) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 1071971067906097160) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719037) (lf 17180327984) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3288637453) (lf 8855193846986918133790) (lf 3288637453) (lf 3288637453)) (node (lf 13758980235) (lf 7527172407557188288576) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1153052355886694412) (lf 1925227) (lf 1925227)) (node (lf 3293455) (lf 140753863868472) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106501) (lf 3539285) (lf 106501) (lf 106501)) (node (lf 93089501971846011145191444) (lf 783718700582027304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1990867) (lf 9298276037806919712880) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 1153019372147982372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1228948) (lf 864777994168983582) (lf 1228948) (lf 1228948)) (node (lf 8389107765) (lf 1144009971319914542) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1062926485121237000) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 6936777505910978658346) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 9371900851529957670964) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 8707601870102859120652) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902398014) (lf 1062963868517138480) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 34637904994319) (lf 7527082316872943042590) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 927847082797678656) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 6936714443421567451156) (lf 7584194661) (lf 7584194661)) (node (lf 3277089) (lf 1153035866433257532) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 872488965) (lf 3408183) (lf 1153052362060709992) (lf 872488965)) (node (lf 1071961176664260750) (lf 7600923336363444011038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 7822347338732888768584) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1153019371074240532) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 3309923) (lf 13892837519) (lf 13892837519)) (node (lf 4228325427) (lf 1134999473396072488) (lf 4228325427) (lf 4228325427)) (node (lf 680007) (lf 1004396186398179364) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 1153049058962374692) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478164998019837231116) (lf 878307492130979886) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4228341791) (lf 8855392014166615818286) (lf 4228341791) (lf 4228341791)) (node (lf 1024093) (lf 936842186350477320) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933528) (lf 8707718980185845383210) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11342758052) (lf 1144027568137027662) (lf 11342758052) (lf 11342758052)) (node (lf 13893165191) (lf 954873077803057210) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 1071933684510490636) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358969585) (lf 8707718984583891894322) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 7718002739) (lf 8855355976573503766558) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092016033906830) (lf 9371900864724097204300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 747687701318516772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 3228021) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 954855486422417448) (lf 8120705081) (lf 8120705081)) (node (lf 2023623) (lf 103359663538224) (lf 2023623) (lf 2023623)) (node (lf 112434676557187077582389300) (lf 6936777503711955402790) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 1144019871287591070) (lf 98962489425972) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892581) (lf 936852081955274760) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 1044932977064558640) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128654538793098) (lf 1144046259834699888) (lf 128654538793098) (lf 128654538793098)) (node (lf 8560262142083443769540) (lf 1135023662652096570) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 9002857861673805905932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293443) (lf 1098981670956531768) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2885804043) (lf 3539277) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 1116979577060327454) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595529) (lf 9150666041026793046100) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372022478413690945710) (lf 846766893926055972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295670933) (lf 3539325) (lf 14295670933) (lf 14295670933)) (node (lf 4094124085) (lf 7822230230848925761582) (lf 4094124085) (lf 4094124085)) (node (lf 2040025) (lf 1062952873400885308) (lf 2040025) (lf 2040025)) (node (lf 139104664461493) (lf 801734195516145706) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6912598055) (lf 954868679756480547) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 8855337974269622157364) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 6272559594774731063308) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527069) (lf 1044938474622779440) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7315267597) (lf 6641611579735509680158) (lf 7315267597) (lf 7315267597)) (node (lf 59928551710789) (lf 8855337980866691924032) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 8707628892800135020558) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 8707718990081450033212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 112159649513604) (lf 3473751) (lf 112159649513604) (lf 112159649513604)) (node (lf 103915996995749) (lf 810740295796162600) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 116011093688328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 1044925280483213348) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1769622) (lf 918841536971112478) (lf 1769622) (lf 1769622)) (node (lf 138551351550132) (lf 7822284274044454305838) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056403) (lf 765702099425329160) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 1153019372550635562) (lf 17114783975) (lf 17114783975))) (node (node (lf 26940786663433) (lf 1080973874818842696) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 1144013269855109172) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 6567806579146423091212) (lf 7047274567) (lf 7047274567)) (node (lf 141304358985967) (lf 1099008059235991600) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 61026049810447) (lf 8855247890182446678046) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 954868680561950784) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 765693303735009300) (lf 68726792429645) (lf 68726792429645)) (node (lf 3227943) (lf 8781713131959281877052) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1138821) (lf 3359023) (lf 8707746012778725933118) (lf 1138821)) (node (lf 96218744414351) (lf 900806791725006878) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1080969471202164800) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 801722100888240148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879698046982) (lf 3440987) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573461) (lf 8855247895680004816936) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 1004396184787566604) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 7674692301558441803812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 221195) (lf 1116999920575774750) (lf 221195) (lf 221195)) (node (lf 4362592315) (lf 9371810776238875213870) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956932425629850) (lf 1062939679260966920) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164280) (lf 1098971775351849002) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31339370061861) (lf 954875284275494988) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 9372080995515052818484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8707628891700623392780) (lf 15638257863) (lf 15638257863)) (node (lf 140204578889919) (lf 1044932977064607794) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483134469) (lf 3309881) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622121) (lf 9298023791147809767454) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465414) (lf 1080973869248675912) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 8707709960891962720276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574514024582) (lf 3195245) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228325399) (lf 7822284270745919422504) (lf 4228325399) (lf 4228325399)) (node (lf 103367511432038938879508502) (lf 1004406082002976804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 6936741474914936373286) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 1116999921649516590) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 1116988373153349678) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 114354578391048) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 1153035865225297962) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 954875276826345530) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 846753699786588172) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224686273) (lf 1153049059901898802) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 133052988022930) (lf 927828391100006430) (lf 133052988022930) (lf 133052988022930)) (node (lf 53331750412361) (lf 954876377143345230) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 6567806592340562624548) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242388008) (lf 1134999473396383784) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510288981) (lf 127558314950704) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320629) (lf 7674692302657953431590) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517145063557) (lf 116561319460922) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592305) (lf 7379562419573154644020) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 936853181466918920) (lf 1990887) (lf 1990887)) (node (lf 14020088509751603462204) (lf 103358120001584) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4093992997) (lf 6641584558137745408030) (lf 4093992997) (lf 4093992997)) (node (lf 1044953874766045380) (lf 139646433230906) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835670185) (lf 1153025967607234572) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227913) (lf 936856480001851448) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 9372026940224896368670) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 9372081013107238862932) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 1062939679261065252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253975) (lf 3473791) (lf 253975) (lf 253975)) (node (lf 8389107771) (lf 918829986595946542) (lf 8389107771) (lf 8389107771)) (node (lf 1007699) (lf 140751649865788) (lf 1007699) (lf 1007699)) (node (lf 9150688575524852891828) (lf 936842186350526506) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 95668787273862) (lf 107215269396544) (lf 95668787273862) (lf 95668787273862)) (node (lf 42336097181701) (lf 927840485727911988) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 6272631652368769122316) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131196) (lf 1044939574134423600) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11068532865974057385996) (lf 8855220868584682405918) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100344827939109294114947140) (lf 7822338327135587500096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8707709957593427836942) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 8707746011679214305340) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 8560226106682844512324) (lf 1204359)) (node (lf 131403384971407) (lf 86867861520414) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 9150666030031676768320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1062930883168043028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 3375457) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 864783491727310888) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 116007872430092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837160) (lf 1153024869706203172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671579283) (lf 92365419511843) (lf 10671579283) (lf 10671579283)) (node (lf 4362592303) (lf 9371846805035894243374) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 846767993437601800) (lf 8389402717) (lf 8389402717)) (node (lf 13872496542763149099064) (lf 7674692304856976687146) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57728185999397) (lf 1135019269370642508) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528711) (lf 954868679756480570) (lf 4899528711) (lf 4899528711)) (node (lf 16577781927) (lf 76969572433932) (lf 16577781927) (lf 16577781927)) (node (lf 9445881521099733975230) (lf 140749434191922) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 7822320294045380313118) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967751) (lf 9298276015816687157320) (lf 131405666967751) (lf 131405666967751)) (node (lf 61029808201775) (lf 8781695095570539806740) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 13959807116) (lf 3375473) (lf 13959807116) (lf 13959807116)) (node (lf 11437512784544570687526) (lf 9371810772940340330536) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2023641) (lf 122606955397162) (lf 2023641) (lf 2023641)) (node (lf 68727597867109) (lf 846767993437683750) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 999903581552427150) (lf 878307492533633076) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691307167) (lf 9372062977818008420398) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827023) (lf 936846584397053960) (lf 1827023) (lf 1827023)) (node (lf 17114833147) (lf 9003074050948594499626) (lf 17114833147) (lf 17114833147))) (node (node (lf 32438747488267) (lf 136352529055840) (lf 32438747488267) (lf 32438747488267)) (node (lf 57730333745161) (lf 113256140750906) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 140746884055052) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157564759124345024) (lf 1153055656971763762) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 891803995751956615) (lf 3424585) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339638579237) (lf 9371873817837565493278) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 1135020364117311566) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 7674611236765148987428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687637) (lf 3219847) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665754) (lf 9298275998224501112872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 846774592051052594) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 1153024869840420902) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125356406538405) (lf 138551552344122) (lf 125356406538405) (lf 125356406538405)) (node (lf 11806208975238779568176) (lf 864790090944610356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 140750642249736) (lf 1990851) (lf 1990851)) (node (lf 139105067180221) (lf 129749620293680) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7315365931) (lf 7600815249972386922526) (lf 7315365931) (lf 7315365931)) (node (lf 5302214667) (lf 1135043453861691450) (lf 5302214667) (lf 5302214667)) (node (lf 9150634525732254580904) (lf 1153049057351761932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162383) (lf 1071986461069115448) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13624500363) (lf 3424597) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 783718698031890472) (lf 64325524299813) (lf 64325524299813)) (node (lf 679955) (lf 1135043453861691488) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 6936777502612443775012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237127) (lf 878297595452440606) (lf 1237127) (lf 1237127)) (node (lf 8389140541) (lf 1080959575597203502) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 76969035268104) (lf 1827037) (lf 1827037)) (node (lf 8523817079) (lf 1098971775351783466) (lf 8523817079) (lf 8523817079))) (node (node (lf 126455515504774) (lf 1116999922857476160) (lf 126455515504774) (lf 126455515504774)) (node (lf 97926681115943859833552900) (lf 8855392017465150701620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 6936714439023520940044) (lf 16443613413) (lf 16443613413)) (node (lf 9445872510601273245884) (lf 1062957271447273520) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 61026184060971) (lf 810734798238023710) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939107644646129676) (lf 9298077853035035983936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 738671705970737172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 8707800054874742849596) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 8781695128555888640080) (lf 1597587)) (node (lf 131404458745999) (lf 1144001175226892318) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9372062987713613070400) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 6936777493816350752788) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11745222791) (lf 3490145) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 92365419659304) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 846754800841752590) (lf 729159) (lf 729159)) (node (lf 1153054011597586640) (lf 8707800041680603316260) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 499733) (lf 1144021519011135528) (lf 499733) (lf 499733)) (node (lf 69823350956079) (lf 9150512897748741242926) (lf 69823350956079) (lf 69823350956079)) (node (lf 761941) (lf 93462246801416) (lf 761941) (lf 761941)) (node (lf 9445854497302812360920) (lf 9002857878166480322602) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727649128457) (lf 1080977173353726030) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1135012667535654970) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 936825693676109836) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304359002361) (lf 8781496953679609561138) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9371846796239801221150) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 8855392030659290234956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 1153052356423565332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 3825639465) (lf 918826689403387944) (lf 3825639465) (lf 3825639465)) (node (lf 1728663) (lf 122607492284464) (lf 1728663) (lf 1728663)) (node (lf 66528305913909) (lf 1062940778772693030) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6510092319) (lf 954862082686738484) (lf 6510092319) (lf 6510092319)) (node (lf 105565935485086) (lf 918833285130829876) (lf 105565935485086) (lf 105565935485086)) (node (lf 12986944728738600517712) (lf 17180327944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 97860293378096) (lf 17114816747) (lf 17114816747))) (node (node (lf 15704899755) (lf 139651063988320) (lf 15704899755) (lf 15704899755)) (node (lf 128107132035269) (lf 116554675683386) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 8560136003903971360780) (lf 132506789388489) (lf 132506789388489)) (node (lf 3219847) (lf 1044938474622779448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989886728839172) (lf 3440973) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 33538661834773) (lf 9298113863140357341214) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858317001) (lf 1117009263874277460) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855513644349823500462) (lf 1153014974101405732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575931) (lf 7084360467899201519662) (lf 4362575931) (lf 4362575931)) (node (lf 1777877) (lf 127558314950712) (lf 1777877) (lf 1777877)) (node (lf 136905641205941) (lf 1153035864956862502) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1368103) (lf 927847081589604387) (lf 1368103) (lf 1368103)) (node (lf 17181450430) (lf 9371810779537410097204) (lf 17181450430) (lf 17181450430)) (node (lf 7852597349) (lf 1098992666072973320) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 855787287454646320) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7315267621) (lf 9150341752166807830558) (lf 7315267621) (lf 7315267621)) (node (lf 15772278987) (lf 7600959383852160712768) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1153055654421626892) (lf 7449976939) (lf 7449976939)) (node (lf 3391763) (lf 7231979464182001549372) (lf 3391763) (lf 3391763)))) (node (node (node (lf 630797) (lf 3359063) (lf 630797) (lf 630797)) (node (lf 93091568025198314593337364) (lf 9150368779262130241576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728659) (lf 9372063014101892137072) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 846766893926121508) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14496743572) (lf 864777994370547742) (lf 14496743572) (lf 14496743572)) (node (lf 1024061) (lf 7379562416274619760686) (lf 1024061) (lf 1024061)) (node (lf 1810587) (lf 846754799297871880) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 7674647268860702900266) (lf 17114800375) (lf 17114800375))) (node (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 1080962874132398132) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544365527102) (lf 140751447654448) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 61026184060943) (lf 7600869293167915466782) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 8855365002464456196160) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 8707601874500905631764) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195173) (lf 8707908141265799938108) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1409359877) (lf 3424567) (lf 1153055660595642472) (lf 1409359877)) (node (lf 1071961176664227982) (lf 7822284265248361283614) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197556295) (lf 954873078608461896) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856929871) (lf 846758097833099284) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 3825623079) (lf 1144006672785031208) (lf 3825623079) (lf 3825623079)) (node (lf 974931) (lf 116009482977316) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 9003074047650059616292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9150539919346505515054) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1062942977795899400) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315186392) (lf 1153025969620500522) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 127554691580068) (lf 116561319559252) (lf 127554691580068) (lf 127554691580068)) (node (lf 8486430125394151096454) (lf 109957605818426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1098955282677366796) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304358969537) (lf 9002866889763781591090) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 133602810945683) (lf 9150503881753393463326) (lf 133602810945683) (lf 133602810945683)) (node (lf 1712209) (lf 1080976068271931468) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 6936723459416915230756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 9150539916047970631720) (lf 8120639529) (lf 8120639529)) (node (lf 1630359) (lf 116011093688368) (lf 1630359) (lf 1630359)) (node (lf 112434528969722038816768052) (lf 846767993437749286) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 319523) (lf 107215269134394) (lf 319523) (lf 319523)) (node (lf 139650795946142) (lf 1080962874132086836) (lf 139650795946142) (lf 139650795946142)) (node (lf 1925349) (lf 1044938474622779400) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347516) (lf 1062947375842476080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288686629) (lf 1135043458626453624) (lf 3288686629) (lf 3288686629)) (node (lf 972891882211819716) (lf 1144030862041055290) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 128108474212521) (lf 1153024868095590412) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326211) (lf 140750105313336) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033287691) (lf 3359055) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 1134993975838244894) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 9298239993616737894484) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 855774093315014692) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 3359103) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124085) (lf 810743596881182766) (lf 4094124085) (lf 4094124085)) (node (lf 761939) (lf 1062965523153518652) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 93462246850602) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88859811084653856798556166) (lf 954868679756505152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 9150485879449511854132) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 666609713886167052) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527037) (lf 1062952873400696880) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4093943821) (lf 783713200473751582) (lf 4093943821) (lf 4093943821)) (node (lf 59928551710733) (lf 9150485886046581620800) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 1153014972625010702) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 9002866895261339729980) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 7084360464600666636328) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 116012436029448) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 1062939679261130788) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1769620) (lf 927848736225869854) (lf 1769620) (lf 1769620)) (node (lf 16913006781) (lf 864786792409727022) (lf 16913006781) (lf 16913006781)) (node (lf 1728667) (lf 90163174998024) (lf 1728667) (lf 1728667)) (node (lf 1144050661371822310) (lf 846770192461004842) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 57727649128487) (lf 1117002671837872200) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 9150666023434607001652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 765688906225369100) (lf 7047274535) (lf 7047274535)) (node (lf 141304358985919) (lf 140753326932016) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 61026049777679) (lf 9150395795362336374814) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 8855392024062220468288) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 6567806583544469602324) (lf 8389501005) (lf 8389501005)) (node (lf 3309863) (lf 9003074060844199149628) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43de04e8436a1eb11c428f848ea1e711c424750f186e2122a877c45b07a21032876c5670c2543ae1e48412a1d301c405550e788e2122a44bc899112d340e2ee867b1a05439629883350c861e4a82dc5b520b51ee62c185670f71438e324864f0aa1438636386d70aa1436e3ce86f70a621b0c367872f21b5437e39382db0e81437611c8f90a1b71e3486cc6370c7a154286bc111011e04a2411c83f1045435626c85c10e3d434e858886ca1a3223c867c8e111bd43362e08696a197148c306876aa19314ac379832b0ee9431e3798313216943161cb83c4a187235446950c191ae42dc24050bf90de1d0446388d6a17b08e413b50bb90da235442650b989ba424285bc8c710dd42d629587251aaa1dd4859c8d321632354471509181da03e283ac5830f19413682688d2a0b71bdc29885a90aa21cdc31b878ca06f11c436a90590aa140ae36186cf0aa11fce44c87f28fc323543f04d59912e22644654d5791c220d26aac7250e81354e47087de9aa3135438d4d49822204aa6a3c51f06e21232699c0650ff3082432d459180a61fe446687c28b1f16442c784c28f6f16443db4d2f805a01f2693c4bf077d34762b385ca9a2315a42e54d038ace1852012c0251a4d31fe2c48c7e99f31d7c2b7861899e701b42834c8189ba03ea63fc04702dd22f626080fa917715d43714045808a130a143c0bf050e41da454c4d90b8e1c72453c50720520fdc03e4845911a2112450c07d113f0fe42048506901b0e641e2436d87360062068c35b08f60db2012c0251a0607540df81d701a11f6e26984c28f7700d424480e08f7319ec2e647b7809a05b23dac03520b51c8634f82428e33084c0b746c1826a2cf235fc719095e1c8235ec8bf11411a662c68047206d186e2a582468c03148c3b445d58f6a000a2d0c5e9036d15761038047037215140b740259a4e00942b98d53038a347429f81dd19e6154e03281ba804b349c0128d3d03b207040ed80d199e634746a980b780ca421a012cd270ede33e405b801b004a00a40aa8cf31a92154c6a981c501a234722a9c4070c35034613e8d2f1a6601940da829d053e351c1028d10816f1dbc67c8d270d7e354c0ee81c519e63474017806502aa01f41ed827d1a5e0a2c6ab8d530aba34cc032855302e241d469380b7037617542f48d55205606d40f485a10d3208d4406880f0f6e1ee445388a10c020a7c35880d08d331a642ae834105fe1cec15e86bc8b4309f46978d330aa605c469388bb0f6e203444f8235053e0af4068c5a11a2102de1ed86991aa61574032855302e241d469381bb0baa17a481581b503d202dc11a834105fe1cec3608601117a22fc45440b7816e20343db87db01a11afe3b78cf920ea4244679802f02aa0a2c13e8d571a5e42cc30d83db080e35243dd90b08c371dbc67c802f02aa0a2c6ab90b318fe320403e861b0ec61d3c814461b8516355c13e8d2f0d3234cc2a9817120ea349c30d86190bba35546ac8d510346155c38186bf0b4222ec467889e9ab31a1c6ac5093a12608d2859c47908f635241c3c35d080e0e1a858c35b0ac211ec1b750918ede045467c476f80660a240aa45539a4e154c0a88007005e33cc0e181dd212234722a9d07b1a920d6c83a8d270aa615cc2bb8d531aae07740e281db19e6347469e802f21520194144827d19f234bc03e847b00520f6c3dd836e8ecf1d9c27a876ea15f0d741c350ad809a130a855c5830b99210e2f181510fbb001c0dd47bb816e210c3dd87dd01a142a6017814ca14f011c0b5508f82ce05a4006908ea14b00340b650a3919a1fe2850c0370af2054a84fc5830e26172a3fec7b90ff942760178154a0eb41d4697909d1a651fd645587f4a13b092c128825319f2355c84dc033213315dc0aa443386be0124219858b073d425e2ef85e10a0d41d683a8cf90496425605f8240a1271fe4466880aa0eb092c83a5091a10e354a847c545037142361ae80370af20e0a845c7850f6142261ae80370af20e12843c5e30375421626b80fca107147c2055081801a06e220ac41509e6103a83fc3d5082141f626d83c4a0f700dc2bc8150a0f317b403781baa0ef1a7c12350759a6609441358d2f1aae41ce2bb869f048e41c6004815491371ee444d853a8b43066c1458d511aae19a42ab857b0b41185e30b853f0c351fae47087eaa0df160c2e4506d8ad61722835c5710ec941a601f857f02bd419e0d1819d0ada1722832c69f0ad21b82831c06b0bc606f2830c8c5118e20e2428c8b710a1417e4f989ff0b3227f22e9c68d0ba3174c29e85d0a08714bc82143b9841241721dac3b9076a130a82ec5e90cad0f1e088801887830f1c25683c0a0b70d742448575070d41662f385e50a0d415e26d80faa0ab136c07e50539122169e46a886c8b4b169c29c85a4a0a321bc46387e2a09f1f84826c8d51121412e1e583e8a0930f6421e48678a62130c3c385068f831f04433504781ba03ea822c52f072e0f4422b8436a0870e5c21d504187a2102a81fcd0b1a46060c694465b8bd206f232cc65b0a8a196281ec4dd01f940ee3f9889911d103fe08482df059d03d607f84b101e940e603681baa06f08540b750358ad21722819c6070c1e1542818c2b5060e40be11c82b0a05b08e416a8276a05735546a986651a4d40a603180670a0d409e29f902580660552811c0bf0489) (ReplayFast.packedGroup 6 0x12f438e5037879201c41f4502d87a210da470c62706521de246ac3f30a0d233e2e383c0919b05240a390ae918f0dec87348c58066124245fc52921d5103e293840e916f1b1481b48ad8f3a46e2455c4dd237522968c5918e913b136c8d748998de645d2446c79d20b5222e15a902c911309c486b48878a5e443a245c7a3091520fe0c290688ef7135c823415f827e057a1b5c35b06d50dbe1ad836e885314a4214448188da120223ec46d08f9120e23684828a6f149c29b47758a561dd2092c52d02491dde29587768ee714ac3b9442d8a561dea215c5290859109e2948426828b14a4215413d827a0512418c83f106121fe44c887e8fb322643ec47e791321f9a3e3c8bf0f8d210646788408fef233c3fb4859916e2162424c8c7109102ee46380ba90fb231c4624817918e205a43dc8d510f51efe46a87be90ab235442a481591aa2052419c8e110f920a64708828900f2384403439590660e52442c8331159220e41988a490d320cc43448479066211a3eac88d0fa91f2e44687ca904b22ac41245d5919a17523e7c8cd0f9d14ee44e853a89db222c2764881910e13b243fc88909d921f644184ec90f7221427644a790fa129a43cc881094d212643d84a68fb321fc25347d790f2129a1cac849072902ee3ec80ba8f7f1f5c05d40038f7e000a88cc527223147760db854b036a476e0098246a1e3134c28f90f0a3b303b409547798a561de21bbc52106ed41d62989074a3af136c8484d498a663522839c28520e50ee62c683b8a09314bc824437f86ba0dfa1c2c35d07091a9623a86a4818f11dc063449388e2124a246c47109191246238849087030d741c0438386ba0e0a21bc52f086d0e7e1af839e887314bc21c44358a5e10d221dc52f087510f6297843c8f2b14c43ca478d8a621e323c8c5310f2104be299812e825314cc094412b8a6604aa3c7c5310f1d1e4e2988792a2c71cbc8b150fb8df643ea8b3c0eb01ed443638d86bf22ce1bd4886519f8452467a8eac7370e6a18f482d90e10d7d04c62998130a3a71c6c35f87690df216ec8d251d1872e117c1e243e787960f9a8e7c3d1082147368608018825b14cc09651cb88ca0efa8e4c5470b950dde23886db06ed41d637e9074a38f1b6c36490d8a38b180c89950d784d609cc73b50c18a66435a439c6b9218121be076905488ff1324236851d0bee0d948e2847f10e621bc44c88c711b6215c3a1811907e1471628e8117022a1d0c1f888db10b7226442d50c188da147417a90c0a38745dc46d51c18c3a19d28dfc56d0b9943063a080cf218146f60ac8ecea3771bdc8dcc71b0e3e1b1c82d50bba1760ec28dbd1470e1546d604791b3812a00628d8c3c1077e15a42c385caa35f11a407b91ad897e0f12891c6ef0e4a147417a86b322b21d02469c8c30e0921b6377872509961ac438488c311aa21b44699122a35741841a751a988a619da8d3c0c901f1469639987310aa1468e27b85050ed9213e463884ea34318248d047e9907e1fa28d0c6030aa145b6397833522d9467e0ac8eaca33b1b2c36e90d8a3371c3446088df91c214ac46f8774a333356438651978da61c6a858c7290a560c7c3798774905742c441551958e520c7c89051938da61afa8c8c09b016543ae33a84270be243aa8c7c5310c821e343c884bd066e027c88750f78a660e5c22f90f6a31b0afc378870c8dbf135c36f518b8a66190404e878d097a443a8c4c07b0031461e236847e87670e2c1d9510989aa44228c2c79723071bdc38d518186ca0ec288fc29322fa0a523dec003111a1ef236fc6df223d123e2388521091d45fe23480b2a2fb00cc0a8517b89b602d4059806100fa00c401683bf22f312fc07b5177913221ca42fc8e110bd45ce29586ef22e545d6194915ea2e7189c33b8779219e22ba8b8c6f70f2e436c38b90fb20b545b6298916ca21311c4884516f88da132c06786b70a2e1202878c47121e1351e2388d46a2db1e643218790916b22dc45a516b8962130438d51698a4618343b251678df216a438b448b8b6a1824347437786ee122a8b2c0651b1d458e29887970dee1e3a884c6d12211447e2388521223d40fe07680fc9d6b3ad40cc903ea2c3148c3b5515f82b20aca8aec45d2085202645b8808a2b711c488f51598e12454e8a988d281bf451c38440d781be035c00c515787a2141a8aac6c90aa1454e46a88c2a2a31c9c359914f85c21d028a6c46d0d6212028a5c0970165452603f90e8a28f169c46151458f4e0d628a1c6ef21694506158913f859e44f640e913b91aa20aa89cc7252191206e470881a8c9319248995137a19e230289ac38b10ef238443b84a6a2671bec37e8550891f135c247483d907e20f2898c8e710cb22dc432512f8c1a44b62338410a2571b7c2908768a05f1bc415c902ea2530be41ac51278996448a892c6250ce9448e28e846d0d621d0408b8480a24308e407f511f81ba123a88ec4d1223716643865119899a114c29b5117813a411288ac5890b99444e8148018a2231cc43b4510f88c210ea886c5b50aa2180c3998764a21715b40a74d539aa6237a207c46d098e14dc23f843f06c6103a884c521091d441e04f9044a20b034c00c51038a0a1da240fc8c7103d440637c86f50aa1355e6ab88dea1ff14c4199878f0a0a04aa87ec7370e6a154287dc4750e6a1a9287cc5670b99)) (q (ReplayFast.packedGroup 6 0x1dac8348768a6f3134c966537789d2109a9bac12f0a0612fc21e537388d217141e2537188d242329b7c3d90031351e2698d46a6db134c1e2536b8a8a17228e2c329238947d6016803109194716318838b079647d421643c7a68e0f1a834c72f238a41a29b4c1a91dc14d9e2b3819e878f46d4079d347025e04b407983c6a6cb44cc3c953638122025c00c5361805e4ba29afc7270e814d7620380b4a6b743f4324c78f0c921e428f5c3650a16412c42a91ea909b0e2c85d83b1109a215408a904aa6b31ca446f53578a02102a9aac4b1097e0f0a9a9c40b0a0245a29a8c39d269f026421b534d83ae3932373c54b0dcd4d2e16e8f92a5ab1bbc9724823a162208c96a5349a16229629a3c10f01e204aa9a2c25905614d0e2ff933aa68311a405a40c7821e031a99fc10b05c21c9c89f533d863a039c98b810b10421fcc092533b8e12454c3a3427784ee120299cd16f019e09de16f823904ed4cde2d1933580a64cce3e588a2a3ff11a48ff5331a32a20ac858532f821e141a996c3cb02894c8e04d812c88ff113c23f513f84720c7489f93169c634c8c718532b865e4ca604d812ea50f4a1c38653278c3a1e32992c32f025d44d62949134a36f132c8db8480a647045c7fd51c18be24702990c7270bee1d0a98fc0a502594c5e0739316a63b0e2c3ec531b8a96185298cc239063a0b847c852b5a56a049298bc31d205d4c5628792d0a62721fc46d4f1f863606a478f5311836a06ec10787370f2920662408277903209da987cf8103aa3a8a986c20f03694c2e2ff8742a6130f2c43f53078b8a11a41e052d18d664b42982c6b30d622db297fd2ff260e4c1477081df1af54c1e0df81d503a63602982c1c70392364297fd2ff1cba35a40e68e44a5ff4bfc6b381d91c954c0e0df81d703a63c4a980c1c703963d7a97fc1c3038235ba97ed2fb063e0cac4ef51738b3245ca97dc32706360ca450b52f9806a42ba97bc09f0165477e1c591dea5eb1de4868d0d10a6d4bce2c3858509854bbe9778436a5e3142c24052ef842e10d295dc56925754bb60e381d31de14bae37988df91be14da974c57302a94b9e2998531067d4b962859234a5c71adc2899234a5c30d948c352dfa386355296ec70925b7356429b52d9800e06e296bc3652529208e41188ea903345dc40c52d5863e40ba85ec2e1217944de89b90b0a5a7433c85852d1a2b24542967c239063e1bcc8ca913d05614b361cb845d07894b2e3218792a083183482052c98e4a0c948c790b30ee946ee32091baa58f190c3c848df91be223a962c5230c1a102a961d24508554b063588708877b13642e083bca3ab1bdc3c791d50f254afe2c4816ea57b119c057455d80d6157295dc5670ecd4ae6052843ca56f1c9443952b5a45210aa959c72906461dd2958c06503714abe1b08506a55b1ea486a52ab8c8210d2954c58321f948961919224a54f43f43c652a580d606e21cac5b30b7e1542001c39500054a8e0b0819ca5430cc43c751838f3e460a8a7c727229d0dce2df837307794a7e2e3871e8c9b06247aa46478c9a191c2a8529da1e6439c3b280db253715c41c15299873e130a94bc8d10e794a56289904b23e611f2949c47d2523451c382528f8e4e20ca946c8492517038c07e52898e0a4a1e3ec88caa50b151c3715283859e4a0641888dc8d3b1a74371527f85721c2293ec4bd078949ee2c39034a4f30e5c21a52778a3e43d424686a706c643aa93ac4e907d94176107905ca38b18248e25273879620ca45ec4af117949c630684670d2d49be0188380a4db140c208526b8b86464a934c03124cf15d41c2526589ba028a931c38b20b5498626e85c30e3d47b628584c7089a0d948f6525f8132006292ec5c30d7d44361c285710821028e3d1910c814302840518018a4b7167c8c6504188b2410292cc79d0dee1c7a456c6f71159495e3cb872f24ab1bdc3c65253819203d28bcc4ad22f1494637991e2a49f01fc215524d8b7a1542925c579215d419614890650535492626d87a321aa491e26080fca48b219444a52438886416a920c363078548fe1df923d86c6461a91dc5dd0c2948e61b186a721cd48de43288e70ef148d606f8480a46700c41c15231a3861cf2898c42722621dca917c501082548b61f688590fc948ae392921f8dde487a914c8650fe1489e8d28506a44b189c3bb52238e4a1dca910c4a50e11487e3128772a43b40cc1e9840aa43713a43b9521986f20efa90bc8e32186463a90ac72524271bbc3b9521188da0f141e0838906c61f5c2d3847ca41f151c370520d8e52482e3778774a4130e5c21b5207a34a1da2902c3d50819480e1c58428a40315bc30951ff8b8a02d405983c1006247f6030807ca3f700c403e51f9a0a611f28fbc4d90b8e47428fad131084d47ce42c8870a3e3206c81747bd8a161adc3de51ef866a458a8f6d1870b4e47ae4488536a177144c1b290bb230d47a6213867523cf1f0445c5149885245241f651e58dde478e3928774a3c3140c21e504789b2171c82383c2a3bf2124472842ca3770f4421a46eb8c5210aa372c6eb0a821b928dcc50b0d621ef629b90530901031e07880c68a771ef429d51af8ad60e0a8c7c51d0e4e0b9c3a0518b80ca01f2875d0eb0e0945d62f481baa21f00dc2bc8154a1d712841d850d78e5e1e32834d1c70f19416e1e58426a08f) (ReplayFast.packedGroup 6 0x3deea4d949f0a8644dc07a81a52942529ca52879b0a9a1524a078655026a26a449189b70c4e08947bd54a7826a4f269e489a8a81f44dc2a1940f034a03d43b794a50f365284a4f81a329360d841af8213042210f409a89a9279226a44db8949132a0b8c3128ff8a94b002c2a1912902a952863b79144a26f526c00585490a860044a5091370f4e44a40a994a30b9e05b424454a388d2523289bc0110a92526c0b685430b96527ca50800b0912054c894879b026a26a44d7897b136e25249e484d1226e4632a50c1351225527e1ae835f09b60f0aa4ed35520a9526e08f87a506b213743d2835d27f2002c00b80150226526c17c80e101f1526e1b084730976130438d874d0ec2141aa4cc00b002a01f4a4bc467258952561279493a9223c140eb8edea92306fc0e58f4ea91f1fa408e498589ae12324bac975088611344bb4975930a111c4ba52c586ba0d84962548d86ba0d7ca45c4db077d52262309482a90f0d741b085230c1a104aa42cd8f1b5607146bf548386c20d7c95543bd86ba0d7c1de5481826a242aa3fc4d509194a7e26c929ea8fb1b4c26e9184a8f725541b2896087b3024c1ec8436a49b1e7492a5231a7f618442ef878c9a0b131c29b4cfb8a2a48c4240448999f63412166c48907090b2e16684eb05951d1e2d8924c8e7f1cfc2718746a373133c8dc530d80d64c32a36d45b199602dc653d46d194e32cc0e98c9c994f0704653546d998632840e38cae999751b4a3d81d303c2332aa3dcca103b632b21c3c0310ae20e1aa3cc63f0c761542a3bc3fb211951d609a8a22a8e704d45145469800a001c05349299252154241fc1b5036e001ca34413f827e20faa38c161009d51be0dd854d0031329e0df8ca6a8db338c66181d7194d51ae01793c4a8d314fc0a85467897612ac07e546580ca06d2a31c56d28c300bc0a8545f9976077466d545d8b1205a2a2dd45b191632540e98c84a8b7516c65081d9194d516e0ea81df19855166146871aa8af01dc8f5c4d123d551563e58050a8a7151430a54518b125132a27c58d02d951363438d1ca89704d45094ce9826a23e2662ccc519aa065467454498b1205b2a23ca1f06ca2862a15d42b1451511657f813513c1510e09a8a26a88316340b4543f808e059aa1ec32d173150ee2c4816aa87300f40285437860a0d4aa1ac4cd17b150ce09a89caa86304e44e9542f86560c7c502542d944a04d4604541d807e5072a15c31d173150a62c6816aa84f19a4a12c57b0b45508e03080a6a843011c10880a6a83f01040ff941d8b02057aa0dc135181950664e581351551505e3e3880ea82b2b1ca09c13513b1504654b8cd7826a2722651c58d214d0abe1578cd71976062c651540f834a03d43b78352a81b166c11482bf1e99331e26e871e9953098c1338e8c855f0abc663818f19410abe0c3819519510ab615784a50559502e03582070371502642387cc9c2b502470a826d1cd9502612b82551be54c8e1979322a80f07443a254058c621ddaa01c38b088e10a24c3c98700315006260878d0f1e1c662c68718a54315348e392a10ca54ffe13382511cb14ff69fe826704a239c29fece7f04b63e229fdc5dd0c214fe626a85210da2439a913c523244d4fde2b3856f0e2d4fd626684470a6d4fce05e806900314fc6266850f0a6d48963949224a7df42c4574470b8de2167c38553ed889618949f587730932128429b9245084d4fae47388e910ca225c21384970a6d4fa626b80db01ed4f9e266845311bd4f966c88e5d03c63d7a9f1c5e327c315cc30a53df8b3616645584e7d805e01f2721c2bf02b23b0a682d3df1cfa390c0c08d04a7bf4f7c0ba818d1a254f7e69a81771d854f7645a8894a7b7148429190aea74f15c42ba8766a3d711348f54d0b950e16645404cfb9a16062c0bf819719f5342e9d3819102f2342a9d3d3a719fd4f6673581df1b4139467288f111d1206fc7ae4e51a7b207040e98e50a7b339940e38ee8a56317a49584d739ae63a246db81d51eb935ce9ec8d9903a635ca9ecc1df03b239929ebc5230c1e1daa9eac29b27a702fc12453d1899e114496e53cf82f205fc72e53cd8cf634729e5c015001601f29e4c9af0b3225ea9e3c01122654f162b98150a7874f049e1897d08a225d29e1c453089a262a9e0c9a912f611244ca53bf826a28329dec577029d4eee2f48552a7733f049b08da8a76f08242d04f819e8a3d541298251049e3e04709909b1cd541ae29086db20d6439a164cf371e920b2476f53a583524e929dace551d3e071473453b39aee3a7c0ee8e68a76339ac6bc81dd1d414ebe83c85e9275b40e428353ab844a3b8a96dd2db0e194ea656f81a916794e9e0c28e3ca74b088472253a396f208e45e1539382164c5c18e93929c8f391c9d18f3f037e39c29d1c1c5039639629d0c01301c1391e77c8edd03ae391a9cfc79b06ad4e769ce939f1ce609ac6f8539f84d2099c70d539d9f1a38541398e6ca7374e6c6b581bf1b194e6e0e481c31cb14e666be8edd03aa391a9cbc573029d4e5601680e0a727207489d82caa723146c03b811ca71f161437f538d806a00629c5c5210c121b6c3b253898f221e4c37e90fca59b171496653878a1a14da9c2c333078d4e0e28684510a6d4e06286844d0a6d4dfe37889fea6fb00cc01b848ca38f15242a68656a0d3471c8348692a6f7))) (q (q (ReplayFast.packedGroup 6 0x5372acfc24b260a1adc62c559d8dba1b2c2a8559ba0ea1722949c4cb252546062279180a1d711f443885a710a2230c87555998b361c1aacbc87d2441565635986b115b90db61af836ca4730d8c1f5470f90fa213c38792390761564e2fd83ecab23127443d558f8b8a1a42ac6c1bf1d1d1c2637882bd0e11562e2b385c8aa271464a8955898462088c59255878d621d02ac2c22314e9560e37e8794ab031b7436590e2aa2f1c9c28c9516aaff08847aa504388be410a914c445010a04949149326aafb0f2c42f8833093a416a185c30b17220c645e3430b86160c94606557b8c82549aabcc0b5086202aa942c53d250955de7de826d1d01385670a8e771f06096c70f514fa506453aabac5430a9e1b8aab9d35501ed55c62c681a2aadf15242a786ff29d952a62a7854d06c252a2ab6c5430a921722ab5c21308794bce97985c8aad3067463f81a4a54315241af854d06c24a82ab3c0b50156027c2355235899648d2ab2c43d0d0a10daab1c30524195586296810b0e4e0f72aafc3b7034a492e01b924a86ff0dfc846856b0349557633f878c91032124440555ba74e0dfaaacc53f0a8a172a33cc5fb0cf1555e1ce8018aaab117c97b555380664ba29ead3d505251ce629f85410e7155460b381690096163a037c06f0379553e1cd87daa637150498d4ea1a0f2141a1f8c1d31d410fae1f584e107e1553618e832b178d552e0d2819d0b1240d2aa4c65f0b36342a8d7c3b7235d551e265914caa8b14fc2a586e2aa8714fc2a586e09f9f1c9c3928a9e9f933d3c7e486691f9d55061178f789c33093c70c52978e4e4a3c94b553f8956141aa86c69f2a1954f62b7857109254a3e296928eaa77132c2688c1eaa734cfc54b55378796110c31893eb0ef13b5e0ac8ed6aa6b178c0db553388864e1aa98c5a72299497e049925eaa5f1e841ab552d8bfe0bcc39f552b8aee054aa94c07f0155549e2308438aa4b3c6477881d31cad4d0e3599342aa47191404f8438aa4306a4778551f91a2433c89c551d899e143435b91f8aa3706a478c5517aa260b940d49516aa330c8c46f55138e4e544aa78d4f11e51545e94082d0aa2b0c94906551385ca4c2aa88c44317ed0f661cb83d8a4ff1bc493f43dda186169c28c84cb0d6211f41ee8056a3f311341b291f90a6d543e1988352aa1b15dc37143dd87ba1cf2373c53f0dcd542e2c983c4aa130cc49cf550785ba54160d482d0aa0715dc3b65501a2a61c1a41dc22b061218a41a78677116a20eaa7fc313060e285aa7ec2eb0d661d02993c62926591bb63769326916349d43a14775915e22c486788550eea49d62719274a9f7216c45c54f98e0a454c39e54f78b5a16e487e54f59cce4bf477554f3a9e61acc3588b4ca9e72d5435b8c02a9e33c143818f2ea9df06ec29f8154a9db0d7c23984c2a9d7143488c54e98a6211c4290872f2051459e26b80d522cd539e9aa88cd919a06929dad3b529ce075c0df8f2ea9cf3df40e58eee9b3f367c23d8d5ea9cb14fc2a285ce9cc33d6473081e11edd538e25484b701f15386077804ea8e3025c1cd9470a9bf118497b4e0b9eb23d8c23d8e0a86870d0c1a48345069a3d5a1a1c3431e920d2c7d84343868e0d0c7a354b5a96a527aa6ec3c5077e15ac85754db8e5e190c3cc878ca9b3238c89d82ce80af11b4289887a80ab037407a400180aa000402b47078e0e1264387528f82164a3aa53c4cb294d535e14d82910d3e0922a6ac9090031534e07780f6a9a31cbc19a878ea99f027c904c45f2411048629683cb07160ec4425885f10ee048421454cd85ae08c41a740df8a320d9406f443b813e194421d54cb8a56433c43b94c989ce482a970c51325c11c2e15f870aa5ab133c96a539384724e4a990c519264144fe085913ea62301ac988511b899a446a3dec4cf0f7942ee26490ba91571e74455542f862650ba84fc569213d238637988e0a60303c40944ca984d632a297ec1bf260149ae3b892fc88df1e8c93540bb88de02ea3dfc46f0f7d52f629894bca96f0be4a5b4d058a163412166c57505994f362c193cca803012ca004e7d80ca39f284dc28f21350dde2698376a98f1ca4186920aa98b18949bb8776a6df10ec21c839d26dd530e88c8453112a22d433c54c18dfa1bec87e90d90f211f6e23887da81bf1ac406f847c884f111c1c58426a2b31bbc8ac8d54a97f0f2ca0154bd88e60d7c26e86f7098552ee39493eca97310f423554b78f4a1b4c3b34f259e4a3dd40e08fee9fa31ea41ac4e9f9d3e3f44132826f1cfd3f467dc8fff04d23a2a74fcfd11d3e09847ff54b58a92150c2e794a30b9542fe26385150d6242fc240501f8d62407aa59c30506ad52c637b879f198d52be1988356a95b1194a4654ab86ba153c2a184d7091a439c06e86e2a9531ce428354a78d6233ea89bc5490dee1e7c89b54a589ba460aa50c7290e4a253aa4dd48d12f9503e9ce8e23049e37e2950c655087944de950878c9ef718a4312892a9b770d74005836108e6005c00a811f01ea36ec894835901c2148426b90e7022603f43a684bb0a0d36ee7bd913701ea526c00a85490a86004408f879b0f4e172426d948d08be11949e580ab014e503c17c8135279615242a68653135226dc4a4899513120b8c31280771b75503e1ae800b002e150c0aa80e1033a148487382110eaa0d4a9e8c50d27a1) (ReplayFast.packedGroup 6 0xd9428d84d1074203d406492e1217621ac438838907161fac42c88b517ea221460380e717d21cbc08f8b91063a049403f83a3066e1e5430e95f287471944ab3903708790da600187990266015c09a86f101ce2fa436f8bfd06ca11b426883a10a5a0da455480f506fe03246a792e110d621dc1c583a317ea118480843698de2039c26881330a5a167c92d82bf11824a1c40d838b22be2fd4a6f8afe80af000c36f813306d2015c2ca4425857e226440d87d911820e24a85918c80af040c296813517d20c2c5fe8c0d17221ca485880e711c623a402b87f32bcd0da62ca84db2bf2568c08180030dbe04cc296813512ce258c4b28be917fa301c5c8851b08da132c18e80e70de2109409287ed0fde1fc42d3884910ca0e2407a95c320aa0324ad094dd01de12048c38bf5087e006435586b506d20e4c1c8932d00b2187c29d823b0f7d109609995a3026a2e445f4851b180e040c03f84250fbe57c607a80c929f702ac03895f0a9cf166c8c6442580fe04cc26d86f101ce000c36f8bfd099611b45f4852d103621dc1c495f71552570c82a95a129ba2fd421f84252afa02aca7380710b2617ec93a94fb0ce957de37881330b360afc8c6915f11922bfc45a95f70cf157e607580d301ed57de21f844508762fd2ad1c0030dbe047c23495a309b612f445e80d929b957d60649186abe717ec33a55f185c60472865c72f0f32432a8cec72f0f321a748ce878cabdf01c490848a58e5e2292af6d02900f94876291846521e20dc436483c10b6648741ca55d59092224aa60d4c10f1d573e11295d4ab6f0e4c29d55ab88a611445ea5561a2760b42834c72f0f3241a2a98c44717ed19e61178678a9930d944c442cd806a0b328b4c1a3033a16e40aa47d98dde208440f87d911ca5322834c46720d245a2442c4af248d20064428800a35316648d4519b8dde466aa7cc03302994e9e819876c8123024481480aaa52f136c8bf934126e601841b6409788d245fc05a8091012e46248bd52938a42459c01c801929d2571a01cc4db01b600e2944c0ef28e1484605580b500fe10fc21451bbab56568a8a6c7990c8618342338692a1d717143d850af82fa50726a6c2330b3656da21dc397087533ee9d390ae8d3b1e6439791688973027c3228886800704cc00183cd826a302a001c1330a5a000c1e6846d0d62132c34e8135180e039c37884b908b611945fa8bdb0716166494444b989961ac428a8cfb17b6166425c4cfb89961ac428a84db19f51a7600183cd09961454236813308ce35342ca81350de21a74435925322991a76073852d219e21dc89c838907161a746064d4d8006119c1e684cb0d62145429684db01ce1bc467dd2110b261c1407a88c3019254c225cc7051186169c86185f9229a045c39f43cd82660f3409a8bfc879b000c099870119f60f3428e84b909a2015409a8b4f180e1acc17a82b90de217e499d43cd88ca0f3267dc00302661c042968467079a147425c84d100aa04d45a786b305ea0ae489180e70de249fc60688c11186430c3a084e710ee0e241c5869da3762fd21e6cd4701b603741e64595826612e609a8bda879b135c28f84711a8e0dc434e80d5077e12e41b6902907aa573a06fc2c32245000e09995ed026a258c4b28be917fa037c6038b910de2039c35890eb0bee132c236851d020614b43939561063a4a5c67d94f90fda1f5c09283cd0796032c06685950086000a06fd5ed026604d45fe84cb0d6211b428e852d01ce1bc406f846909b648442c98705252623041b1887707120efa06fc6f117fa132c358846d17d22f6c1b280df08fa4a4c15c82bf10d6164c5a78aa910ee03d41d281a506fe0a3c6a655ed8266015409a8b4f267e2e42af5c04702d957a68b38018abcf04941e483cb00fe48245fa51998a6e166c37882bf2331457e073832722bd57962b8856f21cd578e359927e955f0afc55755e1857e2a3aaefd25b155d57561c580850c52479a816c44907160214aea436786ce14ea624c61d24c5308622d902c86430c845834bb18b32167c5554ba18a8a184a5cdcb9b08a6111c5d84b9b9736112c5d04c1d983a114c2238c48983b30842258c1cabbb039c09255db8bc640e2aecc44d17b1434e8f290d32a8d575e2fc8ffeabab0c8431492b48dd717c4a4281d103ba3b7a1bcc38b0dd50bce1798378aba70b943a155d188ca3ddaae7c46506e21032466c5c5119a4c1a022c0490089573646d889722314b0626592c0a4b7134492d55cb8216039c3f5881b1052049415982d100fe055c0d3821aab93119c05a55c7812202aa886d10d0819571607e81a5033a03bc95f55c381b203d2ae0c3fd24dd437e35890deab7f119c20a55bd87a2116c20855bb897e03f21bcc5f90e7d00e61bc91f526fa00e2458c7e50fd2216446e88b0a4c7110493155478a2a551aadcc4490ced56de8d58706ab6b145486f55b387a255eaad8c06101691a7628084f521e20dc434e856f081556be28792dd899e4b728f3c67723ce10aa910c49b244122ee24688bb21e556b62348696ab57130482a55978936565a387c59909a221f438784a1223943ae22790eaab330b0cacc55a98b36166455055a7857e2aaa875c51306ca16648754a919522166c5d055a581c6415aacfd59f260a2dea875c4d121d522963cc88a4ab471cbc3cc94db066e1e3aad0c39708be)) (q (ReplayFast.packedGroup 6 0x588e07a876f0339552623b847101c1342e292850696bb5524685859f16b9588607a876f0349587e0769084ac3b0f1cb0dc07b01694e2e08580e7063a04928aac521271645543b25619807a4f9600e80528ff7156409f836b10821fea6b7d3e51add456e26b915a8bd717ac0dd4fbd9f7a39cc7cc82611f193ef6b0c8e8d049e3ef2b0cc24d04aa3a029a5c2392695585e16e81a91de9585611c82b71d75584e15b815904723aeab08cfb92c1f0a7c7ca414590be433c0a2550b8df21bd42a8902b2a1551fe26e871a8dc71ba4a3f86e2ac1b09f430d8247002653bab05c04103e2057a6f9cdf304be3a029f2d60b27ca074c0ea8db8a7cb582c6cd81df27c9582e0f081e303ae36426b7d60b1ade35a40f293e49adf076c6b7560b9cce35d40ec8e8aac1317ac0db5607a8f21a3ab02c5290a1a49ca71cce391faa099c751515f8de20afc8af414588560514250921aac0712fc09456018c8a4a42aeac7a12ba957fe076812eabfb2d3c09a89f08c370024003861b0375388e1208243001e151c0b74e1f9c3e388c1378df2abf71bdc3ce9260a62b133c98a50dba1b61a72afbc5bb0b5e43f2af9cb990c4a2e4aaf3c50f2439231e36a84d5118d4c9e2229326a9ff0c44a7f470b89a21c2a963c331258d4bc626392f0a47b131c91e553b899e54ea970c4c925c1534e26d94d2a13f1a0484f5301821e4c02037c5ed00dd4a36268928ca4ef134493b440f8a16103a94ec52125393e061258f80a38b1bcc8e252e589964b928eac79d23a9575619892c70c864b2c39b86930c1644caae9c3d30bdd573e35c8bba9adf07746b755a38d720bca812c56d2049559e2f18612aac30d841ae8412aabb1cf41328742aa9f1c943a154c58ca24a4288ac56d0336445243cc77909425312212c42510f22f72212c45308494b1e3d092c6aa6f17e43a1553189aa43d2a94c5c10781542e2da86bea9bb155c29d4e9983a63a6221dc45f08750f6622f83d8a69f16dc9a75065a0ca0692a65c61d25c54f1e2879150a69f16ac2a8533d80fe500a5b7cb6508962dba957c473255d4cb60e68ef0a5c7166433a52cf9ffe3c5c0e28f62a5571a2caae52978c1a118c20552938c821eca948c09f2513116c1e88438a50f111c57d523f8d6e49fa91ec50b08f948de23b84750491487639385f92ba546c60b094e0a2af14bc8ab437d86fa12328a3c033033944be0d482251de1444e1128f54a177194422bc3d108ae49e2834c3d108b24aaa81dc46125553a76274842691330e5c25c4823813e221a1d1c5ab07810dce35b916f228e1c1a04bc523225d015e0a18e9c8007025c09981350006301c1d18b4f0de20ae4411911c800704cc1d18135169e025c268800317fa1adc93f813317fa0e8c1b98b4e8007015c09983a3026a2d3c4b3800301ce0ae48348c0d259e2e4243cc4532a610e8e00180570dbe025c2688523026614b409a896717fa039c378846d0a2e040c1d18c070b3203d4ae180c901a6226421f845b17ea0e2cae7887915fe1fa49b180ab00e240ea44cc9670742226407780fd095a452c57f8d4f17ea0f449a74d4f8892573a1d1c1330006015c09a81030dbe2ff428b86f101ce025c2338d4f181a0cac05a80f5074601c406487df2077047481bc2e317214046aea93f49f0f4d8c05549658b32530a438d56111c516ce2d3923c8b2b4a442404097826621c404b8135169e2ff41eac6b7099649fc1b9c8c30b4e45ba04bc0570b2a1194a5684db012e21c409980030a5a57e409a8c0717fa039c28b80f5019203641ea837315510f56265846d0de2166c4b24373a8ce415425b84bf01de0f141b980190b660f5403c922700d202b24b2c2bf29ce4a1c46183890b4e48fa212c44b17ad025e438805708ce165404b84db01ea415425f80eb077e0dd407040978b2a136c001805708ce4b1443881330a5a57e46a78135181a2ff404b832b01ce132c57f842512ca2aa26a7c69d2196349e14680f492cb570c94b489980320f5403c910c90e3015c001870109ae21c42ca94ad08ca43c41b8921d236121c626b805708ce16541b8830b9a4e415202bc133026a2fa409a830b0266015c5a78bfd019e45bc08187d990ea1fa43f846b5896e03bc889430b8d6a04d418584d1000604cc3ec8c070b321bc415c88230e191ad609a800302661f6407388710d6a30321d1c4d1074521c6099813500060c2c26883a10fb2135c290872f0f324a74353927f1047230440d931717211fc617893908fb31b7c5a7430b826604d41858c0d00ae2d3c07386b590462e42355c625246e416a30fd03b02490dde28695368617015c099813517d22f6c5a786f105720ddc5fe84cb06150dde099811f0006015c5f491bb180e040c5a789670a42459c1bb80390c3e1aac00c94e9172254a499e46ab81ce14c49448aff064e48a45fa8099241203bcaa783d7278d187e00185210072459c099811f00ae46ec6038b4f05721bc426d89671552166c07e80ef003253a430f95990d4e439c5a782b91722090411c933d1f0e01fc1db80ac8c3f259c460881b22be4a4c57f436988a25442185c0cf25c5015e02b8133026a2fa400186df17fa0da426880f501924b8443590cf181a0c2c9068b9087471fac86794cb024a1de41c4838b00fe18744438bf486d304cc00186df026a2ff402b8be906d2301c22785990206) (q (ReplayFast.packedGroup 6 0x5a6e29887b08dd3152c30c46e38ede0a2cb4c86e90dc612149be569985164262b4bd5c300315a5683d8490aa0b04e462242d785ae5412b40d68125c15a4e3d48356ad2359ccb3655ef87160f2caf7904aad1f0cc4a974145828a3412b46c72925d545c626e9170ad171bccb425689899e111cb44940310be219444788e70a6e138c9055689899e1bbc27484e111bd5a1e377968486230c4418e8b92a617147417b930aad0b4fd4318888f10be433c90dd21b084d1bb629392430dda2122b41c3232c795a06435885f24c559fe26a86d9230554c636c9530acfb035c879567b8a42141ab3cc88528fd4b5e26886b125ad4c960769324acef137481f5675864659ce471913b2c7959c607180f8acdf0cc426e864eaa7b1434221953c86eb140c27b846506ea01ec206566d864618c4394842cacd70e5c1df566989b20f12b33c4310cb1405614190949ab7356c80e83ab2029560e0b494412b05599628f83710815598e19a80a50f2a1404282843d097e04c291ac6b72469598607580d31901596ea5e8972a75b41e42f193acacaf0f2c28d83ecab9f0be4acbc7a506b13eae1278faaa9fb2d04ae78bcea3e3596cb2b514181da04a2272c7270d660bac16082390de2450427294fd25a2234424d91f0a2831bc416791412b2e20b2b2fc9fd04722842b2ed65b13fd595eb2b8a00acb7596c53486b914a9596e35986b714ad59661888307061e277ab2bc6b113f159560e88e44974314f45d05653a9e6305460086b916a55946571831d13c1593e0768336a5fb100c30b46b581d61ad2725ce4b26064bf47704e4b9cba3a2c0e28e4aa3871ac48c791c32a8d59360888128aaef00241244e1f831a060471f48899c3e2224abb426f84de39b212cc2591f79592eb25825304d239bab25ce7704ba3e0a31cc63924f15926663856929494c563419314a0b7217c867905b09421dcab23c6ef0361419606c814720c954de28e82f72a6d59168599320ac8758bc88c563381da58cab20c4cd089a544c826d04d270d58b6b1688e28c9f1e7c3c991830f1e1c7c327856921f958fe2cf844716dd5366394831f04725364858563d82120b8ca82563b8e4e0b94a8256398e4e0b9c08482ceac573d541a88f48aa7b18c41e593eb28094c56446873524994a0e3789314a29f1c9c941874085c31c9c11c82e1229d05160a2888ea7271da435f871b0b0a469298fc0ef20a946566ab90b085bb0b749c94f9fa266435a746c443270e58144474e738dee1e4a249d53d092643cc20384d32465386e1038589214d2b462b5838484e30f841d4836a84db162412bc7b702da012c261425584ae09b4568826f04aa386a12bcf9f04ae3a3412f8e6e84af095c1388e729f3f37c46fa82591bf12b461368e1704ba38a2136c27304da096c7cc4acf8a0a04c2565c64122664a9a55fc56b0b9d2aee26d836d077d2ace197931e953700d42064915958a245409a89d694ef0324978491581da2b145658acf0a1e245409c8aad26562a6c53b872706362afc559903f2a0e2aec25684c50666027456881290de6140c46f843f086d2afe076932b14ee2a6c48a831b159e2a2411c919515a20ccc9c2934727d2090455f86e50d723e7a8caca9b2c56238c89d9194956703b49958a771536245418d87270a1e40fc82a84c51566111ca83833325d62b42565cac5126e275c56581391559541eae183c6959703b49958a77153658dc56883230e520424565962b05f2238c544913b2a0d58de199939eac5742c454d55b7813a11840594acb81da4cac8609145159629dc54d81b505c606a41128ee090f3433c42f8625028a048c43c520581de02540944d4789b6147c1b88d4708ca00e41df80d506da01e490255af97b204e460f55959a8a0eac7f545758aea48caac2c005001e0384a6946ab888a1aaaa47d48f10e9030e1209095018603daa04c0bd02254c1609a8a6487871edc0b6858907854b6e09a8a54a28f04d453450ff929226bc4da8939267e240a769c135120d3566a0b8000970704d44824b818a3614746214b6f899e4b6a5b2c6b32b5d2a2e19f8356926f04d45624935845a5612357c55907561aa6000940906d5006e00d84af207d0e46199952e8363133c2cc91191ab21c1200dd6372c6a2e0c19980ed025643fc3d08503273e006c5bd8b810a22133c0d8889310fa539c8a38a8a836314dc88c844b16c243dc5b5401bac6a0ccc9cf96370dca2e0c076812b0a0a1e5434c934704821dc400d8b6d260a58ac378918f0636235c7698f9f10fa0a7c960401bac6e0ccc076812b0a0a1e5430e90ff0f4258d45c1810100fe4cac04e91c7078e006c267851d05ce1c9cb1c86a90d5e1ac4aca8937126a2d945b7831b0a6e223c414885f05a20b3c21581b1035e08ec1c895b6ac73133c28e82e70e4e463c46d889701ea21bc29b80c9217e3072b1bc0ed066604ac282879509fe35249a3853309ae4fa4261836d086558d6076879f0dee43fa5c1c0ed17061e84b19d0ff095e03f25c1c0ed0666587c5b88b79273e2e0c5bf809d16d258c62258d052c5f2244b16d0c32bcd2e0e81e8b82a28f03b49a3812b0a0a03f425787950d32451c07080f4a28f451c07a562b81da4d1c5be893915be4e7c81e80a116f62de49f4930516da463cb14c8db22ee494caa3435586020d52b13c29f22760b2ab12c06b0369) (ReplayFast.packedGroup 6 0x26644b893f912c211b4263850b1336254ca4694ad294610fca4f895512d2171c1e5890d29763414b2d8973111e224c07191630e5e51f43cb881b10be1bb4182892f09420ac24cdc96706ba26644b893f91336433c67480ed2162596a4cdc967088e25844478d049333259c4cd8955295a254c26684471331266e4b3810905ce266c3938967092a1334b02895311a2528c99089689337110c4ccc50f0e4e04d447c80ed2cb60c7c9754995acee04cc4ca49978e521c9c4e14233857608cc1a749958272240a4c9d48d130525de07694bc877b11a41de495b86ba26d49fc899e928b1bdc3ce90e491ff23fc4ca49338db2124247fc8ff0272256a47fd6e511fe266cb6f89990de23e34499894501da1dec4c984cb0d62470c8c780c911b6235c07c889722ee21f44ca84db1a0a48f438283a712ed23fe4ca95751326142c6dd88ff2c6e26744a287291f1a24cc17c91452dd2265aabacf8d0dbe24caa07c6a70923135c2484f8d928a153c00b824b048e092cb6f8999057208e4a07899b2aea1acc7c6540f9b7623fcb1b933113393a069ce940f04a2096c74056dfadc22654b6f89452dc6264c28b95cf13361c9cb7387a90f3e265c4ce89952dd31bcc18f93e701da41544bb56e7ab9e266c4a2810906ae0c1419982772c76267489d86f311c64acab72c8ff026a2652b71c35d09aa5b8436c8490adc325144ca893326622674b1a96df826a23fa4bac43f291a25d2b6ed6dd03aa072477156dd9b2606fc6c1540b8bc6502ab62c13514d958b609a8a6aa6472cac1848bc6a5ab506c51452178a42439a8d6d09721d93f360198289029935fe82a84db23592cbe13e94ee962758b485842b184720adc1584b0f91c6430c90e4b0d8d4e59e256dcd8f1ada06fc6bf4865a3ca1ac490b4513823a0b440e88742894f11041c5846d0a260d943eb84a710aa2194af74ad9ac720b443a18237052a29ee064892183a2047213bd67715b609dc076905515b243041978333060a248428584c7161a29ec379968d15e2237c682872511262bcc43e82f924b645147e68a6f2dba02540594a7b860a0ccc19780ed15b6415413b967712422b6428584c7161a43044958b2f1a0a224c43e925b14f603d4ae180c901a646e400c8b31012a0be489491452dbd2c36587968d15c924860769055065e0ccc5958aed16161ca4379852b15b62b640848517065e248c23680ed218242c447185a710f60f2407a95c30192034c49092e100322c4422d935095b703b481e8ada95c3005c0704adb95b20cbc1998adb15ea2bc456a86b70572033c96a8aec95b72b641978333060a2b6c59786f30e522b8428584c716192b861978b2695b70cbc56d8adf15b22b6c197851706662b8439486f109960c14586c27711bd2b6e99c8ad995b203b41978333060a09dc56d84cd2c3e2c8c57586f30e52144446f4b09856e5b1256dd055210a2c2256cc0ed065e421458d4921865e248cb3b8b2706662cac26480ed20aa430418280c901b2034c86980191652481404a82f909ee141405980ab228a11ac59284030b321db4353859484ef03b482a90c1065e10fc9918921162e248c5768b0b162a02cc8428441012a2c6c58880f501fa132403d80c909ba0064593851701a62b7c15c86b704ed248607690c1065e4c8c21f80b3012a02d482a8921210a03d407e80c9005a137400c8b0d01a62b6c2238b0925ca2b6256dcb1325ca2b6a991c43f26454fbe256903ea64702740594b17887e02d2490c91f088e2482586cb0d088e2c5a7e6c32f1c4203b482a843f060a237c29b87250e52223c5798ae5219e42148a2877901ea2bac5778625019247b49f7845b15cd388607684c501f9087e9fe8e20843314cc04d93232656086427f81110962130412b85450b1a06ec10e421981364c8c10c821f022245d276ccfa71f9a0a7c76c52bf833a4afc0d256df8f4a03b482a80f501564304094812f016600b403e840309ee14141a8876d2136552ab6ed05501ea570c06980190a925b6e0b79066adb3148c8ab52c3a7ea0e2c96156d7889618940a256d58b861a5a1bbc32906ed5b4e094850321ed5b46473886524c55b3e281840a8923037424852e58d6e1bc415c92e4ad9b0cd4b65c09b2bfd54c606e9530a6fb22a423551318e4a1bbc22283cb245618949be9130a6274c4c99056c991a24c82ac8c0ed025604a404d8338a6fb56444714381870203d284cd37d213137061b28dc0ad8f0adc11c96152d8b39b40b98f36a65f11dc99756c380f62b42820c52320815ac628a96b0ad8303bc07e56bf8df216a438f56bd85164ef273dd6bd1e963b040b98e7aad7b5af4731817b1c815af60ba81871d655aee1978356ad73206c81846018e62180498d56b78a42135436880a2a6731adc15c9338a71b415498f80f501d64e32b5ac019012a02aab59c2f922895ac62648480ad5f387c6874ebb82b20adc11c96ad1d754aa637b8e7325521e3ab37c6f72cdd07e67578de103f23b82b56c5312882554427e9254870300d41c056ab88d245ea37ec16928821bf486b56a982d250fc0b38549000a03cab53c82d103e0ab2b52c015002e044c95750dd860e43729bdc5210e5e4deab51c5670cf6184ab50c03d0756014c99985a4a35f0ff48d748a78062229ab4fc56b24655a763368703075a06642d240d189ae439a014c02901a1))))) (q (q (q (ReplayFast.packedGroup 6 0x240c073831d0de2528c4bd84d10a52407c4c484a7133e36ec378890306ba26d487f940f2591407ea4b8861136a21944cf501d81da4cac491839106361bc44db87292d21403e9218fc786664762727cdbb0229261e4d386b1138525f60ac82211d4925c67878ee703a6393a41dc83b21bd22fe35888d2822b22fc09c88bf022a04cc43789029077454c9604115917e0ac44b888bf0272407c41d852106ba135c87386a7091a032436f82b1117e04549e4893905821c1c4618815111520ee08a883b278611ac45f92612a760ac4ab6835d130e25f44d489a11316142c1b291f9201e1c0c7e34987822a20ec9e1846b117e4984a9d82b12ada420c1ae8599201e40744c392af2705261e0058017002a00444c38d05255f224c43e86f1057a446a922d383248a498a80ed4c9133d20ee80f8523117e045493082b12ada23fc16c813927924f044d4901d0a621cbcb5280ed057a20ec4918335265140762a68549135223fc4db86530f62189480e5261856225c280fc2b1117e25c42a78543056222fc08a87b324c21b84ab692af279226d480f899ea55f04e445f493b8d4e124449d526185622184158956d08d64f0c80c81392791491e393852907964c4a921c0ed2add484e04d9140822b22fc08a9083827225ea08ac8bf027204526f9cf191eca071480042d783523c3a08ac8bf056226bc08a8989292e119c4da872705b6042484188d1105237cc491830905ad37ce2339497136a0b6c841854d002a06ec6f950838a3a1c9c1ae8361231e1d0c35885f12106267a6f9c8d1219e531c4db81330c86240c19a809b0439218628f94aa822b0ac447f88bf135e04cc481844107960e2c2a680150a92004416c810901da04546f9886111c610a4a63807f136e04bc19a81bd124605bc6ad4df38fc221546f9411581da0f2c1c58071022a484443085a725c242144cf4df38a36110408e904b01920d9407b84d7133d356e22083cb0716498c6f9842892e304e44d748bf92ce22fc15888ff12e2356c28892129ab7111c6ad521392de25cc8e3c6ef0e52133c8ccc31f11bd25c6158896f099e22fc48688ff12e225a42258511233125c667489711ab752d44a94971921a25bc2238d5b12e24fc4740c8931c8721f492d4d5b8a8615241d085cf121a25bc2cf801122da05b4721891c917f0ac44b788ff12ce356c45f4df383fe07dc0fe8ea49ab70d749838953088e133c6f9888f1ab6433c85889729be7144429b4d5b86ba4c1c4a9800311f203b42a48011111e224442f90c31ab625c48b6891d02de37ca6adc50f1ab537ce1c594970f32255492194bf03fe07dc75c4d5ba2a2463c49786b10ef6258245fc2b112de40b445f88ff0562259c4b4844b238e37cc4b848bf91fe0ac445f854d12de25a44b384cf06ba15244b986531d021894ab68d5b12a5471e4b4896f099e143c872d62f0a6d37ce47f82b1117e25bc87284af21ae53448e348bf92ce25a4225896f1be6133c1ae969b0f621ecc39790e509ae136c4b089530a1634141c5888f1122224c44a885f0fc2213c45a83b128f6148c9578101205a03d406482e3023a01c405588bf013618a448e50e5a07e40b600188f8a0371cbcb524f8d821640b2740c8ff0562197c4b3844b0a9a25bc2a489730ca61ec439486252426406c4748465112e4e1c4aa48d38e82430c4694df38b261664a4f89529707131c8fc4b099b76240a570ce81273a094c12e8df293331ea4b5d4997adba397c72681c31ae1265619f835284df3ef44ca826f2c9526567de82652c9524ce18e831f121524c63d4926088e71e7c73942b1a1ca266447f8995056211cc49896771f1a2e0a498c3570f4a1ea43cf89bb137a265c18f9251026a238c482913b043258f44924473a1ca266447f899505620d74239893115c21ea47c68b091266269cb1a813512012c26005854302a62c2449e9635026a23c2584c549002205b400b854f049208e4923891716125852923c4dd2c6a0cc409a80170a9e09244768ebb11dd2b8657089bc926311cc872899909ba491c49894a3207e2e0a923c8ff12b6439418286f30e521334aba493186ba25e49988933126111ce872830511fe265415892470e521bcc3b884c708f2256c26e88ff001611cc00b8015207e03f407a811309760384ae794a90a4a52b409a88fb2aeb111c46f5247a1ca23fc4ca82b109ba40fca4084790016005c07a80e10f3e52941468358a2c704d447d50e591fe265415889990a9e005c2a4801113521ea41ac8f8d049205b48728d2711fe2654158899913521ea4b3c5137a2d603f2872c9130016150c49c81532d8d3e363d484dd248e49824adc5110a3a145c4ad49999f1a14444cc4f8da26e43944db4999a26e3e34468888f0cbe23fc4ca82b12232458ca56886f133252f609a88fd121252ee1739320a2c72b844c151379f1a234444788ff132a0ac489b85112162112c682862522324fac1e5865f026a48748b194ad10de2664520516386ba25e49fc8980a26f4cc449c95cf136a147490e4f8da19e3e3487290b1136d439647f89950562197c5704f8da5a6197c47f899505622b8409a967712152b863cf94a5226e1cbc07a8359051a0c024cec30106b1264622589911386265c08482e72c0a4c8424a904c933745ac640499986ba002c2a6854327f21854a5b84a195c203d2158c35d12ce) (ReplayFast.packedGroup 6 0x85465142818502031483b437d8a3e0df20b9c98102e6398c0bf8e9482e705e40b98f7293033b54759818b1c8125e604d962492ef25dc4bc8eb5032a064c689497992ee343475681971d8525de4bb897902fa05fc69a497992ee348c0c28f4c92ef05ec0c181811a511f760a7814d0a7e1f72096d625036a0444096497594a2297c3588a5c92b7289c50f86b11449250e2a091c8928319440768335014a598c09884bd23c1249e2638872924b038400c80ef2109246e5948ebb158d0ac64ba89b4822b045415888ff826a2522158c115056225221a2c8ff068a0d347b448ff9e9e0d1c7e042b192f214cc1588701022a153c2a4892501da249c48d894109b653b437f811505621c0429989271236250426d900f09ee03b447f9637129e52ac4a394a31296112c8d391b8924f1bc4158491b822a23b448d82b111fe111c07684cf0e02144429b9685111e22444a8885f0b4e430c199963723b204bc4a784f700fe52aca01894709d2449a492c115124d23e631883170ef1107e20f890289430bbc86343bd8c4a1de2158c2b1022a2522158c2b1124a0ef408a897712a10ef615888f9124a250c09c88ff022a1dc4221835d0016153400b8549127e260c4ad94a127f2573c3d28947125a26044a083bd01c2194c25049838c4a18c44a58999123526060679680928704544a14979822a23ca492c1151249256e28683cb27d6416c3b9888f093214da49dc50d07961c949f648f991f20ac2499c6f3125124ae31286f30ee524a6312921a91f3045447c8927827224fa47cc95b295a23fc08a894111f225444bb8925826a23ca47cc6f3026a5a1447988ed123512860678e36883f04e447c42b1929a0456158841f124a26e44d78115094224a4483963713821ca447f88ed124e144491283232a7a23a44c68897295a4fd44bf49299c9e1282492c4a1022a36ec08a84a1083e0ac447f89070a6658dc4e0872901da26bc492956f063e136c26b897f134624a413b91c5292e2632494c35d2932521c4c680771b811286158841f022a23fc25089b9135e24a426b94ab09de13dc09a900f120d24a64df892505ce1474084872706ba0d844d1846d098e3414746888f1122263441490c30e8617c409a890711da119c493840b2c7613dc18291d8924b111ca51897e89430ac420f89bf05ce147408488ff094221844d7898d2642491c46d84950c23225c9c144a18562107c47f89af137e14744d184c70857112c872441f91fe107c3088511099e112c29b888f219e249444890c3056210ac25089c31322463c4308986894310ac20f88ff022a18442508511099e112c29b88912186223c42f854d0a9e15242a194bd01da23b4199812f00fe48744c793271251128628884cf089614dc44890c3111e217c2a6854f0a92150ca568135243a2604484838b01da23b41998929025e18a4927442b91fe045420f86110a22133c2258537111e433c4928015002210ac26d94ad279602ac81f80a7026a5424485442b926623fc08a84a1083e184428884cf089614dc44790cf124a11ac291891f0856260a48fc531123d10ae20f88ff0a22045425084cf0c22112c29b859907160ac4ab6888f219e249444a88b510be15342a48653085623b4a40442b8a9a00540de8f7b125619dc21581ed1e5524ce08a88ff0942107c3088511099e112c29b888f219e2494158854d0a925234ab689330b3240643cd81350ca6242c80b80ed26563dea499d48d132658dc8b149258e52487a308c41f0a2223fc08a84a1099e184449288e9112e14dc9fa843f2935249609a890501da58dc4de86ef2cda2492308c4a111fe107c4dd89330c22262a492d32b124924ce3938109099e0d74a998e8d112211b486189a1278e24ec8c74611894226ec1738727083e0ac443089a124a642fa20fc4a1022a0ac447f85291352042449989b50e4e14741738979136e37ac3148923066218444cf846d09961ac48e1918f019223448618833083e1bc446987d72b4a4f22308c9b5135215342a188612956262430884f7248e17dc8ec8ceb063a240a6f5c933136a0b9c28e8727021212844d482b111fe14a46f5899f10c22624222957d2d9137ae49989b512f7494c8e14979936a14a4915913111c6262486188610e8225d6358899e9267128408a8975136e24cc4cf86df266224e24bac9a911fe153400a854900221e6cb1b95091206195c49180a70c5202146f549338a2e11b4084854d094226a408a82b111fe14a42a48653136e1ca4312921f11c6169c43d916f079624e44c482f9295a55b49e482e31ff1247eb1b901a922f1bbc64d48ed81da4caa250c97b022a23fc47684a1122e1bbca404917a946520428884cf0e5204d447d84471266237a250c11501da4cac29982b112f623b4ab784d70de223fc15894a3022a25ec28888ed0942245c4c1891f12f20c6c64d8865087e25d49628980922f00442a4816f2946111c80f8c9b134e245c07a92bf01920a248dc91451385245e2a485430b9e245a80fc4cf125640763949198922f326c48b8159057e167c7614c9b899e1ca4a8c44a180161282476c3910f4215242a1801106b25a3c0b79623026a153400a81bb11de23b40d4897c92f70454a5182b111fe25ec1c584d1203a407c4db87a12d1e240c07386f111fe14a400a8011014e248c042938b0fde326c424501fa03a)) (q (ReplayFast.packedGroup 6 0x1cdc282879d172204d450291d909ba57ec4a280ed0f122a3cb568ae3025205649528ecd1d4e07bc757435591fe14141aa8bc1026a3f1c508435587be1bdc1aa87a10e6a25244468cc687bf0d5407f90ad17861acc17a851d0a0a140439184f51f8e283c29681031f162edc23680cf22de21ac43a90b710661fa446b811d0e8a01c41ef85f1225a2ea27c5c5051f8e13d4507810312921cd439784d71176032437882b901ce3e2c5768327218a04943f687ef102a207c13d915f0566050454b815703394316280807f010a55ec5d74f8b8f421cdc27a83311f150d5607f90ad06aa43127c5c6430f0e4d921aac13506aa1cd44798f8aa15b141486d48ff858242b447f8b33218e58d44f750c78d8223fe16090c721e2431c47f90c7026a42b439a8737296259bc3a3945d15da2a5c15b919ea18f42b416090c7172258d450750c781fe0bd407f90ad0a3a1c8c86390ff11e65294a5886a72bee1d04ae68a06a1ff58d485650c7858259dc50250ad81fe14741608723218e2e5459986b305ea1d0446b887d215a2e42878c1351721431e28290c721b72cf47e3813513dd431e07f851d0e6a1cbc282872309ea0bd48628fc71786252450786b302061d0446d88d70fce45dc40b887d22de56645db8a971176032406a80db023a01c4055892526c60ae400692bf028209ea862c5051f8e431417a851d0e461d04359944aa18b235c43e944b215b133caf14f8b911a52c27c2c82911a2579a75ec31d021658ea6f1d0c32a25246e39a824286ab1e7c199872f06a91e1eaf290f0879b08e415c8f8481ff141448d8fc7218e0b043978b9705be0bf448d80ed079a1cd439b872309fa14c412182391f2e3e2c1828787066a03fc5828de3105a3af440f858f055a137415c8c149f17431448dd0c705821cbc7c58c0b0e5e1c8c48d879f21b5246e39a87370e5e1c8c12190db178a26d4a5884dd2cde1d1c48d4f8ba18e0b0439a872f026a289c7c5877f0f0e0cc4121872f142a08e44f587350e6e43fc53490ad09ba3aec4ec50ff85723e3a7c5d0c70e5e04d450a82c1144e14441e6873508e629a4121823905723e2c7c750f18d1e43962b5856921cd3e2e39786f10e6a090c3d08a651f163cdc334866b16dd437e09a8a14879b1e241e6877d06ad436e5e28a5f18de0b7c89f43cd8f120b043978505079a476451343cd85821cbc1e650cdacca480487850c78e5e141486690c723b22802866c72f05822d541998a01218f1cbc857c13516f50b0639782c1215e04e45bd50af8a0a431c857877f23b142be397834105fa0b0417790af218e04e456f8b3d066a0c1c7f050c78582431a857c2c105de1cbc1a082fd218e14148ec80ed061e42bc0f487370a0a1dfc8018129254a3c640f78f64a18f04e409989fa9f2304e44fd458f8b1e2642217c239152d0bae3bf900485831cbc1a082fd1f22431c866842f0e6a141412182eb0e6e1c8c09c82c123b21e2419a8b2717864e8c15a91211f2e378cb5342c185d60b0486d8342a1bb14148ec90db8efe3efa868c13302722972866d677085f04e40998a0f1f221cbc1a082fd05d61cd412190dd04721dfc7cd439f885e0e7a45dc4d71175431e182872f06820bf41a150c58a0a4762856c90914d21d1c6634f919f2242b2857c7890efa3f82856c72f210507f60fe82d0a10704e40998a5ea0b715cc9b34f919f221cbc09c8bc49f2304e439a82430e5e0ba41a082fd04721cdc3978723056a0c1c8908f91105a1e2419a881f1f2e0ab45948de383fe07ec6f192a51de9407e414883485b70ad416d8f8384723e0a80dc20b2c4938a6795803f1c5140660bf85a2a02f1634104816b001a196a014c3a10051403e108943e9f7b46c400c4fab88064f827bdd0a31e55168e2bf960a82f3156c0bc857f0b453cae0f990ae8ff70eac3fd4ec3896e12a407e4eb5807a014a74ac02d2a9139ce254953e9c9f1604a0f8635900218d2720c1c11b7135760ed81c51b021dbc6ae4e29a8aa1ffa6c8ce291c8235ec0e78d909c8307940e88ee09c53366c77581cd1ebd1bae375948503863c126cfc6eb1e9d35d66ba81d503ba070c7294d759ace35d40df8d869acf07140eb8d66995307540ee8caa911309a47d544bd89b64312137c4bd0f1610d2132c88904ca32a46fa82691c51096612c964b1f79096612c826e84cb2224654826104ca37e256dcd9f1b29248e56d89231cb6070c724492383aa072476f491d8a1e133c868921491df248c4778139123923be72088ef026a248a720c115013a09dcaff4e37acb25942689cd132ba91fee01187fa8d5f008c3574deba92e46726e0c01d28713536232961a9a6b525c86d42718abe09c2694c6f72c912e0e15c92828a1b14345c14b2f8c362cba31cc5dd2d450f5e1eb863880531584014461b84fa186a5c0c5111701348e9508114918f147c4634d13a9060452686d489022933ae18e95ca82431104090459589961652651c2c51a99270e294957c9347135c94e437faabe0dfa4d0c4cb247d266629192968c9f266432749198cee4f74682464f8f3e1bdcb2494b109ba39cc48c8651022a193a48cc9192551266619896351327277409a8ade93234b9c0b7804b21591be637c8589198d263e3d490cc931b03b49f483c6931704d45be4987ad7a5a524c1c33904ee0cfa4c0c031070e101c9b6929a842b) (q (ReplayFast.packedGroup 6 0x143c13c879f13ae133c7cb89cd2bce58ec46d89c508fb225ca6285370896273a13cc357066209e214bc04313a604e44e589c9021211f414b88d088fb010c4e981391396272439d918f0d4e11f47a98937138e13748c1857da662276a23ed18f0d4e04e44e581090e4e15f447190b113b65294a97968f13ae0c144e2847d2c7620c443a457d8272272c8c786a70a1e1c9c1738743021244ec2d3847d122a1ea41ab947f06b20c1445e8fcd05a2072c0e28e6a88fb449c02a89d0852f20a486790b113b654bcb47830504f358ec4e24043823e504439d811f04f204d45628f53121e244402180551579017e26b829680871bc4173851d063a042c39380e70a5a11b426586b12386463c469914f019a032c46888db047a1fac414928f10ee45dc9c582d10bb6017c021857d08fa156429d4279823e50448628279130e04d456493311509261e18e8727026a2b2437987451586478c4718913a18654da3a2c7a92cf21ea4693835884f304d4a5286a70f3e34a418e8727122659bc53a8745150a03fc8909255105e1fcc9c580851572191c3628abd019e09e23a2c9132cde29d4a5286a705ce0c7439381030a3a22ac561963b0bf220a44688744852f0a544c38296a18b04d40998aa89ea73d4c8628cd71706504a7a9cf531509431609a89c69ea72b1ca9c89d2926f24dc4eb4ae989b64742573d623033a15b40d14ae588ce09dcb0e461f886a10dc30e807f0c3e10b2350c2430e421a84a3f41739dd609dc47783c702e62b9c576837515ca59dc7a98af094df01ec22d89a1813a02b20b9c27702e62ba404e95fe82e709dc4778173131a2baa0b9c9a115da110c1e583db14de2b540b9887d218929be4d083cb07b629bc862c86315da09dc07696ab025e4cf45724a6fa16e59dc8b78af082e709dc0b9969315e105ce13b88ef078e42f4b548aed098e29bc92d918d15ca164c234817320f60f0285ec00521892686576827711de0f1c0028aef217a2bac263967715e254cc449887d29ce26845378ad5218b051c95f50bd91de09dc4c64f5382722b8c477813513be09dc076898d078e04bc575809d01ea2ba406480d9088e1ef456a4eeb84ee4762751cd751cce3bac0e48d9a9c9b248c9cb8d9e9b533c047e081d11b5138de12782531d4510be2178a849b87596471b831b064e28126b8cdc31ea639340e88d709ea7078c0e58d829b87370c74881c91e393d0e8148d2e9cd33d4c85e8f43049e39a285ec26904a639627a9cf531cb6097479b50ad8e8e1afa828d05125c13e2e26e919699d70a14a954ccf8a7a514a4cec1351431249e36186a49237045432b935b0ca5205e2b9876e8e6b1cd439b90e326c90d5639a873721b24d9207fc0ff00921e84397899c858354048c740ff809203fc1aa87350e46333c49382c1294a1a9c121881724a609e245dc45b0869205e26e94b10f3e14147e387350e6e240c3a3966f13a63aec4f2427985ce042428e8239063a0b3c416882f1052205c3f388d104f204740f18744858303fc1aa8049199e249c16084f50a0a3f1c39a872f0e46090c48d88bb01920b9c084851d19d64e8c52e831d059e20a4468921c99d71474359915111ae205c15c90bc92371b9448d86b9019e470c17393a306023e6248dcc57267e2942160c5051f8e0b044d487350e6e1e7ca5884dd0e8e59bc48d8ac31d762c92493cccf0a0a01247e3835501fe1cd439b8135124e24145c18a630f3e52c426e87472cde246c4ea8ebb13cd249e07f83550092333c09a85051f8e1cd43978ceb0e46249c1218b8314aa08e4173851d1f164136b218a329f17351c51f83010c2e17dc7ca4ceb81fe0d540248ccf0e461e7ca5286a7231e234441494b32241333e07f835500923e2c6758cce9f2f1144826932099d71e7c3be85051f8e33aa7c9c13513e533ae28e8501026a27f44ff84cf19d6446429b89f3087e112c93c89f699d758bc4fe4ccf809214147e389fb06aa0c740248f8b0f3e13d42828fc713f61df466780ff06aa0b9c084851d0e6e1cbc39184fd0a622de45bb86f1060248742fc88d11fba20a48d692012c763f6c7ef8adf0e0633aa7c5cccf06ae0122667c0ff06aa01242828fc705ce1cdc397877f0662333c09a89dd060206dca8d4ccf81fe0d54024877f06620b9c39b872f060206dc9d48f1891ff2ddc175c13513f90b06634933f14b5012607f835505821cd4397850505fa012417588ff0efe090c98c8ccf23b22882667c77f05ce08e498c877d1f2e333c3ce81090a3a1cdc39785050a021c8c49391d91446287c7c58f93215a286488c889121861d0c3328f38a15b351c22f8a1b248e28727c5ca23087e114c2288a19219a286a47fc2eb0e5e0bf407f835505ce1cd411c878984863e6a175c049058259dcafe404985d613d439787351176036c06a84d729561e2407f835505820124a168b8310cf000c51040498a0a140427e84f501da4764094886700924732175c7890e5e0bf407f835505ce0b0428287232ca61b94175942d0006287c51080cf217d223609a8a248f130b0439787892ca61b9439782fd01fe0d5417382c10a0a57f4175c2eb23b11e26160892f0e6a1cbc28284f51176035406d95fd07bf03b490291cc86ab0b041aa80ff07be1cbc17e8b9116662e5417a8135140a0ae486e43df81fe0b041aa8b3305ea23fc5c9872f05fa) (ReplayFast.packedGroup 6 0x367a07bc0f905460be40a281092a12262c6cf82a305f203e407b85230a423ccc2468f069b3f051415182f913f60c9439482d30eaa0d443d2875916f24834471913b05a2069c6ea885d15ce436c7048e5f0e06367a704cf1b1ecd37567488e0881f30a8c17c8dd5131639fc17c82a31baa262c0a287290a2204d408482d301f21e944ff86ef099e21c49f388df13263a8c225955513ed375615182f9028a54244c98dc783520894a84939f0f363bc41f7d4651b8d03e60a290b1028a1ca4288813505460be408482d311c623a43f0913b112e58f4168911913263a8c07a9555019235d49c8811d089627d40e195d081ef0be415183ef127227ec0a2810905a603e46a384db1a9a11940598f332b0a02d4073831d00fe018428b8071024a00643f680eb0fc203dc137c0c9023903e615182f907de197c751826f131603e40388357016a116c6ba86251baa02ac573901b0422264c9d49667044a3bb26eac2f906ae2a14117885d0392371e80d80aa90bb3f3407a426f85460be44fd8145273e54244c993a901ce3e346ba83d108b609bc9a890d70e321684573897d150903e617c82a307de3a8c42e843f089235d41ab80f90162027c19f40f985460be41e8935100f624e403c801901d605144fd898b064a0b4c1ab90851e66145c07c903d16f103e64c58109241a1bbc47188710fc2264c08e92ef019212b407c485d828a0a8c17c89fb13160c9449c810905a6217403c807b1b8e2de490688e30fc203d40648925023a035428b8f329b8f24e426e80fd01ea03ac492485d90ba116c6e6485d828a0a8c17c89fb13160c946ba86250cbe371c6ea8659042e02aa1f7c2a305f221741f7848d891a3bec79985fb1d4601dc1f58857216e15d692992e0891b117c8bd43eb889e0d941f543ef85f20a8c77d85fb00ee14bc0a2810905a611c426b83ef132606a411281e7100a1f9c9c880c9221243cc246874d0ebe431c6c3902923f50fbe26b85fb00ee146c0a2810905f20b4c04f857521e6485c064836327221f9442c83ef07d60f24228844f24122d6a2bac09f08e214bc3a685751e8602aa2bac4d7091a027caaa85750155217615182f91df60a8c17c8d75028a0424169851b10b93cce4fc813516d93c1e28b814502120a8c17c82d31aea3bec42ec44500ee17ec1e583ed10ba1fa477ed2532721262e4c58a029df727d409a8b629d473e4c5ad4d7596ce04d44fb493d8de621c2360c09d2a4d072e6ba81ca854758dc0a282f905461b02496c1090dde21c2151c27703520d44076832f166e3bc478482d3125a388c77e82a3127a011ca1f8c7f02de14f4b104ddf821221c249ec277035203b40948ddf0202044408781f710e23ccc49e871901ea00144924b37836a58940368128925b06a47848ef11d560a7c0f881f31dfa377c79982430a8e152c04e865c8d8303b4097892d0d8121c639481a9064621c4959492d813a0452360c0ed0256140c27b812f268e0be41e3898d013a21bc07a9395006a0d5c3d38759016a104c235414585f224b436089ef2c6e2d1459e851111da03b456a8ea316821bbc77d812b025e0f1c4c6807f013a2cec59c96850c622cd40a2837508862cda77dc6ef11da2b54182886f166a5a1459c809d2b6e02cc59f843f044a45ca751c2f90d8259dc4f746c185f21b0273fc31f065627ba702c521221e426490b4e0183ba3b726ffcdff1c023c1c12f8ef29bff37fc70282511df537fe13582531bfd36267778d8903ba3cba6afcd5f038607447074d5f9abe07146b14e5f9e9207140e193b89b3f3db40e18d9e9b8b1dbc2a090229b3f3db46e281c526c2402a375c6eb1b3d38669cb90a90fba386272bcf3b038a393272ad09921cd39367ce8fc104a6402a70cc6eb1c9935ee06281129ad306fc0ea8d8a839339ac77881c91b41072e75181cb03c659520e5cd69039635ea704ce571cbd37de7a7949303c645940da4daba92636aa6bbcd7703863952450c009018a2282668c28719a136ae72481c51cfd336e6f681c51bed334681180bf0d464e542908764996f38e45704c859c1232dc642421f83ae4ff470c821e9977075c6d1824f1b5532de65b81d719a2093c66d4cb79976093c65b4e09a8be382465681dd1941382612781e319a1381e2e381a484b7449c7038e0904b63cda703c267049e381a893ce5b27fe37ba72bcf6903963b8a71cc007274138966bc8e6b0386395a65cc1dd197137ee0ee8e7e84e738e4139826904d637ea139ce2504e63a0a891c53f0a82476c0dd50ff83520c8c9d550098ada1dba79dcf3b1e911b3e36186cf0b86581a748d0091d2206fc78e5009838a4d3278dd009038a3c6a878c5772139431e83c81b7036a1b9c03690c699e733cc0da4e799e923f040eb8e789e773db41298f3aa1bb3e0478481bf038a070c7418fd326c236ba86dc19b2215433612182410a96004c0dd50c788e2141a862c1cb1c1d3e16a488ede9bdb380c6fe81d71bd93d4e9d881d703aa374a4e7c31f10c9273629e920e930f003c0609298926f00cc07a4911a07e03d426b80e0921f010ca0a45db8dee1e3a23ec6f701fe1e3a14bd0b105ce591213cc2b92245010e02189d30272272414b847d04f2276a23ecb1313a909e64ea82e702123e144e589d50a1e09e4182831b06ae27143cf89d7099e579c7cb88db08fa273213cc9cb13aa)))) (q (q (ReplayFast.packedGroup 6 0x1a0e34193d903a607646bc46839b7e3a3c0ea8f648b57191408a9478894f129c6618c8b039a32ba253c4a71966076464344a78386070464a448b9b22122c25381c31c81129e2458f1303b2361a245c1db03ba07146c042af8026002403e42a399b637ba12bc1f11d4d052e238967a828b118421b4121819e1f648b740f9825a0be416981450546052c394810901ee122c192813501f22de4377812115be58f4417913b0fce238c216966d0c3a2d9c23086930c1a3bf477d412182960be4245813501ee04b415180f916f21bbc295835701ce095c09084c509ae136c5b68b5b055e16ac30686991df61a54253864516cd16ae349821701650abe23384611df6129c6ba4257891604d417c80f7025a039c0a582a301f22de4377814502121ca429585450c7e095c34786930b5a16ac2338461150a21745ad8efb1aea0afc268851b00ee0e2c1e5863b1102154c64642578c7e0be43af874f0c1a3bec12b869522f616b42c4858716b62a1442e8e7b0882208c5b342579df611a42308b5b134635d426884a716d9048607b812d02960be42458135054603e45bc86ef028a0c946dd872902421a0c30491a12c4211d4542885d055e122444282568d0749c477d95ad0d2e1a3c5ad84610c3a35d4b68842c8243122c09a82f901ee04b41ab80e702960a8c07c8b790dde36ec29586990242085c109820d0d0602c457390a9150a0afc31dcdab1d21048617c83570d322de409086930c7611a42688b5a8d331834304868922f6173c5738211016518ee349846708d2118477d8b5b1aea129c799852121ca46948aa412186ae0be45bc853f0e66180c349846708d2118477d8b5b0b9e35d426880f515ce03f42538211096e12ec79980ab0a423d0a07cc2f9026a36ec3b8835701f25adc3eb8b6d08da0cfc379863b0d261a3c233846908c2164c77d8b5b1aea0d942648120891703dc09682f90546052c4fd94b309162304447835711e21dc419f869913fe03e4b5b89f9098e1e2a3ebc4dd2d7e40aca85947e8f17144429b843f0d26263c32289f327ea35d234cc3570ee20cfc17c89fb0a22133c29b843f0d3249c430685930d2646341098ae7138d1a664fd8efb2d5611344f9448ba19e20a407b82f9054627ec28888f1028a04240a587290a5604b416982d1034e48344ff84dd2d7e5adc4fc86f308da10b4419861d0792122c8d280f90bde40aca85871a81f31d8c3af926481ef0be415188ff028a0a8c0a5877101f203dc0f4833f1e3503de17c80f715bd193e9cf95090e5e14c417c80f515ce2214a0090d71392163a0a5c14b273e542439782a3028a04b417c82ab24aa1bdc2d0864f03523b0ca5294b109ba1d7c83a89910d322b9c878878b04424e9475281751f091e2e4e3813515090aae09682ab110a435a155c2f912fa0a8c4fd80f913fa54244ee83ef028a06a432089f710c627cc223878b0fae3c0c15582a11d52388c77b4863a68245fc98f94228faf0be44be82a313f603e44fe864113ee1874a8489dd07de27fc2678527028a06a49bf939f060a111c1c5878b196a1f5c424913b10c63a74b1e478b85f225f415189fb01f227f432089f70c6e18f49cf878b025a0fbc4ff88f10e5e4aac233869922aa3bec03891eb13f125f69cf95090e5e0a8c0a2812d05f2264c09a81a907de25f407a8ae7110a500486b80fd13931c6426b898b801e0014070497d950a1bf44be4699825a072c42e8ae70156221434c90d687df54241f7939e85d75194055414b85460be44c5412d85f21e6c096814b023e262c0a58135029604b43a587590f361e941a887a70eaa1d6c17c82d318e226dc63682eb1382316c26b8e05242e43cc0e5803501aa249403580aa93834ce45e342eb820601c466a89b708e2135c70290f323ea035449280652052018403c8dd5188a048c2fd8c9885930194a37414b825a1d643cd87a506a21e9c3aa875b05f20bac4e4814b13820b2266acc5b137b033c28b948f22dd052e0a589bd0591052e15c814a859303b40978979078e03d401680330395052e076814b01fa135c26d8bbf174a16641b9414b81da04bc9a3814b265625e46fb82c90dd5052e076812f268e052c4bc8daa829738640a58ae6939329ac50b823905724ce452c84d71c0a43cc84a848d9e6e39b40eb8f8885d704b43cd82f90546280a096c12d028a0424175412d8e961d643d287a70eaa1d6c17c812d26620d44246813517851236169848d13920cac15c8e791f82397c66a8cd32c563c049d786651f85272609a8bc0825b04b43d389c9266228424e4c12d266227226cfc45316dd27263d2875505f2284c79d82b9141e395c4e487dd1b3d395e86688f301ea2b9c064855d25ca02ac50680651cae03544924f3b8f4a284c507875905f23cec07a80c925ca0ae4506882b1b553cee17c8a0f0f4a284c3aa80f5019242549728e691056283278dc32321fe089431385a11ed504b63ac87a506a21e9c3aa82f9266204b2726c0a101e504b6b659347025a05cc19482411e76393411281c517920ae47804f07822a0f1a488c02d01e9052e86d891102965882751d325014a045449b80a09d233e1472d448d82160c942464e57805a00bc57042c98592396c12385412139367e0a1822f1cb520ae26b8e04891b1ca4246882b2419123616882cf046e395a175c2a30f4e0be46cf82eb01f2) (ReplayFast.packedGroup 6 0x278c18288ff1aea295a47fc135120259bc3cf947d24ae1a842d08e188a271e84b1985130f420424288813514aa119c2178d1314ae278c39382e717063ccc1ac8cf9105e20a43f388d101ea1d0c06482890be2047447f80710395144e69a963509ba04d448088ad1bed03de51d894701ee144c52c80ed0212144447690c1187a318463284cf0de230d429b889111261f8443e94e7158203d482a80c9184a446c15c8b75217a034c4d3809529f530d6630843f089630d46254c3d91da03b42888a7b099e42c447488970a6e10fc61a886f183930d686083d1013a4d44691812916e7043c537801894f71ca42888c5d063e1bcc9f3886f1845296651d8511026a294c52a8a59099e1bbc61a8729063e4f9c4f18c3d11bd26969b180b28a27251c2178dab1476144453d88ed0a262c8cadb831b189621bc61293f5111e20a4b1e4513885e119c0848511063e4cc485888e30fc244ec86180f5019226941738512934b03b486089a516e602cc06c80d3236529ee09a8dab0212144452b8a59063e42c417388e30fc244ec86182d10e86263e53d80f481ef03dc4c796771c45269e4d380189c4704d42888a5714a62964587cb0f216103de4c7852309ba59dc09a8a590e5204d44808a530f4a144418f93310de63ccc07b93e70da6474c517498f826a3f441699693085e36ac2889677060a119c19f8a5914ae58049288a4511c623a486188970e864fd42f8898f145d3866a8481351e66278c52981a9044a08e476e4df786023f426f7c33f2d2536ee91292b30dde31726d5c7290e4e319a6c8c3230e5259cc9054d8785ce0b646014d75a43a4a04b1d4d6b86361b7691287292ce512d634e86cb0dba1cbc29894970c1a148c6f594c121b212d4899833707a6574c28381110369352604e95b299f30c6cb1e4a838c1a52da4a3ca83128d322e07f924c950704d450688ed15052e762339190928f28ec4a38a82967703b46a49696928f04d45068aeb0a22322c5dc8c8d1776133c5ce8537111e224c867887d099e251c4708bbf2c6e2ef4af18b3b19a3570c9c24b9d88a6112c5ce9117175932362889635177e23844748897223221bc5ce4c8b826a28346458bbb15d632341c88bbe991b1bc4288886f2b6e2e74b428bac991704d4b3b8a0c987b28bc22591071489028e29186d3014530ee2b685770e3930e62299172986f118cac74c35899e1bcc48083290c4e4bd421f8453089628bc5228c3389b659ac1ec938c983704d452c4be7826a295a5d3c13514a52d5637b8794957f01e48c44a8382722e3a51dca83187a2d5461c86ef186a133c2888abf147603b45d38729063e237c21f90551836111c059809d18652d5655f967714752a0e5418a3b157f04d461a4a83986a2a0c09c8be695072e9cb1b8c3b186a143c07696330f4203f461b84db2c86306a540c211214d1cf639286f301ce0cac86488e311ca430c40f873d0e8655749a249938bf655024b8c0db1249248e49182ef05b22d0a491cb3305ce2d52444d35107a2336a443c6410f1702742308439110e140cb0146ff855e4e5234dc6f116dd193e5428a81089a2a0a0e3c9710c9e071c645464f991a3a1a301c69b0dfd10be8a2842f132603d43d392712012183489481cb19a2391c74a80f908ce1e2c34994970a4636ac1ab863b04a64ed4166840b20820f4c3eb8abf0c9e2b9a217c0f51b561e9c894860306ae248c07c8cf91b0e3644476842f0b9e35d236dc6db1ad6075c44446db849e094c9d945cf80ca34ba217d095039618ec7239499055e00b49ca91fd04a610bcb5b821b276a12242c186db0b9d36463d3912901ea180c1ab89231b22072c1578d2f272a135ca74903f067d36463d3860312460d5ca328d749b0f361c6bb8cdb02cd361e10982050d1e072c66d944899f31e9c89480f50c06248c1ab8ae7034a16242dc8d7529320abc697939519f246940328067042617bc8aa4d758156406c0e54cf999b605ba491c7a706ae180c07a912920121dbc42e8033204e1a5c347853d15ce5524230864f8426193c32e42699b0e3e3c73a82691f5d180e07a87a72252180c67c8dab0e9e268c71c8d2f0376554c07c8d75124535ae6b58e5903ba39c2217cd91085d2afe29185cf157e15a49a94dab81ea4d04b5587a7225201ec6a380e101d641526c8c23919ad361e71b8e8304ba3f526bad0951aea36069cd93989af3248c6bacd751cd135dea1f80aa9aeb093c1298d769a6f04540a2852f013a5a92684c17f0b4707c484985a299b70014006807c8aff00fc2bf933699ab34940e38d14996b008cb50414586c20512659cee91b3207347ae4caf9eb236540e68ee49933070c0ec8f10992b325478c81d91b1532560e181c11b7d19363268e831cd6064c684464d8c9a34dc0c38d2c8c9b06343264c8d92e207047314c8b9e1e06fc7ad4c87aa4a321cac68f64990f4bb40e08e6a886b0d7c1b084350229272672589c9190e07040ed8e52990f399c0e78e449393392c98181e129e9271e03280b70bd61daa4c9c7a708ce183483c86932776025a4bec06b016123fe3498863a61a4eec0584823aa6a58243b547d98fb239dc77f81bf1e8d1f663ec8edf03a639223ecc1c70382396a3c5c6930b061a5a364c5210e621b243b446999c7638f40e08e3e8d2b1a5475381bf1d5d1a560e981c71d4905161af81450229)) (q (ReplayFast.packedGroup 6 0x2edc2288831177e24ec5d6890104ee21dc57549018c4e323448e8bba90632edc076963506662eec09784cf2706223c42f861180fe4cac04e8173264e2eb21f7c3ef043a0aac51d88312cee42c453d88e9099e1842418c72901da4cac41843ef855628ec1f7821d2c6e316c22880ed2656200c59143ef843a0aac51d851b07de58d44378c6705ce2b021f7c21d055628ec1f789010666319c5868c64920303b499581090a362cdc4808b0d14a50fbe62d8c57133e4e14ae183ee843b28345418a45043a0aac51d851b14ae29442288a5116424b6cae7933113f12c868e38a5094af291410e813512be0aac51d8a5718ae573c9988b6c94af146ca8a88e311d21f843f9938b00fe57c2522ca0d150608741558a3b148a0a5c52b4a45843a0aac51d8135052e316210eca83141a08741558a3b148a29444f18b1f88a2200a52cc59b0d35291658f8a45043a257c09a82ab14762c849cf8305133e039c9148c4714b2200e03b82e30bf606a411281e710062014414885b24ea33e252cc2ab147610fc6198a58964304d458d4a45950608745224b1f826a316a586c2e7099e3e5a522c95f055628ec522813514ae278c572c31b2a2d291662c8b1b15b2545a10ec21d2a1211ce60d8c5a843b2a9c1558a452aaa027c4af8a3b1506146c1738a0d0e4e2b041988651043a11cc0d3932111a2236c414889705a22b647cb94eb099e308a56cc31d14a12b0662d8c252b9a4c8252cc451089e307a522ca59188e04d45224a5994b22a9e5f38c5894b3257c51d8a8314b2146c1738a0d079617dc990924711a2236c24e885f10b64522541d3bf176d2966221844518a928365d38c5492c31bdc9fb923092bf040c0848a0c92bb1bcc1bb450189e614043b4494780ee564a456c2e71f2d19de26e8bb7133e59bc45695fb163619dc5b644e782161ca4192861e85570aac1ed8075176d106e22d80b08557139c15583db00ea315462d810908360d643d387a918b2315c17386ef128e2944438827706a5251e1ac87a918ae1bbc3d38c590a3a0b9c3948109064a4b24a8a86a72b3e238c3f0913b21862b6220dc3db00ea139c62d82ab18aa106c3d383510f52315c4a38a51133e1bbc169810910e22b924a3c6ef18b21474169872902120c94a8a92c911c6567c89d90c305a21d0c0d385f11baa208e14480f488370f6c03a84e718b60aac62a841b18ae42c499888e316da430c5418c59161a463a20dc2ab07b601d462a82d30212139c62d86ef10e22c6c394852b08ce10bc8c8960118b22944623851d064a545447188e92276430c3f982d10e864e2c0e28ccd1eee106c43d44e785560f6c03a8c55085e139a33bc6a11d762af2273c7a107b601d462c87272d1e58cc58d8a5119f220bc3f9938b09bf119c273435586aa53021f7cb6d18b21474378933f0572294471092d085570f6c03a899f09be19dc62d82ab2cde1e7c58d831b044a06a44a28c5907de3bc233bc7292662208a155c3db00ea315c26f867705561e6ca8482b922262c6a33bc3db00ea267c26f8c5906021c9ca9b88d1105233e458d83310cee2944489c0ed2b86028233bc3db00ea1c9ca9b88d1105233e458d833111b222d43f585f90212137c169831d27160b4403f81a7298a0874623861d0cee307c23280b290ef02940974823a16203e4471891318b119de22492e289bf0f6c03a82e30cee315c26f8c5b10ee294418e950f163606a44a28c590a461e6c4114945821214746ba487798ae0b8c4cf83332c6e4d1c62c87272a6e23444148cf9163621dc5b686e52b3e090411c8f9889bf1bc408482e3133e14ac49e90b126622c6c47188e916da1f843f9887714a2039c9c5807f01ea02ac06480b300e20474232845b09be307ca9d931d188d21de0768eeb04ee028408780d91d46535a33bc3db00ea21dc33b48ffac12495243bc72921624cc45b688e3218654dcae78c5890632c6cb3a92248cef316c3cf835888330c1c16a823908320d3a276c12d06ad139e03f80b28833407c16740f799ce130a050d347014204ba03aca5901ee251c51d841902720b8c07681090a2225844ae895f17fe430427684e72d9a2bf459b831b044a06a44188b4d2cee30042678537111e224444a88290fc222d467c82cb0e561cb411d80f520aa570c06480d317b2047400c8599298601d4039803b0cee17d4311853a906306a412582fb1dc1139e28888ff180a1ca437988df099e59dc600439389ce1cb429d80e9072621da276c45308962f6488b8bf28833251c07b8a59147604e40848ac11b0e0bfc07685110a4e300c3938b9d15fa0c6cb1d81a9127a20bc4188c05112e251460084cf0a6e2cdc78c8f0b19621e14276878b1e2a10645f9494592c213744a295fb11561e7457e96ad154e0bf48de4ac1827204241718b9d15fa24f46028799219612d417d4a5981ee144a47fc31f060e3012289c139026a287a07bc947147603dc47f80ed066604bcb1b96350a26042428888ed013a2cdc48084cf14a61c9c4378c1d0a6e223c44888292186487467c8b1c94a7317c590831b03524eaa480cc5d18c62c7c18d8d7491ff28ec4a380f711fe144c09a8a5314aa133c4808a570e4e1444a9b88d111b620a444b8cf90a6e278c22594c514892406a848dc713c5208e4118f1891ff144ca5294b10ad21e7c0848511026a294c480966f2552) (q (ReplayFast.packedGroup 6 0xce436ec11d00e23e1a0aec15b004e04e4638415b82b60574b3b813302721b1e4fd86bba662283a2d5c4692cd10aee3d18f8a82b704ccb3b815b0576420c3d182ef910a3e2a15dc2ef0e7659dc01394ff06820cec0ad84790b5620c415d822d1e9116ae32f81710b86069417f8fdb1a7212841d083ab21123f5a29dc5ab06c24ae408a44a18b4a1266999800088330c5c1868aec82b7056c20c4473869e355c47c415b827213740ad802702661264b3b89e5062e1b74507415b82b61066b3b813908e50ef69ca80aa82b7009c0ad8139026659dc4fd8237941e4cc4530415b82b60b6409c81332cee283a0adc4dd02b6009c09c8133093259843699677141e240ca7f81090e5242c41de82e911c6274c89d8419059e22143988236893340fc530448181161f544134419813e1374ae1903d110a12fc077871d00321d1c3259048877b0c4c3798903148e0ef4475883d0466274cae1903d110a3e1c9b180ef115202cc55f846a8613148c87742e9a32a08ca0adc15b0d8d06be9988b7a82b7057401383410f5e056a0aec027027204ccb3b8a6082b7137428b84a10d4e44da024d2df0901009e024802721a103a61cb948a804f04e4b66891d00922c9c111804917860c2408489ab135a0ba406788ab0a2e4e8c15a834f0832126441a88370e5a1cac35d881b10521f8440a82ad01d20b2c08e827502ba056c25281af004e1efc29d491d9156012409c8b78920319048ae48dd826a298a3b5c5230e5e4f5c3b587690c0e56047cf48ab8092434402481392d9a22ac46e96cd164e2f0c63780ed166e06a448087991de12406b668b27178606a40768b371de231a4b668b27178606a40768b37218226bc07a95c3207e034c1e384ad00321e1404a92050a0610f462686291dd9237602481392d9a22ac17783412d9a2c9c5e1873b01da0bfc59b93689157088c593488b8b72069240cc09d1e0d1f5e19a8941268e045472647938eb21eca3c8cc951ec9144e3c985130f290d0e3c9879109822b3a181c4b7205101261a1871f0f3a1bdc1a08049249a18dc32186412bf6331c33d85b5022a1f5c1814813801e03ac94c43038606053c4e492b11add1c7e68688aa8daf0b641778bc4868704e41a184dd207e11ce0998a5a868704e41a1834108e61b5c23e9677066d126e27f8128893308e444588191026126c24c96b88daf0d0c23984dd0dee1c6c36b871f2cee0d040998903066e4aa2363d677210511ce1a187972cee145c099908313ca283c08483091ae90d0e1188343027204ccb668473141e27ec15a82390d8d1cde70990951e891b1e3508f3688e7137437b824b1f161c6c38f86a70dae1b1c23982d905de2402239c51702661bdc4818a5f141e438c23983070f1a237439b883d0e8e08cc4e94343ad9a1e5c1a182ef21050d0e09c82310f2e5b348418133141e0424393834313f60ad420c4343acc21e5cb6690830266283c393810912060d0428b846d243a17e417f88d11ebe0d0c66088330c2e1e14a628f61148e570c21193631bc1240659e8f8b178911ceada874112921c8c239487780862b1a418c04313b1200e5cd8bc117362e7c5cd8449175d19de101829f059508de11b89268c2302749444563813a3082271c629084d11ce8719254845708ac0b98bff02723152115c1730456300409c8c56845711cc09c84730c222c6c115813314a20c3c15e86f1176e0b641a7883910fa44744378c1e81d30b64084830f047240c4890827511160ab416580e501d2138c395872d0ac605740d7811d004e14ea027c095009d1846239861102e604e452886f1057a03b4b668c5b176e531c472887d223a4154ad74611826611ca289c72f0f6511ce0b98513180a2ff403a84cf2706223c867847315fa48945c7447382e62ff403a8513180a133c9c1888f219e11ccb659563171d144e0b98bfd0a262bf403a845102e6200c5c74513ad9a11ce0b9851317f904fe851813e86ef136cad042ab857e466a10ed5b1016507be2ce899282e70874b3b81ef055628ec0b9821d176e2eec3788391177e23b457583772b6e2eb20f7c173085e0874b3b847302e608741c882ab147623b4b5581ef0a3619dc418933115b907be43b88ed1b560424ae189010c220c141a881ef2162238c89d8cf883df36ac084851b18ce319461282e72b6e133c22693f11896223c74689c3105232f40f782d08c2323b4ae1890101da43049a3812f06a6025416989a706461842480c27711de0f1a43bc10906ae0d64182827705a61842418c6f326622dc45ac844d193519de6338c6517062dd2308c93d2a2e319a239c173043a0e44476810918b2316c58d82e7127908760b9842f043a2a0a1f7c4612a45087610e8771154e0aac51d8473026a0fbc9a4447394a244e41f7cde311c50876239895f02e60aac51d87a11a1a5a3c10e84dd2bf619dc37b94b12d5a4ab409a8a2f13c6274498a844d1dad08761558a3b043a5aac1f792db099e4e1c44890c32a262f9a1f7c44d026a28ba10ecc5915b25a3ca8b8b1a82e705cc5dc821d07de58dc630872901da4cacb3b8b1d2cea36ea1f7c1731772317c084821d01da0aac51d932b15ca2c720b9c21d055628ec28d83ef10622edcb1b8bbf055628ec22880ed265659dc0b98bbb0c4e133c377938325ea223c182885f0c2204ba418c2ab14760fbc10e8bbd01da) (ReplayFast.packedGroup 6 0x106436f8a510996283c183847314b608c41a08f551e8e3d241a787930f0a20e47a78f5110fa19843864473910a536a20cc26f02be2984111872f0a62240c01389fb141e4ce452884710a420244187d16712e203d2111c02702be0af41a089e5061e0cdc1118f4884df04cc137815f004e297c37882bd141e20ec174c05514a109be099802702be297c50784e513f5057e09c815f0832009c15e826f05d2026c07690c1207e570c05584ad0bb201f42b1811485d309bc909810109ee5b2c182809b05da009c29582e90dbe11cc39494c711d223ac41e834f299a08b45618abd173a56dc2368517156e4c2455c4473ad960c1404d80ed21820bb40138a97176e08b428b834f106e20e48bf887d24b62e7a174c2ed05d22a5c11686d684df009c15e9213020213dcb65830501360bb43778473015602cc038843f04de18cc39494c72662238c475913b10aa20f4168834f299a07145bb8b9d2b6e2d8cb2b8b668c67026c05980ab06820bec909850509ee03b48608027046e252459e8ac1176e135c9f48ba71c0a01f40b091b128e22e74201819f24f61db2137c1af0a3a09ba174c027298e239443e8633158e0ba492d8c6b22fe30aa319c0270dde08dc28e886d216a1a9c8ad822b157a45fc92d8c1e88e7009c15e80ed0dde21bc23994c7266223945428e4316b511ce0138b25167909be01386ef23ca42d447186a72b3e1f8426b826f21e510660af877101da0d0420c8339218208cc9a3812f012a02742398aed26622cec56f447385da009c3779697057a18cc11184728c67009c15e8b67158242146234233822a02740a28d2282bf04e40af4227860a5b2a0afc15f2d9a0bb401389b72d96484c04d83050a06089cb0f8c5b0996145c2ec8ac9046631b45ce83ef22fe54145b68c508bb3484c087809b01da430481f95c3095a3ef2113d213021e009c15e8bc706822df417d82411f05057e09c815e82630444098415f941a089c0af9589044e0bb4013823716e203b459b834105f603d482a8289033a06942c4958b057a18ea2c7d61f0455057e0b88a0d01da2cdc17680270682197c5ac82fb057a21340af87991e8e325464393611be5057e9d48b1d04463d9447c86f1057a03b42998cbf1a4a3d5c1a787850f0620d441c8f61103621f40af8eaf0566163c91084d72b3d057e2ec803f0b0207ec0af88010c65213677082231e322b7c576879909ca2ca2113c227126a0bb4013884d16e123e6183830f15d9213611b802705da2134397834105f61b7c115851701da24d415e90c111f220dc182958291f303b449a82bd20aa3ab42e8891d27be3d32426c341126a2132113c02705da089c0768b37175a221c56787990dfa1b7c01382bd126a0d0482a8ead096a23e2567c027057a24d476f422785da03b459b893506820bfc7708027175a2b3c0d48226959f009c15e8aed16521bc441d89ad163523e6567802711f22ee453a8b1516361c245854bb98352056454b46d7ac3e1b5c5db4bad926a0d0417d8b70941b2cac1118827141a03b459b834106723b8a5d3d3e92bd12e6e55f80b496eb1c0c7ae41a1851206825b8c2bd1e8d2db63848c2c96b303d4069903f0952570c07690c10a66343400c9205012a13dc28280ab0166119caf6484d85fe1ecc7b248378de2132c1a788371072169c43e870d0b262d64561884d27bd2d66265823324b6309c426c4db23ae032406c80d3230e0db492047098996167c1b284411099089e4d68bb715da2a5c0ac8227061e1b5c3cc86fd1d711b5e01384cb0dae2f143588708964b2b048428bb69647147c8ad4b218d1a069258ecb2909ca2bb2586c15905592bae392953695cb168477141e780ee17ec0f34add8d0a02ba56cc09521d12b3e28b851b147508cea73906104651c2615e91ab0e112b0628b80cf246920ee28a883a93a32744b2e4aa7886a4dba39ac0790e692a0e1418dc494f707746b34219865e0862452c42f1149295e80d93108a770d7c29d49278dea249a142c2852a1909c6011827094a71e7c694437d89ae0df222ec031235d0f5e22e83d6846f1c0411b4a478c7a18dc32081150aa1291622095ee916314644584a2f86ba4e3235ac4bb0d69283620c932293f3133492246e38aee1b8a300c6010ecd278e22092d693a31c048f844e5860e13920ffc41d03fe393a4d6c0ed0ef526ae87285c8934f2afc05740278272009a39ac46720fd009e11b90d1004e08dcb0f8c568e2f0f2c4d3453b8a86153c29d46498f324dea2dac7350c910c4e3ce86f70b6a1b6436290d9191508de013823685b74a04b1c4237826604e4189813902660154b0f89fb046e04e4099961f00aa1efc52f89fb0682283c16d805509ba030a16dc2fd05b50c4eb3b8a5085d30c4c17446d5a4be410a2dac4d50daa16d438b49a78882480a2d5c5c10b550df606d837c933f18a4adc41af835e2f124c9c4d50db259f24afc6412499250631896d128091b0630e86c0923b2c940ac8ac291f32c440ac8ab6918b10dc08a48aba21e2312413cbc703522caa3dfc4d50da2461239dd0970c250ba616c82e88a5303d406995c329be02cc0aec11526c5056e2949272804f04e40ad802716f205749988bc2804f04e4013815b05b22f0a396c1030212284a013c13902b643440ae89af004e145c1a08bc3021242c447187e12b8603d41e380c901a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ea5b1c3a7075234fa5adcb591cde09446fa4b59849e099c70b4191a79e2c720c6c18d1d1234040cc8e76831b06440c6818f1a7d06467db81911a612c960b481670a7a00140a84b1d9d9238fc0c78ebe963708342da4b158ca2045410692a88d8b1b146a8432b863e0cac508425784ae376c0f58dd884af07b412b4b0b87563ad256fc02f006e104a567c54b03752b062eb81fe957b2af469f81931f6d2af60cb81951a6124d60eb8ff68c6b0eac49a45818b0218d4a0e4ab3846a203c3e380508dd31ba43414aa787b6101ca358feb02e20ea455386af1ff52a9e011817103363efc767803f00a61f14420836b0ac2401414f90731f3529460ee8dbe941b15746f449fb855e2a9a4f2c06b210d27067b2900103ae3a3a4d5c6730b4525c66a28feb2b2a24d24a0c67f247524d601185591d6a4ccca13491d8cc2509247cc571246523ae0c98fbe917f16248df48b195fe056455448ab88624172436cbe917fa0d945ed484dab2a3fea0d7c84d0c4e06ba426cc510c522caa41ec6b12a010ef650d85f7144d0d3e1a783bd18d5104683c840b082200c41c2883b8a7e154a41bc5410a96184a413c6ef0e4a22fa151c2a31bda06fc862481fa88e286a3f8c2bf139513ae28b954710ea42dc3f488d7023a13acac3473d804e288c14b8a1a8df32e3c5ca86b1172d1ba605b8c868d771db42f589c889cb0194a7744878a7e06ea1dec5fb18850d3e2fc85ff187d0bce01695c885b335bcab392fe84d301dc6dc41af8c4a2c52050c1d51bf5015e1de80a1167a042449c8057216224f447188e915be1f843f988ed13f64e2c03f80f5015603240389391023a2d8c28b812102e5050e07c83008273119c05940a182720ef40508fd100ae59dc35d835902061e9441b86e9035d02861de813909ba0c043d282d9014203d4573903d0df222141ab84b701d60bcc4c840a182720ef418087a500ae21740508143056e3a0a111c937029904e613483bd00ae13941a780f5212a0d4c1828223035e04e484d95531056409c0b98e3903761adc967413986b20d4c44280f5027206740d2825902e61624243875108e2264410289c8869f1bbc15c8ac102e6135c05081431cee4ef4455814c84d313941de830100ae1cf4134882b07aa05ca134c301025a03d484a8f8106ae2214573842f0272069413481730b12121c3b0874d0ebe552c23889911ea6351c9e5834e8e7b0c04096885d05723a0c0a180a181422a5a374c51d0bf21cf209cc6ef0271123e2a086e88907135c8878e54877b015c0138b4f01422e421bdc24f1b190c3e745824f1f290c2e05f939481430424a6c409196920d945a34057804e02446068b7d00ae02843d282d902e6033c1ac8b7d05b21e9426e811f178e553435082391c3a3e3c7d082b7067e2b2407e8ae701d60bce10883bc85b31e9426e86d11c0a1a8413440a1804e303402b84dd16fa040c639851d014205cc06786b91bee31b4ad188db0fce45dc3f884832d6231141b18c2d08ca0c2a050cc7300ae009c6068103014237dc6368c450bfe01dc16c8c45087e113c8bd8c2c85b31474458881e814326dc463837d02aa0284090d08501d603bc55f40a1936e0c0418780ab00d64bfa02bcb7d004e30346388057138205ca02bcb7d18e202840908027181a135c2908e0500ae311428d807705b204b45e3954d01860ae416e82392c5606fc73a42d998da31142fd8c7116fa0b6401c82b91b4e01f41ec8c51088a0f2c1f682f310a50b6626b882701fa0694077819d1356058c95f405789ae38144db8b7d00ae01e4187405786fa351c26b89b705b21a9c90b848f06f6035441d812d00ae58840558f8718fe2b9a02bcc7118da30b42cc8ac90ba2015a41dcd6f07f602d2413cc7118da30b42cc8ac90ba2050c74442d998e2351c61682d911820bce40d9317178d0486013842f181902866388b7d004e30340818c730a3a1acc05081730dca033c090916f188a21d485b87e911ae0474ad1873f00e231b42f881e32b7e443c9d940a196fa31c463986b3014231b417988db11ae1f9c43e82d9185a03d46a380c927223112050cb7d18e231cc35980a1188a5aaca968c2d11ae21f416c40a196fa31c463986b30a3a351c61680a105b2230c3f0881fa4a6047216cc4d124fd028603895c881232df45309677004e303404882d902e502466388027181a298407689b727d2028415c8bc7047203b44138b3716560c6c165882d103e40bc04890951de509d60a08274907319344874837a9b22f0241ac2b90e1d200651783be8f271e4c313862515f51e4e5fb863116011e26af98b8c8daf42547c746c78e4a1c9c5e8463386462502050c32f014113966388bc326622de2239c6c90f110c1e1618ac085d31c9c43942d9978e2df499c8c70846f0cbc55980a526e9088e359815f8a3a450a09cc2b91581009e09c802682674d444d340278266009a048c4d72ce1009e11b852b02be009c1118307141e0b640848729298e238c1748a5f0dbe2944236851710f60f24507830d28ce1dc41a0833b057a334c7d88fc50eb61d2c07a80910833502428342e982be283c11b830d004e0c1c43282e8869f135c238830f01fa12ec0484307846e057c3634237826608dc16c815f141d09be314899f07161124457882910be4ddcb1e4237826609bc0af8027046e298437882bd0446) (ReplayFast.packedGroup 6 0x56c429904a9153009c60a483d804e2fea3fdc02718211f560138a268f7353fc1a1431194260c4452a47b58bf217fc51e46578e520b42329c027143d19460138a188c6722a42e387b52939172655f84148b472ab400189ca861320f418445398e5218ca280c3250646278225ec53f26d5121e61d909c886342ccaa74343a85e50aa11bc61d046d0c4628a921c8093145402443098a2a561a12bc5150d62132c8ac421796062c1c5828afd0a2a07c6265882683d70c247b283591a8a009c0f881eb1d9e085480182171ff6065c3348aaa842f07c418481eb1d9e083e023944883d707c41848f6506b23514013825702fa2aac10b8ffb0ce619a47fa90030152083c53881eb20c63c6210bc359004e0c246a28f6502fa07c412b8567042e10c47fa421784ae159c0138aa91eca085c801813503e6272c04d8a7083e30c247b283591a8a009c12b81f106223fec0cb8aab0cd2400c80b8c8728d63252188cf651a8a23ac1888ff503e20c247b28359004e095c5558aa90cd6112c801848715490c4618482570ace07c42c485cd06123d9412b865108ca51ac9f18c9483e335146f4803d06123d941ac802704ae3b3c0be8aab03e23fec80c86730cd21ffc7fa90030f963074201946b24763a3c2b880212b2a014a0f8cd451eca3b3c0be8359004e0c246f481f114e2243412b85670b9217742c193cd0f720d0c10685390a02246a184c30906223fd47b28ffb0ce60d640138d45075a2f741e08c0704ae12f45fb844326ba2faa25ecff51eca3fec3398027075a12f45ee43098612095c2d1819b2816321a2d1c2570ace0c447fa830902e23d946a280271d9e10c65ff8aa720050c4612b83091eca27940548c94842f17742c18431042e195a184cf6506b23514013825706123fec1888ff50ce60eb46038bdd015e0f04203898117d60e5ca88431186123fec7b28d451bd200f40b88359004e095c18890030cd207dc4b88c07046a15c41fd880b0f9e308c78c805d026a021a188c311276e095c2ee8c2086230c247fd8f651a8a37a40b8802704ae3b3c82d81f10b4626ac3348ff520061fec91d43099bd205c47b28359004e0c2480181f70b92066c64386511fea19ac1888b008ca3095c64385e30ace1a0c20186148b933d946f4900303ee095c2b38d45007a009c767941f16c61ffc7fa87cb0faa2af42e485e30c2a100c6e08dbe8b93095c78c8c9500ba100c60f430986123b3c0cd93b7190d0c262c182570bba159c6f48309118a0d0c2a886391a0618044559035036e411432886528687160c12b85dd1eca32546438b150c710c267b2858304ae17742b38d450a72172431c8d030a46100c1fd834306120452611c2570bc61852610cf6504ae32547d58c86983f022c20b846a983b35146df86832c3241ecaca4501918a17748228397086e14049fd4539874205f412b83b7157a3fac3e187c50046428c420960b0a720dac1ed8d0297ff07cc5b14aa79eca095c986923b190e2a9c64a420f841e1e423fdc3db07f61fea5b1c66b17fd2af61d083b71d6a008c7f5478796c62af22c6c4af0f0d14068158500890f17742b386390b1a4f343dc845f2412136446284f3090d27064e0844d08862f5a58ac57326c22c542a84bbd804e506210bc21712352c6e0138c0e8ca3194408a8b1a962b56743004abd9fda34f41d58fe2918b0d7c1b088c48f1b159c3c648438ace170c4214a51994a32fc0ea8c92941b35846d9847b1b7927065ed844117e91e36899878c91571b0c3004487a0564e4a1a1d02b240d095e12b90011be63d941a18209256229421a1c3591382095c1a1819b1ff640046f9868f1eca19bc506802712d2066c7fd900302e23d940fb8971177615e410293891fc2304c18f8b92868727046f990011eca07746df8065090e5182188c027040e08147f08b9306220c7c1a18a228ffb2af47ae8f47033234922d8c53d0a7e42040b5455f83323ee212bc359177a40047b28a5120023d943fe86711fea199480182570abe16f42d885c3138237cc73e85e92562116c58a86528ffb3d9412b855f0b8640045b88a510b8e009c2e18bdd1eca3b3c80081710ffa37a46a28df3261a02a48018ff503e6175c22385808abf40047b28a511eca400412b8171183a197c332867120063fd42c1845d1fd6351483383a10abe37a44558df28abf008c2af8eb50f8a21042fd836a983b3d940138ecf20021ff46f489c1005e15b460e89691be64274986900301ea07cc0699363177530768008f650ffa37a46f9930d01521a4a3fec02702e207c46a28fbf038a3c6411a880f0ffa3cac80182a5256208347f04b1d963a3bfa60dc1f317ff424c795478da9ee1e325dec1a304ad0d0e1a18c129777009c58042579d9e2ef412b8ffb1eca05fc01390010cde2eea5decf6504ae3fec0bf90010aaa1a5c32f8d45138256b4233908d1fd656545de47fb8ff63faa12bcf65200207740eb8dbf28c63a3a0fcc25703f12f9e199890e977b008c2bf4bbb86b22aaa5dcc4f72d9d2ede01f93e4975b06047dc4ba7829e053429f92d896fb135426c908896f313d49174b7789ee49b2134c5ff04d12dc60138c0696db009c57f4b678ada42aa0bbcec71e1e07ec7f8417582ea5abc75f417582ea05dc70f8e7682eb34040ba8d30963b0a7c77a4191963a06447db81751d112d8e5b18fe5075a)) (q (ReplayFast.packedGroup 6 0x294b6280a504ae4c1409286270f56029412b90df0e52144409a8d6b14d227ac37784cf06ae0c149f388df146a112caaa8a4c8c4f029412b81252d8a029412b930521be01540b9850b098e189c3948135121227acae186f3063e5984320c8df26c610fc05940a584ae049407696770f56029463c8bd311da2cc459b912e814b59dc12b82d3014a2f2c63a81090dde21c44768b2c814b03b43bd81730c822f3c0528af3044a253c07695c320aa0f1c5d183051871029699280a500fe5b5c5da464181da35ac13b812f00fe5b5cb65809d1631189e16992250c4e06a4112832311c6239cb15913b101219da2cdc43f11bd115e5ca86f92c8e2e22195ca1b220e287212bc9fb024a095c195859b2cee1cf4413805502e6131c392850f0de604d457588d111b6433c44b892b0ee644649c18a0b0c3a281c22b8a088b37095c195967712990cae12b859b0c82199c589832b2162238c474913b112e01540b98d05087e598439381352c7a24144f395c31349199e28782d321620c7c47187e12276430caa790b90192042449086568c830494b3b866705a601540b984c71f2e131c393850f026a290cb30890b2a6e10acae188db149e225c1e8925f2232482451b459b84ae04943d7859b068651cca3a87270a1e0b4c37990b127ce238c8618d550d4e45ac09a90551431166eb3b825784ae166c3da8640904f04d450847b5824a1cf4a2582d30e4a2a9a39ec135142d19062cd82571299166e12b81250a1e0b4c2cd86410e7a42c447190c31aaa553c0b081350f691cf685888e32186579c46e4641ac5a1904333c13514cd190639385f910ea03d22cdc12504ae0d0c28782d328e6494447190c31aaa2234001859b0e79095e09282d30c820bfc3338bcd1792252c076877b02e61ac412b815f057e0ca454c85d915dd199e28782d315561c9458086ef099e17e4aa788d111b6433c44b87730a6e199c4138abc96032bac46890cf11da23845784aab8a1e2f4437880ed0ef641540b98ba50d6206c2320c1250f560bfc169864115561bcc16983571bbe09da55ec9ad02e52aae3938c77154f246c07a4641ad760d5c320827694e342ac92a4a47ab863e1a4fdc34105fd049617f81251a4e52924dfce0f1ede11ec7be49bb844a08bc53849b9898e50d24a6c135140925162338cda9233088476f48ffabb201d2445c5a111fd21ae2258629123120c60138c0a8857143c21546418bf206a41128ef12a6a3dfa2cdc6a71646256a18ec5ff00ee147429b889110aa430c93a930a82c31a9c358886a824b04940b089bf063a3344534431d824a058409a8c6e82c3049418e81610f420e44a57829d21be04d44f581a9129a20c214ec0f5051255a495f80b3015600342338d2e82c30c7409295c302c2253c9c290de82c3570c18e81251116058414e89bb270a299214ec1092b86133c28882d3053a03d406482892ad202ac0598071087e04748278536853b0a741a8859b01da04bc04e81152709166e4f588310636251214ec357066627ac4b8883082c3570c18e8511024a5b3419889090b3603d4573816104fe034c14494d51f0e190410e806525fa18ec14e8e468b371bc453288310b3608bc15f8b6f1e9a112c22885d1149a42ec520488b826a0c760928bc5136a0c743d094af165206a44dc80f515ce09fc1468289110a4afc87d888b02ca291c95349b996522b1c4a6c2bf04420564756908f1dbd0c7609289b518d6570c9c28a5f063a2ca4112894d01ea2ca40738bc5051255a495f80ab0166003498f8d2f08b630ac7c68c4e929b2ca456382bf02b25034a2e8eac863b2f14ae189b5270a297c18e8c6b0662251456380f501a60a243204945845e0afc7a44641a6c62b9c0b08f870166006403292fd1ba9049609289450c822f0c1c8944a8c8325143d0851d024a0b4c0848727129a34341c8952f295e0c1409a89e919f220bc414889711a2545c3a18a3f0be2119c4bf8693146619049fa8a4a92ff136c9a0931f2bf22afa4a6c1090f420e4452e95c32a5e52bc1828b272c7620bc3f9938b00fe021462684610c8256cc4fd80b0928b04944a2894d1786570c9c2944a928b049416989452b8604d44bf89b9270a298a4bfd5c30e4e1474af388d111b620a444b87e722322a9c19980ed218204bc9a3886f012a25fc00c4aa7ab8604244838a3319f2136c07a89e92bf22a9606486dc928b1c9c084851d024a0b4c63489af2b864e1452e831d2a6e251446888db164e20a43f3833105a2069c513c0f5132f0b4c0648289023a01c44cb4971857e55fa48dc0c901ba42fc0b9487581920374a538172824b04943d080f501ba05cc35882d301920a34144930f09d521ae5918172824b570c4358125121a0b4c50885f9123623aa435c3330fd303b440c812e824b25c451381352a5e0c14b478aed01ce03d406480dd02e6040c169954710d621d43f587e9024a4e4403f8085175256cc5d74a2780aa25c4a97830502060b4c0b99253144d295667c913d22bd289e35887270a3a551c4358875216e20a43f488d705a2501c08e49aba58e163427a94aa92e3243409a8bc10bf223ac169891b8d6258a439f490d92f623ae02a81728a33146492345b58c821a4a2c6c7a10c864b1c19892cb0b6a13d42c648ab879622aa16ec1a905b922ae28d8077272217ec91648338e4e0424419415b8882) (ReplayFast.packedGroup 6 0x27422d83d1025e10e43c28f268307017c17c886f01da43041698bbb11de2b8c57b85110212446444887e101ea570c06480d300322b6408e41618f620ce4097807f013a19640b081831e3e2e620c1c793065240320b0cbbb160e2bf4b6b8afa824b144429381a90e520c8c0848ddf0cae127c377882f22762f7c44b887f11c64fd41e487770d822fe2052c3d108b656f49a88abe80bf017c0b0883102c2017c5e2812518e602940c181ab14be0c9439489b529be313c1138c2b00aa316428b810a844f25fcb554183814a017c092816118e62f143948b292d0644ec4718323030637bc9058c6e8307017c092816118e62f143948b292d0644ec47180a50de60c8c394842d2cda18743c58c4e82c304940b0805f2d8a04940b0805f044e04940b0805f2cee31ec02f812517a602940d58b31035203b414e8b3715a60afc48c416193f6017c0b0944302c2060c11d8511026a029402f8909142a29a439486ef099e537c526831f11be111c2218a3512fe29020c1c16100be510c02f80a5024a37bc1698135142a27ac4968a6882c30584476851100be2e5c39496cb10de26b48c88305137210fc975416185fe03b402f877b02e6142c0b08af30de6017c052886f2b6e2e8cb428bb482c3049416995c3030605820f8c8e32cd905861198983078d017e0138161024a017c1458c71181a02940f894df18a20e3462296ab00ee30b44f188ea871b02940f884670a5107c6092816100be0a2c63881f114c22f1c59580551d7a316c41486b111a2463a145c161024a017c11d8c0c83e30584092805f181a0584092805f2cee31c45e38727014a06ac595886f135a0a746168c5b19f22b24358882d10fa1c2a0b0c16105fd042e264810a82c3029402f838d03e21c9409282d305162f0c507954d23ca057c471816121864c2c5d4428b814a017c1c6890d03e2297485888e311d2430c3f995132716137c62041f185a606ac43789ad053a05cc28a828b17862e7c0f88a9685170a2c4e78b26871b08ec17f434f804e259a11dc23b01490c3630e86310f162fd2085c0e70de611b4295810b23bd0a2e1698183821224f202fc12500be060c145873c85a3009c514428b804e060c02f80a5026a1c941698a0504762a9c50941838306049402f8951014a21bcb3b89ad174a2f445df86b10a1a2eac5ce82ff15ea570c1e3829d06a225c454f4289888e2fe20c1d67705fe02940d5829d0e4a0a241a88182851302940d581250466541a11dc7a9047507c62cf81f083570cbc0d5405f80be0bfa13ec28b0512266a02fc27d00be1c9c09282d305a208ec11e42d1814a09f4476829d2cee1c9c0c142cf81ea0a24ab4427d814a1ea402f8727024a0b4c13e823d847a03d213ed5c306a20494b658233078d08f648d962c80bf0294110805e839308140e44221a9be088211dc4dd110a516407a4221822a570c393850f00aa03d40b980d3098e1bcc18f8640835b20943e4405f835a049419f805e839307246b48e2483070b4c07a891b0512193448a405f814a06b4b49835724d60a74021823d2d5608ec02f8d770162174c3458489107e060a02fc0a5053a0d5cae1812528ca01f466d806300ce059c110828b051209f4a30946329c6017c39c8cc51a1508ee14e823b06ad060e6d48e0903060654758423d814a119c11d80b2844308846ea423bac4a50fc07a897705121a1c6ea41ad91da06b2110c687091106b60528125053a08cc0d68d2701da2cdc4d681732a0e09dc1a881a91e6a3bc43588221122906b607682d319021ea4b49828d060a06b413b4131ac4a04c40da4217861a14020d6c1a922d61afc92e8b370b5205a48588f091d56589c47141abad76026c10c853b01e602cc0a38b20814b029410b8bc5014a085c41880a5024a085c63987290a5631ac08486f3063e35ac594823b14be039c0d58c6f0f56483447188e511d21fcc9c5835711d601fc43e846d0a2e132c43d94e710920f24563838908422b9cab58c4e8357029410b805518b2145c236812518e60c7c6358d6b0476297c07386f302121ca429589b313620b4c85888e311ca239c47487e1227621ec45a87f30cae0b3c1e4938b034e06ac0d6823d00fe289c1a8842318561324424838907160e341c78c4f011610dc21e87d1087e116c30e889b069e165c33a423b965226d413b8912842f02940928217178e0494052821704760494052821705a2243463842d1842e04940528c6d00aa316c084851d0e4e26dc169953711a2236c3f588290fce59dc530954d27160b4403f81a72cc2289c1a88423185a11fc622903d01de189e55f80aa8477009c60640bb847602ea12bc0271441085e12b80a5042e189c52d442381ea4154146916a8217039c236810b09920e2c42488810fde108c9c5462797821474085832505a642c447187e12276430c32b898f2a9d095e10b80a504ae283ca8f8aea84af2bac96988d0842f029410b8b71014a085c0928bc1135a3154b3b8c690f5652cc4324217842e0bfa11bc0271721085e052823715d642cc10b4237935a05cc28a8b0e842f1c9437988e11256488c5768237175d029610b80a504ae04d43ea4217824a029412b8217044f009c60c4217814a095c3fd8027014a095c5cb80a504ae009c2889677182a1bbc394812505a626b44378be108a616649f38917044e085a052c257024a))) (q (q (ReplayFast.packedGroup 6 0xbe40398027014651f4604814510cd0586260964f0f1d051602f82f9004e01cc5c88b6d03522dc411286df17fa145c08482d3028a2fa403b85fb03ce20143f3885b023a0fac06491d717b50516076905500be0be4013807316da2dc45ed805f05f201cc0138b9101460c6ca3e8c090b32089481f84ad0ac609bc5fa40a380be0be4039802717220d3c6068729063e058436f8bfd0a2e0514510833b0146537c5fa822702162f6a051c073004e017c17c80a318121b7c5fe851717220c7c394810916da5a0c52a882f15521f9c07a8997059e0baa0a2c161040601cc013805f05f2028c60486df17fa145c1a7886f173a05142ec8bdb17d22fd43848aa8840701cc013805f05f2028c604827d1819028e02f82f9004e01cc36f8bfd172204241a782d3057613743d188bd0146080c0648be917b641449c84161804e017c17c8073181a2e441a78b711ad62db436f8bfd02c23024265800321622884472887d29ce1764554416180be0be401380730dbe2ff428b8c0d17222dc46b58b6d063e1ca41a786d309ba5984b3b8a2106760584b608bdb02162fd404f828b17d221b41c085fb200e1d64b3c428b957e106a13fd39125a61f7a13ec02716da1bbc5c887292d0644ec4718323061a10b211dc05f0d3a0a3445e8dea840717048c94201887e268421241b38366114c5c441b3889611445c69117171504ce57b81a9171101ce013813300be0be409a80730366288ca6f8a1d19d2089c50c86df0ca614444a68201144a515c9fa8a1b111e45348678a2906864832100c05f05f211bc3d189cb04fa19320d9c05f05f204cc09a894d02121444674807305a606cc50c911911221f8407a95c303e3032406986dc836704cc09a805f05f21b7c329894d02121444674807305a6415407581b31a0a22443f080f52b862a920d9c44b08a20caa0d0d2d3111d058626e96c100be51f4b3086d305f24154260916b01ea208c38e833b285e1d2c3ad875901b209fc2dd85af124e1ad400c8551036635c20a2c6450f1504ce013805f00e604cc8b686df0a220be4437809b13720514a6f967702b6060cb65830500be0be436f886f1372058429b888f1126433c43e81a1241a176492d8a8e83431764aef4183887e46420b0cbf9172a305c223968c82b75b2c1828bdf17122f8c37891910e52166a099c05f0dbe144403982f92d9a21bc04d96cb242626e41828503021e59dc0ad822b0de204cc0c18161172624fc2cc84530bb257845b74183ad9a1bc460989730b32114c2ec8aaf16dd058602f82f90dbe21bc4dc872911be4f9c101842482672f745f1895317121ca446f843f084a04ccad5415b972a303c60b8bdf08a65a32039c02700e502062cc8d9e80e7020402f82f900e6253467486df026a194c0ad8a2928fa22943cc8a25143a12d450d9457237619420adc05f05f227840d4810905a6140432b882f22761f9c471920d144a137415d88bd014603249c88a1a8103017c17c8073129a0204a3e86df0a2204d41158a2313c2289411281a902b64154260964f1b862b94289415b844a28642cc845312ca21ac2f885fb143a286c22d83d10a4610448e7840b2d863c8a040c1351452288c6b589e080e7017c36f80ed2cee21bc039808102c20be4288815b17122e3c3788183114a1e6425a8b8d28ae2e2a0c1c339173204bcb42809d1719056e07680732182056c0c1812909ee068402f87990e5e03d4442828d1a5e435c3b2867f0159060e02f86df01da59dc437807302c2056c59b81828343017c3cc82f90969060e02f8799114a06a42888183034207c4223838b27ea3c9c44780a91052217c90884e919f107c602f879905f212d45ea41a180ee110c6c580a91e4d060e02f879905f22fcc5eb84b517ca01dc1b28d8b24de3c820adc05f05f202e60768339046604bc04a9347167502060b0805f05f226e429382d3172a25ac4b68c0117be14440d4810908da0c6c0c1872f114a1e6425a8bf917da111c1c583cb00ee0d941f4815b252a214c42b872b1052217c42790b70dda0b2c21384290762461c25280b90c5e02042ab80cd0725060e5ca831b0672305c09786f30cae027489d81f117f1058602f82f916062bf457b8161114a1e6425a8afb28ae2be20b0cae306722c1c097831f00fe0274b448afa80e721bcb3b805f05f21b7c0c18511045601cc2368b93172a2e24112859912ca21ac2fd8b8d171602741e8820080e759dc02f86df045611b4288818305f203b459b8161218221bc0d58073013a04a428181a10402080e81f80f5095a03242b191ed17d5080629382252232224c44a88b52352187421e84ad07121bc494641a1821e2f744a98b1f17aa158c537955680e711b4288805f05f206a436f886f13720b4c2128d05111e22444498895100e20a43f085a710fa22d40d0807306361bc41659135054203d43868d1701920eac8c34089844a18a48d44073822a0424288805f05f206a436f886f137203b4860811f05a62fdc4ac8957044a46a42cc831b0de233e44b286230c421c34165872b0bea03d4ae1889b053e032406980190fa2080408e803b00e602220d0c86f00be0be42128d05112621f4447880703521b7c4dc8bdd17ae0894a73831b0c5221ac55082030b2603d40ab81a0835714440d48b1b17be2c7c18d845322322fb4447882910be58f427484e317f2) (ReplayFast.packedGroup 6 0x6ac027801b0666133c0768511004e11e41e68537111e224444a90cf0b4e22d48b7892f168e42c45ab96cd0e5e03d407e8ad7019212a48c380910a4605140448b4a879b006c013843f084a56ac04e83d10872158c25680ac873f14140a243338e020b3c19983918f6607aa027c86f079a0f74b66839102e203b486081ab0e0203d406e822b01a603640648073099e042400d8511004e0b8c0da81eb073e14dc44887e10b4e4e4408e92f1230e01c4353804f0d5e1c0c698404fa07e12b407690c100e60fa44aa8af90032013c0d4920502ca155478843e98ac60454b5a43dd83561c04039801b0f620f121e6c1ab0e0201cc00d87b3078b0b8c0f5439181da43040d580f501921c0406e822b01a60364039801b0a22009c2e88391078a0f341ee89692b4e1bc400c91b716de4814353839f08590f760138511003606ac03980f501921c0406e822b072217441e283cd2d9a009c17189bb1eb90f3638087b12b221bc421686a70b290f163d982e31ff50e7e21f8425013a04bc09487850a0610e21c8d5a917622f72199c2df124506aeb3b801b004e0cccb668b0301da21bc59b81aa815b03b42c584330252043c848939513160e7c0564333803614440139677181e305c39486f3063e4f9c4378bde82030274b69401b82020e4400d4241887e0f14401401b803603b40808333025e58dc288809d022a090437883cd07aa26340b943cd81da04bc04e811507ba26345a18b39167e05cc22591b90d6203240d891d7166909060768101066604bc04e8115003658d4b1b8bc917660f744c6844b168205cca7e80cf1a0a414c978401b82020ccca9781011f8e043c1f4824101da0ccc097801b2c6a58dc476809d022a11fc2cd8915079a2e0c18d8a7888ff03b4097809d022a11fc07a43e987d204021eec0ed025e570c40c420385f23f42080c10107ba23b407680f501fa135c4c592bf0066080c24f816f22d10f7607a820300e6034c1a9832f2b8603b4860823305e7006404a80b30156119c03e410191da080c08082f3085e1402179c277060a03b407e84d701ea13a40b980c9098a4154b3b82030f4e0bcc1ee8bcf07aa2d0a1eec3dd21a60f545a243dd96821b1c43942f38a2256dc179853b0a6e10fc059807f07ba0f545b58b872d122d821eecc2f27ea314a179c51105d2470c5af8b852d162da2080c0ed01fa135c07a84e91316059c0b984c520aa59dc10191d9268e0d5c080939501c2151c28c87a70a4e0bcc05a843f0d1a34144bb8891122a2a745498fcf07b914661ab87a70a220bcc05a843f0d1a34144bb853b0a323f3c43945478a8e2b541ea8af08a8f1e9c29382f3016a10fc3468d0512ee224429d89151f9e0f7453944e980e60d4c19784e901ea0364119804e89d359dc07680fd09ae080c03983590f4e0d4c19784e88a77223c44990cf10fa42c463d8ad324b630c2101c5472cee03b447690c1046614ec10145978066127a101d6770a8e080c2cb88ed0466166e07690c110de03d42e88977000a059a2cbca87159a4cc454c420391da08cc07690c10a8e59dc101853ba0aa03d400292bf00665b6c24fc53d02a90016002800f124911fe09783c7006655a2101d67710de174447680ed166e151c29d80fd01ea135c84a849f04ee166c23f94f9212a165c070800f02ce12241018a8d153e585c14f87d88b3709dc07680fd09ae05cc07a94f9212a23b459b847f0b2e0384007930102ce01fc04e84892dae35ac54a4597805a4bfa23fc35108fe050a2bfd2bf2ad20694aa5819d02ca04a42aad58b2345151e29d85112b8623b411980ed21821dec0b984c700e603d406480d30032481404a80ab016610fc29b88910b4e4bc435391a3080601f229dd6770f56140224dc533287e126caa84519951a29f4544864f122d145608b81191ac9140617c8358809f40fc25680ed218203d4027910489d32c940b48547139a0d0a26fcc87138e1a0a264d10f034912d628c8495892a3e5a252c79f08f909e62678278893f0d5c096835288ff08947c0443785f20d4a218c02718060b9c5c7442d89ee440a214c43111c1109e01382f705c62e5a211cdaf0e06375a208c14705350fa619981b687271474419438f857a1fc21c6c19b28b90e062649180847713ec11d422783ba089a1a1c07327a90cae03994d6821b01cc88f40bb821a02ea130c26116b1050e0398142865301cc02b4325832e18d2191c55512390c360b9865286031b7c41542ff8dea1b1217ec073048d0bee039912a853301cc14c429580e60a5214dc07305350a4e0398292852301cc14842f980e60c02175c07305f50b3e03982fc8577101c47c42a180e63a5214ec07321510a36039946c85171e8c36740138026228213ec477102509be0c2857e847711dc4c342279aba29ea02fc05f20c9080e34a869883cf0afc58641b780e60d4a0b0c07306b1028e29190792a6a028a0a2c3d108b64d448ab811116e5028e0db81b528ca01b4209853f000e052c1c24073804e01cc02f82f901461b7c0a2816129b608ec260905503ce2fa20b0c0a300be05143cc872f05f2058482a805f05f2009c03980a3028a1e6425a8be90dbe079e436802700be0be40398077028a1b7c5fe80a328fa30242658517114a2fd44e0904b10ae03d485b95f4828b017c17c8073004e028ca3e8c09028a5b34433414580be)) (q (ReplayFast.packedGroup 6 0x6c05c933113f902e639484dd02e6131c00d851126621bcc73f88df087e4f9c22589f313ee025e1cb83d9100102469988a00809f05cc02795cf2cc2570c039801b0e7a1374b6084c7026a006c2888a11142a23cc00c8075111e433c1a9830524a101d629b91190896281c1ec8a0a809f573c02784dd2b865b04b30813502e6131c00d8a6d14ce242c1738f9714862afcb188a4f24be106a027c4dd02e6598402781a109ba5b04ae19661026a05cc263801b0a2214dc21f8075120a497c00c83d9146211344d38a3c80eb14442638537087e1374b6096610e5204d4084846d0036149c9c184532162238c43d83c900ea027ca6788c501622afc515407580e6006c4ca404f822a1ca409a8109098e11b400d85110a4e570cb6090b111c623a42d390c310f6225c1e4804f14922994746801905ce28f403c874301ea17c4064840e809f14442638537087e045409a801b2706112c5cd8a388037025c03a804f0036009c5cc8091110e2e32048c0b9009e006c03a8027173203fc5999677172a024404b8511099e21bc5c493f5112621f4af1927f172e1a9c3cc869d134502e64d68091acee013c00d8091012e01cc05c80270036013c03a9677172a2e648658b8f1716221c4378b8d28ae2e2205cc04f003659dc0138b97171e01d45cc8b95012e221c5c6886f1712111c92991b8815b036420840978112013c00d8027172603b484285112cee013c00d8027172a133c0d98537112a22d4449887d1122169cb668ae3127e2e3c8b78b3300e621bc5c485990de21c1481f80f52b861a9c37c84ad0192034c8f683df1716468c2b185f1171a18a49714089803601d4013804f173101d63b8961f011201d4027801b0123009c5ca8b8f07aa2cca03ac4dd011201d4027801b01da1444013893f171e2ccc067959109ee13fc282810f212203849ca8091020205145c491ed171502463798503098e2e340488b8906ea2e2c4ae953315c6223cb659341219e0c143c48778812347b49fa8b8b111e025c42f90cf12662e4a044d67700e601d4027801b01da1444013893f171e21bc5c48089013a04a427b84ff0a0614140a28b8b0a1a47b435380c9085a45e4ab287b081132e345ca893f171202449fa85d91126390c5474075ac3e006cb3b804f004e02e45cc804f003601d40138b97172a2e3cb6591d7060a03248694075809e006c0138075127e032a03ac1150036009c4dc804f0a221be45ca8b8f1712022403a8b9d0bb2143405640b9803659dc027802704662e6443780b90197013c00d80ed004e1be45c78b89013a14340948b8b09ee13fc1cf40b9804e144400d804f01232b8c5ca8b892d0e2e32044c4571725020e22693f080eb009c5cb92b71665016e84482cd0525013eb0f886f0112013c04195b700b6133c00d8511004e02e4b66809111fe2f6403a8bf3169a2bf411c82b90a6e0b7c18d888f103620a442f82ad059607ec9314091ab6e133c00d8511004e0ccc0659533111e224442f88550b4e45bc5a380911489032e01383d5169102e6041801b004e02e45a69331180902e602795b700b6133c380801b0a22009c06596cb02b6060c37880b9060a54749ac8b568197144401380cb17aa2f945f88af9088e245a065c4cf0a22009c4e085371122169c8b78b4716962b5c29c8b568113013c04195b700b61c0400d80ed004e119c5ce82eb05c62cdc04490cb29e61b947f98f17026606a49434089809e0b8c1ed807508ce020c02d8109011226f403880b48113016c380804f0036009c56b812516ad020e039805b099e03b4860804f0212006c28880270112032cb668d0d110e03d406480d901a60f1c00c8305012a4814066808311fe01d45f98afd0862300c29b8727111e3a344e1882903fa325a041c0272386020a066c4f700e61e64216828f09bd02b655182bf17aa2a8c0568be48197022402d84cf0e02013c00d8511004e564437884f70a06141469b80f5019203641e3830506720fbc0ad818301724d648f68c0481732f545f28bf1088e4072044c07300b6013c00d80ed004e0f6c2338b9d00ea0b8c59b8089110e432c07a80c923862f845fd8b05088e0b5a056c6f12c7d02265ce80b881072fbc8f68be080b721bcb0f804f0036009c4dc805b010602245ef8c01019e0ba499891ed1152305c5f682eb2195022616f804f2b6e006c01389b90a22137404480ad019623fc5ec807517e614dc998888f180a217c6248c8a8197137402795b7022a006c01382e92122425406591ed17c24cc48b88be28197009c5f7933122e22fc2056c0c92121022626e95b7022a006c076853308ce0bac85c8b9d01121bdc645879d015a03da044d591067213dc281810f078e4e5454d408380b6006c0768027207a2d4a02dc01b004e016c041967717be30048f68bec810701ccb3b808880b701cc00d80271372013c08480ed0a220324640896b12da2f7c600846d019a032c0448bed089a4e1c2868365111e2244449885f219e215442790b1182e5b344438b0317f20e2c9318e8d0e2e412c1d8857b0c561cac02d808329b9022600d802717be013c0768b9d08ce2c0c1718b37024a06a460b8f0f110e0a22027c86f0112006c076804f004e2d4416f81ab0212421400d80270e0208ac4de80cf00e208043de408990de0222167c2cf07210cce01383d5169502260d587010b1e) (q (ReplayFast.packedGroup 6 0x2420c1c135014a080c0b0801b030606849988a6683430b9c084801b03424cc452184b51f2e293c2669555146d068600d9331148627b4a5d823925f60b6a0c1c01b13ea27f414b8a0282c3015402740cb8b3e2a4205cc3132949029609a80a5009e02e4267801b0a2228546a38a0701962844233805513de0bd435982790de20ae450b8b6526761e8422385f10b6a282a065c01b009e351c50384d7099e144488c859908a6224c43e884f24ee0374af189ee814b04d402780b90036144405280cb00aa280404887a1057208e436b80f48197351c51a84d70a3e2994065859908a6224c387887d109e49dc06e82b91401029605c80a5009e1c040c140a58172013c39382e70e02218400d851100aa351c0a98b8306fa135c26787010a3e27f482f937f2232114c4698893112a1a9c42788b501a243d41b180d5076202941c589f682a72e0c4f940a587a2116c052925f238210e205cc04f02a602e400d8161030721842338121016905863d0967f06fa5294afd952b1071054e05c801b02a6512c00d9147026a013c00d851114c6351c8264153809e59fc3cf80ff296241d4a52801b0a3e14c4b529255009e147c00d88b70242459c08980690155010e084830500361444173914f231e597c46d88972232058494f804302a619320b0c2e113e502e600d80b9040658b405c82030036512c02780b90406006c09a8055266227fa0afc1dd1eb502e600d815f2c5a057c09a804f0036284c6a38a33099a02e20afc04f02be04d400d851114ce285c53695e711b6225c6a39119146d057e09a804f003614440af8a1514222bac46d88972232351c503415f82be013c17c88c700364cc428f848311e2048416c415faa62013a0add47f0d7e4aec880414586621292092ca6514d2539c4ec41178a464e9a074c4c7256d032e5329119146901d63588116809f05cc0278075026a131c00d842f142a032c4f780cf0d724bc42d388c301d2578c50940e9885e080a065c01b019603a450b40cb803610bc50a84c7256e27bc03980cb14261ac41a98305022f434c08b815e8197006c2178a15098e4adc3a289ee80eb04d4027842f019601d40b984c7003604940a283d51401051600d84c712f604964ff82e914d1032e09a804f2d66013c06580e98f420582065c075009e01cc0b984c7003614441a98305067e032c5348a6d0dde1ca446f843f0a51032e00d807306a60cfc1738727044208f203ac135009e05cc03a87a90036032ca5295fb277a1934217890e8197006c065842f0121032e26382e902863f42048c09114d901d63a2804f82e6032c03a804f026a006c4f783d51425013e0278075019605cca5284dd0d4e131c00d851101ea03f406484bf01d64bc43dd81350b4e28444488537223210fc1df8a0680eb032c0278173026a0494ae1801b11e628442888a1500ea284c35886f10362281c07a84db263e415406480d3003212fc8dc859507b2164c12040cb826a013c06580ff02e6131c00d80e913fa0ba416f8a650f364e7c1ea8a63294a1374a58818324a903a6065804f028a03a43cd81730036056c067879b2a120f5411c89e9044a1cda0adc14306b103a60848173003627440748a691402033c16f89bd0f7a01c458b40e9898e006c28882e9231e236c44b91770a6e446491e843f089627cc1b180e913ed051602780cb01fe05cc3cf94a509ba52c425292550d4e05140ad82e303070cc407a81eb01fa1684804875f01d64e540e5415b8036280416f82f903d505168c788db22ee29dc07a40cb809e032c09a80750036298c092801b121a2992065c13500e6013c06581338f360d62065c0cb009e04cc00d807305c606dc19889eb035208944428ee128ca295c055413382e6131c48682e71f2e1c9c00d8a3f062210ac4688a4b1052531467c89e8824b1e6c0b040cb809e01d63cf8160809f04d4065804f02e6006c5098a1700ea0f544f740758036284c37788f3142205cc263851100e6570c09280f5263e034c00c807507b2223c50590cf0c4a50dc3bc4125ab86284c37788f31422281c88c9647111e2244358885f219e169c50a89290aea282c504852308b60f449a8910d157e033606980f48197013c0b980cb026a006c066812507aa280a092c0cd003604941ea89fc824b033409281330dde131c00d85112aaa0f544fb8e7f08964d62099c01b2162238c2d3916f1ad62772092c0cd0dde1ca400d8511024a0c7c9f3412587aa27ca080c35701ef04b417c40cd898e006c05c8a6a819704d400d80cb14ce006cae1890b02120b8c06680f7146e136c07a931f2aaa57e40648019149e087422584651156290a07bd5c30036242c288911911221f840f880f4819b0cfc0db40cb809e05cc03984c70036144405c89950dde570c394807306a60c14858935911d210fc44b80cb120a03dc51884db019903de9fa92f71491032e21f86ef27ce112c06584db291a0336afc89a481974bdc51640b98e52006c2888a630de60c7c9ac93e7089611445198a4b147e441c5318d6b13d1013e09a80b9009e05cc263801b142227bc50b92b7142a1e943508a8b1f020d5c1178cd7207a03ac8b5835901ea2b9c10293950ebe426c0e540b9826a013c0b984c7003602e450180cf05d20b7c53687a50d4208e47cd8e1d1f1e0adc4ed903d15ce0d5c075916b067e4e5484d81c88173) (ReplayFast.packedGroup 6 0x34435386df0466144400d83dd123e0454158800b002e0054008890b120a08f437782b92c8e4b7447d843f29190cb6178805684670124134852107ba247c4a482e30dbe015a08ac269056210bc001835f022a0d8481d84b9046609a4217841e84d30124196886104d215342a18619279626d44c482f70bfe01dc17c8db884d3002c00b8015002209a400d813529a909a6024832d04d221849e54269809204541ae83610a9a150c134851f06d509a600d82f7001615342a1861906960554039813504d223f21a5c01b05ee143c15884cf1ade01cc09a88fd11e21bc415c934285630cb44d7801b1da501261588049004e0f42158c049069d07f63818f7c80930d2c02789b505ee0cb44d782b102e6153c2a186e10016005c024807301c224e40aa916f019e42dc6fc84eb11ae078c39f404980920d2c02789b505ee0cb44d782b10a9e150c370854d200a1e844d486132bad01261a5804f136a0bdc19689af02e6132c15881fd24a601221a5c32d004e0d2c4d7804f12dd0d2e0138391205a0d2c1c8c3e9022a002c2a6801706be00542a180110ac610bc1c843e980360d3a1bec37d0f210d2e0278b0886930d241a5834d1f710d267af83491e9d0e4630a93cb07210cb61f493cb065a15342a186150016005c00a8011072351bc1c843e987ba0cb408a800b0a9a005c2a4845b118a10d40ae865507d2148c48f43e987ba045422d8435065a15342a4800b002e23140ae86550f3e14021eec027069e0f4600d8ce886af1e1421e432d804e0d7c08a84b91a1a08cc1968def12e50cb6013835f022a12e44778d0d046611841b083d11206259c196842f06ae26d407387250206187a1e8c02706be045425c8d0d046637bc67443cd899a4e021cfc1e11cd50e4600585430916072c039815486fb32549968da086eb013c02b40ff81fe257a1b5d561081a116430942db85b637cc77881cf1efd0d5e37989b686730a0c06980dd00e60ce47ac835d2496016c98f8abe867301cc19c8f5f1e8e0a3c7b182831e720d5c0548d251eb609c41d48845108e228c3e6969d00023d740b89462867301cc1478f6301ba00b41c3946b1eb205c42b08d2500460ce405491fd1eb60f6c1d486a8867301cc06e83871eb251ac6928023051e3d8c2b081711bc200f402887c510820ce41ed840306d60ea47ad433980e63784a358d2502e203741c38f591e8e0a3c7b182831e7200b403e833900c60dd432f86871eba1c0c65a437580e632fc66183571ebe185c9f08757212d0d5e7a38de106ae518c0cd829f1d5d0d5e6928f471eba1ff43818cb50bf61aba19cc0731ec90c5e1e9909708150c5618a89df15ea0c645714315862e0c54a1e4317942e0c5c502433382ba02aa188d62b08e50bfe3d0850085d34a4c3d642e183b607147888f170e063bfa16dcdf30382076c79842d996e217ec16bc02717d10b365118135180d0b2ea1889ca855b006c02b42978a4211c497f89c9194e01e43a8874907f210642494289a0f2019405b81130bd6332c0a54279ac12028a13ac1e51efd098e0e68ee284c335bca3289c8849b443c23395bf0d2e16e484e42458ada41ba121d3df04862a5c5588ab72162238c2d3857484870afca73919b11861ca42d38ba90aea2e7a120c165033908f647880188307147c0684125830604920aec09f02b908be08195dc84571b5408a845f086908861e888ba84071c848888242840338541308263049a37c20fec04f136d07ee2e3903d1c0e492c9aa41f18cda3d720e4c259212a09920d9c29b017e0a4a0d8c04300ad06ae0d08352834f010c43b41a185a60ca20b0c4ad2b7505660278a5e82a704646ce41459f36425471540cb82e2032a092c057024a2f1416f8b7a824b0bd41738b3c818702ac05a845f28d102e60278ac4814b0f545424091848a0962040cb5d15122dfc2ce8b5e8087013c238801b014a010c05c80c3010204d45208a6902c2280416f84d7057208e40488531135627ac18d96ab146a1134092881d1042205489d87c10596069c0a280f52b8a032413a414593d62764aa881591ab629342308ec0824b0c6c945902e8123006c04840818172010c052801b0a2204d45208a6914ca1bc42679383112621f4092816114020ae438680810b2628d4264949c818702e400d90de8173029409a80b902c2030c0d0814500365aacb2081528343133c173801b028a3e5c5c189fc828b006c5c18efa8187013c021801b09ae04d40b089ff120e029451f80b90e4e0b9c08480c314c65aac5198083111e20a4998912114d60c6c2c689e8818727fc22884b51f2e292c2668a3308be030c17c934a817304d402180a500362824509816113de1acc37882b916ca4f442268a112d56281a021c0a5009e11c400d84d5030659fc07f879f08fa051437b92550c3a010c09a8a411212285450089eb2962294c35080b905fe41d43238a6513222934b0989d9253e27e451a404383060684027967f0f3e11f437b8135294a294c35380431a1a02e2021c04f0086036c07a41a183061e7c027967f01fe1bdc0a2847d09aa0294238801b026a282447994b10d4202e483a8961142226442fb8fd31f5a0a7c76d41838036060c86f8183014a0584101801b0a2204d45048a17142227bc39285f712760bd43a184291416236c4ef88972aaa44645034183826a060c00d804f00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc006807506a606dca9782d3052e0ab4a0a407582ce10bc0b9800d060a0be41ac8fd10f4202e40278ac700ea2b220b3c42f2c3e059a0b4cab1156e113c5614167801a069a0b1c1c129e1032e7bc81fd1e9d0166050835300b20834958405981420d641a9878500b2032c3d580a106a60d643c2865911da00bc0b4807c80b300bc006816709ba5b0403e91fd00b259dc0b4841709ba1c04050835306b21e1444280f5090e1c64125828302c607a419f416989ba00340d380fd01ea130484d937d0439059e050835306b21e143d540cb81420d4c1ac87850f5602841a98617005e105c00683410e021374b60807d23fa016444280f5090e1c641258283067207e40658de71f72059c6a040cb838a2c7406541638c2e058c0ed81cf1dba3b7c14f8ea482c70d040b181c11bba347c7828167807a120416341639e9e3cfc14f8eb6824330ec8be410182023a2449a8f5c820304040e981e11ef1040674d81db1cc903de0e08cfc801b05c409082232b8605442b6800d12ed032e0ed81c51d4d003e00585c8801b04840b88b25020204840b882232b8605442b9835304d6122c29e8a8120f615dc248856d060a03dc10c833102da0034007931f2d821ff4059807d022612a425584c509ba10041fa85070e46013c1718bc3178e032c155412182020d4c07b8171024227246b78065037614fc2a281630b961224102826082c701940b884dd2d82058c24485cd20aa28bc07a825b1a5d058e102816a824303dc0b881211742058c0b381690911059e0058617174234742b385cd09ba03f4232931f1a9a03ac10e801882c703dc0908617174204041a9835902e20cc43d584dd2d8205b424490ed0ace18e42e685e301fa086c6a68272824304041ac8751024207240404121820204841ac87570ea21d2407b95c3051a06cc149834302ba48dc98d93ad02c64bfa090c10106b21d5c3a4959701ee048404095c32a6a002c08080f702e24bfc35a90550ba2059c244412180160d643a8824b04b209948ee902325fe4c6c090830a820305c442e810106a21932135c2050b6103de0b880f700e606dcae1835904d605442b6853d0ae60a841518289042605b424589450d210a8e07b8073036e0d640b8826b2b8605442b68976802f05cc5e2815918e630ac00b8c4e854305c45928976852f0bdc1ba42898a7a14fc85281ba81ef05c411180f706b209ac1a9427381d60572135c26b06a209cc4e4806503761514144868d091208140b44289a03602ca139c6870d16122480780b284d70d4497f8d6f0bc61a2c4be81ba84bb04d4123425b897e12c48e5424784960cb210fc0271435085e10b8321145107462128bdb17ea1124603414f804e50ca0a6c2d3009e0ca207cc02717b503de21782f881430be400580a101ea1dbc2a0803300e6409c0a6825b01ee050c07c812d043e42b454194ef00fa0c040b9814f009e09720a7c6b71b1207147c0414d814201cc0a68009029e150414e94f904b603dc0a180f90fba091c37581d11bfd097662085fb18d1096e050824fa13603d2113c1d1049e09441138dfc849f38046be41d19abe07140e882511b19087e1808e3883c71bac10f825103c5087e79f8da303863be207bc143014203e407b8fd3043e408484d90731c6a09447d6421f84d6094c71a8a831f59078e6af8e02839706b416340a18286078c0e580a101f201cc17c82af025a091c83b86a30eca148437f82a3276a09ac31d41e3839602842a9854b055e0bf20e5c073014243340e541d5a8be32420e5c0f90395028607c80a10396028407c80731c8e18eca4a825304a24ed415186ff1a5e0be403180670e9a052c64e8cad038a3282050c101014203e417c87610e9a03d40ea90790b9e321412e850700da502419781b483ab087c2e781d5049e078c1bd8d8e849f3cfc1278f4e83ab075465d421f843e096a12ecc9f1952320a050cae10b9e03e473486db091a02846d6825d1ad903e60398617025a1d3c3b1875f01f209cc2f193e32bb641e484386151ce6448c8358cb684e7185c150875f025a4c6c07c87630e9e01cc13980f915c204b40398289052e1bfc25d905513450a8640b80f4852f2b8414482a11e8509ce8118272851335e46c0420184022d6a134c4f526ad08ce0138233169d08f61ce809929c108ce00d95fc82df009cafe416782ce35dc592804719b627240b1c4030165001600280f48103058c26b8081002a148407c8e0525fe47d465389c908e2006c6438749052e57b20b1c04f00290206040810d174e03e4a328d6f022f418c055410d81ea001402492bf0b2e05ba040c0f9022e020407a8353040a0122040c10d022e178c07c9597085e005402793970a42135caf286151a8e174404080b71ae5045e086801501f20454027939708e2148426b8c87194e4bfc3a4875123ea57b42038182822b002c07a83592aa6425444280490eae1d243a88ca725fe058c3528ec3022e3d0a086c0f92b2e0054027810d09ae38144e4410daa1223b400a80f9009e135c7028d6f1996135c290806523ea1aec03e8d47021a019426b81bb05121514301827c821b4a4432581ba8217009c5a74015804e2d3c00a80f9026503468578a0100362dea002c00b001a0012024c1a3204a067200bc7290215005602b82e3167900461a1810d2aee0542005c233026a0124134852106ba) (ReplayFast.packedGroup 6 0x1a4434b827f0fd1031e2338095024a02d2047c08f012a119c13580c7001a00dc00740c784d6119c06386910ada098483840c784e6027404d808f012a119c11e812b00e605240a3800d04f2197400b804f0086432c11f80c70d4909e62d695708257119c11e826b04f2140c078c09d01360254233910f049a1054007909d01e214f4095827f8f0a1972139c26b013a026c23385c32daa1a443ce8273047a197429e910f213a105213cc467221e102a11ec08f012a179c2f2823c84e7027404d808f012a14cc0a3800d08ee043c82c95710cb909ae233826126c202d2130c08f012a051c066800c84bb3d5c6d881c31e15031e1478285018d090e3d6837c847b14cc997800d024a00dc206422f8ab20eac13742239b4a359412f8dd68437087c09a82d683fb04d450d41819816006ca21408983023aba024c049004e0b3404481fc84330124108cb71026a009c10680491445083600d81fd80922dc20fcd64d0019073608a871c836f119415741b1836207640e08cec836333bc0e68d14835f3ee43818ff68357073c77141a78356069c7bc41ab8382076c794416982d206ac0ec81db1b92374423d8d62835726fc0f28ada8197032c0d581cf259e2dd47a341ab9dde3b7c3818ee8834f073c7744173882602820b5c32f09d905a67058a0d03ba389c7f3847b1ffd059e7f78e8703ae3d6a0b2c5e9002d002e00591b482b7002c0ad415980161e320a9c00b062505360058992825b002c3b5412580162afa08ec00b051504560059100821b002c1aa41098016192207ec00b0d6903ce0058aca81cf002c9a740e3801653da06bc00b0e8d034600592268173002c9f940a5801603ca042c00b0729020600591d480eb002c8d240718016438202cc00b01ad013e00591328087002c87e4019801640ca00bc00b0aa100360058018800b002c00680f5019222140028049085e24c417f804f11da537c02180592b8601540db80d30a5205cc1828f8708d2119c03880e31702005c17b84ea80b3034417b8056808701242178042809f002c0068049085e0bfc07a804f06a60cfc08680ed2b86034c86082f2809f0034039810c8093002c002800d1d8603d4064814306b20d4c024804f010a4b9c08695c301a6016402a93850f3e1e143bf817300ea02040388abf00f24c7ca048043113e0984ae9909b202a052487d855102ca08f40d18593014a2ca40ac8c6b189e353c61540a585ee4b3c2758975164e30a46268d4f18d1020605a80ab091611945d096db008e419a03ac6170a4a57b42454059867e59dc3d5404f80160034002814306a60cc4024835902c21eac26e903d2d8203ac0278617024a570c02a815d1f0e00640fd80b30592019c23589c900b210f2027c00b207a03ac26e96c100ea2afc52340498016003400280812b8603d406980491f0e05840ae91b10032019c36f80b3157e0dfc03888ed02e6050c1ac879b2b2e0d4c18280c9009e038c0528c6d178230fc90682e3021202e2071cbc30e5a31c462082e304fd02e66a99390814b02cc21f81610de202945e38ba90bf61dd405c846b173e532c21e40b9a93a55542c99125175d0296265851705c6042408e87df0fc61f9486790b710b248348c38c4506ca17ec1f683cb185a55546284049800a050c1ac879b06a6260c00280810dbe013c0a183590f36565c0248c6d18d236445e04049800a020436f804f01ea034cae1814306b21e6c024800b001a03d4002814306a602041ac879b2b86029405980d32b2e0cfc076886f218215fc1ef8d2f2136100c8d140a58016034c8da833e8093002c05a80ab2cce497c0244085a8ca58940554049844a06bc0a98f60800b0034002824b021a0124b4782f10361012600282f9001a001407a824b00920d641a98331040a084405587ab06a60014125888509ba121c03a86171391001600680f504960124002835906a61e6c0428205022a2724180804f048d0216086800c800b003407a824b085e0284276807509ae00140968049110a1c6486b814c80eb002c006800501ea012407e810d01d60844313400d82d605cc0068167034e145c03a8ac308da021447695090356274c56481a1060a14b408180e70de6565c54b80b9241a1ca426588e311ca23a443d88490fe60f241c4822f08422ae4a6784e708b6090a042c00b02ce00340b581a702e629d40b4808503f202e403a80a501c6570c1828327078e274a071c173017202940398ac327be17445588a75044a038c8b98ac90f3638c20fcc0750f4a573c04082470e5e52c45298a7081c703245588ac314ea08940b985170172174405293df0de245cc039859515921a9c3cd86fd0c024f4c76c4085801a01d456184db10de415407a816113a603240428ab907b2117c400408582060c9c0718517010a18a491492b5045e2adc24b87ed0b66096a0b4c1a702ce05ac21f816909b605841df81c9843a28ba0b4c00d00ea2b0c53a8225156205a42248ab90a5e0724564879b152e09e4a9041c9801a01d40e441a7809e05ae0b3800d00ea1b7c040961f02d6091c12e857d19ad05aea8487bf02d6274c54b8a7505ba2b120b5d50902d604d44e2416ba73e0c143df879b19ae0bc411c813513aa275c11282b90621059e21b816b00ea00340d382772c3e059c0e4c04f158635ac54b416b801a0be45f3835282cf013c564407582ce)) (q (ReplayFast.packedGroup 6 0xd460d09000869f06840d482251dc254d47af434d834201940318ca71d86227a1a5c1a1190d052ea33814a86831834017807d00c6519ca358609064e1714983846927b62604453839900e90bf60d083131eba0684017831326c20bf219fc34d15650bf67fb81c509ca3c42149c1a105f909660d08259052509265678248867300d45684331834235ba15ac1a1091503162989079018a141a004c1a10011060e5fe8bf3088628ea070c18301c107d60fa8123068e27820b7c2b514fe0afc5a9414f8036009c0b78135029e2892197c4af24f90cb62b79566863f3d2c0e08f0284eb4c3456e4009801209d218ac7b9004e006c606831f046d0c462a98d6e851741e414542f183b233d2170c1db03ca33ba165cee7039e3d6a0f8c1c11a3d02560308095001906be0d7867103e106be7f6866f1eb5058e7af8ff70cd23ff2065c0cb05960b840b181ae85974b3c0ed81c11e5d098e1788c991965097612e826306290b0e33686731ebd0ade01787e8850b1e14a208ed08503114414242778502000c328413f807e0eac011822f00a6089409f87c284bf27249dd8d6e81b7006c45840d581b60352129c01b1299088e12b8451043d07562e390ea829f0b0c165410b804e035a039c2770622053a004cf5303aa07740ec81c320023cc40858009204201cc019861b04bd01ce0ee81d9200201cc00490210216070c79881550a8258347d682531fa507560ea8dd303b636fc039810b0012375c11181550a8258346d282531b5d088e08580330c36088a148c95b1436286450f850d144109de0138aa8836b20f4224827682cf059c0da81db03a63a5a05fc20105220b72048c0bf01220b72063c02f018d0a4e14982dc856b0ad415b82b91559097e7d6825f1c690c4600d8aa88403080470a40899a4a02247a341df862229440ec81df193d0ca62f485dd13910c9e25b90548643066ca3143178d124f8a189c56d21390c461898a5084c70c4413142f19b0a0bc46db431584ba0c446c943139912074c64140bf85fa06cc05f825905b905ae03480b902d6044a07bc29503a603dc67f431183b207046c1430b81ba261217fc2ab212e1cec30a8749113d0bf614d826505b90aae3ab84090c2d016602c832a818b031412441bb9fbe0aac7d84011837614fc2a5801085f33fdc2af8d4085e7108c6e742f183823662176c06f2c1233ca175cba12b150b361668c8684eb3d9413a8da085cf006c5a742dd800a08ca169c44307cd0b3616d936106f90b26643909d06f90ac697091f307d50ab645788b910be225c27184e122310aae3818fda81a314fc06842a3804e5112117c023045d039622483788177039405d42a18d3e005a009c477002504b6039812c853b011c059429599aa33fa140c02717bd09de0138be084a3122caa992fe844f42848549397082907860f08c9f1956076c65241e1844e074c0f08cc8844f337c0eb8cbe83c72894186837313e106d60da8f7482e7078c113817319fd089e0eb81db1a01078e6958d0703a635020dac1e11cc505ce0f08d2482d7031414a411d9b96076c6cb40a1807e1644795400985f21d843aa875f00120284b4c800700e6443c87896bd0216426c83982eb03c6047483c817280130be40509699000e01cc878810b21361d7c839800903c502860b582f9044e5a6400385eb165e17c4b5e810b21361d5408e81b50bb602840cd87f904a20122050c22701425af20dac2272d32001cb5e81b5040a028605081a2844f5a6400380092d32001c0399545037500260da81bb03d200220b5c5f102d601cc878810b213615dc839822681af302414b888c80131d84b4c80070bd6002403985ed0dce381473982eb022609dc27640a18ec21d54b4c80070be25af4361811d01ae17b456f80a105d507566c581c51ba505aeb4c800700e643c414086eb0bd6075414e816b05f21d84750429d991e32e466c411d823a170c32d868e85031d7c17c416b80e6443c87884f70a060a040b5875f2bb61b8c2478837081a1a2c085807321b905ae17596990012001c14e81b5022605ac17c429d80e643c437541658b060592130c2f105c60982144c2891e850a5e00d8c08851f2794057428b8bd6141a144c5210dfd0946144828b1e9e3cfc1288e0e85170a2c14782511c221984706428f9e9a19847a8428b9e82198479e4289851219943378e2f1f4a09447e542899f920a241288e2d0cd238ca144cfa30cd23ea20acc67b0d0e056210bc21706290a162278bda84ff0ffc46a4279803604d410f426b8cbe009c13541d1804e0742139c4d90e3909ae1b4844b17c9050e5108a1d0896288a08fc3d51449035606a800c812f137422f8096821701cc08f81430215047e0a1826b023e09ca135c01b04d509ce039816e84d700140398f9113e109860138b32835709840d58f6903823c720d5c1db035509867ee8f0b038a3d5a11fc2ed206d08f60138b9105ce302a078c00501e104ae013812a83430014175412b8036001409581a11722023c1e2412b800a023cb3b87b081a315141e980d0818f148c83d8151053a09a4a81408f8272023c06384092b91031e0478467018e101405a40c7818e119c04a80cd001d03c6013801b1815031e04784f708ce443c20a909d215214fc2b680f10d21023e04780c700124f140878477013a026c233853320f6054418b853d0ada) (q (ReplayFast.packedGroup 6 0x3ff4a0f87ff0f960134335816303423fbc6a0802908ba3f9c0118050809b06840078de7003a3ff4a0f90a310163d7c0fb83490469007e00f8029801e02aa00fc1a11ebe0c847fb81790342007419081631fee003c6f38f5f1ffa07dc0148d41064a3f9c84683fd1fde3ee41d6801e80530c840d083a1003a058c7fb800f1bce3d7c7fe81f71a823ee400fc4a1057a356411a401d834200747658029003e0e340cd820928c6122a00fc1a11fee0684014801f003a3b2c026848b005e003c6f38f1300ba3d7c0f68cdd19c23504059803d032e022c04682131fba02941a38123010e1f443e987c70fea001450e8fb9054e0aa4000813b075e0e942889010811b06847af8029003e0074765804d1e26350400780b30116122c0178de70cb2400400287851fba02940fa408b8342065c0078de7007a01740f6841708be116c045908d0fa23f9c3e380231615013610483b9256255e2014c1a1003a3b2c4e48d6f00ca0ca410481bc803b06847af8053034235040d0801d001e379c02080b3015611747f3802300a2068400e800f016602ac22e8fe70b06097c0d087c9104a1f144208157003e0c4ca31824b1f720d2414f804d058e3e54713870120e6419c0148ffe80d715a4150404d83420a0cb07401d834200744e481a11a823d7c7fb817f02ae04fc7f381a320f500760d08ff71a8206847af800f015602cc0d0806502fe04fc7f383fd23f5003e0d0800f0152122c98681a1001e35040548db9003a122c6b78f5f1ffa012c0b1804d00563b2a026c207071900ae0be8e28801f068400780051fde007c10882c31fee00ac0e88093013203d406a833880570724007c1a1001e3fbc02582c31fee3d7c3358ffd0b060d44002801f19be00ac3d887b321161df47ee834701ae000c026809d20ba122c15b89c8809b050c1118bb92db100ae0d08f5f0b8e08547dc83491d9605ec039400f83423fbc02582c31fee3d7c3358ffd1fce0d44002801f19be338c21981d10132027401587150e22130c1a480eb0502003cad58be8805700ac13b404b803e0862015c1a10752350200fc1a11ebe06846a0804b1fce01ac7f783a9009a008c015801f0142379c065808d2001032e0d08d41007a3f9c7f783a90046197c7fb83c10d22065ca148eb503d2084c10486430f863f747898ab50f9e01741768319010d02360d0803d0cbe1a04a1d8ffd03d210741378eb50f861f343e587cf10d220440468455026e08d2050c1a100d600ac00f82150d2208bc70d9463139101ae0d0804b1fce350411390011fee1a141d585591ebe3ff40cb8499284d01360d0804b1fce350401580471bce09d411390011fee1a1417c8f5e809706846a080cb014200ac00f806b19c605b4026804b03260a7474582fd13910a76846924b065e1f6a0c9c0a108d24214ae0416d8062513c0b686910a7a11a41c140cb83423504015801f0b12032c2e08f5f053a50ec7dc819306a62a0404d8005068a168a1a9c22701650a761138275853a00aa137c1a103263ee2050c1a1014108be0d0848b1c3602ba0bcc1951f7100ae0d08ecb00563502050c01f20f635ba029c17b1f7100ae0d08bad0342007c035805300560e840508fe7211a27246b7883b2465032e0d0806b211a5a7c6b740a18342197c11783a91fee089c7f740538342008c0108fe720f63a2a015c1a1007e007c32f80530f9a220c0158ff7045e05e41378fe71d16155c01b8fff19d65842015c1a1200206843408ffd01423d7a00fc1a1003e0d24015401f8342007c0658ff6803f06846a0801f091636e47af817100d617140cd908d1d963f9c1138fef015e0ea49868bb71ffa3dec3e1422783421a3480040cb8342350400f848b1ebe01ac2c981a30aba379c05784692002423413a8352803f06846a081a106b23fdc32f801f1fce08bc1ae8eca803f06841aa835900d6197c84683a108d21a4411381a11fee3d7c0b88d091d9634cc78982ed03da007c11a8e27101e426c35e80cb0b490d760d083591fee3d7c1ae80a92002379c34282f886bb068401183591fee0eac1aa8f5f02e2197c3488d331e260bb4113c2271bcd0bb60f682ec86b306847af817100d617140cd969f1a823b2c7f3803f00464004340868d1ffa3fbc79583a90b2100ae0d0802b1fee27246b780651ebe01ac03e82271a82067c0188de71a660d4e7f382f9864a3ff2015c1a11ade3a2c7af817100d6197c2dc85c524663f9c0158d41044e379c1a886810d1a3ff47f781f707520bb611a94171d69089e0d0806b044e122c4e4802f23f9089e0d08f5f02e2197c9868ffd0aba3b2c60d8d4080d7068466f8ce308ce40047f7806b1d16350417c8227000a272417e868106a6170c2e2835501ae000c12b86510752111c7f38a1d080a4a44176435583420d221a9c1a100d63a2c6a08f5f031200145de82f980d60be217ec1a100423fbc32f8ff70d220eb42ad826f1a663b2a17cc1a108ce27244bc80b2844f06846b7806b83420f6c6a0806b20f63f9cadf94631fee0be4357406b834235042338fef20020f6c0b88f5f00d6089c17e8fe707521abc0008ff70f861a040cd90a31ffa3cac76542fd80f2016e07a8055145e0a0c02d406b834240042338cdf19c6122cadf8b7704ea4af401b8691186e01ac568851f0515089e0d0846707b6443c1138fe72b7e35040b886af05f9) (ReplayFast.packedGroup 6 0xf3c3e180bb12c617520adc0a3013a03b48a0812f0a061e149f7843c81b7001401396cd04fa03e402080a30f2e0a5c37880d709a20424106859900e6036c2e882bf0452463414288c11192232c40d8851116a225c0f382b3133e08e425180a5011a184436f826f079a0e045fe412d80fe08948f340a3800a042439780f901ae028c3df852105f60bf40468203025a0b5411c8374825b00141068297047216647d340a385c6009c00281090e020bf439780f90a62035c106859902b60d54130812d04fa028c0d48f2c86ab00141aa9013068b006c43642fd8e5e0d14acd42e3800a042407c8027052e08348f7827d111644ba084c01b000a03e41ac879902120d54013886d05c60bf2052c005014903e6002801b046d035e013800501f2035c4ce40f9800a03e2167c005059d01ce0138072868f1c7c0354073800a01ca1a1c3a107b60d941aa82fc86731a1c34480fe865b07dc0e083a905d90c8e1d5833884fb001400d8afe81af001406b424d81d60d1c1d680f7034108061a1809083fb0cc42a9801c82a704740a992e9000e421c1664153859a002473e824d215103fe17e81570752057a035c4dd0f3a1bdc29882dd01fe322c31e863721aa496438d85c30cf6054c38d806b04fa442c1009395066101260e08217001e1a4414e8469015242340b682ed007a008c1d58049266a0c8a09bc027000a04dc16b832d03f904de19883db026d0cb6198808f04de04de1f1813726e20382137c00500360b5a0e8c00503a108fe00280028333093c1af80cb06621d4419640c3877e00c40614197800a08fa0c2c18502fa065c76a41859ee60614759413787ca07940ee82ec823b022c050c11d014204dc13740a181420fc208ec13d01423dfa024c3730092069c0cc811c834306843c341af834206ba188c1a106210b2e0d082ca84c7068413140bf834202fa14ac1a1052903de0d080f683bf06840ef41e1834207821c1c1a119f502460d0809086ff0684253432983420ca20ddc1a1037505ce0d0817284a3068412842c983420b22166c1a105990df60d08cae86f70684426425d834209720b3c1a102cd05a60d08168835706840d543798342137a121c1a1048504060d0810085b7068416d42038342080a0a2c1a102890dd60d0847282ef06840bb41eb834207aa1b9c1a10ff906360d0818c86d7068470543698342468a1b0c1a106f90d7e0d0868286bb06843644109834204221acc1a1219508060d0820086ab0684aad4353834239821a8c1a128b50d360d08ca6869306847924347834239421a2c1a125750ce60d08db6865f0684744432583423f6a190c1a11b650c6e0d08de4863306847d9430f83423f5a17ec1a11fd50be60d08f0c85db06847ac42e783423b12161c1a11fc50ade0d0876c855306843b342a783423fa2150c1a11fe10a760d08f60851b06846a1428783423fe213bc1a11f7509d60d08ecc84e70684652426f83423a3a133c1a11d0909960d08d0084bf068473b4255834232fa120c1a11fb108d60d08c7c84670684672422f83423ce2113c1a11a71085e0d08f5c842b06847db421383423aba104c1a11cb907de0d08f5a83eb068476341f1834233c20f6c1a11a7907260d08d0e838f06847da41c1834234920dec1a11e2906ce0d08f0e83270684753419183423c420bfc1a11a3105ee0d08cf682f306847a34175834234c20b6c1a11bc1058e0d08dbe82bf06847fa415b83423fea0abc1a11a8904fe0d09004827b06847b2413b83423f82014c1d9005104de0eb800e8267068477f81c51e8d047608e81f11a5504760e781db1a2904561708d2a81c303840d0811502be36d208ac1e5023903860078f7503b2372a024c049039e07047a740a183b60e7a024cedf03b63c1200cc1a10a4601d400c86cb0ed100660d0807500324582009c0050342012400986d3003a181c0ad804900261b4c0d981a125fe0684024801d0026028420180e10e921b4c14d802d069a003444481d1038d0286303860f022a101c20187490da60a3429182730b5e0a6c00c802d08ea40a455d4013803a02840658403080e0f040d0804901c20074307834b0ea21d2406580130806071c092c12511120742009c28d08ee004c17f412388ee043c17f40eb8342071a06bc01b17b50296013801b17e902860d0801d06961d243a880e100920a3497f8ec301d60d3444f8013024a02842e882412b1502863a8807b0e92101c0504013851a02f400940a1851a2aec069801380260a62024c1a1014a028406b8048814306841a592ff034227240d0807b0cbe0b7430787510e92101c6538ec301420bfa075c1a125fe100c4e440e18342035e30689c88197068497f40a5834204cc0d0872f25fe2724761834b0ea208cc0d0807b080e14c444f80a18142038413240a18342004c05e82548127009c10b408d804e0b9a044c1a101123fd2045c1a10dd1022674c8f76810f013402ec053075234840e08d2c80a73dc40e08f20809b3ddc0e08f26808701d402187ac80970684044404180362db418d82368053077400740218342064200fc1a102e900760d089c8801f068400f8e8b003a012c0b18d6f1ffa3d7c3358fef08ba3f9c2b28d410312003c6f3803d03423a2c0108fb900a21f143fb813d1d3e0c3c13382871c4d007e0d08f5f003e3b2c02981a1001e379c0208f5f003a)))) (q (q (ReplayFast.packedGroup 6 0x28741cb8377077e0364018851500ee058a02cc00509b657e412b851101ba534c8bc80590d36003422183d9143902660028057012e01cc012821103d6088c04c82f70175025e002805704ae00d402a95c3119a0c341bb84c70286025a02bc00500aa00d402b82568133001412b86df061a131c01a809700e60094177803b000a131c682889310fa539c8c682110b26020a04bc0050a22570c4668377042228749c183cb112221544a34025800a095c2888025012e00ea02bc30d01ae494c8f64039800a095c01a95fd000601ac01c8057013100e6002800302e214443d187990076053c16886ef060e287c290803916de164c2cf808301ad00e60028443089a287406b8ae900721a048b3822a81330014108822301310096035879700490266002821102e2095c288803b029e296204bc00502e2095c1c796ab0422088c52c408388d235fa035c00504ae00d405d806b012e00ec3d684cf01c601cc04184db013257e40618a1d08860c72061c00508d20ba444c8397018608aa04cc00509b601cc12b803b099e57f40a780f505ea1acc06480e72a6628748e883d91202164c0f1809901a9039e4488893102a21f413d87070282164c0c64083800a00ec12b803501ae3a0404140e3800a095c01d84cf006a038c06b82910106015444995fd10fa578a071c4690b8a35fa04bc06b068e025c06b85c1004a221444e863300e5025e00280bb04ae00d422684cd063901ae00280bb04ae00d410887b301c601ac04b80d7140a1334456406b800a00d450e80e7000a00d41e583bd0176095c28d80e907da216446c806a81d30014293811901d22812073c3cb0a36039a035d4bb00d503a624a8392804b0014012967714410096002803502e2006c04b8057143a1ebc22185c108d216ac01287b70309039600d85fb00ee039402b807281cb001407a8885019218cc06b83cd23da224450f885524724fe200ac0050f2e039407a80c9006a1e8c10880e3026a03a45fa91f701ae00142fd824700ee0ac400a86df17f903a628d83cb10f2039e429894681cb0014a0d4057800a1e5cb3b92d5000a00d43d1821101c61e5c18a805681c700141408451088a025c5fa4057800a1bcc29580350a361e8c108967700ae0f2c31286ab0ef24fac24e88e31442040c43d872900d5015e002967700ae287409a8bf480af001401a87a300ae084206fd33100d700144a6823680af1bcc04b80d70b3a17ec03b87750cf100d6002827917d1000e00282dd00060b7c11b800505ba000c16f82528007037c28d83db05ba000c00d813500d6035c02b80e300764fe43689109006a4a6c15440e3800a0f344488855111e217c226815f03d6055c23082b9143a1a6c1d58a4480d700141ed84db03d611a40af8443143a0f5c57483970b6e039c07a83bf06ba4be202bc3430619000e002805701c62884001803b00d607aa071c00505ba002c8eb8237019208e40a240df800a0b7405d82f501c6037c02b806b0076000c12b886f0015037e00280e305ba02ec17a851b003604d406f8a2900d600ec26786b3027e551494280e52a660f3450e80d701e615a457440e5800a1acc44890c326be281206fc005026a006c17a80e9143e135c07280d708d2057c2218535143a4b349bc80730b82037c01d40e5800a0bd40ab8725003623dc47a82330a36113426683cd02be223c448846110be21548618a1d0e861d0474692630e2e29142f985fd0d5a041c082862d007a0d9a071c2dd01760bd40f540bb800a0602056c24d0782035a052c0050f720cec0d5408d800a1a5c34887ad0f0a190c6e181aa8103111c961405989a6486201dc0050215002e013800b00e6028c01d80d701e2016428780810176167c15f869b088e11340528d4904dd02061a380a280b3028c02c83470175016600280f9007608f4078851d0e4e035c268800b00e6167c15f830917fa1bc446986a700b203b48ad84d70922147c84696cd0936007a02cc005007603c40058073014603e406b808d00d605bc05d859f0d660b02005c005014600ec07c80d70016023403580bb09a20ae407886f10a3a4b42005c0050076109c02c8081014603d4ae180cd2182002c05581391a5d020600283352c9d017e1bd868b0341016607680050076028c02c80812c3e02b4aa189cd01ae017c93380e30082069409d8325061e052402183a701ca013c955824081c7020402f87d6815b001401d80a300b2020405d80ad03761f5c02040598b72170c071810d0d021a1c3ca86fb0212080400e83310dc2019409892a3268e0162084c1470fae03960028041026206aa06dc005084d02ee0028027052d028e01380a32d9a09f2051c03b01e208342fc81e9014603e41a7820c814700ec07882e501f100ee06b8109004e0834b66827d0076212c42f80a300fe039404e80a48147450400280a30f2e009c14b86f10212035c268820d0b3200ec42888c90e0a1a9c076884f11665b3413e850306d217c4097816106ae08340e880a50c5219d201dc00501b6009cb66827d01461e5c14b80d709a20424106859901f2056c0e880a5071618a41d983b100460d6c096800501ae083414b85990076232445a8225133d00ee00280d7041a0a5c3149301228203b4860838b02e21bc42688599223a1c1415c86a701ea02340568369019200342f8803b25c647a402888b3055a) (ReplayFast.packedGroup 6 0x21bc041c13501850206022800f056a020405a8469076e086407b930d015502060228331211a422428f800b221e06648ad40458216032c05a808128ee020406b810b008a098c08381110756047a040c0ab02160dfc05a8469019615cc23286151d86185c041909709b60152022c0b502163b0c1bf8689008a043423283bb0c2e020c84b80ab00ab032c07a96c1006602e2002c09b024e001412e4045816a1a2408580cb0ae63b0c1bf8055010602ac04081eb0ea21d2438887150f2e0114060861508d6425c04e80bc818315cc13f812b017b24dc0874081816a02ac03f80550d12042c06585731d860dfc25e958b048a18542c28587044207ac02387490f2a09fc093808125e60304092408181ae12c4036c0cb043203d401d9085017a00cc11f8333017e0c3403680c50a1618a40404055816a1a240858ec306fe185c31c90ed17420bac1ff845b0bbe425c0f580550e221c545aa823b0156049603481270225047e0f881c302fd044619081c305f1043e0b5815481071d5c0f54037810600dc12e410d8ace1a2423286148217279405541098a4617ac15b4103838a19bc0c840f781ee0a743378286809339f40078049038a040c0bf41078382041c10b410383220eac17c40f9838207740f840ed8346007a063c1c9051a07b4560817a8097012c33886630539012e0fb86650541008607680e6803f01cc00f946306e5007e03980c7009603e400e806500fa119c00f801d0042405c34840fb82e604041d58266811b059c0eb83a904cd007e046801e818f012c07c802f031a007c00e868d011b386c059404fa3160072025c04b06e601ca025c21900e603e4007804f0e2a0234025801f2d825122025cb67117e012c332828d02fa09d2046c073263e5124a31801e809f03ec2c9821900e603e4aac803b0ba208fc02382cf0e5e040c15b86a7213e15a4688804f0b1202341828ca300061194063801e820708fc05f85090a46037400182c50d3503eea3180fb00e603e408184b1059e007c2c48d112bd60da4094410380e6042408584c10206007a085c073021203ec4a180f9003a007c70d8103025e1e0c9c7410984e608d40c48254820714cc13640fb8e2a40fa07cc103016603ec22e80f928d601cc00f94510b121c5487c931f0785041e1d582ec820b462c03e82ab0c2e0d3476187492051040ea358073031a083c00f40fba8d6063403940f98d0e03ec07c807281f751ac104821700e6063c0bc40f98d0e03e4343946b065e065412f40f980e6061c0c5821480bf0ce402f40f78cca198410b40f38782068406b40e9835a0142073d30103f101b6013806c81cb0be40d983a902fd010611f8002800b001402040e3800a060a06fc0050249010e002804281bb001411140d9800a075206ac0050435033e00281b48193001413040c5800a0a8a061c005043d02fe0028256816300141354099800a0b5a04bc00505b1024e00287d48123001440f408d800a144a041c0051b8501c6002969a80db001450e406b800a2fd202cc0050f65015e0028c0a80ab00143d74047800a1ec201cc00513c100de0028336802f0a5407b8265037e05fa008c489033e01ca005c03909ee13fc27d85050022101c00593ad0195002e00886050ae20fec887907b0016170c02b400b800a00443068407001600e428284fb09fe13dc9d68242802300e40088b770662118c8878579006e01541c24011802200e427b8505006203f400e8017173a2cda00bc063281235ec05f40118072018c02d910e80170d6401c8505001641ec00b8331003a0ff403190390c6e493434894e506e2550c2a580110121005e005907b0072101c30290390195002e01c85050a0613fc27b80170a7e152c30286370bde30dc03680c5008e0cc401883850016044ca0482590182121407d4047802e18dc30280390a0a140c2f7806d011e502407a4017802e182c0414017807240e400b8361080e0b6a00bc03920720d643ce804707fa101c00b86810c861e140d580050082023200bc0392072011c203801d221e0ff427b8691186e16b484480170d9a456a023c04f0072141415a80cb07f6056433e80370f2a068c02c80b1008e01a405c942122f241a202cc00b021e04441b6907c80af2df402c86d900e22034844403988ce02d4202840700721cd402b907b00d5015e20380570a7e020e2bc81fc80af101420387350072015c035c5eb0039015e0028407080a1cd401c83fd221e023c0358b7d00ae1a5c34880430efa18fc2f5833d012606aa035c00509f213f403580570d2e1a4402190590c7e1df40dc80a480af17ac02b406b8b861a4482c81cd0db201c4934858b26e501662e181cc80af00142d6804305b500e676183f7080a519c2834025800a0d12001c005006a095c01295fd000601ac01c80d700ae287c02c82110f32037c16840598a42135c06b83cd1126113402c88350075016606b844d01ca000a02bc0cf23d900e60028025007201cc01a800300d657f426d80570422088c03b811f00b2287a03bc0f5110a18ca02cc0050a42095c288803b0f62133c15c86f10e5e4e0c9e8869b11221a9c2c98855242e0adc8e883630be20b4c50e4057800a136c924846926e6047c10e839b22f2035450f4025800a095c288803500ae025c03980250132020c23485930b8200ec15f80590d36001423484db0886)) (q (ReplayFast.packedGroup 6 0x4627b80a92281000e00780270022000c29180251cfa0472012c0010a4614849378053059a024411f82ef0075006e0af804d1cfa022200ac01b00ad000e0078011004e1d5c06b852300a2007401a8003047e00ec0248015043201cca3181ee8023148c00780270a4200443ab8051003a492c26d8003047e00ec44281fb0242518cab9401b82ce39f402781db0691004600780110a42148c01883828023003c2918027002239f416d875d28d6411c020803a80230224050834b2316178c016810d26aa415a007c0590a46148401383312496017c012821900ca003c0cb801b002101962fd803480bf36546e481db06410096024803b0a4201640708469004e148c012823f0121016629187570eba37341b0835f062e4f8c02482f30075013e16583488023009c008404b804e02ea024c7a300921b4c0a940498f460aa408e804906c2210c35f4049a6c211bca354021820a0d2a006d66109ba5b040064019843208fc06e400b82e6000400580da802304d4001400b803a0cc4032800b1a5e0abc195400b86620074024801103fa151429f907900020784a33800b003203445dc802113321a3406b83ab0201012603285eb0da6027c697829a8023004402380a080230cc400e80650bd6004404f8d2f055e092414c4011814207f4198801d28ca01942f581e128ce1d4c14580112ab212f402480b3036e21bc0894049840e0672008c331003a51940329175002215741028795098200741988065025e502445e402186a6076c010404589660c9ca5c402186a6074c7494017875a0e9c6a581cf1a3500060228001002e00c42038571070e01f403180670086008410e40438c2e333c03a814a80430114000801708d20aea00bc045000200840f58017005e15cc9b09467007a0aac76180cd05fe141403195ed01fa00342019055207a452c07980b301be091488a906302ee031201ec2ab02460254059840325fa336c03e87490606039a00bc001008a02dc000802103d6005c3a48045055600ae761834d00263d0c07a401f81620264222802700d5005e022802103d6007c00092fd00b203cc46785bd01ae559c00b4023805e087403e4017865a005c0758049075206fc13340218002011402f80d708d20e8ca948077260e03cca26811c8003003c02280210056000410c804b035e160c021807b00f2008c2b58ad1080a41b401e8313003a0ca4188403d801e06bc02585830bf2053436c88890106033c0fb81c522ea06ca011c00f004200ac10c81af0002035c01e802301fd010e01582190002035c010800f008a013c02b908d0ce20cb2000c02b0042003c02281eb003e05c4040807b0432012c0d785830b8e16fc0388043059e148c03a80fd01b21e0400081c50ce2059c0d990f10d960592000c3a103ee09540e083b500020bb43e2884104e1020e03a809e8087010c04f805881030114010802b03d6007c0078219012e012c0d780d900ae02c41ec843b00fa4ac4017801c80af003c0fb8167038a39f40d9402b80420114015800b00ae03fc08e807701ad015e010802b0016011400f930700ad00ae01080450056020434986910b8a007a040c081003a0084431408180560084022807723fe41ea03bc0f3260e518a027c0d7008a05cc0b3803d075a5a7c08040218042119c234802b808a013c015811d1cfa0b6a027c031211a013a010c0450152003c0f5801f0102119426d807719b6086401d85fb047e030c010802d21210206022800f03d6035c04180ed01020ff410c810701ee34cc081408183d6020c06b800f008a08640408e7d211a040c0834083808a1174011801d00ca014403d84010bd603f481e84bd0aa5020600e800f008a040407b866f1a6603b409e405180ca00fe488807c807b05cc007808d0659008e0158219008a0c4c00f819b0056015c04080a902e2003c2fa85fb007e0bb40b6821302f2008c01e80510f861f148518841283e0dbc14e82450e260dac14f8283045d00fe022800f0cca00fc09993bb04ed00fe00786650462071402283130496007c0cd802b010205c404182f9037a064c0118245007e014438081ca8107003c3328231008a0c4c125801f033600ac040817100ca154c8ba84bd04ea0a9c380803f004603a41634081808a003c0e081c502fe019410c866522ea0a3202bc02b01ae003c196805703da19c410c4057808a035c007832d038a0124032805722ea012a02bc02b0431012617c83a9036500ae32f80d7008a007c0b8800f0092119c079832d0d02075c0e280e500560994146819b011e05d406381c903e60a94113820b018900ae00781d701ae015c1d480230542059c0cd802b03e9015e0b882a704ce066c17380271835012632f80d7008a007c0b8800f00921a34340832d03ae0714072805701020b0c15382670bae066c18c82e703e6160415281ff0882111c187831b04162c42040c1710752008c15081670336071c0fa803f03e60cfa02bc1d71cfa0992024c0d7008a003c07981070d0a075c02480fa808b011400780f90102026c06b80b50012015cadf81370d1a0c8c1904057808a020400782190bf2020c5bc8199013e024c01380568127011400785f901e204d4049409f8a460ada041c045001e08642fd80b5013611ac04b80ab013a020a037d30d24f2027c037409b816a11a410c8045001e17ec2348465012e) (q (ReplayFast.packedGroup 5 0x47f403194672bda1cbc8a080a48017001c00280091cfa000400580c88013001c00280790012002c006824f02110036002801108ce001c004800b00f601e400182db001a011c397800e8023001c004800b000a01e4001805b01ea09a484d82b6801303240004007800a02dc00280090576001c008860d00fa00bc08e86870d1602b2008c00500120aec06b80010022100c043800901ae086400380110026005401d823f000a01ec201946701664d8430780010be200f407a830101a602fc06f830d02ba142c18f8965057a089401c4015800a01ec00693608023001c01f8004800f0014003807900220084002807900220874031806100ce000c2b9946727c22504022909680230874002807900120aec06b800100061824024868b00760b24029823f06160044186836501a90046002806300c24502004c0050012101c1c380310ae201f40338063043a11a40214009800a02dc008800500121ccc398874906960214a354009800a000c00a800904b6415200ac00300560012008c0050782100c2348ccf26aa02dc008874900ea15cc1a54011800a100c001801100130c9c0044011800a000c1a68ec31e86415a002c005056a00440018015049e0adcae385ea802b000cb04800f849e0ada002c0110006005405a80050c1a11941f9845b001e035ca3380190e92045c7618507015601fca34806925d2029c00680ef00d9001605a8015002215cc001801708d20c9c30a93e30e6617841bf8507006e00140554017816a005400885730006035c846801b28ce00643a4868b043218549f185e11d86141c0628225000202ac1be81b10756005c26e805480370064345846b013a02aa00cd53506c1005e2b993e30c2a12f41314015802a005c12880f4802f570c0668332802b571c843401183be0d4419880cb00064eb43a48378801f028c0954009805e519caf64003802a148c00180110a42492c004843f00020f0406b80191cfa005c0d34009802a148429180112496000c00480d7001e006600080190752045417082f08033017c01481e51edd003e21f80228013004429085232496000c21f84f300124c1c46782190076007c87b801880130044000856d002a1484291924b000610fc039946302a2002415a80af00661d4c0378169001e038c51d805f045a0f846cd40158eae000c00a8361087e0a3a00ac0110ae61d5c29085232496000c279802f1cfa47f400a834101ae01740004015887e086491d8439003d004629184f509e213bc00883310142002c3a98289052500463ab808a8007000c08c8000801f07640f2811b1c1d000e291800f0006004400a800f0006004429187570035) (ReplayFast.packedGroup 0 0x300960bdc000400380060014003800900160074761802f00fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34446 : (runProg 6 (evenMask 217) (s34446,get4 s34446 0) p34446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h64 h68 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7793 u64 64),(R u1 Z3 1)⟩,⟨Z1169,Z5245,Z1169,Z1169⟩,⟨Z1984,Z5776,Z1984,Z1984⟩,⟨Z2755,(R Z7217 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z316,Z3724,Z316,Z316⟩,⟨Z1340,Z5343,Z1340,Z1340⟩,⟨Z2178,(R Z6008 u68 68),Z2178,Z2178⟩,⟨Z2871,(R Z7451 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z618,Z4232,Z618,Z618⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5547,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6784 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z7589 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z997,Z4616,Z997,Z997⟩,⟨Z1779,Z5648,Z1779,Z1779⟩,⟨(R u49 Z2588 49),Z6962,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3242,(R (R Z7687 u64 64) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7851 u64 64),(R u1 Z38 1)⟩,⟨(R u22 Z1202 22),(R Z5272 u112 112),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2009,Z5803,Z2009,Z2009⟩,⟨Z2791,(R Z7253 u92 92),Z2791,Z2791⟩⟩,⟨⟨Z340,Z3795,Z340,Z340⟩,⟨(R u27 Z1363 27),Z5373,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u43 Z2222 43),(R Z6304 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z7485 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4396,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1586,Z5575,Z1586,Z1586⟩,⟨(R u109 Z2361 109),(R (R Z6817 u64 64) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3104 u92 92),(R Z7617 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4680,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1837,(R Z5721 u93 93),Z1837,Z1837⟩,⟨Z2650,(R (R Z6981 u64 64) u88 88),Z2650,Z2650⟩,⟨Z3299,(R Z7711 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),Z5290,(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨Z2050,(R Z5829 u112 112),Z2050,Z2050⟩,⟨Z2821,Z7405,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1426,Z5407,Z1426,Z1426⟩,⟨(R u107 Z2240 107),(R Z6459 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,(R Z7525 u92 92),Z2971,Z2971⟩⟩,⟨⟨Z883,(R Z4520 u93 93),Z883,Z883⟩,⟨Z1625,(R Z5605 u93 93),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z6852 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3181 u64 64),(R Z7640 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u22 Z1097 22),Z4728,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1886 u68 68),(R (R Z5743 u93 93) u112 112),(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨Z2671,Z7009,Z2671,Z2671⟩,⟨Z3337,(R Z7744 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3682,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1318,(R Z5306 u112 112),Z1318,Z1318⟩,⟨(R u72 Z2085 72),Z5859,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,(R Z7427 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),Z3881,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1526,Z5520,Z1526,Z1526⟩,⟨(R u45 Z2299 45),Z6587,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,(R Z7569 u88 88),Z2993,Z2993⟩⟩,⟨⟨Z968,Z4568,Z968,Z968⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5623,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6908,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3203,(R Z7657 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u22 Z1113 22),Z5225,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1955,Z5759,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7109 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3452,(R Z7775 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7808,(R u65 Z21 65)⟩,⟨Z1187,(R Z5260 u93 93),Z1187,Z1187⟩,⟨Z1989,(R Z5780 u112 112),Z1989,Z1989⟩,⟨Z2771,(R (R Z7228 u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R Z322 u8 8),Z3739,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1350,Z5349,Z1350,Z1350⟩,⟨Z2201,(R Z6054 u88 88),Z2201,Z2201⟩,⟨Z2878,Z7456,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4248,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1574,Z5553,Z1574,Z1574⟩,⟨Z2329,(R (R Z6792 u64 64) u68 68),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R (R Z7596 u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1001,(R Z4632 u112 112),Z1001,Z1001⟩,⟨Z1784,(R Z5708 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z6969,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3252,(R Z7693 u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1208,Z5276,Z1208,Z1208⟩,⟨Z2018,(R Z5808 u112 112),Z2018,Z2018⟩,⟨Z2797,Z7263,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z383 72),Z3813,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1367 27),(R Z5377 u112 112),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2226 107),Z6332,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2947,Z7495,Z2947,Z2947⟩⟩,⟨⟨(R Z772 u80 80),Z4416,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1590 27),(R Z5579 u112 112),(R u27 Z1590 27),(R u27 Z1590 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6824 u68 68) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3121 45),Z7623,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4696 u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1850,(R (R Z5727 u93 93) u112 112),Z1850,Z1850⟩,⟨Z2659,(R Z6993 u92 92),Z2659,Z2659⟩,⟨Z3308,Z7727,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1306 u81 81) u91 91) u93 93),Z5294,(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨Z2828,(R Z7413 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨Z1477,(R Z5411 u112 112),Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z6478 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,Z7534,Z2978,Z2978⟩⟩,⟨⟨Z924,(R (R Z4536 u93 93) u112 112),Z924,Z924⟩,⟨(R u16 Z1637 16),Z5609,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2513 113),(R Z6863 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3186,(R (R Z7644 u88 88) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u22 Z1101 22),(R Z5197 u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1890,(R Z5747 u93 93),Z1890,Z1890⟩,⟨Z2675,Z7018,Z2675,Z2675⟩,⟨Z3355,(R Z7759 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3696,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨(R u72 Z2094 72),(R Z5863 u112 112),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2847,(R Z7432 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3885,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u14 Z1531 14),(R Z5535 u93 93),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u45 Z2309 45),Z6612,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2997,(R Z7573 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z984 u81 81) u91 91),Z4576,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z1749,Z5635,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z6934 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3207,(R Z7663 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1148,Z5232,Z1148,Z1148⟩,⟨Z1965,(R Z5763 u112 112),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z7144 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3458,Z7779,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7822 u64 64),(R u65 Z27 65)⟩,⟨Z1191,(R Z5264 u93 93),Z1191,Z1191⟩,⟨Z1993,Z5784,Z1993,Z1993⟩,⟨Z2781,(R Z7235 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z329 72),Z3759,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1354 u92 92),(R Z5364 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2205,(R Z6064 u92 92),Z2205,Z2205⟩,⟨(R Z2889 u88 88),Z7464,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4295 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1578 27),(R Z5561 u112 112),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6800 u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3083,Z7600,Z3083,Z3083⟩⟩,⟨⟨Z1005,Z4648,Z1005,Z1005⟩,⟨(R u43 Z1801 43),(R (R Z5712 u93 93) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),(R Z6973 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3261,Z7697,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1216 22),Z5281,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨Z2807,(R Z7286 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3827,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u27 Z1383 27),(R Z5385 u112 112),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2230 107),Z6413,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2958,(R Z7504 u88 88),Z2958,Z2958⟩⟩,⟨⟨Z776,Z4436,Z776,Z776⟩,⟨Z1607,Z5586,Z1607,Z1607⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6839 u68 68) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3137 109),(R Z7629 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1057,(R Z4701 u112 112),Z1057,Z1057⟩,⟨Z1858,(R Z5734 u93 93),Z1858,Z1858⟩,⟨Z2663,Z7001,Z2663,Z2663⟩,⟨(R Z3315 u112 112),(R Z7733 u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3656,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1310,(R Z5298 u112 112),Z1310,Z1310⟩,⟨Z2063,(R Z5846 u112 112),Z2063,Z2063⟩,⟨Z2833,Z7418,Z2833,Z2833⟩⟩,⟨⟨(R Z483 u12 12),Z3873,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1490,Z5416,Z1490,Z1490⟩,⟨(R u43 Z2250 43),Z6520,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,Z7541,Z2984,Z2984⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4552 u93 93),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1655,Z5613,Z1655,Z1655⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6869 u68 68),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3195,(R (R Z7649 u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u22 Z1105 22),Z5202,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1918 109),(R Z5751 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2679,Z7032,Z2679,Z2679⟩,⟨Z3385,(R Z7764 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3712,Z247,Z247⟩,⟨Z1326,Z5330,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5867 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z7440,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z551 107),Z4204,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u22 (R u14 Z1536 14) 22),(R Z5539 u93 93),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨(R u109 Z2314 109),(R Z6722 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7577 u64 64) u88 88),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z989,Z4584,Z989,Z989⟩,⟨Z1768,Z5640,Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z6938,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3211,(R (R Z7672 u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1154,Z5237,Z1154,Z1154⟩,⟨Z1969,Z5767,Z1969,Z1969⟩,⟨Z2734,Z7191,Z2734,Z2734⟩,⟨Z3464,Z7784,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3569,(R Z7836 u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1195 u88 88),Z5268,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,Z5788,Z1999,Z1999⟩,⟨(R Z2785 u86 86),Z7244,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z333 72),Z3763,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1358,(R Z5369 u93 93),Z1358,Z1358⟩,⟨(R u43 Z2213 43),Z6156,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7478 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4372,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1582,Z5570,Z1582,Z1582⟩,⟨(R u45 Z2337 45),(R Z6809 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3100 u92 92),(R Z7604 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1009,Z4664,Z1009,Z1009⟩,⟨(R u107 Z1818 107),(R Z5716 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,(R Z6977 u88 88),Z2645,Z2645⟩,⟨Z3292,Z7703,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3616,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u27 Z1255 27),Z5285,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2046,Z5825,Z2046,Z2046⟩,⟨Z2816,(R Z7292 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z420 1),Z3831,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u27 Z1417 27),(R Z5398 u112 112),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2235 107),(R (R Z6454 u88 88) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R Z7511 u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4452 u112 112),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1620 u91 91) u93 93),(R Z5601 u93 93),(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,⟨(R u49 Z2490 49),(R Z6848 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3153 u93 93),(R Z7634 u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),Z4712,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1877,(R Z5739 u93 93),Z1877,Z1877⟩,⟨Z2667,Z7005,Z2667,Z2667⟩,⟨Z3322,(R Z7737 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z194,Z3675,Z194,Z194⟩,⟨Z1314,Z5302,Z1314,Z1314⟩,⟨Z2078,(R Z5855 u112 112),Z2078,Z2078⟩,⟨Z2837,(R Z7423 u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z499 76),Z3877,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u14 Z1522 14),Z5512,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2276 107),(R Z6554 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2988,(R Z7560 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u27 Z941 27),Z4563,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5619,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z6873 u64 64) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3199,(R Z7653 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u22 Z1109 22),Z5206,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 Z1931 109),Z5755,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z7086,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3405,Z7770,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),Z3718,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1332,Z5338,Z1332,Z1332⟩,⟨Z2155,Z5871,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R Z7445 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4216,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1558,Z5543,Z1558,Z1558⟩,⟨(R u109 Z2320 109),(R Z6758 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),Z7584,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z993,Z4600,Z993,Z993⟩,⟨Z1772,(R Z5644 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z6945 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3236 u64 64),(R Z7678 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1160,Z5241,Z1160,Z1160⟩,⟨Z1979,Z5771,Z1979,Z1979⟩,⟨(R u22 Z2749 22),Z7200,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3498,Z7788,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R Z7795 u64 64),(R u1 Z18 1)⟩,⟨Z1170,Z5246,Z1170,Z1170⟩,⟨Z1985,Z5777,Z1985,Z1985⟩,⟨Z2762,Z7223,Z2762,Z2762⟩⟩,⟨⟨Z319,Z3733,Z319,Z319⟩,⟨Z1341,Z5344,Z1341,Z1341⟩,⟨Z2180,Z6042,Z2180,Z2180⟩,⟨Z2872,(R (R Z7452 u64 64) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4236 u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5548,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2326 109),(R Z6787 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R Z7591 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z998,Z4620,Z998,Z998⟩,⟨Z1780,Z5650,Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z6963,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3244,(R Z7688 u92 92),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1203 22),Z5273,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2012,Z5804,Z2012,Z2012⟩,⟨Z2794,(R Z7255 u92 92),Z2794,Z2794⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨(R u27 Z1364 27),Z5374,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u43 Z2223 43),(R Z6312 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7488 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4404 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,Z5576,Z1587,Z1587⟩,⟨(R u109 Z2363 109),(R (R (R Z6819 u68 68) u88 88) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,Z7618,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4684,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1844,(R Z5723 u93 93),Z1844,Z1844⟩,⟨Z2651,Z6988,Z2651,Z2651⟩,⟨Z3301,Z7723,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),Z5291,(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨Z2051,(R Z5830 u112 112),Z2051,Z2051⟩,⟨Z2822,Z7406,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),Z3859,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R Z5408 u112 112),Z1428,Z1428⟩,⟨(R u107 Z2241 107),(R Z6460 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R Z7526 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u22 Z894 22),(R Z4524 u93 93),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1628 16),(R Z5606 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2509 113),(R Z6853 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3182 u64 64),(R Z7641 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u22 Z1098 22),Z4732,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1887 u68 68),(R (R Z5744 u93 93) u112 112),(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨Z2672,Z7012,Z2672,Z2672⟩,⟨Z3351,(R Z7745 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3683,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1319,Z5307,Z1319,Z1319⟩,⟨Z2087,Z5860,Z2087,Z2087⟩,⟨Z2843,(R Z7428 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨(R u22 (R u14 Z1527 14) 22),(R Z5532 u93 93),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨(R u45 Z2300 45),Z6588,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,(R Z7570 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z969,(R Z4569 u112 112),Z969,Z969⟩,⟨Z1731,(R Z5627 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z6913,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3204,(R Z7658 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z1114 22),Z5229,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1959,Z5760,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7119,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3454,Z7776,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,Z7813,(R u65 Z23 65)⟩,⟨Z1188,(R Z5261 u93 93),Z1188,Z1188⟩,⟨Z1990,(R Z5781 u112 112),Z1990,Z1990⟩,⟨Z2772,(R Z7229 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z323 u8 8),Z3741,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1351,Z5350,Z1351,Z1351⟩,⟨Z2202,(R Z6056 u88 88),Z2202,Z2202⟩,⟨Z2880,Z7457,Z2880,Z2880⟩⟩,⟨⟨(R u45 Z634 45),Z4252,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R Z5554 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R (R Z6794 u68 68) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3076,Z7597,Z3076,Z3076⟩⟩,⟨⟨Z1002,Z4636,Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R Z5709 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R Z6970 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3255,(R Z7694 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,Z5277,Z1210,Z1210⟩,⟨Z2020,(R Z5809 u112 112),Z2020,Z2020⟩,⟨Z2803,(R Z7264 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z3823,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R u27 Z1368 27),Z5378,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2227 107),Z6334,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,(R Z7500 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z773 u80 80),Z4420,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1591 27),(R Z5580 u112 112),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6825 u68 68) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3124 45),Z7624,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u22 Z1050 22),(R Z4697 u112 112),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1853,(R Z5731 u93 93),Z1853,Z1853⟩,⟨Z2660,(R Z6997 u92 92),Z2660,Z2660⟩,⟨(R Z3311 u112 112),Z7728,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z5295,Z1307,Z1307⟩,⟨Z2057,Z5842,Z2057,Z2057⟩,⟨Z2829,Z7414,Z2829,Z2829⟩⟩,⟨⟨(R u14 Z466 14),Z3863,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1487,Z5412,Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R Z6480 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2979,Z7535,Z2979,Z2979⟩⟩,⟨⟨Z925,(R Z4540 u93 93),Z925,Z925⟩,⟨(R u16 Z1639 16),Z5610,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),(R Z6865 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3188,(R (R Z7646 u88 88) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u22 Z1102 22),Z5198,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z1892 45),(R Z5748 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2676,Z7023,Z2676,Z2676⟩,⟨Z3357,(R Z7760 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5311,Z1323,Z1323⟩,⟨(R Z2096 u112 112),(R Z5864 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2850,(R (R Z7433 u64 64) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3886,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1532,(R Z5536 u93 93),Z1532,Z1532⟩,⟨(R u45 Z2311 45),Z6613,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2998,(R Z7574 u88 88),Z2998,Z2998⟩⟩,⟨⟨(R Z985 u81 81),Z4577,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1754,Z5636,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6935,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3208,(R Z7664 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1149,Z5233,Z1149,Z1149⟩,⟨Z1966,Z5764,Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z7171 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3460,(R Z7781 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7826 u64 64),(R u65 Z28 65)⟩,⟨Z1192,(R Z5265 u93 93),Z1192,Z1192⟩,⟨Z1994,Z5785,Z1994,Z1994⟩,⟨(R Z2782 u86 86),(R (R Z7237 u64 64) u88 88),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u72 Z330 72),Z3760,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1355 u92 92),(R Z5365 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2206,Z6066,Z2206,Z2206⟩,⟨(R Z2890 u88 88),Z7470,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4296 u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u27 Z1579 27),Z5566,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2334 45),(R Z6801 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,Z7601,Z3089,Z3089⟩⟩,⟨⟨Z1006,Z4652,Z1006,Z1006⟩,⟨(R u43 Z1802 43),(R Z5713 u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2628,(R Z6974 u88 88),Z2628,Z2628⟩,⟨Z3262,Z7699,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1219,Z5282,Z1219,Z1219⟩,⟨Z2041,Z5817,Z2041,Z2041⟩,⟨Z2809,Z7287,Z2809,Z2809⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z3828,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u27 Z1385 27),Z5387,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2232 107),Z6416,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2959,(R Z7506 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4444,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1608,(R Z5598 u93 93),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6842 u68 68) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7631 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1084,(R Z4703 u112 112),Z1084,Z1084⟩,⟨Z1862,(R Z5735 u93 93),Z1862,Z1862⟩,⟨Z2664,Z7002,Z2664,Z2664⟩,⟨(R Z3316 u112 112),(R Z7734 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3671,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1311,Z5299,Z1311,Z1311⟩,⟨Z2066,Z5850,Z2066,Z2066⟩,⟨Z2834,Z7419,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z488 76),Z3874,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z6538 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2985,Z7544,Z2985,Z2985⟩⟩,⟨⟨(R Z933 u81 81),Z4556,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5614,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2522,(R Z6870 u68 68),Z2522,Z2522⟩,⟨Z3196,(R (R Z7650 u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u22 Z1106 22),(R Z5203 u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1924 109),(R Z5752 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2680,(R Z7033 u64 64),Z2680,Z2680⟩,⟨Z3386,(R (R Z7765 u64 64) u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z255 14) 22),Z3713,(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨Z1327,Z5332,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5868 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z7442,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),(R Z4212 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u22 Z1537 22),(R Z5540 u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2315 109),(R Z6725 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7578 u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z990,Z4588,Z990,Z990⟩,⟨Z1769,Z5641,Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z6941,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3232 u64 64),(R Z7673 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1155,Z5238,Z1155,Z1155⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨Z2742,(R Z7192 u92 92),Z2742,Z2742⟩,⟨Z3465,Z7785,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3572,(R Z7841 u64 64),Z35⟩,⟨(R Z1197 u88 88),Z5269,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2000,Z5790,Z2000,Z2000⟩,⟨(R Z2786 u86 86),Z7246,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u72 Z334 72),Z3769,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1359 u92 92),(R Z5370 u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6165 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z7479,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4380 u93 93),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u27 Z1583 27),(R Z5572 u112 112),(R u27 Z1583 27),(R u27 Z1583 27)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6811 u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3101 u92 92),Z7607,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z1019,Z4668,Z1019,Z1019⟩,⟨(R u107 Z1819 107),(R Z5718 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,(R Z6978 u88 88),Z2646,Z2646⟩,⟨Z3294,(R Z7704 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨(R u27 Z1266 27),Z5286,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2047,Z5826,Z2047,Z2047⟩,⟨Z2817,Z7398,Z2817,Z2817⟩⟩,⟨⟨Z429,Z3843,Z429,Z429⟩,⟨(R u27 Z1418 27),Z5400,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2237 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2966,(R Z7512 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4456,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5602 u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2505 49),(R Z6849 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R Z7635 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),Z4716,(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1880,(R Z5740 u93 93),Z1880,Z1880⟩,⟨Z2668,Z7006,Z2668,Z2668⟩,⟨Z3324,(R Z7738 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R Z5303 u112 112),Z1315,Z1315⟩,⟨(R u72 Z2079 72),(R Z5856 u112 112),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2838,(R (R Z7424 u88 88) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z500 76),Z3878,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1523,Z5514,Z1523,Z1523⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6556 u92 92),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2989,(R Z7563 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u27 Z953 27),Z4564,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5620 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3200,(R Z7654 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u22 Z1110 22),Z5207,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1943,(R Z5756 u112 112),Z1943,Z1943⟩,⟨(R u49 Z2700 49),Z7098,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3413,Z7771,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u72 Z286 72),Z3719,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1333,Z5339,Z1333,Z1333⟩,⟨Z2175,Z5872,Z2175,Z2175⟩,⟨Z2867,(R Z7447 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4220,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5544,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2321 109),(R Z6779 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),Z7586,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z994,(R Z4604 u112 112),Z994,Z994⟩,⟨Z1774,(R Z5645 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z6959 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3237,(R Z7679 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1161,(R Z5242 u112 112),Z1161,Z1161⟩,⟨Z1981,Z5772,Z1981,Z1981⟩,⟨(R u22 Z2750 22),(R Z7201 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3500,(R Z7790 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R Z7796 u64 64),(R u65 Z19 65)⟩,⟨Z1185,(R Z5258 u93 93),Z1185,Z1185⟩,⟨Z1987,Z5778,Z1987,Z1987⟩,⟨Z2763,Z7225,Z2763,Z2763⟩⟩,⟨⟨Z320,Z3735,Z320,Z320⟩,⟨Z1342,(R Z5347 u112 112),Z1342,Z1342⟩,⟨Z2195,Z6044,Z2195,Z2195⟩,⟨Z2874,Z7454,Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4240,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1572,Z5549,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6788 u68 68),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),(R Z7593 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z999,Z4624,Z999,Z999⟩,⟨Z1781,Z5651,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z6966,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3246,(R Z7689 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1205 22),Z5274,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2015,Z5806,Z2015,Z2015⟩,⟨Z2795,(R (R Z7256 u64 64) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z346,Z3800,Z346,Z346⟩,⟨(R u27 Z1365 27),Z5375,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2224 43),Z6314,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z7489 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z750,Z4408,Z750,Z750⟩,⟨Z1588,(R Z5577 u112 112),Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6820 u68 68) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u45 Z3108 45),Z7619,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4688,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1847,(R Z5724 u93 93),Z1847,Z1847⟩,⟨Z2653,(R Z6991 u64 64),Z2653,Z2653⟩,⟨Z3303,Z7724,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1304 u81 81) u91 91),Z5292,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2052,(R Z5831 u112 112),Z2052,Z2052⟩,⟨Z2823,(R Z7411 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1431,(R Z5409 u112 112),Z1431,Z1431⟩,⟨Z2242,(R Z6464 u88 88),Z2242,Z2242⟩,⟨Z2975,Z7532,Z2975,Z2975⟩⟩,⟨⟨Z907,(R Z4528 u93 93),Z907,Z907⟩,⟨(R u16 Z1631 16),(R Z5607 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3183,(R (R Z7642 u64 64) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u22 Z1099 22),Z5194,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1888 u68 68),(R (R Z5745 u93 93) u112 112),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨Z2673,Z7014,Z2673,Z2673⟩,⟨Z3352,(R (R Z7747 u64 64) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1320,Z5308,Z1320,Z1320⟩,⟨(R u72 Z2088 72),Z5861,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2844,(R Z7429 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z3883,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u22 Z1528 22),(R Z5533 u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2301 45),(R Z6597 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2995,(R Z7571 u88 88),Z2995,Z2995⟩⟩,⟨⟨Z972,(R Z4571 u112 112),Z972,Z972⟩,⟨Z1742,Z5632,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z6916 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3205,(R (R Z7659 u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u22 Z1115 22),(R Z5230 u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,Z5761,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z7138,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3455,Z7777,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z7816 u64 64),(R u65 Z24 65)⟩,⟨Z1189,(R Z5262 u93 93),Z1189,Z1189⟩,⟨Z1991,(R Z5782 u112 112),Z1991,Z1991⟩,⟨Z2774,(R Z7233 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z325 u8 8),Z3756,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1352,Z5351,Z1352,Z1352⟩,⟨Z2203,(R Z6061 u92 92),Z2203,Z2203⟩,⟨Z2883,Z7459,Z2883,Z2883⟩⟩,⟨⟨(R u45 Z637 45),Z4276,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1576,Z5556,Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R (R Z6796 u68 68) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3077 u64 64),Z7598,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1003,Z4640,Z1003,Z1003⟩,⟨(R u43 Z1792 43),(R Z5710 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),(R Z6971 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3258,(R Z7695 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1212 22),Z5278,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2021,(R Z5810 u112 112),Z2021,Z2021⟩,⟨Z2804,Z7283,Z2804,Z2804⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3825,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u27 Z1381 27),Z5379,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2228 107),Z6336,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2953,(R (R Z7502 u88 88) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R Z774 u80 80),(R Z4428 u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,Z5582,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3125 45),(R Z7626 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u22 Z1051 22),(R Z4699 u112 112),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1856,(R Z5732 u93 93),Z1856,Z1856⟩,⟨Z2661,(R Z6999 u92 92),Z2661,Z2661⟩,⟨(R Z3313 u112 112),(R Z7729 u64 64),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3653,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1308,Z5296,Z1308,Z1308⟩,⟨Z2060,(R Z5844 u112 112),Z2060,Z2060⟩,⟨Z2830,Z7415,Z2830,Z2830⟩⟩,⟨⟨(R u14 Z477 14),Z3866,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1488,Z5414,Z1488,Z1488⟩,⟨(R u43 Z2247 43),(R (R Z6489 u64 64) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2982,Z7536,Z2982,Z2982⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z4544 u93 93),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u16 Z1642 16),Z5611,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),(R Z6867 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3191,(R (R Z7647 u88 88) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u22 Z1103 22),Z5200,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z1899 45),(R Z5749 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,(R Z7026 u64 64),Z2677,Z2677⟩,⟨Z3359,(R (R Z7762 u64 64) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1324,Z5312,Z1324,Z1324⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5865 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z7434 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4192,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u22 (R u14 Z1533 14) 22),(R (R Z5537 u93 93) u112 112),(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨(R u45 Z2312 45),(R Z6718 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R Z7575 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z4579,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1755,(R Z5638 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z6936 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,(R Z7665 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1151,Z5234,Z1151,Z1151⟩,⟨Z1967,Z5765,Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z7189,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3462,Z7782,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7831 u64 64),(R u65 Z30 65)⟩,⟨Z1193,(R Z5266 u93 93),Z1193,Z1193⟩,⟨Z1995,Z5786,Z1995,Z1995⟩,⟨(R Z2783 u86 86),(R Z7238 u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u72 Z331 72),Z3761,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1356 u92 92),(R Z5366 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2210 43),Z6068,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2891 u88 88),Z7474,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4304,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1580,(R Z5567 u112 112),Z1580,Z1580⟩,⟨(R u45 Z2335 45),(R (R Z6806 u68 68) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3095,Z7602,Z3095,Z3095⟩⟩,⟨⟨Z1007,(R Z4656 u112 112),Z1007,Z1007⟩,⟨Z1807,(R Z5714 u93 93),Z1807,Z1807⟩,⟨Z2633,(R Z6975 u88 88),Z2633,Z2633⟩,⟨Z3263,Z7701,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1226 u8 8),Z5283,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2043,(R Z5823 u112 112),Z2043,Z2043⟩,⟨Z2810,(R Z7289 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z3829,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u27 Z1414 27),Z5389,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2233 107),Z6425,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R Z7507 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4445,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1618,(R Z5599 u93 93),Z1618,Z1618⟩,⟨(R u16 Z2453 16),(R (R Z6843 u68 68) u92 92),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u109 Z3143 109),(R Z7632 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z4704 u112 112),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1866,(R Z5736 u93 93),Z1866,Z1866⟩,⟨Z2665,Z7003,Z2665,Z2665⟩,⟨Z3317,(R Z7735 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3672,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1312,Z5300,Z1312,Z1312⟩,⟨(R Z2074 u8 8),(R Z5853 u112 112),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2835,Z7421,Z2835,Z2835⟩⟩,⟨⟨(R u76 Z489 76),Z3875,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1520,(R Z5510 u93 93),Z1520,Z1520⟩,⟨(R u107 Z2271 107),(R Z6540 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2986,Z7552,Z2986,Z2986⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z4560,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5615,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),(R Z6871 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3197,(R (R (R Z7651 u64 64) u88 88) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u22 Z1107 22),Z5204,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1925 109),Z5753,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z7035 u64 64),Z2681,Z2681⟩,⟨Z3388,(R (R Z7768 u64 64) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3715,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z1328,(R Z5335 u112 112),Z1328,Z1328⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5869,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7443 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),Z4213,(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92)⟩,⟨(R u14 Z1538 14),(R Z5541 u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u109 Z2316 109),(R Z6727 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),Z7579,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z991,Z4592,Z991,Z991⟩,⟨Z1770,Z5642,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6942,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3234 u64 64),(R Z7674 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1156,Z5239,Z1156,Z1156⟩,⟨Z1973,(R Z5769 u112 112),Z1973,Z1973⟩,⟨(R u22 Z2747 22),Z7193,(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3472,(R Z7786 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3574,(R Z7847 u64 64),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),Z5270,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2006,Z5796,Z2006,Z2006⟩,⟨Z2787,(R Z7247 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z335 72),Z3773,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1361 27),(R Z5371 u93 93),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2216 43),Z6300,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),(R Z7482 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u14 Z696 14),Z4384,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u27 Z1584 27),Z5573,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6812 u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3102 u92 92),Z7608,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4672,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u107 Z1828 107),(R Z5719 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z6979 u88 88),Z2647,Z2647⟩,⟨Z3295,Z7708,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1267 27),Z5288,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2048,Z5827,Z2048,Z2048⟩,⟨Z2818,(R Z7399 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z437 65),Z3845,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1420 27),(R Z5403 u112 112),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2238 107),(R Z6457 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2968,Z7513,Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1622 u93 93),(R (R Z5603 u93 93) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2506 113),(R Z6850 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3179 u64 64),(R Z7638 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),Z4720,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1884,(R Z5741 u93 93),Z1884,Z1884⟩,⟨Z2669,Z7007,Z2669,Z2669⟩,⟨Z3325,(R Z7739 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3679,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,(R Z5304 u112 112),Z1316,Z1316⟩,⟨Z2081,Z5857,Z2081,Z2081⟩,⟨Z2839,(R Z7425 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z501 76),Z3879,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u22 Z1524 22),Z5515,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6585,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2990,(R Z7567 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u27 Z954 27),Z4565,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5621,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6904,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3201,(R Z7655 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u22 Z1111 22),Z5222,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1949,Z5757,Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z7103,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3417,Z7772,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z3721,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1338,(R Z5341 u93 93),Z1338,Z1338⟩,⟨Z2176,(R Z5994 u68 68),Z2176,Z2176⟩,⟨Z2868,(R Z7448 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),Z4224,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5545,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2323 109),(R Z6780 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R Z7587 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z995,Z4608,Z995,Z995⟩,⟨Z1775,(R Z5646 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2578 49),Z6960,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3239,(R Z7683 u88 88),Z3239,Z3239⟩⟩,⟨⟨Z1164,Z5243,Z1164,Z1164⟩,⟨Z1982,(R Z5774 u112 112),Z1982,Z1982⟩,⟨Z2751,(R Z7215 u88 88),Z2751,Z2751⟩,⟨Z3501,Z7791,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7799,(R u65 Z20 65)⟩,⟨Z1186,(R Z5259 u93 93),Z1186,Z1186⟩,⟨Z1988,(R Z5779 u112 112),Z1988,Z1988⟩,⟨Z2768,(R Z7227 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z321 u8 8),Z3737,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1343,Z5348,Z1343,Z1343⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨Z2877,Z7455,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4244,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u27 Z1573 27),Z5550,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2328 109),(R Z6789 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3074 u64 64),(R Z7595 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1000,Z4628,Z1000,Z1000⟩,⟨Z1782,Z5652,Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z6967,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3250,(R Z7692 u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1206,Z5275,Z1206,Z1206⟩,⟨Z2017,(R Z5807 u112 112),Z2017,Z2017⟩,⟨Z2796,Z7261,Z2796,Z2796⟩⟩,⟨⟨Z352,Z3811,Z352,Z352⟩,⟨(R u27 Z1366 27),Z5376,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2225 43),Z6316,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩,⟨⟨Z764,Z4412,Z764,Z764⟩,⟨(R u27 Z1589 27),(R Z5578 u112 112),(R u27 Z1589 27),(R u27 Z1589 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6823 u68 68) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3115 45),(R Z7622 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1042,Z4692,Z1042,Z1042⟩,⟨Z1849,(R Z5726 u93 93),Z1849,Z1849⟩,⟨Z2654,(R Z6992 u92 92),Z2654,Z2654⟩,⟨Z3305,(R Z7726 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5293 u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2054,(R Z5838 u112 112),Z2054,Z2054⟩,⟨Z2827,Z7412,Z2827,Z2827⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨(R Z1439 u12 12),(R Z5410 u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2243 43),(R Z6476 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2976,Z7533,Z2976,Z2976⟩⟩,⟨⟨Z923,(R Z4532 u93 93),Z923,Z923⟩,⟨(R u16 Z1633 16),Z5608,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),(R Z6857 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3184 u64 64),(R (R Z7643 u88 88) u92 92),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u22 Z1100 22),Z5195,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1889 u68 68),(R (R Z5746 u93 93) u112 112),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨Z2674,(R Z7015 u64 64),Z2674,Z2674⟩,⟨Z3353,(R Z7748 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3686,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5309,Z1321,Z1321⟩,⟨(R u72 Z2091 72),Z5862,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2846,(R Z7430 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3884,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u14 Z1529 14),(R Z5534 u93 93),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u45 Z2307 45),(R Z6598 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2996,(R Z7572 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R Z4572 u112 112),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1744,(R Z5633 u112 112),Z1744,Z1744⟩,⟨(R u113 Z2549 113),Z6933,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3206,(R Z7662 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u22 Z1119 22),Z5231,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1964,Z5762,Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z7141,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3456,Z7778,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,Z7818,(R u65 Z25 65)⟩,⟨Z1190,(R (R Z5263 u93 93) u112 112),Z1190,Z1190⟩,⟨Z1992,Z5783,Z1992,Z1992⟩,⟨Z2777,(R Z7234 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z328 72),Z3758,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1353,(R Z5363 u93 93),Z1353,Z1353⟩,⟨Z2204,(R Z6062 u92 92),Z2204,Z2204⟩,⟨(R Z2888 u88 88),(R Z7460 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4293 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1577 27),Z5558,(R u27 Z1577 27),(R u27 Z1577 27)⟩,⟨(R u45 Z2332 45),(R Z6797 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3078 u64 64),Z7599,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1004,Z4644,Z1004,Z1004⟩,⟨(R u43 Z1793 43),(R Z5711 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2616 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3260,(R (R Z7696 u64 64) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1214 22),Z5279,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2028,Z5814,Z2028,Z2028⟩,⟨Z2806,Z7284,Z2806,Z2806⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z3826,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨(R u27 Z1382 27),Z5381,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2229 107),(R Z6404 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2957,(R Z7503 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R Z775 u80 80),Z4432,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,Z5585,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6833 u68 68),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3134 109),Z7628,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1056,(R Z4700 u112 112),Z1056,Z1056⟩,⟨Z1857,(R (R Z5733 u93 93) u112 112),Z1857,Z1857⟩,⟨Z2662,(R (R Z7000 u64 64) u92 92),Z2662,Z2662⟩,⟨(R Z3314 u112 112),(R Z7732 u64 64),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3654,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1309,Z5297,Z1309,Z1309⟩,⟨Z2061,(R Z5845 u112 112),Z2061,Z2061⟩,⟨Z2831,Z7417,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z478 14),Z3868,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1489,Z5415,Z1489,Z1489⟩,⟨(R u43 Z2248 43),Z6497,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7538 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z4548 u93 93),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R Z1647 u64 64),(R Z5612 u112 112),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3193,(R (R Z7648 u88 88) u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u22 Z1104 22),Z5201,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u45 Z1905 45),(R Z5750 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2678,(R Z7030 u64 64),Z2678,Z2678⟩,⟨Z3382,(R Z7763 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1325,(R Z5329 u93 93),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5866 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,Z7435,Z2853,Z2853⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4200,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u14 Z1535 14),(R Z5538 u93 93),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2313 109),(R (R Z6719 u68 68) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3005 43),(R Z7576 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z988 u81 81) u91 91),Z4580,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1756,Z5639,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6937,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3210,(R Z7669 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z1152,(R Z5236 u93 93),Z1152,Z1152⟩,⟨Z1968,Z5766,Z1968,Z1968⟩,⟨Z2731,(R Z7190 u88 88),Z2731,Z2731⟩,⟨Z3463,Z7783,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,Z7834,(R u65 Z32 65)⟩,⟨Z1194,(R Z5267 u93 93),Z1194,Z1194⟩,⟨Z1996,Z5787,Z1996,Z1996⟩,⟨(R Z2784 u86 86),Z7239,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u72 Z332 72),Z3762,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1357 u92 92),(R (R Z5368 u93 93) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2212 43),Z6133,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u88 88),Z7475,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4312,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1581,Z5569,Z1581,Z1581⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6808 u68 68) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3099,Z7603,Z3099,Z3099⟩⟩,⟨⟨Z1008,Z4660,Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R Z5715 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2640,(R Z6976 u88 88),Z2640,Z2640⟩,⟨Z3291,Z7702,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5284,Z1254,Z1254⟩,⟨Z2044,Z5824,Z2044,Z2044⟩,⟨Z2815,(R Z7291 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1415 27),(R Z5392 u112 112),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2234 107),(R Z6452 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,(R Z7508 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z787 16),Z4447,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1619 u91 91) u93 93),(R Z5600 u93 93),(R (R Z1619 u91 91) u93 93),(R (R Z1619 u91 91) u93 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z6847 u64 64) u68 68) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7633 u88 88) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z4708 u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1875,(R (R Z5738 u93 93) u112 112),Z1875,Z1875⟩,⟨Z2666,Z7004,Z2666,Z2666⟩,⟨Z3320,(R Z7736 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3674,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1313,Z5301,Z1313,Z1313⟩,⟨Z2076,(R Z5854 u112 112),Z2076,Z2076⟩,⟨Z2836,(R Z7422 u64 64),Z2836,Z2836⟩⟩,⟨⟨Z495,Z3876,Z495,Z495⟩,⟨(R u22 Z1521 22),Z5511,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6552 u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2987,(R Z7556 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z936,Z4561,Z936,Z936⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z5616,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R Z6872 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3198,(R Z7652 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u22 Z1108 22),Z5205,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1930 109),Z5754,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7036 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3403,Z7769,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z3716,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1330,Z5337,Z1330,Z1330⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5870,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7444 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z4215,(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u22 (R u14 Z1539 14) 22),Z5542,(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨(R u109 Z2317 109),(R Z6739 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),Z7582,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z992,Z4596,Z992,Z992⟩,⟨Z1771,(R Z5643 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6944,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3235 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1158,Z5240,Z1158,Z1158⟩,⟨Z1976,Z5770,Z1976,Z1976⟩,⟨Z2748,Z7198,Z2748,Z2748⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7848 u64 64),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),Z5271,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2008,(R Z5802 u112 112),Z2008,Z2008⟩,⟨Z2790,(R Z7248 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z336 72),Z3794,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1362 27),(R Z5372 u93 93),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2217 43),(R Z6302 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),Z7484,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R u27 Z1585 27),Z5574,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2360 109),(R Z6814 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3103 u92 92),(R Z7611 u64 64),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4676 u112 112),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1833,(R (R Z5720 u93 93) u112 112),Z1833,Z1833⟩,⟨Z2648,(R Z6980 u88 88),Z2648,Z2648⟩,⟨Z3297,Z7710,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1290,Z5289,Z1290,Z1290⟩,⟨Z2049,(R Z5828 u112 112),Z2049,Z2049⟩,⟨Z2820,Z7402,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1422 27),Z5405,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2239 107),(R Z6458 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2970,(R Z7522 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4516 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u91 91) u93 93),(R Z5604 u93 93),(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6851 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3180 u64 64),(R Z7639 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u22 Z1096 22),Z4724,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1885 u68 68),(R Z5742 u93 93),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨Z2670,(R Z7008 u64 64),Z2670,Z2670⟩,⟨Z3327,(R (R Z7740 u64 64) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3680,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1317,(R Z5305 u112 112),Z1317,Z1317⟩,⟨(R u72 Z2082 72),Z5858,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2840,(R Z7426 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,⟨(R u14 Z1525 14),(R Z5516 u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u45 Z2298 45),Z6586,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,(R (R Z7568 u88 88) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z959,Z4567,Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5622,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6905 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3202,(R Z7656 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u22 Z1112 22),(R Z5224 u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1953,Z5758,Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R Z7106 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3451,Z7774,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1339,Z5342,Z1339,Z1339⟩,⟨Z2177,(R Z6006 u68 68),Z2177,Z2177⟩,⟨Z2869,(R Z7449 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),Z4228,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5546 u112 112),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2324 109),(R (R Z6781 u68 68) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u91 91),(R Z7588 u92 92),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z996,Z4612,Z996,Z996⟩,⟨Z1778,Z5647,Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R Z6961 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3241,(R (R Z7684 u64 64) u88 88),Z3241,Z3241⟩⟩,⟨⟨Z1167,Z5244,Z1167,Z1167⟩,⟨Z1983,Z5775,Z1983,Z1983⟩,⟨(R u22 Z2754 22),Z7216,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3505,Z7792,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34446 ok34446)
