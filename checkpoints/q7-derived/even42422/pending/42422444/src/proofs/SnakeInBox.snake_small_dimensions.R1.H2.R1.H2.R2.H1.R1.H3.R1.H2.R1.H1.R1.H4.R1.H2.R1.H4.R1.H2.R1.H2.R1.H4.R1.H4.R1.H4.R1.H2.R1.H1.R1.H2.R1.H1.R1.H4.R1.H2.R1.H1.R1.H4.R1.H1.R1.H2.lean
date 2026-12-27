import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s29604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927831143100301328) (lf 57349) (lf 57349)) (node (lf 104465350049934) (lf 9371846809433940754486) (lf 104465350049934) (lf 104465350049934)) (node (lf 7583965263) (lf 909809593067552790) (lf 7583965263) (lf 7583965263)) (lf 9298262528114529304756)) (node (node (lf 1207006484530069508) (lf 837765199141748782) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 12282388631) (lf 1157562553523453978) (lf 12282388631) (lf 12282388631)) (node (lf 5973401625) (lf 9224173767756588924964) (lf 5973401625) (lf 5973401625)) (lf 17114816703)) (node (node (lf 10330573028833030774792) (lf 5756068777307456864272) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 7231763262812585050120) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 1125997771565350962) (lf 17114587343) (lf 17114587343)) (lf 3506473)) (node (node (lf 3691307015) (lf 6641602578033813061672) (lf 3691307015) (lf 3691307015)) (node (lf 12101460473106039095304) (lf 9224065669270903930894) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 62129722466349) (lf 3342687))) (node (node (node (lf 11074084997) (lf 837759151089598488) (lf 11074084997) (lf 11074084997)) (node (lf 16174686381) (lf 9298140900131284402234) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 7453223280784909303834) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 13872528070710125068344)) (node (node (lf 13892968591) (lf 981883685752750132) (lf 13892968591) (lf 13892968591)) (node (lf 12416639145) (lf 1157540564095877158) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 9224317882944665042980) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 12550627467) (lf 6641602564839673528336) (lf 12550627467) (lf 12550627467)) (node (lf 466993) (lf 7748326140072920563720) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 1126007667170000964) (lf 2105561) (lf 2105561)) (lf 3391797)) (node (node (lf 11879653543) (lf 9150395803058917769260) (lf 11879653543) (lf 11879653543)) (node (lf 129207314784459) (lf 7453367389375915655182) (lf 129207314784459) (lf 129207314784459)) (lf 9298226494919463764140) (lf 3441009))) (node (node (node (lf 40133315338247) (lf 927831143905607708) (lf 40133315338247) (lf 40133315338247)) (node (lf 1482805) (lf 9298140911126400680014) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 801725403449671706) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 140204713140459)) (node (node (lf 114361021636744) (lf 963872585778118714) (lf 114361021636744) (lf 114361021636744)) (node (lf 138001394393267) (lf 1157554859760517188) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855771) (lf 7748515307749944885286) (lf 138003407855771) (lf 138003407855771)) (lf 3326221)) (node (node (lf 14966841495) (lf 8043483061248158040088) (lf 14966841495) (lf 14966841495)) (node (lf 1663171) (lf 9224119709167897591816) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 1098993765584617542) (lf 1876165) (lf 1876165)) (lf 3260741)) (node (node (lf 19998916654) (lf 9298077842039919706156) (lf 19998916654) (lf 19998916654)) (node (lf 7315497029) (lf 1125977980356378638) (lf 7315497029) (lf 7315497029)) (lf 16175177937) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 783720904101576748) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16443154597) (lf 141296371875848) (lf 16443154597) (lf 16443154597)) (node (lf 47834326425623) (lf 9224434971037418749978) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658288700)) (node (node (lf 1237015) (lf 1080977171206242382) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1157540566511796298) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 9003074048749571244070) (lf 8389369885) (lf 8389369885)) (lf 3244315)) (node (node (lf 1315079681179164676) (lf 7895981168451274506268) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8412670170696942895236) (lf 1125974681821167624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081577) (lf 1126029657402884204) (lf 16712081577) (lf 16712081577)) (lf 3195219)) (node (node (lf 1433647) (lf 7600896323561772761134) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 7231871356900223533078) (lf 61029271330887) (lf 61029271330887)) (lf 68727597867061) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 1080953530431176720) (lf 1597573) (lf 1597573)) (node (lf 3288719377) (lf 9372026953419035902006) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 1098960780235685910) (lf 5436416017) (lf 5436416017)) (lf 17114800311)) (node (node (lf 43431850270727) (lf 927848737299611694) (lf 43431850270727) (lf 43431850270727)) (node (lf 12282290327) (lf 141298250596388) (lf 12282290327) (lf 12282290327)) (node (lf 8120901657) (lf 882795694300626980) (lf 8120901657) (lf 8120901657)) (lf 1056895)) (node (node (lf 14563877001) (lf 6641512492847125954576) (lf 14563877001) (lf 14563877001)) (node (lf 12819325111) (lf 8707502788712033533960) (lf 12819325111) (lf 12819325111)) (node (lf 778273) (lf 945853785665323058) (lf 778273) (lf 778273)) (lf 3244331)) (node (node (lf 95668787273890) (lf 6641611587432091074604) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270277) (lf 738668411596603406) (lf 14564270277) (lf 14564270277)) (lf 1639371844329504812) (lf 3473761))) (node (node (node (lf 13221798021) (lf 927831143637172248) (lf 13221798021) (lf 13221798021)) (node (lf 8855234388183685070992) (lf 9372026955618059157562) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823505580115) (lf 6567788572444494970906) (lf 185823505580115) (lf 185823505580115)) (lf 2039993)) (node (node (lf 5435957263) (lf 837769597188259894) (lf 5435957263) (lf 5435957263)) (node (lf 16711622837) (lf 1157562554328760358) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195851) (lf 1098968476817408036) (lf 67626341195851) (lf 67626341195851)) (lf 3326211)) (node (node (lf 1286173) (lf 9371864802941729341456) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 6567779555349635563528) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 9224317900536851087428) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 11879653541) (lf 7600896322462261133356) (lf 11879653541) (lf 11879653541)) (node (lf 129207314768011) (lf 909805195021041678) (lf 129207314768011) (lf 129207314768011)) (lf 7584210991) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 1080971123422527516) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299813) (lf 9372026969911710318676) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368595) (lf 909811792090808346) (lf 14564368595) (lf 14564368595)) (lf 139105067163867)) (node (node (lf 12147957893) (lf 1135009371618508858) (lf 12147957893) (lf 12147957893)) (node (lf 138001528610971) (lf 111059332055110) (lf 138001528610971) (lf 138001528610971)) (node (lf 1126021967331868826) (lf 1062940778772873254) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3375377)) (node (node (lf 122058542629006) (lf 7379472332187444281368) (lf 122058542629006) (lf 122058542629006)) (node (lf 46734412128261) (lf 801715507845021704) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1126029657402867782) (lf 15906676901) (lf 15906676901)) (lf 3342663)) (node (node (lf 368677) (lf 9371873825534146887724) (lf 368677) (lf 368677)) (node (lf 130306155323589) (lf 693636810684973078) (lf 130306155323589) (lf 130306155323589)) (lf 2007283) (lf 3309947))) (node (node (node (lf 900812294652559497) (lf 837764099630121004) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307680295) (lf 1157559254183215118) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384979) (lf 747687702794911780) (lf 14564384979) (lf 14564384979)) (lf 139105067245757)) (node (node (lf 1252030384833748998) (lf 963886879429279828) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 12685107373) (lf 1157559258746617938) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 9224471006431507546150) (lf 8523604059) (lf 8523604059)) (lf 3391773)) (node (node (lf 125906229502117) (lf 7895990175650529263644) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435608825863) (lf 1062924286232985608) (lf 43435608825863) (lf 43435608825863)) (lf 136355549839528) (lf 3342675)) (node (node (lf 3154436111) (lf 9371864819434403758126) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929465358) (lf 9224119716864478986262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1675405039931916340) (lf 878287698908119056)))) (node (node (node (node (lf 1089541) (lf 878287699444989976) (lf 1089541) (lf 1089541)) (node (lf 7583703081) (lf 9298077849736501100602) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9224317875248083648534) (lf 16174948559) (lf 16174948559)) (lf 139654621708470)) (node (node (lf 1216014783430647814) (lf 1116988376039227438) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8120639543) (lf 1157554857613033508) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 90167336026148) (lf 14564384921) (lf 14564384921)) (lf 2105599)) (node (node (lf 1270064576834273307) (lf 7379400270195359711248) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292335) (lf 5682272789415183171592) (lf 12819292335) (lf 12819292335)) (node (lf 1056857) (lf 9224434984231558283314) (lf 1056857) (lf 1056857)) (lf 3359023)) (node (node (lf 22542605918217) (lf 6862999537914772619308) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211803272) (lf 7453232281387094294542) (lf 972891882211803272) (lf 972891882211803272)) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 4764803079) (lf 1116982327987077144) (lf 4764803079) (lf 4764803079)) (node (lf 168228903354419) (lf 8855365009061525962828) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380739748034) (lf 7748380193164053757978) (lf 981902380739748034) (lf 981902380739748034)) (lf 69827377979451)) (node (node (lf 97316511015049) (lf 981884785264377910) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 1157540564901183538) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 801731997835083814) (lf 67626072629275) (lf 67626072629275)) (lf 3482023)) (node (node (lf 10403111055) (lf 6346382606463792283672) (lf 10403111055) (lf 10403111055)) (node (lf 1548473) (lf 738665113061720072) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 1126007667170328644) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 11879653513) (lf 9150422824656682041388) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 1098956382189174798) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523735119) (lf 3342709))) (node (node (node (lf 92918464454789) (lf 783718705078321192) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915996995749) (lf 9372063014101892137072) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771141) (lf 1098962979258941466) (lf 134704738771141) (lf 134704738771141)) (lf 9372081034555501134010)) (node (node (lf 14295474309) (lf 1117002669690388552) (lf 14295474309) (lf 14295474309)) (node (lf 1126004373065261210) (lf 7382548513) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869901) (lf 7748542329347709157414) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 270353) (lf 8043555118842196099096) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 8707745983091911983112) (lf 117111747322053) (lf 117111747322053)) (node (lf 909383) (lf 9224317903835385970762) (lf 909383) (lf 909383)) (lf 3162443)) (node (node (lf 130304007577765) (lf 9371900847131911159852) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049668) (lf 9002704744784033169430) (lf 129756131049668) (lf 129756131049668)) (lf 2056435) (lf 3441021))) (node (node (node (lf 3020136465) (lf 963864889196724268) (lf 3020136465) (lf 3020136465)) (node (lf 12416639155) (lf 909809593067249686) (lf 12416639155) (lf 12416639155)) (node (lf 122609976631447) (lf 747687705479266340) (lf 122609976631447) (lf 122609976631447)) (lf 1153060609606975676)) (node (node (lf 14429659287) (lf 1117012565295038554) (lf 14429659287) (lf 14429659287)) (node (lf 12685058205) (lf 1157562559026380908) (lf 12685058205) (lf 12685058205)) (node (lf 12913288357382577635406) (lf 8707746006181656166450) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3522845)) (node (node (lf 8412526037914533249156) (lf 7379535384781250838556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834057990151) (lf 9224470989938833129480) (lf 47834057990151) (lf 47834057990151)) (lf 1117024664285675688) (lf 3539285)) (node (node (lf 91277957943850287122137102) (lf 9298239972726016966702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122059751022794) (lf 8707664925995200561174) (lf 122059751022794) (lf 122059751022794)) (lf 139104933028021) (lf 878296495001272336)))) (node (node (node (node (lf 303109) (lf 783715955561054232) (lf 303109) (lf 303109)) (node (lf 11879702673) (lf 9371873833230728282170) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1125982378402889750) (lf 14027432081) (lf 14027432081)) (lf 2039929)) (node (node (lf 13892722831) (lf 918833290969448500) (lf 13892722831) (lf 13892722831)) (node (lf 3825541145) (lf 1157562554194542628) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 8707773020082839044132) (lf 16711885001) (lf 16711885001)) (lf 3162371)) (node (node (lf 14698127515) (lf 7895909104260166680592) (lf 14698127515) (lf 14698127515)) (node (lf 17114325167) (lf 675614718278418440) (lf 17114325167) (lf 17114325167)) (node (lf 1827033) (lf 945863679390826564) (lf 1827033) (lf 1827033)) (lf 3227955)) (node (node (lf 101716168335525) (lf 7822230229749414133804) (lf 101716168335525) (lf 101716168335525)) (node (lf 181425459003467) (lf 801718803695550478) (lf 181425459003467) (lf 181425459003467)) (lf 9298240007368016167116) (lf 3342701))) (node (node (node (lf 2617434119) (lf 783715955829489692) (lf 2617434119) (lf 2617434119)) (node (lf 837769598330101922) (lf 9298140910026889052236) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1744981) (lf 7231925402294775332890) (lf 1744981) (lf 1744981)) (lf 13946306041455445753914)) (node (node (lf 96766755192968) (lf 900822190994817082) (lf 96766755192968) (lf 96766755192968)) (node (lf 67623924949019) (lf 141299190448178) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066907) (lf 801732000519438374) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 14966546575) (lf 7379400274593406222360) (lf 14966546575) (lf 14966546575)) (node (lf 2105529) (lf 7748380183268449107976) (lf 2105529) (lf 2105529)) (node (lf 1597603) (lf 1098989367538040902) (lf 1597603) (lf 1597603)) (lf 3522881)) (node (node (lf 163831125229612) (lf 7600977387255553949740) (lf 163831125229612) (lf 163831125229612)) (node (lf 5167996997) (lf 945833994456023054) (lf 5167996997) (lf 5167996997)) (lf 1974385) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 927833893154439208) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443154611) (lf 74771488579592) (lf 16443154611) (lf 16443154611)) (node (lf 1098997070630109380) (lf 945840591525789722) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9372076526007534436538)) (node (node (lf 116558702772356) (lf 1117004868713644108) (lf 116558702772356) (lf 116558702772356)) (node (lf 4094124085) (lf 141303619682374) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 8707809049979369701414) (lf 8389369941) (lf 8389369941)) (lf 3408153)) (node (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 945830694041993224) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711983305) (lf 1062964968163213394) (lf 16711983305) (lf 16711983305)) (lf 3342667)) (node (node (lf 129754184655012) (lf 9371927868729675431980) (lf 129754184655012) (lf 129754184655012)) (node (lf 61028197556295) (lf 738672806958759958) (lf 61028197556295) (lf 61028197556295)) (lf 16846315699) (lf 3408255))) (node (node (node (lf 5167751173) (lf 1135001675037114412) (lf 5167751173) (lf 5167751173)) (node (lf 105015642841255) (lf 84667093229594) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 7453286336677250744356) (lf 1777753) (lf 1777753)) (lf 14093889002893577273406)) (node (node (lf 1253401) (lf 1144046259834699888) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 141304022384750) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 945853783786176562) (lf 1827035) (lf 1827035)) (lf 3326245)) (node (node (lf 3154452519) (lf 9297996768450533867548) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 6125012664882062114830) (lf 1646665) (lf 1646665)) (lf 137454793089226) (lf 3359067)) (node (node (lf 104465417232550) (lf 9371783757939645825076) (lf 104465417232550) (lf 104465417232550)) (node (lf 122059683872910) (lf 7748515298953851863062) (lf 122059683872910) (lf 122059683872910)) (lf 9298276040563618513108) (lf 819744752043212816))))) (node (node (node (node (node (lf 17314136068) (lf 954852740864573456) (lf 17314136068) (lf 17314136068)) (node (lf 1450033) (lf 9371864823832450269238) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 945838390623387670) (lf 5436448841) (lf 5436448841)) (lf 9298276040562678857908)) (node (node (lf 1207006484530167812) (lf 900815593925050414) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 105015642742935) (lf 747687700647411745) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 882795691616272420) (lf 5973385289) (lf 5973385289)) (lf 17114587327)) (node (node (lf 10268893321) (lf 6198790635077291409424) (lf 10268893321) (lf 10268893321)) (node (lf 4228309039) (lf 639585918575034376) (lf 4228309039) (lf 4228309039)) (node (lf 1827023) (lf 7748542335944778924082) (lf 1827023) (lf 1827023)) (lf 3522857)) (node (node (lf 10846928735012546469894) (lf 9371765736944066543656) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039078920) (lf 6125057700878335901710) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 68726792233005) (lf 3375457))) (node (node (node (lf 13221568645) (lf 878304192119652376) (lf 13221568645) (lf 13221568645)) (node (lf 11879653521) (lf 9371927876426256826426) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 7748371185964799000602) (lf 1728595) (lf 1728595)) (lf 2040053)) (node (node (lf 927837190414786698) (lf 1080962877555081268) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639129) (lf 1157554857747251238) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978131) (lf 1062939679395774500) (lf 67626206978131) (lf 67626206978131)) (lf 3260675)) (node (node (lf 14698111115) (lf 6862963493724590800912) (lf 14698111115) (lf 14698111115)) (node (lf 1056825) (lf 693629116787933192) (lf 1056825) (lf 1056825)) (node (lf 2105553) (lf 909834884250943556) (lf 2105553) (lf 2105553)) (lf 3424565)) (node (node (lf 12416524455) (lf 9371756731943835041836) (lf 12416524455) (lf 12416524455)) (node (lf 129206375243915) (lf 8707745986390446866446) (lf 129206375243915) (lf 129206375243915)) (lf 9298240007367613317292) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 927848736091652124) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 9371927887421373104206) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 882790194058133530) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204713140443)) (node (node (lf 10537345157) (lf 981886984287633466) (lf 10537345157) (lf 10537345157)) (node (lf 138001394393243) (lf 141300398407748) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 882796793812254758) (lf 138003407790235) (lf 138003407790235)) (lf 3211535)) (node (node (lf 104463940632718) (lf 8855139800492854706200) (lf 104463940632718) (lf 104463940632718)) (node (lf 1728707) (lf 7231925392399170682888) (lf 1728707) (lf 1728707)) (node (lf 1876133) (lf 1126015363751493702) (lf 1876133) (lf 1876133)) (lf 3293509)) (node (node (lf 1417261) (lf 9371864818334892130348) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9224470993237368012814) (lf 114912724082885) (lf 114912724082885)) (lf 16175177905) (lf 3219847))) (node (node (node (lf 900803498022609028) (lf 810742501865848876) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9002857885867424759972) (lf 1157559253780561928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996333166656897094) (lf 1098962979259269146) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 114852675792889672121417788)) (node (node (lf 47830433718279) (lf 1117005968225271886) (lf 47830433718279) (lf 47830433718279)) (node (lf 8389107757) (lf 141300801060938) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9224434977634488516646) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 1315079681447600132) (lf 8855211860285916020764) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8412670172895966150788) (lf 8707773004689676255240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16174882985) (lf 9224471044914414518380) (lf 16174882985) (lf 16174882985)) (lf 3227987)) (node (node (lf 3288719399) (lf 8855274920576303972398) (lf 3288719399) (lf 3288719399)) (node (lf 61028197523471) (lf 747680006213517334) (lf 61028197523471) (lf 61028197523471)) (lf 66528305913909) (lf 734170311808974864)))) (node (node (node (node (lf 1335435) (lf 1116982327450206224) (lf 1335435) (lf 1335435)) (node (lf 7583703087) (lf 9372062982216054931510) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 1125982378402562070) (lf 7583965201) (lf 7583965201)) (lf 16711868599)) (node (node (lf 43433863553039) (lf 954858789453594670) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010591510958326464662) (lf 1157536165915082788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 909817289648947236) (lf 14564384981) (lf 14564384981)) (lf 1056893)) (node (node (lf 972878684850667656) (lf 6862873421732043227152) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819325103) (lf 639585921259388936) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 9224317890641246437426) (lf 761937) (lf 761937)) (lf 3260715)) (node (node (lf 100066833784994) (lf 7600842279266732589100) (lf 100066833784994) (lf 100066833784994)) (node (lf 13490495625) (lf 6567788565847425204238) (lf 13490495625) (lf 13490495625)) (lf 1639378441399271468) (lf 3490145))) (node (node (node (lf 1006706695) (lf 954852741401444376) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 9298276008120105762874) (lf 1466419) (lf 1466419)) (node (lf 185823505596499) (lf 7231871359099246788634) (lf 185823505596499) (lf 185823505596499)) (lf 16712114393)) (node (node (lf 3288473609) (lf 918834390481076278) (lf 3288473609) (lf 3288473609)) (node (lf 12416524441) (lf 97861232902177) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 1125990074984284196) (lf 67626072694859) (lf 67626072694859)) (lf 3350935)) (node (node (lf 10478164998020239958042) (lf 9372026932528314974224) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564857) (lf 7231862342004387381256) (lf 1564857) (lf 1564857)) (node (lf 1876163) (lf 1062957271581818948) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 101716168319113) (lf 7822257251347178405932) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478226456770) (lf 945833992576876558) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 69826572574799) (lf 3178869))) (node (node (node (lf 79791760605864921497911300) (lf 1116982328255512604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11363716799950966136868) (lf 9372026971011221946454) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 945840589646643226) (lf 134704470319301) (lf 134704470319301)) (lf 140204578791643)) (node (node (lf 14295441541) (lf 1144016570873266234) (lf 14295441541) (lf 14295441541)) (node (lf 138001260109979) (lf 141300800766022) (lf 138001260109979) (lf 138001260109979)) (node (lf 1126021967331803290) (lf 91266847653926) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440913)) (node (node (lf 122058542596238) (lf 7527046284777389129752) (lf 122058542596238) (lf 122058542596238)) (node (lf 1459208065542299652) (lf 9002812823478508863496) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16443547845) (lf 134148204118086) (lf 16443547845) (lf 16443547845)) (lf 3424585)) (node (node (lf 7315234853) (lf 8855392013067104190508) (lf 7315234853) (lf 7315234853)) (node (lf 1062963875027697860) (lf 7748326147769501958166) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16846332147) (lf 3342715))) (node (node (node (lf 10403045515) (lf 900814494413422636) (lf 10403045515) (lf 10403045515)) (node (lf 30239992635415) (lf 738672804677034006) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 7453232293481722200100) (lf 119311441748119) (lf 119311441748119)) (lf 139105067180221)) (node (node (lf 10256777044238889312262) (lf 1117009266760155220) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685107357) (lf 1157562557281550418) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 882803388197666866) (lf 6376054863) (lf 6376054863)) (lf 3440925)) (node (node (lf 6641602578041397330052) (lf 8855220867485170778140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5839069255) (lf 9003074032256896827400) (lf 5839069255) (lf 5839069255)) (lf 131956697792680) (lf 3391829)) (node (node (lf 7449468967) (lf 9298086850338686091310) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644900102929432590) (lf 7231925400095752077334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1675407238955171892) (lf 756694357259911184)))) (node (node (node (node (lf 73733) (lf 756694357796782104) (lf 73733) (lf 73733)) (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1062931982814380054) (lf 14027448465) (lf 14027448465)) (lf 136355683942582)) (node (node (lf 9731956875) (lf 1135002774548742190) (lf 9731956875) (lf 9731956875)) (node (lf 3825639465) (lf 90167335747617) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 1098968476817080356) (lf 14564368585) (lf 14564368585)) (lf 2105597)) (node (node (lf 155037179789339) (lf 7526974222785304559632) (lf 155037179789339) (lf 155037179789339)) (node (lf 1564855) (lf 6124994647185017716744) (lf 1564855) (lf 1564855)) (node (lf 729121) (lf 1098976173398802482) (lf 729121) (lf 729121)) (lf 3457327)) (node (node (lf 10920724719606218145800) (lf 7379508371979579588652) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1663051) (lf 8707610878401625505806) (lf 1663051) (lf 1663051)) (lf 139104396091565) (lf 3178861))) (node (node (node (lf 1543626759) (lf 1134996726496591896) (lf 1543626759) (lf 1543626759)) (node (lf 168229171789875) (lf 9298086866831360507980) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089988771796639938) (lf 747682207921127450) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 68727731871803)) (node (node (lf 114908697059465) (lf 1080963977066709046) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232307) (lf 1157554858552557618) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357961242) (lf 7453286337776762372134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795)) (node (node (lf 12819062935) (lf 6420169582758764707864) (lf 12819062935) (lf 12819062935)) (node (lf 1548465) (lf 9002749773083725561864) (lf 1548465) (lf 1548465)) (node (lf 1925283) (lf 945866977925742662) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 12416524425) (lf 9297996777246626889772) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478159274122) (lf 1125977980356050958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523735087) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 837761900606865448) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685058227) (lf 9372081028500401651824) (lf 12685058227) (lf 12685058227)) (node (lf 14564368581) (lf 1125984577425817626) (lf 14564368581) (lf 14564368581)) (lf 9372081034555501002938)) (node (node (lf 14295670941) (lf 1135017068199903304) (lf 14295670941) (lf 14295670941)) (node (lf 1126003273486450842) (lf 17247879238) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389369947) (lf 909818391576526886) (lf 8389369947) (lf 8389369947)) (lf 3211543)) (node (node (lf 1351843) (lf 9371765728147973521432) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 882780301137838088) (lf 125907840344261) (lf 125907840344261)) (node (lf 909351) (lf 9003074068540780544074) (lf 909351) (lf 909351)) (lf 3244363)) (node (node (lf 130304812884133) (lf 9298122878036193493036) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756332400836) (lf 9224065673668950442006) (lf 129756332400836) (lf 129756332400836)) (lf 1990867) (lf 3506557))) (node (node (node (lf 5167620113) (lf 981879287706239020) (lf 5167620113) (lf 5167620113)) (node (lf 101717107859607) (lf 141297311399958) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 9224119724561060380708) (lf 14430134423) (lf 14430134423)) (lf 1153060609606910140)) (node (node (lf 118209782161559) (lf 1117024659922944112) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 134148204118049) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 882803390882021426) (lf 14967070935) (lf 14967070935)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 7600896313666168111132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302181895) (lf 7231799294908138962958) (lf 5302181895) (lf 5302181895)) (lf 16846266603) (lf 3359063)) (node (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378728590) (lf 801723204426416150) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905641074869) (lf 783715955024183312)))) (node (node (node (node (lf 565253) (lf 878297595049787416) (lf 565253) (lf 565253)) (node (lf 16174686383) (lf 9298113878533520130106) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 6125057707475405668378) (lf 16174948553) (lf 16174948553)) (lf 1693423836756607064)) (node (node (lf 113811198713999) (lf 927840490224205876) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639529) (lf 91264163037217) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 909817292064899108) (lf 14564270233) (lf 14564270233)) (lf 3187075)) (node (node (lf 102814874558603) (lf 8043483056850111528976) (lf 102814874558603) (lf 102814874558603)) (node (lf 2089151) (lf 9224047651573859532808) (lf 2089151) (lf 2089151)) (node (lf 1827025) (lf 1062957271447289924) (lf 1827025) (lf 1827025)) (lf 3277107)) (node (node (lf 92919941079177) (lf 7896017206044386557996) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459019851) (lf 7453286324582622838798) (lf 181425459019851) (lf 181425459019851)) (lf 9298240007368016167084) (lf 3285391))) (node (node (node (lf 4764917767) (lf 900809546141335580) (lf 4764917767) (lf 4764917767)) (node (lf 1089971177462849698) (lf 9372026965513663807564) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327135158341) (lf 801725400765317146) (lf 64327135158341) (lf 64327135158341)) (lf 1702428837122097210)) (node (node (lf 114358941237384) (lf 918836589504331834) (lf 114358941237384) (lf 114358941237384)) (node (lf 8254873627) (lf 1157559256599134258) (lf 8254873627) (lf 8254873627)) (node (lf 122610245001371) (lf 9224173768856100552742) (lf 122610245001371) (lf 122610245001371)) (lf 3178765)) (node (node (lf 14966841499) (lf 7526974227183351070744) (lf 14966841499) (lf 14966841499)) (node (lf 2105521) (lf 8707610875103090622472) (lf 2105521) (lf 2105521)) (node (lf 1089999767986520226) (lf 1126010965704917062) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3547567)) (node (node (lf 163831125229612) (lf 8043699245025388494892) (lf 163831125229612) (lf 163831125229612)) (node (lf 7315497035) (lf 1062927584767868942) (lf 7315497035) (lf 7315497035)) (lf 13577380161132323242064) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 963862690173468712) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622757) (lf 74775448305672) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 9224317877447106904090) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 116560313417880) (lf 1135019267223158860) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124061) (lf 137447141326881) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 945847188595556390) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 29140078370853) (lf 6862963500321660567580) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 1062924286098456584) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711983273) (lf 1098993765584846930) (lf 16711983273) (lf 16711983273)) (lf 3359055)) (node (node (lf 129754989985965) (lf 9298239971626505338924) (lf 129754989985965) (lf 129754989985965)) (node (lf 43435743043599) (lf 7748371183765775745046) (lf 43435743043599) (lf 43435743043599)) (lf 16309182643) (lf 3441023))) (node (node (node (lf 5167751197) (lf 1144008874291871788) (lf 5167751197) (lf 5167751197)) (node (lf 12819292339) (lf 84671052955674) (lf 12819292339) (lf 12819292339)) (node (lf 5973401685) (lf 7748434241857140441124) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186097745982)) (node (node (lf 10330573015638421454856) (lf 1135043456478969976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 1157562559563251828) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 1062947375842639922) (lf 14967038159) (lf 14967038159)) (lf 3211559)) (node (node (lf 2751782919) (lf 9371864809538799108124) (lf 2751782919) (lf 2751782919)) (node (lf 48933166964805) (lf 7231817309306648477710) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 3391835)) (node (node (lf 96768768655502) (lf 9371864822732938641460) (lf 96768768655502) (lf 96768768655502)) (node (lf 1712209) (lf 8707745990788493377558) (lf 1712209) (lf 1712209)) (lf 9298276040563618513076) (lf 837759150552727568))))) (node (node (node (node (node (lf 1138821) (lf 963859940119330832) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 9371900852629469298742) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 1062931982679851030) (lf 7583965261) (lf 7583965261)) (lf 17114800371)) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 12819292327) (lf 1157516374705487908) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 7748515306650433257508) (lf 8120901717) (lf 8120901717)) (lf 1153061709118423230)) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341879) (lf 7453124191697502322696) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 8707773027779420438578) (lf 2089183) (lf 2089183)) (lf 3162411)) (node (node (lf 100617059377319) (lf 9372026945722454507560) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 738668408912248846) (lf 14027399365) (lf 14027399365)) (lf 1639378441600868428) (lf 3408225))) (node (node (node (lf 1351813) (lf 900809545872900120) (lf 1351813) (lf 1351813)) (node (lf 16174686377) (lf 9150666026733141884986) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 738675008666370074) (lf 50033618231379) (lf 50033618231379)) (lf 16712114393)) (node (node (lf 1187857) (lf 1116991674574110772) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 141298385141798) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 9003074047650059616292) (lf 51133398278171) (lf 51133398278171)) (lf 3293443)) (node (node (lf 14698373275) (lf 7600842263873569800208) (lf 14698373275) (lf 14698373275)) (node (lf 401441) (lf 9224065665972369047560) (lf 401441) (lf 401441)) (node (lf 140752388292816) (lf 9224281871739832057924) (lf 140752388292816) (lf 140752388292816)) (lf 3359031)) (node (node (lf 11342766217) (lf 9371765739143089799212) (lf 11342766217) (lf 11342766217)) (node (lf 129207314800843) (lf 882783599672721422) (lf 129207314800843) (lf 129207314800843)) (lf 8523751535) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 963859940924637212) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 9298239990318203011150) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 882790196742488090) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204713140411)) (node (node (lf 12147990681) (lf 1080966176089964602) (lf 12147990681) (lf 12147990681)) (node (lf 105015911276699) (lf 1157562556342026308) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868874) (lf 909818389160575014) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244303)) (node (node (lf 122056126677134) (lf 9371648634557661675544) (lf 122056126677134) (lf 122056126677134)) (node (lf 1613893) (lf 801715505160667144) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 129749754937414) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 7315267629) (lf 8855364991469339918380) (lf 7315267629) (lf 7315267629)) (node (lf 130306155323595) (lf 6125012669280108625942) (lf 130306155323595) (lf 130306155323595)) (lf 16174948529) (lf 3244411))) (node (node (node (lf 900812294115631236) (lf 878300894926897196) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1499191) (lf 78070023462926) (lf 1499191) (lf 1499191)) (node (lf 12617996333166656897046) (lf 1125984577426145306) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 114852675792886373586534460)) (node (node (lf 47832447000599) (lf 1135020366734786638) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 1157554860700041298) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 1098969576329035814) (lf 6376087639) (lf 6376087639)) (lf 3293467)) (node (node (lf 99517413531813) (lf 7379481341585722294300) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 909801898902110216) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711753897) (lf 1126034055449444462) (lf 16711753897) (lf 16711753897)) (lf 3277139)) (node (node (lf 7449485359) (lf 9297996778346138517550) (lf 7449485359) (lf 7449485359)) (node (lf 100949364644900102929465414) (lf 8707610882799672016918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727329169461) (lf 878285499884830736)))) (node (node (node (node (lf 1597579) (lf 1144003925214478352) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 9372080996614564446262) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 909809595483504662) (lf 14027448525) (lf 14027448525)) (lf 17114521783)) (node (node (lf 1216014781417381894) (lf 963865988708352046) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 3825655861) (lf 1157540563961659428) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 945846087204782116) (lf 14564384969) (lf 14564384969)) (lf 1056889)) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 9002650693891923230728) (lf 1564859) (lf 1564859)) (node (lf 1056861) (lf 1062947375977168946) (lf 1056861) (lf 1056861)) (lf 3309867)) (node (node (lf 100067236438178) (lf 8855220876281263800364) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399305) (lf 7231871352502177021966) (lf 14027399305) (lf 14027399305)) (lf 139104127639757) (lf 3514795))) (node (node (node (lf 1543577607) (lf 963859940656201752) (lf 1543577607) (lf 1543577607)) (node (lf 32439284441139) (lf 9372062984415078187066) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 747682205236772890) (lf 120410953392339) (lf 120410953392339)) (lf 2056315)) (node (node (lf 5435957257) (lf 927841589735833654) (lf 5435957257) (lf 5435957257)) (node (lf 16711622825) (lf 97865192489010) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 9224471005331995918372) (lf 50033349713947) (lf 50033349713947)) (lf 3416479)) (node (node (lf 12684861595) (lf 9372080975723843518480) (lf 12684861595) (lf 12684861595)) (node (lf 1564849) (lf 738665110377365512) (lf 1564849) (lf 1564849)) (node (lf 1876131) (lf 9003074065242245660740) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 12416524453) (lf 8043618180232095678508) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 1062927584633339918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574767) (lf 3277173))) (node (node (node (lf 79791760605869319544422404) (lf 1134996726765027356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716973740197) (lf 9298239996915272777818) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 1062934181703106586) (lf 14295916741) (lf 14295916741)) (lf 140204578660539)) (node (node (lf 14295670937) (lf 927851485340483656) (lf 14295670937) (lf 14295670937)) (node (lf 855787295844221082) (lf 115454224416801) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1126020317460381850) (lf 1098969576328708134) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457297)) (node (node (lf 270365) (lf 7600833261072361553944) (lf 270365) (lf 270365)) (node (lf 1459212463588810756) (lf 882780298453483528) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16443547813) (lf 137447141654598) (lf 16443547813) (lf 16443547813)) (lf 3457353)) (node (node (lf 892973) (lf 9150539918246993887276) (lf 892973) (lf 892973)) (node (lf 114362968260804) (lf 8707556839604143472662) (lf 114362968260804) (lf 114362968260804)) (lf 16443662547) (lf 3391869))) (node (node (node (lf 13624270987) (lf 918828892922937388) (lf 13624270987) (lf 13624270987)) (node (lf 11437260579666835849238) (lf 747680010172940310) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384919) (lf 7748380198661611896868) (lf 14564384919) (lf 14564384919)) (lf 139104664527037)) (node (node (lf 1252047979033059334) (lf 1117010366271782998) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 16980091067) (lf 141303082762348) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 7453367409167124955186) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 8412526040113757855906) (lf 9371729701549977747484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528711) (lf 1098953083654619144) (lf 4899528711) (lf 4899528711)) (lf 136354744303784) (lf 3424597)) (node (node (lf 7449600047) (lf 9298140893534214635566) (lf 7449600047) (lf 7449600047)) (node (lf 114912858300559) (lf 801723201742061590) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576213) (lf 878294295977984016)))) (node (node (node (node (lf 2483101701) (lf 774708756306296856) (lf 2483101701) (lf 2483101701)) (node (lf 11879702701) (lf 8855364999165921312826) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9003074039953478221846) (lf 14027432137) (lf 14027432137)) (lf 139654621479094)) (node (node (lf 96216999387275) (lf 1144009973803499566) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639449) (lf 141298250924068) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 1125990074983956516) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 10537361547) (lf 7600761199080276983824) (lf 10537361547) (lf 10537361547)) (node (lf 17114325175) (lf 6567716504954852261896) (lf 17114325175) (lf 17114325175)) (node (lf 663585) (lf 1125997771565678642) (lf 663585) (lf 663585)) (lf 3162419)) (node (node (lf 10920724719606218129416) (lf 7527082324569524437036) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50033081294923) (lf 747675610851360782) (lf 50033081294923) (lf 50033081294923)) (lf 132507057627309) (lf 3244397))) (node (node (node (lf 2617368583) (lf 756694358065217564) (lf 2617368583) (lf 2617368583)) (node (lf 168229171806259) (lf 9371900864724097204300) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089990970819895490) (lf 9002758790178584969242) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 69827243499579)) (node (node (lf 114910844559503) (lf 1144014371850010678) (lf 114910844559503) (lf 114910844559503)) (node (lf 3959840795) (lf 97863917256737) (lf 3959840795) (lf 3959840795)) (node (lf 104576584825608357357895706) (lf 7748434242956652068902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3547567)) (node (node (lf 14966546583) (lf 6641530511643681980440) (lf 14966546583) (lf 14966546583)) (node (lf 2105533) (lf 6567788562548890320904) (lf 2105533) (lf 2105533)) (node (lf 1990851) (lf 1062960569982206022) (lf 1990851) (lf 1990851)) (lf 3473729)) (node (node (lf 6789194545579406164104) (lf 9371783753541599313964) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 8707773007988211138574) (lf 1679437) (lf 1679437)) (lf 7449731119) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 900812295390167080) (lf 92919001325701) (lf 92919001325701)) (node (lf 12148170917) (lf 9372081032898448162936) (lf 12148170917) (lf 12148170917)) (node (lf 16443449557) (lf 909811794506760218) (lf 16443449557) (lf 16443449557)) (lf 9372081034554964132026)) (node (node (lf 14295670917) (lf 981896879892283468) (lf 14295670917) (lf 14295670917)) (node (lf 1126004372998078618) (lf 134148203790369) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869853) (lf 9002920926362240368678) (lf 6241869853) (lf 6241869853)) (lf 3277079)) (node (node (lf 1368227) (lf 9372026936926361485336) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 9224254817156718952456) (lf 125908377247941) (lf 125908377247941)) (node (lf 581671) (lf 1098989367538335818) (lf 581671) (lf 581671)) (lf 3260747)) (node (node (lf 103365905588388) (lf 8855419034664868462636) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 6125057705276382412822) (lf 1695823) (lf 1695823)) (lf 1990835) (lf 3359103))) (node (node (node (lf 5167751185) (lf 1080958479508570156) (lf 5167751185) (lf 5167751185)) (node (lf 12416639143) (lf 1157559254720086038) (lf 12416639143) (lf 12416639143)) (node (lf 14967038103) (lf 7231925407792333471780) (lf 14967038103) (lf 14967038103)) (lf 1153060609204256956)) (node (node (lf 14429905047) (lf 1135039058432458864) (lf 14429905047) (lf 14429905047)) (node (lf 12684992669) (lf 134149076582510) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 9224254840246463135794) (lf 14967070927) (lf 14967070927)) (lf 3227941)) (node (node (lf 1368103) (lf 7896044218846057807900) (lf 1368103) (lf 1368103)) (node (lf 5839052807) (lf 675618014128947214) (lf 5839052807) (lf 5839052807)) (lf 15906726091) (lf 3408215)) (node (node (lf 105015105872015) (lf 9371765743541136310324) (lf 105015105872015) (lf 105015105872015)) (node (lf 114363102478478) (lf 9224173760060007530518) (lf 114363102478478) (lf 114363102478478)) (lf 139104664461525) (lf 810737552788455440)))) (node (node (node (node (lf 4630814725) (lf 810737553325326360) (lf 4630814725) (lf 4630814725)) (node (lf 11879686313) (lf 9371900854828492554298) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 6567779565245240213530) (lf 14027399313) (lf 14027399313)) (lf 13872528070710125068344)) (node (node (lf 11745222795) (lf 954862087988478004) (lf 11745222795) (lf 11745222795)) (node (lf 8120639513) (lf 91268122722342) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 9224281854147646013476) (lf 16711884953) (lf 16711884953)) (lf 3195139)) (node (node (lf 120407060603019) (lf 8855139796094808195088) (lf 120407060603019) (lf 120407060603019)) (node (lf 516129) (lf 7231817306008113594376) (lf 516129) (lf 516129)) (node (lf 2105567) (lf 107759522070596) (lf 2105567) (lf 2105567)) (lf 3309875)) (node (node (lf 11342766245) (lf 8043591158634331406380) (lf 11342766245) (lf 11342766245)) (node (lf 120410416455883) (lf 801718806379905038) (lf 120410416455883) (lf 120410416455883)) (lf 8855504637150434525356) (lf 3375473))) (node (node (node (lf 4765048839) (lf 900827138327379996) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376486105250) (lf 9372062994310682837068) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 64327403610181) (lf 7453286331179692605466) (lf 64327403610181) (lf 64327403610181)) (lf 1702429936633724986)) (node (node (lf 114361021636750) (lf 927843788759089210) (lf 114361021636750) (lf 114361021636750)) (node (lf 94905178124558541550665754) (lf 1157562555134066738) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 882796791127900198) (lf 138003407855819) (lf 138003407855819)) (lf 3244301)) (node (node (lf 12819030159) (lf 7600761203478323494936) (lf 12819030159) (lf 12819030159)) (node (lf 1153025970829459632) (lf 747672312316477448) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1941733) (lf 1062964968028782662) (lf 1941733) (lf 1941733)) (lf 3178821)) (node (node (lf 19998818348) (lf 8855355984270085161004) (lf 19998818348) (lf 19998818348)) (node (lf 5436448837) (lf 9003074035555431710734) (lf 5436448837) (lf 5436448837)) (lf 13577380161132323012656) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 1080956280485314600) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685058213) (lf 141296371548168) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587159) (lf 1062934181837635610) (lf 48934106587159) (lf 48934106587159)) (lf 68727732084845)) (node (node (lf 116560313385092) (lf 1144026466477916236) (lf 116560313385092) (lf 116560313385092)) (node (lf 8389107771) (lf 137447611514950) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 9224317884044176670758) (lf 8389369933) (lf 8389369933)) (lf 3473689)) (node (node (lf 10773132750418941878276) (lf 7379472334386467536924) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8412670172896167502018) (lf 74774173237256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369576617) (lf 1126015363751723090) (lf 15369576617) (lf 15369576617)) (lf 3457359)) (node (node (lf 129754989961380) (lf 9372026947921477763116) (lf 129754989961380) (lf 129754989961380)) (node (lf 52232104534031) (lf 738672809643114518) (lf 52232104534031) (lf 52232104534031)) (lf 2007157) (lf 3473791))) (node (node (node (lf 1206988891270283268) (lf 810743601377476654) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 100617327796375) (lf 1157554856941944858) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 8707664933691781955620) (lf 5973401673) (lf 5973401673)) (lf 14093889002892771967038)) (node (node (lf 10330573028833030774806) (lf 1144052854756982908) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341815) (lf 5534662808028219293704) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 97863917420594) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 3691372583) (lf 9372026939125384740892) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 693632412638461966) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930637) (lf 3490139)) (node (node (lf 104465417232526) (lf 9372026952319524274228) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 882787997719232534) (lf 5436465229) (lf 5436465229)) (lf 9298276040563618382004) (lf 900809545336029200))))) (node (node (node (node (node (lf 1335429) (lf 981891930814890000) (lf 1335429) (lf 1335429)) (node (lf 3288719401) (lf 9371927874227233570870) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 82470754631702) (lf 7583965257) (lf 7583965257)) (lf 17114800343)) (node (node (lf 25839664226311) (lf 927837191689322542) (lf 25839664226311) (lf 25839664226311)) (node (lf 12819292311) (lf 90164651393057) (lf 12819292311) (lf 12819292311)) (node (lf 8120901705) (lf 8707745998485074772004) (lf 8120901705) (lf 8120901705)) (lf 2105473)) (node (node (lf 12416393353) (lf 6420151563962208682000) (lf 12416393353) (lf 12416393353)) (node (lf 8523341871) (lf 7748272096877392019464) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 909824988646293554) (lf 778333) (lf 778333)) (lf 3195179)) (node (node (lf 819750800968704162) (lf 9372080988917983051816) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 114912455598217) (lf 8707601871202370748430) (lf 114912455598217) (lf 114912455598217)) (lf 1639378441600868396) (lf 3440993))) (node (node (node (lf 1613957) (lf 918823944382414872) (lf 1613957) (lf 1613957)) (node (lf 16174686353) (lf 9298239979323086733370) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 9224110711864247484442) (lf 185823237144659) (lf 185823237144659)) (lf 2040025)) (node (node (lf 1140973577) (lf 1144013272338382900) (lf 1140973577) (lf 1140973577)) (node (lf 12416622745) (lf 1157559255793827878) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195859) (lf 9224434976534976888868) (lf 67626341195859) (lf 67626341195859)) (lf 3318163)) (node (node (lf 981886983818403978) (lf 9371765723749927010320) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 6125057697579801018376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925349) (lf 945863681269973060) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 97318121808009) (lf 7527109346167288709164) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439435) (lf 9224254820455253835790) (lf 120410416439435) (lf 120410416439435)) (lf 7584211023) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 963877533110681628) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 9372081009808703979598) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 9224254827052323602458) (lf 119311307530437) (lf 119311307530437)) (lf 139105067229403)) (node (node (lf 14295474329) (lf 1116994973108994106) (lf 14295474329) (lf 14295474329)) (node (lf 138001528610995) (lf 111055641034785) (lf 138001528610995) (lf 138001528610995)) (node (lf 999919527894007962) (lf 945847186716409894) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 122058542629014) (lf 6641602569237720039448) (lf 122058542629014) (lf 122058542629014)) (node (lf 46734412161093) (lf 7748434226463977652232) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1099008059235991622) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 4094009381) (lf 9298086849239174463532) (lf 4094009381) (lf 4094009381)) (node (lf 130305886871749) (lf 6567734527049943171094) (lf 130305886871749) (lf 130305886871749)) (lf 1153054011597390000) (lf 3277179))) (node (node (node (lf 900812294652502148) (lf 819749701120606252) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772796951) (lf 141296774529038) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617996333166656798742) (lf 7231871364596804927524) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 139105067245805)) (node (node (lf 47832446984199) (lf 1144027565989544014) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685107381) (lf 141301337931858) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 1125991174495911974) (lf 6376087631) (lf 6376087631)) (lf 3375389)) (node (node (lf 99517145063557) (lf 7600842270470639566876) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 9224317867551502254088) (lf 5302198343) (lf 5302198343)) (lf 136355549839560) (lf 3293523)) (node (node (lf 4228243495) (lf 9371783754641110941742) (lf 4228243495) (lf 4228243495)) (node (lf 100948774286038799349235726) (lf 747680008897871894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1675407239156768852) (lf 734172510832263184)))) (node (node (node (node (lf 106663500660868) (lf 734172511369134104) (lf 106663500660868) (lf 106663500660868)) (node (lf 7583703085) (lf 8855355991966666555450) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 9002920917566147346454) (lf 14027448521) (lf 14027448521)) (lf 139654621708502)) (node (node (lf 9961593105863934074886) (lf 1080959579020197934) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3825655833) (lf 1062939679260966945) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 1062939679261245476) (lf 16711885015) (lf 16711885015)) (lf 1056881)) (node (node (lf 50031738724379) (lf 6862891436130552741904) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 9224011622776840503304) (lf 17114325179) (lf 17114325179)) (node (lf 761889) (lf 9003074055346641010738) (lf 761889) (lf 761889)) (lf 3326251)) (node (node (lf 1384489) (lf 9371729710346070769708) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 747675608167006222) (lf 14564270217) (lf 14564270217)) (lf 130307900154029) (lf 3539297))) (node (node (node (lf 2617319431) (lf 981874339165716504) (lf 2617319431) (lf 2617319431)) (node (lf 1378133375436881971) (lf 9372026963314640552008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361361107) (lf 7453232287984164061210) (lf 133605361361107) (lf 133605361361107)) (lf 69827377979483)) (node (node (lf 82209907429036952849072136) (lf 954863187500105782) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 141299190120498) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 7231925408891845099558) (lf 67626072694811) (lf 67626072694811)) (lf 3449251)) (node (node (lf 12617752730) (lf 6198808653873847435288) (lf 12617752730) (lf 12617752730)) (node (lf 2105535) (lf 7748371176069194350600) (lf 2105535) (lf 2105535)) (node (lf 1990891) (lf 9224434994127162933316) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 11342749833) (lf 8855274919476792344620) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 78072708120590) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856700463) (lf 3309941))) (node (node (node (lf 84122371432581) (lf 774711505823563816) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416622771) (lf 9372026973210245202010) (lf 12416622771) (lf 12416622771)) (node (lf 16443416787) (lf 84669777887258) (lf 16443416787) (lf 16443416787)) (lf 9372081034555501134042)) (node (node (lf 12147990661) (lf 963880282359513160) (lf 12147990661) (lf 12147990661)) (node (lf 1126004373065261234) (lf 141303082745926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869909) (lf 1125991174495584294) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 270361) (lf 7895981166252251250712) (lf 270361) (lf 270361)) (node (lf 1459212463857246212) (lf 7453367386077380771848) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15369543845) (lf 1126034055449444422) (lf 15369543845) (lf 15369543845)) (lf 3490121)) (node (node (lf 7315234853) (lf 9298113870836938735660) (lf 7315234853) (lf 7315234853)) (node (lf 129756332400842) (lf 693636813369327638) (lf 129756332400842) (lf 129756332400842)) (lf 16443662515) (lf 3416479))) (node (node (node (lf 13624369291) (lf 927836092177694764) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 82468069974038) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038163) (lf 8707610890496253411364) (lf 14967038163) (lf 14967038163)) (lf 1153060609606975724)) (node (node (lf 12282175639) (lf 1135024764781297750) (lf 12282175639) (lf 12282175639)) (node (lf 12685058221) (lf 1157559260491448428) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 7748515314347014651954) (lf 8523604047) (lf 8523604047)) (lf 3490077)) (node (node (lf 8412490009117514285188) (lf 9371765730346996776988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839118407) (lf 1125974681821495304) (lf 5839118407) (lf 5839118407)) (lf 136355549610152) (lf 3473749)) (node (node (lf 7449468943) (lf 9371927869829187059758) (lf 7449468943) (lf 7449468943)) (node (lf 122609439694991) (lf 7453286328980669349910) (lf 122609439694991) (lf 122609439694991)) (lf 139104933028053) (lf 774708755769425936)))) (node (node (node (node (lf 4630585349) (lf 878296495538143256) (lf 4630585349) (lf 4630585349)) (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1098960780236013590) (lf 16174948557) (lf 16174948557)) (lf 139654218825910)) (node (node (lf 11745239183) (lf 900818892459933748) (lf 11745239183) (lf 11745239183)) (node (lf 8120639541) (lf 1157559255659610148) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 7748542328248197529636) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 12550643867) (lf 7822122127965194256400) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 675614715594063880) (lf 1564847) (lf 1564847)) (node (lf 106390194915959185433296928) (lf 909834881834991684) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195187)) (node (node (lf 97318121824421) (lf 7600869300864496861228) (lf 97318121824421) (lf 97318121824421)) (node (lf 181424653697099) (lf 9002758783581515202574) (lf 181424653697099) (lf 181424653697099)) (lf 139104127393965) (lf 3309933))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 4764852231) (lf 4764852231)) (node (lf 102816619602099) (lf 8855419052257054507084) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 9224119719063502241818) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1702429936701104186)) (node (node (lf 114910844559497) (lf 1144021519950659638) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254873651) (lf 97865192816690) (lf 8254873651) (lf 8254873651)) (node (lf 122610245066955) (lf 8707664934791293583398) (lf 122610245066955) (lf 122610245066955)) (lf 3178761)) (node (node (lf 12819062927) (lf 6862891440528599253016) (lf 12819062927) (lf 12819062927)) (node (lf 1515697) (lf 747672309632122888) (lf 1515697) (lf 1515697)) (node (lf 1990819) (lf 111058056986694) (lf 1990819) (lf 1990819)) (lf 3506497)) (node (node (lf 3959808045) (lf 9298059827641410191404) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 909805197436993550) (lf 59928551710789) (lf 59928551710789)) (lf 69826438094895) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 918826693899681832) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702322573477) (lf 1157516372826439688) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416773) (lf 9224281848650087874586) (lf 16443416773) (lf 16443416773)) (lf 9298289549712696230074)) (node (node (lf 98966516727940) (lf 1080976071694614604) (lf 98966516727940) (lf 98966516727940)) (node (lf 1548349) (lf 134149076582470) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 9224281855247157641254) (lf 6241820749) (lf 6241820749)) (lf 3375385)) (node (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 909801896486158344) (lf 117111747289221) (lf 117111747289221)) (node (lf 196819963920422) (lf 1126010965705211978) (lf 196819963920422) (lf 196819963920422)) (lf 3293515)) (node (node (lf 1062952877965025444) (lf 9298140892434703007788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139599) (lf 6567779563046216957974) (lf 44535523139599) (lf 44535523139599)) (lf 16846315731) (lf 3383707))) (node (node (node (lf 5167620101) (lf 1116987276527599660) (lf 5167620101) (lf 5167620101)) (node (lf 12416639127) (lf 1157522971104264218) (lf 12416639127) (lf 12416639127)) (node (lf 999917878962176150) (lf 801730898323456036) (lf 999917878962176150) (lf 999917878962176150)) (lf 2089087)) (node (node (lf 117659959230615) (lf 1144046257687216240) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091053) (lf 141303619682414) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 909824986230341682) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 30239724216359) (lf 8855274910680699322396) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664488512367419398) (lf 675618016813301774) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16846250187) (lf 3424599)) (node (node (lf 855780697969049742) (lf 9297996781644673400884) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059751022734) (lf 882787995034877974) (lf 122059751022734) (lf 122059751022734)) (lf 139104664330421) (lf 878300893047848976)))) (node (node (node (node (lf 1122437) (lf 819744752580083736) (lf 1122437) (lf 1122437)) (node (lf 11879686289) (lf 8855419042361449857082) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 738675005982015514) (lf 16174948497) (lf 16174948497)) (lf 1693423836756377656)) (node (node (lf 13892706443) (lf 963869287243235380) (lf 13892706443) (lf 13892706443)) (node (lf 12416639157) (lf 141298384814118) (lf 12416639157) (lf 12416639157)) (node (lf 9150562459341049888920) (lf 945846089083928612) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227907)) (node (node (lf 120409073885339) (lf 9371648630159615164432) (lf 120409073885339) (lf 120409073885339)) (node (lf 499745) (lf 693629114103578632) (lf 499745) (lf 499745)) (node (lf 1777873) (lf 1098986069003124804) (lf 1777873) (lf 1777873)) (lf 3326259)) (node (node (lf 97318121824393) (lf 8855247897879028072492) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206509478091) (lf 882783596988366862) (lf 129206509478091) (lf 129206509478091)) (lf 9298240007368015970476) (lf 3408241))) (node (node (node (lf 1122313) (lf 918823944650850332) (lf 1122313) (lf 1122313)) (node (lf 1089973376620322978) (lf 9372081008709192351820) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 8707664928194223816730) (lf 64327672045637) (lf 64327672045637)) (lf 140204713140467)) (node (node (lf 936845489248256136) (lf 954865386523361338) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103916399648923) (lf 141300398080068) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 7453367402570055188518) (lf 120410684874907) (lf 120410684874907)) (lf 3293453)) (node (node (lf 14966513807) (lf 7895909108658213191704) (lf 14966513807) (lf 14966513807)) (node (lf 1614019) (lf 9002758780282980319240) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 115456103563334) (lf 2007269) (lf 2007269)) (lf 3227973)) (node (node (lf 19998916652) (lf 9150503889449974857772) (lf 19998916652) (lf 19998916652)) (node (lf 6241755205) (lf 1098956382189502478) (lf 6241755205) (lf 6241755205)) (lf 13577380161132188794928) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 1116985077504344104) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443220149) (lf 1157554855733985288) (lf 16443220149) (lf 16443220149)) (node (lf 52232641470487) (lf 9003074042152501477402) (lf 52232641470487) (lf 52232641470487)) (lf 68727329366077)) (node (node (lf 116560313417860) (lf 981897979403911246) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094074925) (lf 141304022384710) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1062940778907402278) (lf 6241755165) (lf 6241755165)) (lf 3490073)) (node (node (lf 1315075283132653572) (lf 7600833263271384809500) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412634141899923931268) (lf 1098953083654291464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 9224471030620763357266) (lf 16712081609) (lf 16712081609)) (lf 3162451)) (node (node (lf 1062952877965025444) (lf 9372080991117006307372) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556239) (lf 6567788570245471715350) (lf 61028197556239) (lf 61028197556239)) (lf 68727597867093) (lf 3506559))) (node (node (node (lf 1207006483456327684) (lf 819750800632234030) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 12282388647) (lf 141297579835418) (lf 12282388647) (lf 12282388647)) (node (lf 8120901719) (lf 801730901007810596) (lf 8120901719) (lf 8120901719)) (lf 17114816735)) (node (node (lf 84628054252200188107210760) (lf 1144052856904466556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 6124958618387998687240) (lf 4228341807) (lf 4228341807)) (node (lf 1827031) (lf 1098976173398474802) (lf 1827031) (lf 1827031)) (lf 3424553)) (node (node (lf 3154436103) (lf 9372080982320913285148) (lf 3154436103) (lf 3154436103)) (node (lf 12101460473106039095364) (lf 693632415322816526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 68727060930605) (lf 3318163)) (node (node (lf 855780697969049742) (lf 9371783759039157452854) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465225) (lf 9224254824853300346902) (lf 5436465225) (lf 5436465225)) (lf 9150688575524852891828) (lf 918823943845543952))))))
set_option maxRecDepth 524288 in
private def p29604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c4fa816503bd297e3488695141628143498a0d0bbe1a5c50487b90afe2694190833b066a297c531853f0c062b8672e81de94bf1a443498a0d0d2e28243dc857d14060c84291838b07a527fe24286208f731a4434a8a0b0642297c732838b0d2e28244ff8ae10f421abc37f8acf0f7212244a9805f130615540c94e6585360a744c1805f12a51ee61908a5f07161a4434b8a0913fe2b843d086af0f721a5450586870c3d2b8619086910d2e282434385230b7e1014503c3d3140527fe108821313060174493458f86421a4434b8a090d2628341a88a030afa0e2c52f43218a7a163c348869514161a5c34985210b3227fc1908485090e12245028a0112a60d4422c80cd12df17242fd432193fe1a5c349858f0b3215ec34886951416283434385210a3a0c842ee85df0bc228144fa8459019a034c1e3895312de053c27082e51cca1ab437487cd0256198c08684c7140e12bc2588ae09ccb1a4434a8a0b053a1a1c3cfc7b70c3d0c862bd86910d2a282c34b8a090d2628343438523067639944b784e105ca398c332832105360a743e6898312a61ab43cf85bf080e102c500892700be0302732c6970af61a4434a8a0b14121a1c73286210f6e1ee43df86ad0d5e1acc3e687a10dbe39a44a9814f020200fc72f89271cd7084c20585be9cd31a4c3488a0d0d0e031c0628a0513ea1364733c2e10cc9399614e829712a603144fa4e6385ca138431086650f6e39863e787cc9cbf148c19d80c093ff27fc72c4e57803a395c1a74e598d2a1a5c2b44e578e8a1be40b14a978dee1d0e3bf874293ff1a5c349858f0b361a4434a8a0b141a22d445b8339066a0cbc4ff853b0bb6175c6fd89f50bc2395472b49ff8b9a14ea3e8c2110b7d163e293857b0d221a545058693141a22d43438a9702b200944ff89f502e6178417082970b1e092c501872309ba1abc3e8866493ff2a5c72c85730aea149c348869514161a5c3498a0d0a460cd41978255059e27fc72a85df140a396c71385a31cbb05942b44e5b8d2a1a5c2b34e598a5e149c34a869304c217ea72bc2cf13fd2a5e2938a969cab2bec15b8aba952f1a4434a8a0b0d26283434b852306760cd40ea859b0b4614bc2ba8567079a0d442fc8a050bbe2a5a729c1c915212a5e348833b066a2a5c0ea81c9134939460ab85d9059608fa727c52d0a5208fa726cadf07b22be26bec54d0b9e35f2725c42b0ecb000c3b2879b0d4539266b787628d6f000c02686990f821ada723c06b001d391625584289c871a442808524823b04740974e41861a04840a44e3f86060a341934e29882a38a271ec51d07ed38ee197851d0291046e08d800e9c7315041b14e37823a003a718c5171c621e1a709c5171c26111271ac5ab0a2e37443ea87828e431c841254e2f862238ba719c3270e6638c635787b90c3d38be10b818503fd38b61758309067938561888e1d1c29388e71184c69c57150c0b84e2986a20e421f9c33f081e13d41f98525073a124c1b14e2786a20f32712c731064d0fce20783f29c4710c421985d70995388619f83609c3f054c0aa81b49c3b175411e4e1b8ba2183a70cc2b70469385e35a878e9c2b06141454e138f0a38463e7876a8f171acc3c585168fab1f5c3ea4e0f89260372369c7c30da538360da818d82aa063264ecca1095a3272370c7b30dc1382e2a083609c1315240ed4e07890a1112702c5730b4109e616382790bb208fa701c21d05de05940ea4e0195320cf26ffc10b0a420cf26fec5d10a7537ee0b28df985de098a6fbc2a501ad37d62b9853d0a7537ce177821d067937c60f78cb89bdf0c241664ded82a6096c0cc81709b8f0cfc6e34dd582ae37523b0c42b0ec21b4a6f5c79b0e1537a624b810a9bcf0e5c6bdcd7b037d37962a3853a9bc7176429d4de18936042a6efc30d028537762148ddb873237663a987629baf044c31d86e50efe1f226eac341001d1b163d986c48cfb1a24276867c8e4f1f5c3934dd38d1213bc33e4dd18d1219f26e7c7cf0dd1373634785bd1b970c9c3d187a50e693726345868f0b0d371e22684349b8b1d8c3e2c7b30f89370e28b87790fae1e0a6e0c54d0a7536fe2ea853a9b7b1f5c3b94dbb8f3a1d6e3eb875a8ecf10a4353c7670bd61a9c3d747938f821e4a6dcc5431b711a6e382869b0f26162a6dcc26102e51b563cd86d49b6f1a5c3498691148e16b45224db586760cbc0fc4db38a460cec05e4d819b020e6a6d8cdad03811a7e34f80029b5f07a40e046ab8d561c3a6d6c70d0d4b000c35386a49b570e6c6d4cd7b03811b0e3e186c29b4f009400747618f861d823a9c7b30ea536962e8864e8e1300740b146a18e12057c35086f48df31aac37c4d958d2e1a4c6ca4da38de61c126d0c73d0ebd35ce0018d7302c5367e06a800e9b3b17842ef8d9b8466363e6c784289b331dfc3b34d978f361d926cac3c70b31364e13286109b2310ac11a8d8f8ece1dfc38e4d8d804a037a6c5c7150de71f043794d89848e08ca35dc7c10d75361e013844d01bd36163cd871a9b070e646c0c0030ea61ecc34f4d7f803a057a6bec6950d26095c2fd4d7b8e1a1d5e3bf87569af30edc1cc4d778ea21cf63e0873c9aeb000c6b9c6f30f821a626b8c1cb15291d1e3e187469adf1ecc3844d6d8c1e0a0423b4d6b8b02160c5264d698aaa154c56946fb8f861bea6b3c1eb0381) (ReplayFast.packedGroup 6 0x1384343876b0af619942ef8a490496059401088f711f20d4473c476b849603cc356876b0d261a4434b8a5309c21a54528852314ea0f4c1a283511492177c7034a7582d21a5c348833b066a01ec0ed89dc8c431b7c35987bf0c410d862a78360949715ec291833b066a01bc0ed89ff879e24a40b449538d261a4434b8a5305ca138434385230a3a0cd4197806b00da0f3c2bd859b0cc615cc26582d11ce1092e0b281af12a5083e2f082970495059634986910d2e294c34a8a510a460cec060892b149617844fe807113ba05944a986910d2e03cc35689ff041e2922525c6970d2203cc35689ff14921f34374869314a60b9427086870cc219942bd862d0d221a5c291833b018224ac3498a5305ca13840a6851d025601cc086816907a6115c22684c915d212bc52749ff8d221a5c291833b018224ac3e6876b0d26294c17284e10d2a294434385df090a19942bd844500e60d141e98168841f1a4434b852306760304495820f06a20a460398168841f150c34886970a460cec060892b01e61ab43e6869314a6138434a8a510d0e15a4038807313ba05a40b283d313fa15ec52f40f38d221a5c0a6869514a21b64079895509120a7407e40f38d221a5c73b89fd0f6e1a54528833b06720cd419780f31bfe399c0668a751492121473d829b130a017c73640f38d221a5434b8a5101e60a44077820e81e71edc34886970d2a29440798a4b08fe27fa73dc6910d2a1a5c52889ff8d0e399c31040f38d221a5c73b89fd0f6e1a54528868701e6083c1488e67019a27fc5244e778db21a4c348869714a61a5452885e11cee255473d847f149603c44c18a749cfb115c73c4e7b8d221a5c34a8a51052e1a4c52985e10f6e1a1c3104e799c76003a73bc297029a122407e43218d2a1a4413f83209ceb0c9c07f87330db71eec36d4e738e660c9a738ca291cdf18cc5274e699492034c4fe4e678d261a4434b8a530d2a29442ef85e1149203344fe4e6583de2a92392c7d70e4938ee29183cd00da01bc71d4e5f8f7e1e3436f4e5d841616fa71cc06d001d2a5e079810a94bf17847334a3d8d2e1a5434985450bf214bc2cd4a3b866a297c06c46cd8db61eec3c346b18d621b3251ac05b01812836091800e94170cfc504c5470b1d281e0138e38930714fc4c18e6e940b14fc3de4a038d2a1a4c1308a018a9a17ea4c1c44f0d2a1a44290851d0b92183c30880f508ed22de19f88b692531a5c34986911252260c52949fb878205a23dec6950d261ef24faca97069927a60a9854d02e1270e34a8693018e03141c149a581a617e24c1c58113bd25ee34986910a460cec19a80c103be24b44b7c07513bd24a634b86911251254e34b86950add24a62be858313b9249e34b86950a4614841c88566916f115c4c147bd8b9e09642fd47a387160d7a368c34f152e058235ac6970d2a06942b445a38d6a1b420b4c33b0b461a440b48693147e1a5c51d833503be270c2bf8e528f43148c19d805d0181168e0b486950d2228f43498a3f0d2e28ec2d189fb0f461ef40b287a1138625ec2bf8aef01a6177c51a47bd8a8639623d1c6910b4609844fd47a18d22168c4fd8523067605940d789c3018201c4494474d8a861a5c34a819d0ad1168e34a86930482150c4b786910d2628fc34a8a3d0bc2150c34b86950ad20674553855315ed05a62d186930d2e167c34a85fd02ca05a42b445a38b461a4c34888dd0d2a28f451f89fb0e9a17842fe854902e2067457b869106760cbc0fc8aa703d627a22fec6930d2e17f42cf474d8d2e1a5434985450bf614bc2cc47218dd21f3c36c46038d621e8a2d1c6930d2e180c2cfc5a30a4e167a301c0250bfb0cec19a81d48ae31ef42aec7a50e990e0e30185290bf90c862ea8610841f1a5c34a86930d221a1c5068a09141615745008407090e1c844a9814f053a0c844d2820f0afe16fc3d086af0db622dc08043218d221a54505855d06421a4c506833b066a0e0c2f089f503ae1a5c34a816902ca15c21c1c6910d2a282c3908953053a281434b8a090aba2804243840706421a4c50686870a462bbc310857d0f7a280c358874d116e39741c148b78d221c844a9855d140200fc0228e5f124d1c8645b86910d2a282c2ae8a01090e0c843498a0d0d0e0cec19a8e65140e03344fa82e1052e18843db81df0d5a05643904a07916e1a4434a8a0b0d26281c5064e65940a22dc348869714121a5450583210d2628344d2857f15de281e2f080cd13e9281634b86950aba39a245bc6910aba22dc50280271c1528163498691141a281434b8a090aba280419085231cca281a736c6970d2a39a629f85669ccb15f41a38ac09307152c2c7c02706c51576348855d1406163c01f85230676030473289268abb0c842918e690d221a54505855d13060a6c1908693141a1a1c2918a050bbe121426c86210f6e1ab43b584451cbb0d141e9455d9cba0c847368aef0a4615747348e6f8d2a1a4c2e485f89cdb0c84348869514161a4c50685230bbe2814734c35107a53976190852307a61a443498a0d1cba1a545058687068a0d4450285df090a136431087b70d5a1dac2224e658d220c8419d833500ea076c4d24a5f825e1ee6037800e8b1f0c84348869714121a4c50685230f7215f45018a5f0b1e0f4a72ec6910d2e28243498a0d0afe2694190869514160cec19a829b052e)) (q (ReplayFast.packedGroup 6 0x25564c685ab1315248e4d3895b00e6248a4a9c62f136524b60e68aec925726b431889d6925316dc2d780c291ff29fc2588af891fb29fc15d8af891f328e451b857f137517d60b486970d2628c42d589b90afe28ca2f6c5ed0bea14ea3e8c68f0fa11ea610f80bc817f107c11380be8f470be43394773882a14922dec68f0b791cc6078814a8e47107405e47038bee19c2380c0230a821e8a36fc54706bd1b3e2a383628d9b146c1e744d9891a13ec2078524888b0b8434582050b0638fc22284d88d67053416d810f02551a1e2cb8a088ccb009471544d98d1613642f2866483ff17341a1844f0869065614e84890a2e1b3407e416583fe007c291868702ca0f340ca806d0d650a6e2e8865082cb06540ff86930d2223f447f833b066a28fc14d81db13be059403d802112fe391c097429b8d2607fc34b833b066a167c0ea8549035e39620ffc6930d22148c19d8335018224b4367829b03fe076a14dc6910d260a6a367c5230d0e0f4c0ffc5230d0e1a5434b8521072207fc2a485668d0f1a443498195004e1acc0358335025e25fc291833b0d2a1a5c36780c1125a01c44ef8073147e150429086870ad238a470180de8d9f15041c585668d0f150472d44678fae1dcc233419586760cbc34886930a46065405f892d0a3a0fdc0fe88f883ff148c3498691124e14f41e9897b147d065634986910d2a295449487231252254c1c589550d221a4c6d9892d02a200fc0ff878d0d9e02bc34387a90e761c0c36f869514aa06544c3805f12ae1224080468781861a4c34886870a4616f42df892b0af61cc455f4195831e1a5c34a86930d22148c19d8335032a05642b4853d07a6077c14dc96f147d07fe34886931b6624b44948953007e1a5452a870103fe05d40d289870536064a4aac6930d22030c291833b081602f4496495381861a4c34882110426261c02e892c92571a4c34885230a3a0f8c49549298d221a4c49489570d2a1a5c2b781a500b224b40ffc5230a3a0cec19781fe925303e4494492b87ee291a494c01f1b66018a0ffc3f703fe23e63498691148e030c4f985af0d261a4452389f30116299a3e6c7a70f1a1b3a3cfc6950d22183a398c3c107a628fa391c29b053a261c02f89568193032400747218b921bbe29f853a8d671a4c34888fd11fe003a357c1531b4d18860a7829d0912188407e45fd8f1a1bba242c5c90a751116730873085230d5c1e9424b8b9e055c12c823c841f083c15d82b51579083e54082b714ed046e6e585be81ab0aec0df40c393060cd4348869701aa25f4061801f052204bc47b869314a623e4007811b149604745148aef149e18cc57d85730ca9030e061820f0d221a5c06a897d11ee1a4c47c86950496111473e8382888b1a4434b80d512fa0cd412589c3041e23dc47c85230676034c1308a3b079e075451e424b8d2a1a4c06780d10705030e34886970a460cec060892b05220cd406a897d025e148453180a714d201ac0618955008a28bc12580270721092e3488697066a03544be812f00d6092a061c6910d2e03544be88f711f2030a107c6910d2e148c19d80c112560a4419a80d512fa04bc47b88f91306298c0538a69041e01ac4c2804312aa030e061800e85231a4434b80d512fa1a4c529869514a2177c2f08e68841f1a4434b852306760304495820f066a03544be8983025e23dc3498a5311f21a545288e0313fa178453180a714d201ac007802503a9083e0b486970d2201d44ee40d58d221a5c291833b041e030449582910d221a5434b8a5106760cbc19a833901aa03841078dff12aa0a742448523018224ac2fe869314a60b9427084450bbe29242428e27145e011435644458a4617f41e7857b0d221a5434b8a5106760cbc19a833901aa03841078dff12aa0a74244869314a61a1c731420f8d221a5c01f84451492083c4aa869314a6138417284850d2a294424487208d5b0534356420f890a17f434986910d2e294c17284e1029a1a5452886870a460cec19a8e67019a27f409586eb0dde1abc35987230fa6083c33281590af6077c4ff448581aa038428e832f0909111606a80e10a3a0cbc2228485821a051a222c6910d2a1a5c52884850d26294c2ef85fd05ca13840a686870a4604ac37586ef0d5e1acc3b687d3088a19941a283cd13f51c860a6829d0d5b0404390812a8bfb1a4434b86ad0bfa01bc47b88f90dd3007c00746ad8d2e1a442fe810d0d2a294419d832f066a0ce406a80e11bfe255414e84890d26294c17284e1029a1a1c09586e90d5a1e7a3b5c027001d17f606a80e10a3a0cbc0a3424b91ee23e40074165866a0cec0ea86970d2605a42cf89291ca503ce19a832f0aee0b4206ac6910d2e0cec19a816501aa07544ee40d58d261a4434b8a5309c203cc35686870d2a29443e685fd0af6297c4fe82e50cca177c52480d5049623dc47c85230676070c038892b017a003c4a983551c7517f62fe86910d2e0cd419d816503be07344ee45fd8d221a5c19a833b02ca077c72989dc8497059434b869106760cd40b4824b03be01ec4ee424b8bfa059607986ad0f9a1ba434986910d2e294c17284e10d2a2944343876b0af6152452f866313fa05942cc85750c5a1a4c348869714a60b94270814d0a3a0cd4197825502560b3c0868a29099639ba0b2c6970d221a4c529869514a20b9407986ad0f9a) (ReplayFast.packedGroup 6 0x381e12a823c8e9f381c0b9472b857a12cc3a7872a8f9f153c0e1817304820ed42c187cf087217aa773c5430a753b962608e969dc70b9c1664ee18686391a76fc06b024d3b7626086589db70bbc10a833c9db30fac76bcdbb0b793b5625083989da7172c768c5f70cad3b3e6d681bc859310ec2f542518bb209441644ecd82e205bc12081c304620fd40de4ecb8442171a6e1cdc309653b260e1816e9d8f1d4c1cc4ec584ae08ea761c12901053b0620c87a89d7f396c75ec70d0e3a295275dc1cd01013ae60ce81889cff39fc3ac4a299452063275bc2b507f139e61c58e789d6b10e421a4eb3802e00b434f4e8f80623a3a758c3b7069d3abe11a8ead9b0a1a8a755cd7502bd3aa632c864f05da19d2753c015030a3652752c2f30ce93a8e37a8d6f037d3a860df83f504653a7e25083b507313a7625084350872398e731834e9d37130421a4e99889610ca74bc5d7086d3a566ed842a9d27398c1a54e91848208c2747c02b17093a3635f80829d1710442e34e89873637642144e83803a3a0a743c1a103113a1617c86568ddf172c3774ded895a37b2741c01516a51b1e363870c9d031b043a24e7f8d5606f232ac29d0e5d194e32a852f0ca539f60c88dfa9cf707bc0de4e79804628fa73bc01902c528c651881f09ce300546dc4e6f8bb208fa736c1571bc539ae19f85410a7539a6081801f00cd399e6bb83969ccb091c1184e638e7a000a72ec1e90379396e0148d990eae12b41cc8429076a10e43e74e59833605aa075c0eb1c7f1b543514e3b80561a92715c6a50e3a08c2714c6a90eb20e5a164c2c104790b0e16182c89c4f153c3d942c985920cf270ec49d01b9097612e81729c2f0ac40df4e158bd21e1438a4e0b814e0202703c241046537fe12c87ba9bf700540af4df384ca06326f6c39b1bb21e526f5c4ad1bb61e526e5c69f000635bc3798dc1837e058c3cdc2b10f3536e601686a49b6f1afc3864db385ee19d26d3c2651b2b06340c581e1031e36526d2ca8102c6099437a818d1ade07840de4d958d4206f26b6c02b014e004c34f86bd01012be61238a818462362c0b14a7f856a1ce253bc73f0f0e162a53ac7510eb21bcc355815f14e706f4534c18f14c707840c44a5f8032057a52ac2b514a708cc0df8a518482070c0b94a4f85d2076a4fdc43b084d1f5e08180d88f9f153c1b147c38a9e00a41b147c1839a0eec2c547bb8bb20b2c11e47b3805205ca3d6c4271b420d3a3d5c1530b9637023d2c3bb072d1e6e120823c8f2b12b421547918c061e0a0cac14f03291e3e1508e148f1b055c374477f80de27ea310c68d0c411a1e19f86868efb1a3c72e473b854a37ca30fc68d0c3d186e346861a8257053409546798d1219e233dc6890cf51876346861c8b771a3c2dd45bf8d1e16fa080c14f020103ee0a780fa81fb053c07e40ff829e03fa330c68b0cc1198e34586628de31cec378474f8f1a1df2396c78d0e9d1aa639686a88e3f1cb438f46c18e5a1b02372c77f0dc91afe3bf86be8ebb1e943ae47138f4a1c4a2abc7bb0aad1dde3dd87768edb1eec3b6474b8f761d2a3bdc7cf0ef51ca63e787288ef31f5c3bc47898f361eb2371c79b0dc51e1e3d987948d7b1ecc35e46b98f861ae23c2c7c10f55155e3c885568a2f1e3c28b47838f12145a3c0c7870a2d1cde3c285168e6b1e0c28b44f18f0213c2193c737064d1a6639a832680071a6400146a98d52000a34ec69d000502be0a880ae941315dc50447d1880e1f42398c4ff0e611c0e34987028f471a4c3d1436180520d8236fc33f0dbd19960a986649497055c70e46cf867e1b3a524c0251b711ace26a86b2948f1a3c735458f867e163a503c33f140d290620a8e2684f3055413c4a3f867e382a51ec2a51bf528ee0128dec947324a46db435f867e0d7a1d7c341075d171e34b85c686c70cfc1b14433868610ca218c34308610d7619f835c886b0d0c21a4437868610da1d5c34107550ece1a083b2831305540c443ad86820eb21d8c34107611cce2ba8d948ceb1a4c33a423f82ae08fa0c5c1550315061e0aa818682df054c0b7417182a605c20b5c15302d505b60a9816c82e7054c0b9423b82ae08ea11cc157047108f60ab823c8d0b1a4434246738d2619ca338c6930ce119be349866e8e030cfc38046ff85ea04ba0c9c193064e1ccc3dd86fe8e7308d41fa81be8e5f0c9c28b8e170e711c9e19382bd0e4e1cba51bc72f064d1c6e193873b0e710fe611a81c107eb37ac38d420187f2146c1fa41fb83f60cb410049278d6a249a4eec53d0a7e27745674a318f3a1c463eb8710945f154c54f4a2984ca08d250fc555154927f634a86910a4214744fe496f8aa22a92351c6a300050a6e34986910535255e4ab897b12dd28662a88af892df1a4c348896e942b029c0474a098d261a442618da48d8f1dfc36349ff8d2e1a54291852106760ce40da83910add27f62ea8d6d0c2127ee25f83b293bf1a4c34884bd0c9d1f1e3cd87c69387277c4e18ad293e707a473249df87be0f8c56549dd8cba2b624e1c3db15c526362578a22930f1a5c34980c3149a18c450f498595ce118453942918a460a424c1c4b1073525fe31e8dc5085525f649486970d2228542d68a188e1f1c3c31e872d0f9525ee31a863302c925be4ab8a430c6229024adcaed07b22b3a4abc6930d22284c50c862f142d))) (q (q (ReplayFast.packedGroup 6 0x10ec1a642919af60e62107c54115861a5c34a856f06f2150c54a801d01922b8c3998aed076e0d2c39f8d6f15a615540e58aa514c606f2064c3a70f3e25f4148820f01921a5429085410a7e2b0c22c8af7087627323cfc291041e1e7c4be80c90d2614842a0853f0a862b0c22c8af7152a10ec00e8427139e1d7c2f086f302c525f6399820f15da072c2a18a948f3f116c294879e8523083c0648ae6841f083c0e682908f1b059434b869313c627aa107c291041e248c0b487330a4615041e9420f8f1a0a44064820f12fa16942c3853f0cba2ba24bec0c90f321c7c34a86910a5218441328553154214fc2a1823115d2091c546420f8f1a0a44107897d12f618bc2c587990d5627840dd497d92fa154c4d449ab8f0e16224d4c6950d2214a4307845b1352162c32e89aa92fb0c844be49ab8a7e2a9a4d4cf010f2d25f629486910d2a183c22d842b0ec61e1c2c586950d2214a430882650c1e116c32e86311b2214fc55d420f8e660cec19a820f0f1a18b406482910d2e0cd4197897d0afa18c44d789fd059d25f634b86930b4a276a4a9c62d0e661a4c19d8335065e0ec403782d103b624ac4bd89529247030c2be81648f1b1e34399833b066a248c2a081d70d221a4c29485270f1a193c06489231c0214fc5628aeb0d2e1a442908afb08b210ec4e885a51395248e34886930a52149c3278aa88f1b128406485290d2a1a44307861108b609943c68aeb12462af421587690e3e08c45548a990a7e091c57d49238642270a3c6c6950d2214a430780c90a42147423b85290a4e0a6c34a869105021842148c733052229f429480c915ca1a54348861114120994578892315660adc3c649238e6623fa3c6c5290f1a1ccc11a871d1b32150429f8427158210ec57748ff8642154c551478d8d2a1a4422d860e8523043439980c915ca14a429386930d220cd4197829115e219446b482cd06422a8a148c10d0d22147419a832f0c5a12bc15d84c905a2288c2d289868193032429685290a4e1ccc28e832f0296051c25f878d1dc20a4421a478d80de12fc1d8477f8d8e02421d3c73306760cd4107c54303ad077e2a18e52823b25f447f40c98192149c08e87330a460f4c1d7806d1e6d032629389df065e14ac08e877f066a0b4429685290e66153c2a5812f1ca6077c11e8f3700da009c22680c901b1077e19a833b0e66075c19782d10d2e1a5434986910672083c13189a9136a26bc4d889b3132216ac78a411d8a5a14ac291811d001e01b471e411d83be149c08e8733000a0e9c216829107610e9e19a832f0a4e277c16785290e661a5c34a869306760ce421a84bf073a083c29f854304c6075c1d389ab132226bc4d889a71366178c2be8aee874f1ccc729435b8aa22b3a13ec5810afe28420efc52d0a5614a421b8433074e003c1ad852d0a5614a421b83a7001e0e7425f84330a4e277c399852306760cd41978025003e032c06881df018203dc4ff827d05a2394c1078922823b14b429585291e721e3408e80cd1c9e03223c6c78d1e7314a407a823a8f1b09543c64e4f874e10d23c6c52713be1ccc2918335065e1e3413e8e4f05a212fc03783d307611e36295852313fe38f4036878c9e6f149c295851d065e1dfc0a4411d8a5a14ac2948335004e11340078435023a0362700c73306760ce419a832f15e2072c7004e53839a394a79ac02706bd1ed63da87d50cf1249e01089269b5300741a74a579b520e5a493c19b02dd1cce39981e10d2e1a54349833b066a249c2a3856707163cd42cd81c303aa1d3452b8a5d153e06f4009802f1b59295e2aa8a57037a004c0188dac9e6b1a54348852f0d2e249c2a385690e660cec19781f9030a1842493c73306760cbc29e892703f13cce1a5873d0e093cc66d084269e5f06140fc4f2d8a8a14ea73fce7f072d0a6e19a832f053628241664f2b856e36c2794c74d03f1277e2eb89de9e4f05546fe4f25803a1b42791c553154d1c3e38781c09e431f1c3854aa195620c845504f1f912a16ac4474aa98aa61d345544d8f82a6152429d4a678c061bb24f8c5a513e128be1da84390f85287e255842a93c716ac4f849e18b6616a406149c38aa62aa247fc9e10d2e1a444f385ab13c51e866c782308e6728bc5698a1f0e6628bc57186950d2e14f42b485670a4614741f8869306760cd4197874d152a3c7c4e18a670f4207540e480a30b3601ac2b988ff11fa132c16889ac9e3f28bc3a68a950a7a1ccc57186950d2e15a40c7833b066a075434b86930b3e0ed41cb87511e3b07243798a5e945f1ccc291851d07e20cec19a8a2f0e9a07544aa855103922a22517c551145d2b2e2a88aca92ab1a5c34889549e37180c3ee4f19833606224c7cd6f038125564e48955131d272649486970d2227142d689c88e671ccc2ba86970d2a1a4c291852106760cd429e85670b3615a41c881af03a93c5e15b87388e67151c3994f158bc22bda789c575075d3c4609782f101b93c3e175812e9c0f17647034f0d80520d7a785c2f503b53c2624785669e0f086c2e34f05862e052274dc5d71d353c0e1bc856a9e0336642154eff83c237ca77ec3d9072d3bee0b78171038609047504ef98a020fc2360c6c10eb13a461328e909def0edc77ac34f073210e425084349de709940c54ef19b5a06fa777c19d03153bb60f08eeb84ca0fe2774c30d0599) (ReplayFast.packedGroup 6 0x286c21384590ec60d443e2827d0c7612844a9432181e6174c4ad873301e60cd41978ae515ce17242ea8ae9059e2ac415b897c83bf197457b41698e6629f44ad86910a3a2b94264898c823b0adc77540f38e6603cc576811d156627844ad82b70d2a1a446c983f8823b16c4079c95b019204740ef80f30cba1ef457b40f382d2047410780c90682077c0ab853b0e660cec19a83a303ae35c407983b5073e0c82079c20f0d2626cc079869313821d9c1e0802715851d9e107806f1ba90e8e0b4811d041e03241a081df02ae14ec399833b066a076c107873307460ed41cf892d064117ae1a787430f5d0c860b286970d26276c2c589c70f32100435581bb060e082c1908dd2874735f457b80c90e661a4c49689c1037e0f043828ac30f0a00a41b18173087209042f54169823a083c064834103be055c29d895b0e661a5c34a833b066a0ac411e816915c20ac447e895b12f61ccc4968165047a083c064834102ae14ec4ad869312560e8425f8ae70482281457b8767019210e421d858f158505a64bd820f0e661a4419d83350cba18c457b80c302d235f41d141df823a256c107834101921ccc349869106760cd419782cf03be1e3429d815303ae21a443d863110f11e364ad811d066a0cbc16781df01921ccc34b86950d260cec55c82b70f1a197457b85fb11922b844d748c9823a083c4ad878d0cba2bdc55c82b7066a0cbc16781df0d2215f446489b5134e18bc1d089ac91931a5406486930bf61ccc34b833b066a2b823c6c11d12b62ae415b8335065e0b3c0ef87330d260cec0ed89b286433c6c2de41df841e1a5c34981df1ae22ae415b81c50642289c13e839f0742255c51084e70e9a1a4c34b8a270802083c1c98db513ca27cc76b83e88643083c34b857f0b06030c507862f0742261a0efc20f0682032429d81531ae104764ad820f0682032439986970d260cec19a832f03be25ec08e853b02a6055c0eb82cf10d223142bf88c8823b256c0ef84a1041e0cd4197878d0c5e030c0b4839f023a0b3c2d38956823b256c0ef897b0f1a197431780c30afe083c0b4839f06421ccc19d8335065e07e44aa811d03ae0b3c6be8f228f1b059434b869306760cbc4f0878d03f227c23c6c16512b6077c4bd86970d260cd41978321059e0ea20efc20f0682032434b869306760cbc0ef81570a7624a419081f912de35f44d8878d074a27b42d68a4c8f1b28e43c649b192b61974791496f86760cbc0ef832103f20324107834102ae14ec399833503ae25bc4aa81cb0aa62a12494c20f0e661a4419d8335065e030c0b281690afe0e7c1d08a4313b224a40eb8f2913dd0e8e0eb857f0745077e4ad81df066a0cbc167897d13530adc2a88aae92fb19740b286970d260ea62d28a2683bf1a5434881df0c1d0e8e1d089d883bf077c19cc55115b1077e34a86910c220cbc19c81df01ea0a2a0efc69501921a4c2fc85fb041e0d040aa853b03be0ea46cf41df82aa032410783410a761a5434985fb0bf21ccc19d83351406367c0eb83a303bd25be107839f074a077a4adca1915bd248e0e681bc91ff10ec3d648f9885a131a3cfc5330a6e193c09286508da307340df46b58fa617f409545f583c228a22d8c73311fe2bb20b4c92302d1077e34b869303be26ec4eb857d13a9077e0e186970d2635ac0ef4523805205ba1f8cd9908510d6e15d81c0841f35a4291851d07e2083c4b78a9e86ab00546ca420f866a0cec399874d03ae032435a86970d2a15a4107835b12b616c41aa83d90396297475389548b630d6c399820f12b6032434b86950d6a1d342b4818f15a6298454a803103960054755435b81921a5c34a86b50e9a083c19a833b0e66075c2b4818f0d260d6c5308aed152a072c00a89c5138e057c2be85b086b7083c399835b01921d3435a86950d2e15a40c785f50dea154452e8a89039637ea2fac7530f4915be15b83f883bf1a5c34988f88193077c064820f95962b8a0efc20f031e032439985230a8214fc2a183cb0ade077c19a833b0e66075c34a869315ee2a5456183b7039627042fa89be83bf15bc0ef86d08b630e5c3ab86f683bf0edc2a1833506761ccc0eb8523019215041e585b10e66077a368c5410aa22afa2b7c5430e660cec19a81d701921ccc107818f0a86148c2a083cb0a7e2bbc2b78ac08beb00742f085df0da116c60b486970b4a26f22b7c7331522007434a86931ca635fc1dc86f7138226fc3a185df069d0d66256842886a700741a5420f8ade150c064820f0a52149c34986910bea193c32884a105620d4c4948355039606ec386875715960e642d8892286ab2a2c1ec8a8886a7150c19a833b0e66075c06485230a3a0fc42b786970d260d544e38a450b020d4c51943558a860cd419d873303ae0324291851d07e215bc10783590a860cd419d873303ae0324291851d07e215bc1078697138a15f41aa45f58192083c5658543066a0cec39981d70ade083c34b86930bea0f647268a89039627740b285ab13b517d62a1833506761ccc0eb80c90a4614741f8856f041e1e7c4e48a3906b3160c1aac5f506a70f2c1ac835306aa28fa3cfc543066a0cec39981d70192148c28e83f10ade1a5c349879f1c02271c4e2857d1cfd1e7e06485230a3a0fc42b78543041e0cd419d873303ae154454486930aa227740e589c68adf1ccc1ad820e874f)) (q (ReplayFast.packedGroup 6 0x1d7c379873d02c6160c6d44ae3831e3bcc1184ae18aa22efa56fc27f04752b663b48745084e0dac1a64ad3972a15445c74acb95962e52567c60f12b6184a565c555175d2b1637b81609587116424b80d69583154c5d74abf8d521da43ca404d81f201322f0c4bd0b6217841d94abd8de61c546c44abb895a360a3b2c7651379283e15a8ead1b1128160e58a05141d2ae622d82650c32184a559c6270c1d2ac638e84a10e860ec4557c3b51b512aa61238aa7857212bc6cd4aa581ae37a406f4aa389422a8a349c03b08c21aa43494aa3876a0ec2524c765085119560a786548f9f00a43e747918d1e1e42512c14f1491046e0a8811a942f053c512469985fa1a62392c14f0e4927961ff8a168a9b15344f243f385b20fca0cac68d03292a862e68e9894c3082c5304a21803228824e4c2a1139127861e389e093d7054c4f54a9f8026382a52ec48914b919862708660942315d45084a998a96009c22b8e20952b176c21b49bf806e26fa2d8c5770b611a562a186948c9b0c3c3264a19862628624e0c31b13810cf620f833c9523176c11f4a8d8a9e3c32545c5db04792a2620980bc950b0bdc3394a7d865a0cdc1454a6785120632531c5d5050208ea34cc2d9051a1a62530c5af0b7919363268a5f89ee1a1252ec29d0c3d1876244861c948b18d45224a4d8036398a524c489053a39d2523c5d70a75046e109840b02351e462058791148d291618086788d4f091c3538426948718fc73546558912195251ec1c31473054c52444d389a618cc25a4a37835e05ba519c6f1025528b66e7812a945714fc3118566945314fc3118568944f0f7c0f78e7e944b0a742448e329447299c09547258d1a0a742448e3084db28dc392826c857f0afc11e4a218392057a50ec4f308ed01f60a6815100f9286e08c812e943303d427f8146942f11f4275851688a311440b44a11878e0ec2507c1cb037d28260df8a059b46058a501c5c91e5927fe17b821503a91dfe3bf81c093fb0ec420683b293f315cc2e586670cad27de0e683bb052127ce2a7844d0b1d232600b88c893e300ac1ef8d8093df1c643b18233085209044f6c43901bd27ae0ec886c93cf15dc75449e5861205cc3a689e88bc310342eb8e970bc210d21b0c33f06c1278e2148dc50c7527861cf84f50761277e0ce856a93bb073c52f49db86f2275a4ecc6230bf5275e0c7856c8cc30b9433049d58a7e188c2b649d18b9e08ea4e7c2a5053e062a4e6c2550cc923e627988f8939712bc21541dd80c2019c20e87a883b3076419981dc93930cdc198829f02e238240b549c580ce0184246841d02d10cd610b821b0669270e109840b0b79187614e861c938314140a549bf806a00ac59b44718bb6270411f8ddf061a052423889be9383176c189873b029226fe27c8436937b12bc21449bb83a607440b249b5884e26c66d0834c8e070bcc38149af8aee37f2343c687070526b6141818c9353118421349a7883a15aa4c6c4171e0d261e0cd80210a863ae40b88927130b062c188829f018525f62a7817092f70a8c0c5495792ae25ec1ef83e319ed25ee68383db19f925be18d85050291256e18a868482cf059c0c44957973a2e641ec8b9a8f1b13cc3c6495587720d2a4a9c4ff1e0924b62558e88835700840d58170925700840cd892982de0bbc0b848fd80423962280c5010d0923261be834a8ecf12ac3b347bd897a3a5a3d7c1a503111e3624682d28ee70f7c1cd476787363764215474d85421a5a39dc31301ea13fc0a5473387aa02940514697843a0ba40b24695833a15b2349c769084d1a466d084288c5f007c03045e389fe05122f0c48b0bbf13ec0b445b1897a0ec22d2c5d9047914961db83968a43176411d451d80da15dc1d844d988e6174c21943f385fa0a3471243a9814613fc07a8313074701ac0a3439f878e3c4a1aac2f70b2e19ca19ec22701810cee246849b01ed0ce60e68ebb1b6e06f219ac52b0ad10cbe2968568864312f42eb843485ab068c13a818a8187030c76d42c381860b0a169c0c30ee50a6e06184d884fb030c1f9420f81861cea0efc0c31c5905a6061852482cb030c19e40c985a60ca416a40c3841e030c2bb829b041e030c2bb8341019239b2079c1cb06a9030e07985c901e60cd419780c30baa0b3a061c95b04fa05940b480f30186077c2ea8e5483bf256c13e816502d2030c39980f30cba0adc19c41698e66077c57640c384fa059406187330d220cec19a832f02d22bbc2bf89b503ae1d340fc8aa703d6279a0b4c6950d2209f451681650642108c4ad873301e6083c32e85df0bc205a450e89f900de034c09384a11b360ce62ea8ab284fb256c39980f30d2e1a4c19a832f0baa0b3c13e833915660adc1d487330672256c07985d515660adc19085c915de09f419a832f059e1a5c34a862f1b3a1694512433981e609f42e4895b073e197419c439f81e617541cf827d1352256a1cfc27d066a0cbc07985d5059e1a5c349833b144e16b42d589e5142e02840fe427d866a0cbc07985d5059e1724190842312b61ccc06486970d2a1a445768af71572197415b8569073e09f422d861515a626142aa828915490e7e349869514562bdc39985e313ee28f449689b284fb032434b86950d26256c07985d515720adc19a832f059e1ccc57685c915ee197451383210ace108c297820f0a42) (ReplayFast.packedGroup 6 0x280c671903f0c4628ac74587210ada0894808851b09920eb40368b8e99c72aa43538ce2a07f154c4bf8ce8940715d4501903e98e7154c4bf8c72a07f33345548cce9c0b199c7025005a00a0d3a81ec03516e926d600e89b49f5315dc7d44f3f8aee3cfa81dc55119a5409e8138d00a0730de430c856ca06f1a9479d4a539ade361452950358916184a0fac28503ea0632074c14f01d140ce2a98d44a06340546665029882e40a2817c18d0c22184c27e8d68a05b063c2b5502b8ada40a611285c68d231a4475850278aa23452812c55119cd408e2a98d4ca0431d8c6b781c901a9407e2a88cb8a03b0dd44e54fdf8aea1c82764c5550aa23392509c6e51fbd1c3e39c81af1d9119de2e486230c26183c7bc82850cee1a1438784f70b6a284a80dc5c90c4617e280ccfb11999405e2e48fbf9b0a1f1c7df8232a027404c6a55015930a324a809c55319993efe7df863aa02315d42e3500f8e42352a7f7cfef0ec5403600d86a8a01734dc2a98cc4a01312bc69d50078cce1662802c1c320070ed42d0500180661a927ffc2b90c3d3ff615b80331ff707bc6d84ff98b9637d27fbc9bd1feb36647da4db9802e36e27f9c6a51f693fc637286a51fbe00b45b8461f8072187a7d8c0391f613ed638e870d1f693ace7598fef8dc2044a7f6cfdb04651cbe133872e9fd70ee40e482909d5f0adc7574fe98b6e18f27f3c4ab056e36aa576c24715d92aa621d8aa89fcb154c6ae4fb7806a0adc7db49f1895627c27f1c4ad19ad3f8627e86849fbf12bc15d81129fa33f443514a7f839629fa7a4cf491d253f7611681629fb709047e64fd9895e0ae47ebc0331f221a8a7eac52f0c46386c32085fa9ef33de4307478784821e1a745c623145615b41128e8a9fa7006c3524fd18daa03b24bfc2bb095e272c4bf87631ade16cc0e045f58d561c7c2fa4fcf8b923f3631185fe9f9726f47e0c7631f821da27e4c261147205c40e1858b0cb615941c14f5180363d427e3c5c91e33188c3074de389620e62542c62302e62a142fd492b8aee378a0cdc92b1e32066c493818b02e2085418889cf939e05927e2c2b7186d261675c819d02e226140b740c3939e030a7e1c31505153f066b7871f14a93efe32d8fbe948f15dc5234fbf8482180251eca3d05213ef62a98d3e9f07150c7c14fbb895a0edc7274e5d806a39727dcc3190a012bb621d8aec9f6f36b46d74fb5856a17d27d9c6850c2d38ae1358e2a9f630ad430fc26b1d5d15c630f857107013ebe0e581bc977b14f45de4e679cce0d4a7d3c53d1f4d3eb61ef8d3e9f57039c1184e4f9c9e0d3a7d4c4c307612ef629f8bbc9b8b07246e24fa78a7e351a7d2c53d1a693e8e29e8c8e9f43072c5394cbb9976154c68a4e5d8d4a39727cfc0391cc53e764d5834e9f3700cc7ccc1ef1d9d3e5e2a98d069f2b154c67e4f9399fa154c6584f918dc6044a7c7c31103ed2a8e551834e9f1b154c6484f8b8aa630927c4cda915472a8c2144f87839a3c8a7c2c53f1a713e0e29f8c929f03072c7914f7f803a374a7bec53f1a953dee01986a89ef3184c18a85009eef073c6b64d79895a35e27bac227044a01927b9c3b71bb53dc618681469edf1e541b7839a9e6315047984f6d83960fd615a8f2307ea3622652c53d19493dae15b81c09ecb14f47b24f6986e21e527b3c2b51de132962a18ca49ecb14fc6704ca58a7e32927b1c53d0a7e354a6edc4ad1bb63d8621d83589ebf15446aa4f5d8aa230927adc43b1e993a0674080829eb314f429f8d0e9eaf00640e48d729eab14f429f8c5e9ea715446794f518782398a7a7ce2d056a3ce27a6c37506da26d27a5c0610e46019a7a4caa31c95362e6c58232811b1b0c0464f478986195a7a2c03b17a93d0e2a88c629e831544684477f80760f8c0f7877e9e7f130c1d94f3d8aaa31c23c3c65b0f0d17d62fa81c09e77072c37b870d14e729cc6bf4f398e1a06fa72ec70d1cb93cde01b86a49e6314fc29e8d2c988f311c15a8cf49e5b15445fe4f298aaa2f82791c2b5037d3c560d28ed69e270ad4776c1a503163bb40c44f0d9e6236a2780c27503193bce2aa8eeb8aa2330a76dcc890a8e328a353c43b0d4d3b5e144818a9d8f15445d24eab9922154c63447cb8e3e1f2a754c76908512b167388ac49d4f00ec2308abe9d330df421d8ae595ca0d3274bc4ad14913a262568d809cff14fc6a04e758a7a34f24d5c9ab0e7d39b615d8ef09cb315446ae4e5584320592729c317028d393e763873e9c9b12b46ee4e3d8d0a1842719c26305e20362718c01d03960edc53a8398822304a40884e2d80761a92712c2e704c526c64d4801706fa26c2705c65d0c751e1e0b1858b0f0e1bd2704c5551755380615a871f0d52039c11a4dfb9d5a08ca6f4c55116fd377e1be8e929bab2ec421d8baa9ba70ad40e58dc59b2a099439c4db7856a28126dac38d00c9368e29485270c1a196432782ed1bdd368618481649b3f06940c54d938612364a6cec5010c21177e1d989fd0bbd364e185818c9b2313e40a24d7d8e8a0d3a6bdc21903f935c61b686a49ad715445ce4d6986321a125cdc6751bde19424c7c1e1131d2bee33b861095c71be438f8ae295ef091c5714af18316156c3094aef8aa22ee2576c4ad056a366a575c4ad07312ba637b8ae78e3a2b8e571816095cb1d046cb89a88d4f091c00e84270d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x374c6b146778cee2f0a4e5c03b08c201b47a4498588c226124dacb71130b40844e547ad9e261c3a3d0c2b504661c646b78f228e1f006c0f6870f0f2b14fc2e48693056a38b421c871d1fd91d7e20d848d07211c3e0f68ec90ddf10ec34946e18a862612348c34102aa15dc37746399aea39f222ec247155108167e08f6083db03840f6820508ba1b843488011003a005c311853f095a1c3c31c83b71af21b947268751165a10e43c98fc90d291a46370845d040a17440f684ad01c21a4438786230a7e00b46dc8abf1d2e1c7422d84390c263a447e6470f8c721b945ad46918a7e12b41db8d790d222aec3aa84391b0a365c7e6879504823eaa372c6230a7e06940c48a290ada106c78346398a7e05542e884231bea199c004901b0e1e10e41328639031606944c28b2c8dc3117410281ed0dc21d7c37287a11ee6324c4c38b5e8f43323c4c38b5a8dcb1b940aa81750ba212b46fa800920622ac47b046e1895a1b823afc45d03da3c4c5768b5e8e1f14fc80d89d9087209043d0445d80361172372c5430a7a3e0c7b98c8e88bb03840f6820508ba1c3c01680390a7e1b946348b37035e008413081708e1f188c29f85d104562afc74b845b0872386c3098fcd0d020a7c14546e588ba14fc10285d103da038401c86e508723f3480d82410cce1eb2372c4231f7618e466446e1856a3aca242c1531be911760f6901908763d843af873d07720d3a102c1ed14aa006c24284ad0dc23e0c37285c9040a10e47e689b504c23252102c2051d2e00b422e46e1895a10ec7b08e970ec600b437089e308b9121600d84ad0e1e121421d8f611d2e1d8c01c86e113c6333a52ac1ed095a295457686e50a7e172455c84391f9a09044da82b51d6608cc5b0898f8e3206944c78188936b14fc4da4ab9895a10a4558c2b51fdd1b966a782b91d662d7c0d2818b04ca08d438e81138dca044a52ac01d14aa1214387c53f0b9212b438784391f9a09045548ccf136b0ae44da4aa9807238aa387c2050e1d295600e843b15521c3e74b8039199d12166a78fff199907b60f684850e1e150c7c28fa51eda322a387c1ed090a2954645870f198a261c5ab8017005a0ad434f8d6f03822a9e0f08eb8954700244c2470f84d60ad47d88011002e1c3c5ab4a5583da12140708423003a3ec46628a551a72374c69a86670c7210e480d46398ae618e252ac01d1f62331415a843b048e3624507871d0e2a00b43a1878516ae0d342f481a52071284e21d82470bd2109c55c82308f57072439c463d8ed21d145514485868215dc24286ef02aa1eac75583410aee121437781550a7e174400e863d08723f3480d82410cce3ec43d6cdb7199118f600e83410aee12143778155001614fc31185d101c2108c31c8fb10f5a33241da8a7f075e0994745829b0c2518e6311853f0ba2199c80d89d90482155c13286110c2619fc24584768aaf00741188a810e3a070c3a18aaf0b4112162ab85430a7a121431e843b0c7118f624286390c7a323c00d83c10f5b0d3c3d68e010e891a9e00f8b2c8c7b007431e8f6d141e00cc5d6463d8aee01b415a82471b362ac46c446399f4e3dfc7c1455d8ed21d147c445578aee0d046fe815302aa1216809848518d212960e483f4890b00e4755845f803a283a133c1af0cc9081631185c9057212bc4de8aa70ec61da412087c50e3e276411a865b04ca2bec31c41ed840a150c29f853d04ce07b46558d651eda35820f6c267040a14f429f85431a9e325421d801d03da1a9a133c20504ce14fc22f8ff708763df222fc4850876352a133c2050a7e150c1338c8b155234e2133c53f0a86099c211845f08763e9c7c181cb003a3e6c2ae897f1ba9117e6398a5484cf154c6348aa91999081622f8d4d08be12940ba82b9095e3fdc21c843b136a0ae42578af515e6284c386871d0f92155c06a81c1046608d431e820505be0c1c1338e72894b0ae42578485087210ec4da8d4a890b0ae44de87690e3e08d41358cca88bf117c21c843b094a31ac69d834102aa353c2e484851f9a15d412082611a92325400e8db6894b117c21d8439095e0ae42528d39136b17247e6901b0482196c11987cb0c7519de15c84af1d662c32252c4a5057212bc21d84390cee004400e8dd70cb6406c80a497f82aa1cbe1a08e388cef08ac08684a512fe116c06482b9095e10ec3978fd70cee2ec2397c155068210e4036800f0aba17242428fcd203615d42d9c2f30ce5157615c84af0876007c7598b5e894b154c21c80e1045625fc22d84a50b92188c7e686130c1e0a7c7e144a58876333222fc9b50b6631cc0f6801d002e117664a898716c107b622f845d15ba2b6c15a8e010ed21d14214834f069a129420187830aba0e046dc870d0e3a3c8c0e0823504660b7c10281ed0e5d31ce15c89bd0ed21c7c11a80e7201931ae2a98cce8b67154c66784af057226f43b18d6f0f8a18f42d9835a936b26d41a0897f1a7526d652a89b4959f188c515856d044a171c28d851f08ee2b3a353cd4f0d4e352252acff5084d26d62a98a55136a14cc0058c6b12fe335a635c10d084631cc78683b507620ebc27a84c894ab109c3b4871f0ec635bc501c02514a9278e15c8112936b154c4da8cd718d612bc15c8aa71552278c1208cd50cb627662e489d8936b154c2138769021a108c639801d136a3c347bd8379076a) (ReplayFast.packedGroup 6 0x3d2c00280090dd109ce17a87ed03be0c4c0a7881b11fa04543178273120a0592139c313066e0a8413986528c5f077c47e881b05ea1fb41898131120e0a8448580970c5d242e47e81151036201a483c165033e07cc74847ed83be0c4c3f689071216206c47e81311299242e48382f503be053c0a882eb102e1f943f189098a620274374481785ea077c40b490785ea077c189814f02a21cec483833305d60be47c78531017a146c0a481150232242401087f69213338c05e8723151210641d6859f129e2522483c7ed05ea077c189814f103623f40b28115120b007c41187f10432240e10b80608fdb0bd40ef8265066e0cc415087ed003e3d2a3f6c8fd103604c43f648fd803e334240dc1171e1d1fb63f68817812e024c403c14f003e1fde41187f1902e206c00747ed829e05444848903120a01840ad801100422a0c53580391bad194e0a5851b003e02f40304531920e24140db890a85eb077c18982f50a62007c7004531866e075401089c883bf0c4c15180ef0ca6045c062894d03be0bd40b2819f042a3a420efc313054603bc3298117018a253408a81df02a214c43f8878f803e27a2298c0c506260a8c0778653022e253447e811503be054429882f9003e05944f4819f0fee1fb40ad8ec9150d14c60628313054603bc3298117129a23f44a781150a620c4c15180ef12961ba2298c3410a6214ac19f859b0b42105c1e6465383be0c4c15180ef1296054450c8143028e13e4282801f025e031406382f505d60be42188653129a25444bf88fd013a1e3c00787ed100e1fdc66b87f092a30c4c15180ef018a04bc175894d034a3a424a7c1cd03922a3a4a6ca4b0515077e07782a3062601644a681430162025c0b281df05e23a424a6c05901de0a8c1898117025a39540628e909297055c0aa828a903720540db8818902f205c0db881a90472084411800e9293053c4a8894d129e252c4a4839506ca2b1a783c21d03a93b262a88a929cab0c4472a4eb3843e0752259c42509653a465258e7c9d17153c0b74e7d83120a2a739c6850c1d338e20f8ce299af056c61042578b9e095c66b4e3f806a1a92700c2f502ca08747004e39843a3c2a0b5c21f044605aa715c11705d637ba700c21f00c1375e71f80e89bab08dc54a8db901a6049c035873a952f0a8c54b4da1853e3682138c6670ae627e432884f7098d093e138824f0475077600f810303b9337629f844f1f9d334609780d6993b173c11e4a9789222a5a64bc541070a15aa610cc97184e308c2558c20992f327425884af192d25f6014897c9863339c61984b119a530be6178cdd186212c46684c2f9baa12bc2558c2e9bab3f8c61b4db98bb610d26cdc39d09951d863b080ec9aeb176c11d4d638baa08fa671c2270179335e2a6823c99ab0c4410d8164995b16742cc8c7385ee19c2635c48b0bbd306e2458bc389e605a255ccab91c412dc620b8566966714b42078afb8822159a2bfc8db13d615fc46b4af5800e0372579c44f09892bb61dc839895cb15b456ec567044a387a56dc4550bfd2b3e4fe8e4307652afe18682ce95730d8c3c6843495630a840da4aa38a5a0a94154856c912f225c44d8365113d2a76179826294c3388452ac48b02d1291e0e7886a942b13e40934a03911e21842bf889293d3055400746c58d8a28524f1c1af1399038e00d80e28c7b10ec31e49e184c227a2071c55501c6054c0b683410aa6313c01287b888bb27f41e940e38aaa3e34071826b0aa611742bb85751a8a35340e58f1688bb001c22e83410aa6403a071c1750aaa038a3c8c1510f21046e347811a93b30d0452349af868226ba495c341125517862bb85e09397150c55149b58a7e27624c2c53f20351eb62e98ade8dfb1004530455d8aea2782153c06f1f51064e0378f3e81c73aac071819104d600b46dc861f0dee1bf473e81b7030503ae2a98b5c81cf0a9c13140e382da038c005806f00da039c60d8b7903923e6c61940e782da3e2c55482410c3e0d040b682470aa60adc073845b18c63194390853f1fa9039e01c86a30daa09ac07640e38682003c07580e30d5214cc07384390876064c29b852d18d2324c7ed8aa88327000c379869f1ade1af40e48f57144201f40de81bf04860914103817905fe2a740c940e78aba3aaa071c45b0a6e0384115803901c6039c6348b3703922be466686230c1e184c53e831505160cc408381d5102903ae3d6803904d62aa435480eb04821da407c8427087203723d6c5330a6e14b40b68c69185a07241a287ad087210ec666901b1f9a09040b186f70dea36646b7842b037e128415b89fd0762333c33383d28f5b157478686ab076a06fc7d48795856e333a387c1e907f11bbe17482cc8d4f0094353467780422cda2d9c01f166d07b620d8eca82db006c0f6879502da07b4753869308763d7a0b6c70f02aa07b41a085b30a86261c0ce89af0dde19dc311872114521a542ba841b1d963c1c0b3c16d02ce05ba33bcff10e1a1c7450145b38e1e07b42d9853f0a7a1eb437789850cee2cca4c2c527007611841be86a91c963a4c3a484a1076a0ddc1ea83aa8cef374c5b545b386821c3c0aa81ed01c2108c4d787ad0cee17243908575159e0de45728439203616cc7e646778076118433b86ef195a12bc72546778dde11844da837d130a19dc7ec85511ac926164e589850aea)) (q (ReplayFast.packedGroup 6 0x49a56fc1c900323b3a4fac01d13ea058a566c52d082a2dc255fc0070212036255cc52d09360aac56e4a9b843a387a549c8e306ca2342139c27302912a3e46585b711010bd60ab815305ea055c0a98c81056a309a544c4b1150f0aec4614a83803a3ac2537ccaf0aa633ca2c9c00701ad088617b81530b2608840eb4a6b82aa08540fc4a658772376a51bc31b0d0928360ab82e7157d25de0ab8976939333c41dc8d0491bb22ec46e8631039a262e0a981c9194d25de69782b719e125d6038807310d925ce296856a87fb054c0ec405589ce0ff402a497182a607244b6cc87077232624b5c30d1dc525a604c80971315259e10980ae92cb009c226894292c713047288dd50f7525860aa83430ba60a2423984d901ee10dc0658a0c92bf11cc49b8125152925762558fea92a307240b1494f9aa6091c64c494d881a0e141af494989f60d7c2068a60928b173422589428d431a840df4915868624522a6c0250a991fc628180990826052419680bc8c431fc44118621118d1fc64a287f1036e188443b4945903218844484943957210ca4a0c43b1c9d24fe21d8ddc927b0a24578493b802e3a6249cc4ab1d2924de1408d62926b00a47458543151a16542b5493380da1572498c5731e4d24be354874906ed148e2a785229257151c1e3839f000a0d7a494c0230e5d247e1ed8396923b0904713491b87b2260a48cc3c70aea166248bc57507a524562eb8df4922707246b647b986861ee2488c2471ead243e230803b1c9524362508aec9217151470242c180420b02484c01f0e5d241e0e48ea31441241600f80d88d8b1b1434f49039c5a3ce2480ceff1c311dfe15a877e91fb055c49548498e1a1e5c49185a90b11211e0e481bc908715cc19f8de4907b00ac7ab481b8ba2184a40bc1c91bcd204600986a4900f004c71f4161803a05823fbc3c70dbd0d5e1ab84348fdb055473547e99b12005475647e58ba212123e8c3951c951ee62eb84848f5306d42b5477b800e002429d4639805e18e2396c4611c9510be217853a8e5700c46ef445388a605a2389c1571b7d194e2ea823a8b9f173c762462f8f0a0b222d2c5410ad914c624a8e1c8a2b0ea40c6831702c9143e1dc8e4e896b09fc1d443e9892a10ca1d4c18b042e06321c0c19f03e60622192c491092e10ca18fc5d515bd0c765c88b9507b22e3a17ac2bb056e3072160c543146d09ce18980f7028908de07b814682430b042d24115822a31248048d32822b027c6a184b11895027e25684ab18a5016e1a087b880ab0e5426880538e6e1dec25a404f84ca05440a6811500a60a8c090831301de252c11b828b009e1fa402d805500be003c488809d013e01ac03683a9122a051c48c836509f22b1c53c8a95123612b4566405b803e0c4c02982a301de252c090823702a204540a68265009e1fa404285150a26143c18e8509001e019404e809f00d601b4139890d075224540a381eb1232146c27c85051236247c6e887d90fba38443ae83e9072a244c52083cd122e0d142128440809f0534027805900b602c404c809302ca003c2958343107a210c49482f506ca211c27f849108ed0bd65378a9b150e00e400c8dd6846f05440a6811500a6048411b817506260a8c077894b0dd209ce1898085064a0c74284814d02a2027404f806b012624340a389150a0a247c2db81f10e261f746e842378fd2016404b818882d70d941f5412180a60a8c08a850f063e0c74284814d02a20c4c077873b029627040a1894b0a3613e4281810d003e05ac13989110fd2246448a891f1236017c0078121121e18d417a8381046e086c0fe43818a2a0c9418e850903bf16ac2de8f1b0cf505ae02980ef0626050c0a5801f0e76140c28d82a31296270408a814d02a205ac02c8ce3017a1ea411b82190702077c421896712be003c0db812112e5077e1b281de8703211c4b08969001e06dc090897483bf05345328ad103be16ac4b6416b86f2014c07783130296007c39d8503022a05340a88919122a0d940328a65022a05340a88e2f034a05ac48642f5921e0a8c73e8e91045603343958425122d09ce02d80bd0f5220f410c895d001e25940db812112e108de48e8849017a1ea4007821912c604844b581b712ed077e0f081e903122a6a0b5c1e91535014e08a81df029a053c39d893f00a60c4c407815112022044007816b1262087c05e8a890e46146c20c893d1272052449d836500de048c5638395128105ae0a7814d022a203c40881df0e7624fc029800f02a22404139805d083a24bc67180bd12860ccc10c8933036e24dc72081211bde14142818237128a24f449a816b0b56056c5494273829e053408a880f1022077c39d893f00a6003c0a8890100ce088c7178933036e24dc720851b0179014e0a6814f02a2240428a8513007e0084028805319c624bc49c82731262253c29e856a84e7338c4a1821f03b22a242bd893d0fa20d943d3872d0701077e0a6814f022a05444808093101e20443744115862609cc178829f02ca14c409781151caa087c17a81df100d14c600f81df05e2053c0a882f506260a7c0b289031c0214c217ac2371c5509ce0ef814f02a20bd43f6815504e60bac31786530fca2422329c62f04e60bac40b462f84e60bac19982f50fda05540ef8313029e05443178e2f0a6202f4028851b0fee04540a4462f83be) (ReplayFast.packedGroup 6 0x268402b862d0cd619a432189a30602077c4ca84df06fe266c2168459064e13bc4cb840f0a823cd2193c2f705da0bcc4c8830100ba0be44ac867909be0fec0a687df0f1601cc2438921083a264a0efc3fb083210344908997042613bc0ef405785ee0bcc0c289a100ba146c1fd80570832105420689211326265c1098487064e19bc2bd83c50b7e13143ce8423085a36f44cd836509d6118a193c05d0a362bcc17b82f300ae218c43283a10bd9015e17b82f3030a268402e851b10c60be44ac886506620ca44ca84df064e0f2c21684c5099201bc34289a3074a121c2448993128e03c402b800e874b0bdc17682f313220c0417c8959132a137c347805d07f6053420383a5132e13bc71a440785ee0bcc43288630bd90f2e33682f705e6268402e851b0652266c745837f88fe1a3c02e83fb05f20bdc1798959029a0bb44c883010c350c9e0c2805d065219bc2dc851f0a360c9c65685290a8e11642168e72864f146c29785750d0a1314216860e830b1a3c2dc805d0a360bcc17b886305f22564176899110ca0b5c19983290bde0c9c337853d06fe167429785750d0a131426589a3085a0434180899b0c2e13b41e58dd10b5616b44cb8989081e07e40c2856a8797265426f8a2d0fb10dfe28d83c50b1a10bc262432780ba147c2f783fb05f20bdc1798959029a218c176899110ca18b432186490c8e37f44d18e6b0ab20c0422c8993084610b44cd847d09da19e43ed87df0eee1e2c23184df06ca2654108c40d132d017617982f710c60be44ac82ed13222194199805d0a0e142c26d84df09aa26644ca899d064e268c180837f134212542f7816909ea265c72a899f0b5637443ee86030b7616f42bd82110cde2604324855b1bf90dfe17b82ed05e6264419389a306020be44ac805d09aa267426d899909be2654286850710c6219416b8333065213e40b48497128e0f2c4cf837f0c5a1ed452e43cb93220c0450b8213041624844c4809703f90dfe2c8866f0bda114480883ca864f0bdc17982f912b2017426a899d065213dc73e41019cfa267202ec2f705e601744c9837f133e101c19386eb05f225641998329020215ec335853d0d0a05a44d1856708f20534247899b09da1e2c3c887a7124216ec3be80bd0b5625a2080c2f705e60c9c35682f705e601744c9837f064e1bac17c895910c60bb4194810113462894342863f0c8239ac1e98991133a043c19486850c5a121c0a68333132a01544cb8e3f0a3a3be2080c32702d20bdc17982ed13220c0402e8993090e0dfc4cf8407064e1bac17c8959029a0b5c19983290c36266c2488947020213bc4cb8a1714ba084c10587b7124226246e7809b032a04aa080c29d029a1e0432a86db0426040469789208c3713b43c587df0f7e19e430d862d0bba19ba512c643145619ba1bfc32705ee0bcc1bf872513451d2e15b8d208e4b0ccc19486850cd6171a1bfc2f705e60ccc1bf8e5513290dfe193816905ee0bcc17c8a3505ee0bcc1938a25134205a417b82f305f225640a683270dd601744c9848708061e043a587251466251c4cd849713320d1c1b5837e94670bcc19382f9146528d6276899b1467295424880da944b0c9c27146eb85e60bdc34686ad9342138e3138168864f0bcc17b82ed13220be44ac805d13260b5c74c814d0a0a140c27f89a3132e266c3448a3313c9017617c82f705e62564176899105ae01740b48e99025605a437387d51322138c27c8505133a02b652289a280bb0bcc17b805d12420be44ac82ed13220b5c194851908f2126424d89a1128e0a741938085015a040403986dd132a1ac44b3899f0b220e241e94327832a04ac37586db01fa03840a54195821a3902056c2f305ee126c4a3849913420a74346848d13360be44ac84790a320534176899105ae0ca403980ab015a2654193812b0d6604344ce814701c2065427584ed132e268c3218d9a864f17f46e783270e6e0bfc27589890142265a02ec2f905ee0bcc4ac82ed13220b5c1998329146a251c751851908f212644d08d2f053a1a34356810d1c82030404b814700ba2624070898105fe081c5124ea385e60bdc51a894705f20bb416b833302d2030401f805d13020a644c889591d321ab424084ff13353a6608784f9133928d61998a349d2b2654748c07312413a2e34289a29cfb190c3424e558b22171a720c10f133a13e40a44e3f80e602f44904e2f841202ba157c2af093a042a715c30d029538760778e058a0a051a02bc0571bc105ae275816a92cf102c4b34e01839207346474de5892205a26efc5d308de10da6cbc2e7061605922f2cd851b2e1f1c11984290bca18ea061c311018509f61cf8547142209f43fb4ddd888e05a23b1c4ab056e24b421487631ade1f147f481c09bb714dc30b4dd78932237620781688093012446e87e29bab33941238cb891cf221c47085ad11cd36fe0ab8957045a2a3a450c53300160ecc0ab88df1142255a6b1c4ff01ed354e0fc80a29a5f00fc0604d05800e018420e806699af206402187f2994f2cc46538b48995f10442b54ca7848e2db264cc04510a923760238824916321b446e88da914322c4450822d1185134e1ca84d28093010c02487fc9683055415b8b4082b721440ad8860908b21bc1b28870907720ec42283651081321e19581f8972b05540fd4b718a6e11242194af18942))) (q (q (ReplayFast.packedGroup 6 0x14dc33f84e30c2504160828a33957215b2516c52d0ada106c19749a5945a05540ab89a5171528b60aa815703d237c2515cc330aa230b24d2c1eb17390bc629b852d02ae054c17889a504c5289631485370c25285e151861293ff2f7c2aa8bec919f05541f681fa890711ec24188ce91eb063c4b947358b2e076208fc157023e137a2c1c47d06ca0ffc233c4670e6916062c0858311e927b64f6888491ef104c03248e791ce3c7c2db85af11ed27b643080750fe523a65dd83c1174921360ab81531c49120e241847d11d1137e17582cc89bb137426f884c93cb21b4038883e91e71a3c34688f286330c64185865093c313e418681250291274657f8b3d07c62cda1e6c51f079916363338984860b163418249a194ba12244a3ce5f01f91eb60e68a9e8e930e2c73c8267035e2682326c5db0eb21aac3a886f30396370218fc281126e11cc326831e84ff1eb413f8946863f176c30b42858d521d243ac831f15b109d6142827502c9273e00f8ee0920f096464e80ad089e07fc06d89071e1d26b62bb84bd0755163e0e68b868abb151c1e3839f0aba163a320c6411485268e2e984368b1f163c79a840f08a526860668068933f2f8c4cec55117cd266e1dc8940933309846c649978f4a004c1dd80a70ea21aec75d4995842e0c447974935835e0e2c49a4811806220424c9c667079d264672980a2931300144a2c54b1289260600a8e3a8cfb1aec39e8083069e04a44f642e3839e0eec54f42e185c60b8416e89908be317bc22c45bb801a2852043c2f3010d0c16182867c8b1b16ec23242a98b1a19ca043c2a90be2098a020c0410412021c057497d80521b824b4c51b0a3e11da4afc3c302d114867038255061214824acc289019603da4a3c3a9152124f62008965004e14dc02d430f8c2618441878fe087530b9c6c983a9139d24862a089648243094c0904907885a047c06d48c980da1782432c0270a9e0954184823a8fbf09fc72847db876a242a3ecc3ed075d1bae2a086ea8863176c4b2439b8bae25921abc54b089617341ae83571c410dde1be801700620ddc1cd845b09420d3421c8430897312e46ef47cd84b2298a3dfc25913a11ede0a98ee68f6b095452540c3831605c40c480c302dd1ece25687571b323dba3c8c1f5075205923c0c55116911df627984ca8eef0adc750476d88321672394c551176d0c8e0d28322896b13e426443f389f23c12046c02b014e023434e431f86ee10941cd42d98baa093c18f827f096a08fc6cb818c857b0b6411683f30e520af23a6c2eb023e04ba378c2e71b411bae27d8a608db7150c0a989cb0a750c2618481730e9a05c2365c49520690c8e0c4833f0716008c3808065083227a404a83228d670ee473346ad878207342c5466d8ba610cc32ac46902d1191e1e088c88c7f091c00c863583922a020fbc217036a0cac0fb461b87be18161dc83968bdb25f403380cd06c1173e01289e08173088c05c45bb8eee1f6a2adc0a707760ce213bc62904ee184a2acc6ff0f660bc4097451d862e26b228bc38d00c5143671980dc8a1738ac093442f8e8610ba283c4a11c9d13560688126890f0ccc19b826288ff0adc48344719ab6091c64f4463991a091c6a044018a5212fc200843688a314a4239893c8883113c74d442f8eae3bda203cf1101b110062948527097e01bc635843487d7257c23843cb863638121d2c0ef02950e8e2bd85c683b7076c24281d482d70ffc0b543a188023b621bfc4010b5e1bf46dd83ea864f0ca419981fc8647086405e43018aaa30da12bc59913fe1672108c48d02d1077e184869680130d0c19f80091586037a0cac9c30f9a259a0c2c2570b9d03fe36586b10db61e0c19180fe82030ab40b240ad8b9a024e227843280bb0e2451f405785ee0bcc02e8185124210744c98057133210644ca8347083e267c347841306520b5c176899105f2256408084db0a360fec0a680ad0a2e1e04378876d02561acc220810d032a26742118093098e132432483ae815b0bdc179805d030a248420989970a360ca4056418586520b5c17c82f305ee0bb44c8805d00ae077c28d8959030a02b44cb4185881a06120efc9590202266426d851b07f6053443280db03be267c34787350a2e01cc3ad86f1132a04ac3598415021a06544ce8993010a051c0788e2313360e4c108836507cd077e4ac8417030b01cc4ca41019332120c4c98415083a3a52056c4ef09ce04044d1405785f20bdc179895900ba015c4cf8417132a107c748405780ba0be417b82f312b2053417689910d1e015c4ce84d5030a10542068993132e02b44cd89e50de21aca056c2f705e6015c4ce82ed13220be44ac86b305ee0bcc02b899d00ba0614206899709ce10544c982f912b2135434783fb029a0bb44c886e71b9e1f5439b84871342181c056418585ee0bcc17c895900ae267402e8995030a139c4cb84131d21061617b82f305da264417c895900ae2674347805d0a360fec1948185134213540a6886310ca1acc6e7873708fe12244cd894701e2032c39883a3001d061617b82f3030a268c176899105f2256402b899d09aa1a3c02e851f07f605342f786070c0a266c3598dcf0e6e11f44c98385086e11620c2c2f705da0bcc4c882f912b2015c4ce83010c6a13a433c87d91b9e1aca02bc68f00ba147c17c82f705e625641768991030a) (ReplayFast.packedGroup 6 0x28c09881f9066637bc32886590cea17bc71142298b5e1084189851b029201ec0aa84df03f618a44a580ef02ae14dc003853302a6159411481650586194404385bf85f2035a2d7c3130a3616bc10082a7029116be00384df0c520c4c4a580ef081e018c29685330b3a05540ab807b0a6e054c0988f190ad606d41998b9a85fb055417e44df80f60cbe29b860e85fb02840fd420382aa0c5c530407b970e01ec304820312de0bf41974483853a268217ec52d132a02e4296800b1486028a101c07b0c122e1c18d815502ae080c098828b05420cba101c203036e0be45c3807b0c120c6c4e0827702ca0bf410e832e85fb080c0db82f90636270413b851b00f60e9408b81191dca18245c3851f000e14b4299815702a60bf42ce89f90792116428642fd82aa07ec33a85dd057b038410fc00700161882101c07b0c122e1c296800b04062b345168567071a0a844ca840f1536028c4b787d30016190c3228126841b2ed41dc8ba2840701ec3048b870a5a02e620e856680f7147c29b80070a5a055c0a986130172190c0438437040601ec20e841906be17c406f407b8172190c32282030a6e10dc0ab81530c26021c5c380070c5a120c03d82f7043d01ee15e807b081a210440088e1117a22b446f889b029a0834347810f0d690af643a8867106e21a43f7886310e61a3c10982fd029a043c15e44838636002c05c86430c8a080c093896f0a6e10dc0ab81530c26021c5c3800702aa0f5405181f90666087e42a80de80f7087c038807a843f1f9c03a883e840714cc00580b90c8627f429b843702ae054c30980870c8a18a45c3831b02aa18b417c8165040617f40fd896f0402043445084b30d1e120c10f88550a12255c26f85bf0e6a05442898055072a16bc446847b11151cd63fc822d0ff516fe44f87f51132227423d815100a9137e0a98734890702e429b861305f2120c2bd84de890718b45c380b90c8a055c0a985370c26021c314831b05f2059410185330016190c4fe85fd040225bc086843702aa07ec45088e5044621542b284b307f6120a284c80102a22a42259c20102ae238445988c5114608b44ab44838d1e16fc3ce86030ef2120c401889c8907133c241878302a2142425988048f072a4427387829007200c45f88af02a21a62472c62906360be40b2852d134e08a22fecb870a6e184c05c8643086e0be4314831b02ca02d442a815702a6021c00385fd01b9215628f80070a5a17bc2f88675129a0e141e484208bfb14dc3098629063602e417c8165170e1604098851f0a5a042c1c681b10ad5160617c812e89bf188c33a40b98a6e0c6c28d853302ae02e40db896f046e160426f86568b03146c29c800b0a66160420c8413075e0b822c0c51b0a720554005812f0666031c0fc8e2307da028a170c0c71c4506de29b853302322ae205ccb8702a602e417081d9036d01ee03d87fe8afb16042be41b7970e02e40db85fd083a1f4e50d87d314061f9a3e9ca1b00f725d403d45fd970e23d405c41b7831e14b40db42e1831e14b42998599036f10542b540b98a6e184c3148b87063614b429981b7017216642cd84150d2e25ca05cc00b0a6e184c5c3831b0172103420a84190bfa028c4e080e105c1137610e897285c3054c0ec883b0ffa0534170868b09c201c4438886f10d613ac2c142e182a607643e988e4817318a41fe80b909ba18a442a80b9883a104c4698b8b138203dc02c80b8836f2e1c18d852d02aa14cc170841d082a166450d89e50fd629840db49e58a6614b42cc815303b2280c299852d0b32279250dc5330a5a16640a981d909b9280e03a883693cb054c0ec8974836f054c0ec87f30ff606dc3f742e185c228fc0a98413081a21760ec885b89ba215642a87e700f701ec3f7485580ea25d441b44dd93ca1ffa170c5370c2618a45c3852d0a660b8420c859911a6270407b80e111de217442d885710b2215441a868f09d613740a6858291df05540a9822300b206d2469c153016a02cc70f81d917150b8618d8b870bfa002c051896f021a002c18d8b870bfa028c4e080f702060b8241dc153106e20ec70045fd8a5a055429981f914d6085c2cd8b8a85c314dc3098629170e0c6c296853302ae054c3168c9d02ca080c4b9821d0c46166c24387fd02a22a443e982e10bfa286c41b47d382a623bc43c8a8111a517f6270812b0dda17f430187d30cc6280c37e807110e93276314852d0666387c2b54b87863614dc0058411082e107c57980a312de27042e2827702ca2e1c3098561025a32743f5885700e620d264ec153193a34be2e081d8970f002c20f841106362bcc051851b0c120e945c342778a6e09da64ec5c1082e002c20f818f06362bcc2e28411014625bc20d87fd145a18a40b2812d13ca32740398836993b106c20881531c0201c441d4b8b82a6216c4278859150221525c3c41f000e106c0318e1f14592bce0aa821b03f12b0e05189c0943714dc29981530cea380441d812f14362ae608b86568afb21d42be88788ffb054c40287ef10021ff4540c3651c01144e45588d711762a0444c45118a22144c35a4a91915a238445e889b15031a3c35ac2fd0579198633084e10d69298610b81f894bb14b42b34a4586ca15c22d7c5af01162eda521c40f0acd28fe2968533081a10442cc4a358c52001c0ab81530c571254315850c8cff)) (q (ReplayFast.packedGroup 6 0x13fc2468169082a106c310815303b2041402780f101c213fc2468169082a04942418815104e01d43f1412582a6076443b88d900ea202a082c04f09fe12340b4815702a604141968333066e051c0928263088225a2092c007009e13fc082832d028e0cdc09282370c0e16bc5524237809e12341c68168824b002c02784ff091a05a4082829b065a052c05182031459047e02784ff0a6e14cc0a289c11c563b72082c04f09fe12340b4829b0a6e002c29980fd014605144e08e2b0cb213044b440fd82aa0c5c0fc40fb809e13fc0aa800b02ae03d439d831314fa03ec14d848d02d210746a940fb809e03d40ab815506260a2c150807b8c160882027c07b024a05a45b8811f024a01ec0b481050a6e0cec18d82370c263874027829708aa1094082833b063614dc316811f024a01ec0b48497046e184c70e82eb009e0a5c22a849312de038423c85330cae131c1c98483010a23b446888c711f60b7407d80fd0dae1b743ad86b1052a0bf404c8891101610240228e2e852b23444718a9307fe13ac1f340fb8a5a055c0a982950532229442f80d3090e16fc01f8567074603ea175c00702ae0b3417582e701ad1096003815702a6160454e80d6852f0c6c0828537023e049403d8169092e08dc3098e1d01c211e4003852d02ae054c28685dd0bf2190c27088f111d6133c47684e5084a0a5a270c29d128e1872027c31b020a14dc08f812500f605a424b82370c2638740708479000e14b40ab8153105a013c249850d105617742fc8643105e139421284cf052f11942218e110ee9013e18d8e1d10621a34416896f02d211e4003852d104a08842df8063009e06c42e187f10ace059414b88290e4a207427582f11066160c270880e8b872094003803f00c6026441483ff148916fe2968adc846f0c6c24e8609046d125e29b8105079604943c18146857b22b443f85b7116908a609883f6820b0494114813100f60fdc082422980f604940b482bd093608a215ec49704530af403d812502d2001c06c84950451125e15e807b024a05a424b8abf093a14b45194229823e14dc0aa81571c361a04114449f82a2127a15ec5af020a0af409881550636055c08f828b00f619fa24fc14f0fc50af6092807b07ed041603d811f02aa055c082813702620a2c33f82bc879b0be40db42bd800e01ec0928169057a125424e85af01b10af629b8155020a04dc0ab811f026208a61458612820b01ec09281690676270411480ef020908a603d811f024a064c19d89c101ee18242df8229079a05a415e8455093d0af619d89c101ee055408f860900f604940c985bf04520f340fd85dd02d214dc29684930b1a17e4765864505790f360b480070a5a14cc0ab8153090e098c6fc85c70e4a143422983cd0b4103ee07d84830db223ec4258e6109c2198a114c33b023e055c4e080f70c1201ec0928169000e14b40a985c3045214322e1c33b138203dc0aa860903f601ec09285370a5a054c2ee85c30b1a17e432281d90579170e30481690a5a08a22dfc33b138203dc304807b024a05a429b852d15b601ec0928169000e383c19d89c101ee047c18d8609000e035c0db812d02ca19d42e18a5c867701ec09281690c4e386a082c52d01ee0cec24e8104824b047c29b81550a66055c27c8505024a193c18682ed059a04d41458616823f14dc3148a17023d012602487eb1932204a08fc6290a6e047c14f8612823f16fc314807b000e047c70781688b7f18a4296856d09bf0a8451242298926159a110c52d0ad9049629b853309f2141432c411f8a6e1414307407b800e01ec26f85c5023e0cc431481250cea17f46fb8a2c823f08a420f841700f6047c3e982210bfa216a08fc0070b8a137c299807b0a6e16fc328864f061a213408f80d68b7f001c33a8ea50b7d171611485c509be107c208807b0a3614dc0aa800b0dde1f4c33a832903f2028c1d286168fa708a420f841100f60b82377c2290822107c03d82e10dde08a42e2807b0cd214dc0b287838626185a377c6290b2f0aac516412586620cac29b853302ae194432781250599137e2e0822881cf055c0a980e685c314dc2998651061a0b82114c07b0a36001c296815502ae054c26f8629045210742cb80870ad623bc11181b5016609cc2cdc5af01ad165e03d84df0452104c20c841d0c5214dc29685330ca2193c2cc89e1205a234a170c53702aa002c29986510c9e04944f0878301460ccc0fc422980f6137c3148537000e14b4299815702a608a43e983c505c2165c2cd80870c2e0c4c4a580ef01ad165e29b853302ae165c328864f061a049437742e1882a103403d851b0a7214dc00585330b5e1f9c051814904e60c3417086588fcf14b43f347d38452105429687d30fcf080c2b547d380f608a4206841502a607643fe851b0016028c3e98071107616bc097832902911f4e473887b10e221d4437886b10c213b4109884501160e82114c07b0a6e08a430b478382ae3ba22fec5370a6616bc097866905d61942114c4df0c52001c2968313129603bc11485fd081e018c35aca9b0ad518862968533200d17f603d84df062608a45358629129603bc0ab851b000e14b4005853302a6028c0a485af03b216642f8c08701ad16be29b85330232045c32c422989be18a4189894b00f6146c29c85370a5a0554005853302ae16742d783af0452) (ReplayFast.packedGroup 6 0xc5452f45b787823a4a2d7c50304e5167e1d4823e8b3707cc13a87908b2b00942a181df84aa1ed44e6865303be05ca2acc54f0ab103fe01185ec8173053c07f40b5816a02e20a4c20102910c1627683048b27005c39544d389ce134a046c013011914462888e2685cb0b94330458f8b1e1baa020c40900810e9618983a48b1f15044a6454d84c215322c1c5471231160600e834c8a7313d46cd419b8042066a291c53f1f9d077e15081de85a7124c16945138c46172429f85f905e63f3a288c52300521b3c54687030ac6167a149c33f0ed5092600e81cb0dee1c346bf8163037e06f41498207048e092417f87268a13154462044e192d2306a26ec55118a9133e30b861112d213fc2478168898f154461944b3877612ac6c1409b8136018a24bd02b0acd12262968cae890f07242c7433b83de05540a9833a890702e40e4886d041a0eec1e08ba088b30df40ca4425856a36c21f3c5370a5a055c0a9857d12ca27244b6894f048e0ee469643cd90c20b7c43e43a3913616dc43e4287850e25a204dc155013607ea19ec41310b50b8629682e1053625ca10bc15502a6085c64381b4867707a4638433780ea226218bc065138a104c6f2430d883e1db217ec1eb174902d64d28247016902e60aa815301722e2205ac155016a2efa175c17d11510a5e29b8610844f181c566421f891e18420dbc155159506ce135870e8293055c4ab89a5110d047e24881b6820b05540f58b8e81f705540f58afe817307ac5c140b583d62e5a058c01d1cb901560ec80b50b31013e02a8007009e13fc05880bf083a338c296811f00aa02c402780b9020a052400384ff017e147c260847701e2046407d853702ae054c3cf85f10c210526299800b000e13fc05f8419075e178c47c80f1080d04160588055009e13fc20983f6817f05a42488296817302c410f80550636013c398814909fe001c05c80bf044e27140d981048173087c05889c100aa013c27f852d0c0e11b405c8168843f14cc0a4804f09fe14dc32c821f02d2015420f841d0a5a0bac16186290acd0bae296841f083a088c2b54297817a02ec11189c4843f05242d780070162013c29985370cb20c3439881b7891603620a4c0b1009e13fc29b8533029225bc1868658816b054c17b8eb28163013c05a848d0a5a123c2b38055036e02c4003804f09fe02d424889c50a3e122c0ab81530b8e06cc2c6850c836f015402780b5091a123c19e8a5c816b015402784ff02d2107420f80b501660bf208fc6070acd0416005816505860f340934055836e013c27f8105092205a407880550a5a002c2b38a2d0822080c23b80a3023d06de02784ff020a12440b480f10a6e001c005853302ae054c30381b7010e087c2f181471ee22644194865907da23e409780de843f013c08280f100aa12443038007055e019431485370a6606c41618659098228720dbc79f009e13fc29b853307963dc43284105809e14dc299815702a604140db8297010e0cdc19d41b780aa001c03181050a5a2a8c572410595ea041417585af036e0be402a804f09fe295410f86750c0e14b42e08566843f013c08282eb09fe06dc245811702aa054c2ee86670bde0764220847701c204c40fd821e85d704142c081b7820a015402785370a5a14cc0db8af5062e17ec175833b8c0e1942175c30d05d50c5e02784ff091605a40db8537000e14b429983170c9e195c18d82ea862f122c1d1412589ba0c5a082c055009e13fc29b80070a5a14cc0828593066e0cec203848b02d2049432b83a3885a23e422c83c306bd0496003810502ae054c2c9805500c6049429683a2867704142c98055000e018c092852d02ae054c19d83a3810e15b219dc04f020a164c19b8055000e018c09285370a5a002c29986510cae25cc30385f9183623e42088417075d0cde0ab896a862f001c03182fd8a5a05540a98a5d0c521ea2170c411052b05a4247856c846f018c0edc52d15c90496003815502ae054c15285bf036a121c2f98406820b001c082829701ad041602a800700c6041409281db1bee16fa0edc1530fd620d4038884f03b216540398856824b015429689d6820b297402ac105000e08dc02780f101ae0b8429b853300aa04bc7878e8480ab013c08280f1046e0b8427f848d02d2106c14a829b082a03ec316810d02620f3408b81db11e6127c299800b075e05540fd8125114212cc10585130a120154244881f103a144441041db8a6614e429b852d03b61672170c237009e0414078853300160a6c27f848d02d210541d780070b26046447c8f1083b7076c10e8a2c8417082c10987f2852b08dc027810501e214cc005829b09fe12340b48415083614e429b80070a5a054c14a85990b3a095c335860703b6028c196859b02910b7643788750b5621ea14ac04f0c0e054c0ec804f09fe12340b4841505360b8442d85af0b0108de11b8295052f055c0a98087009e181c3cf4237846e0a56027810501e214cc005829b09fe12340b48415075e14dc003815702a60a54051813d01fa121c20382eb11f23b4214ac04f020a03c414d84ff000e055c0a9814912de0ca419582e104c604bc2fb80d8846f013c27f848d02d2105420d85390a6e14b4299815702a608dc24382950b32167417981da852b013c27f848d02d2041411b80f1000e3a940db80d908e60e1422c4237809e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd619783790016228429983af076a085443b804f02ae03240a98c3b18ee0d6c386874306a633ac1e382f4865f08540278157019222f400588a10a660ebc460887b044e21dc29b815311720d9461d8c7706b61c343a18d99065e10cc25a432f876a10e424a89bd1b5233e467583c3101d0b4e43d8227009e055c0648215118222044508537001614cc0a984f71f7213241d788bd08660b4c24a88b910160d9417ace0105bb07644344227809e055c0648215110221ec19784f71ad1085610a822710f6002c4508533075e13e44224227842a089c43d88a110ee013c29b852d09ea14e4264843305ba2254318889305ea12542f781690cde104442b42f5842a089c19742dd809e21ec45084f50a6e1324219852b119e05a419284950135085643d88a110ee013c29b80070a5a055c27984c9085a250c40182150a720a6c44588cf02d20c94247809b800e14b42b6809b042d085643b815710f6013c279822705ea22840058533075e1e3416e88950c62224c1aa88610b22123c40581cb0429164629685670b22171216ec87b09e6228417a822710ee055c29b804f099214b4003842d1286200c0058533075e1e3416e887b09e61bac02784c9000e10b420342dd82ae013c41d800b0a660ebc0aa81530a3e0f1420b84190c4a076410a837d039e21d43f781fb05ba02140ca422790f6228443b804f0a6e001c296800b0a66055c27b84c9111a10b44a18803114a0ebc113866c914b013c27b84c9085a14e47dc829b1117221444583471105223643d804f09ee13244508537001614cc0ab8433107621141d78fb9111a14ac1b588828a57103c295484582ae013c43d84c90a6e10cc41d82f51142054c1ce82d316e2202c312821503b2073c4224625809e055c0a9880b042a0764523450d892a189424e850c9147375c7bc487b914622844368877009e055c064815510f62a1c0aa8157095e155465a48a3914221b443b804f02ae032461d883b19f212bc461486d8a6e002c299886c914321dc02781570192227c45088a3114a230c2588c3a914b013c0ab883a9147055c67b48a1913e22844518877009e055c0648155151221ea451c87702ae0aec61e48a1913e013c0ab80c91186155443b815502ae32cc2588c28913f013c44ec4f909950bd602782f49137155441d487b8aaa30a243bc157009e055465d48718ba621b621a8c6b1345085610a82b7056a318210acd11057630fa0fcc3b508720e646ec8e4483af08540fc832903ad19b62e9866d096e10d2435c2ed0ce5219e208841b1255217e2a5844b15420a6c1ae45838a8e15d42c18c730b39215e2ba8cac8c9f0fb4327485583de07ac5c8484d883e028a3d5c2650f55212e4078169075610da028c223083201440604841812e3c1241fc447101d0bce1aa867305e6389a41dc83b056a0aec680483b98760adc62948378a5e0eca41ac09900c520ce01189e890630874527482f92be26b446e835e905b15d41e28bc30bbd20ae0278914875713cc27d83aa8fb301b43ec450789b211cc21c85071345209e3ac8745072e0d9c1a547038eb21c0a412c9c1099d207e2e989648c73005431c481d87821ea23f3c01b07821f9a409c3c1102508ee11f82e70475204e4d5834a901f12dc0b4480b878a05a2402cc4710070aec15b8c3883670adc0d947f980562b7a3f8c01b1d020d2a3f3cf3312451f4e00c801316551ade01586b68f53006c1a5479f9e3a1c120ccc70d0e0a1afc3c98081032a16220cbc1970332059237cc1c90df21aac539478783920ee402388468f07148c3c389848eef0d3c72b873f048235bc70b8a8a808f006438687050d7e1d0c379808106a6011c0af47758e12395c37b84390eae3b546dc476d9eb61dae3548ad884db29b4136475b8b9619a42fd4101843a040239dc02102dd1c96008816f02e21c8e0e182410eed14ae24981688433040c4824095803e14aa033c00500ce018404a82190e450afe54183b714ed033e00282cb0f76130c067812684a7094c15f468d80de1782076c46101d91876123861c8a5714b42958e468bcf1a2c34685e683731c947b280b11ec63294798801d07723e9c39587430eae06e41a5836986d20e5a395c6f70e1a288453488468e4b1c9401e8fa68e4b06e43924727921a10d2392c70d0dee32945108179108d06e66528f31003a1a92058c7250e4e14b40dc8f65016224245de40b1994a07240588f30837306e43958bbd006e3e9a398cd8b0e111cae39287270a5601b43c7423d80de1e3a0dccca503921c943938f31003a14b429480030d3e3d5c3798d6f048228840c7818903c206e4158823d1eb20ad47aa801f00b51c963928ca51e6200747d385551eca1b1e00186f30d8d1c9e29f853d16d51c960188fa68e1f1a7c35487530e071d1477b459f8b3e08ea185c30b064e0b32377c4ff01e2051a375c49117850d465208351122e0eca36ec41917850166155805902151b661528d968daf151430085a108722aba363cadf0cff29a451046758a863e8a331c3df03de36aa330c031007a2c9a327c3ef02d119164808f6a811f1b1c0474643855625ea310c02b0bf918760e587768bfb000c35286f315cd17de6f98e188be729fc62145ed876a39322e3c0290a9e033412d8de11c4117162b690290acd0bf62e282fd171917160f481ef1985170e3118fc70c26) (ReplayFast.packedGroup 6 0x220403288348287013c0ab81e480cb13ec05c8007092205a42068413026e045c03287f310720aac34b8974827f0304027853702ae026c0a184110826080c7dc82170c220abc0a78049027d080e027853702ae2204441887f0fe60c3c09f82af008a20620f2c32b06620b3a0a1c4fb02d2123c04d80c1009e14dc3088fb9061e2202060c1430137182c59981e302aa055c53e860b02ee13ec0b484790182026c441889110321fcc14e8409008a15c20f1c60b02ee071e003883482ef13ec296849102d72bec0b441438286028443f41438286055c1358f94829f001c031852d038e21fa0a1c04f02ae2fb415b8c0a827f2d141358b16825f0e8c45340b9825e0b4c05c412f817204bc15a830081f3002c208884c817303e429b80b9027e141430b413f828604fc0a740b9809e055c06480b9117a03e40a180850a6e001c00581451196185c3078313029e03bc411816b1082265457987fb02ee214a0b5c04f02ae03240a180b9028a232c07c88c1117a13ac042800b1102028c54783071ba21f743ae816b1172107424c8168828b013c51b40b981f2013c29b80b90c2e0c6c28040b9809e055c06480f91182001c005814f01de208c240814301422204189850111960c1c27680990ff608242818145010a14dc7bc8dd71172102402280af0d9202e43ea8dbd0cf2119421184a30992230a0ebc49d0ad905160278157019203e409780e1028a09ac454814f82aa055c29b83cb0626183c314828a828f0c4c4a5414581c203e40a1800b0a6605140a781d703c60ebc0a3899083c703e429b814503ae10cc02781430c9e12547bc41d7828603e40278157029e001c29985370016054c2648215076605a47bc86290a19053e299800b07de0dc20a2c0f90a6e089c44f843681f313fc0278157019203e444081430a5a05140b4814f083e107405981c7842e15aa0a7c04f02ae03240a788bd01f222046b488cb02860214003800b13221fec09e820301e22bcc429882302ef231402185ab0329053e0a28169009e055c06480f91102104c208840d0ff622ec29681550a66054c03a825703ae21a20a2c04f02ae032407c88811ad2286429b821e81f328640278157019203e44108491028a13fc3778169063609ca0a2c04f02ae032417540f9809e055c06488a9060607840a1853702a603e40a7828f028a358c09e8fe111961a24236816904da09cc26581771186214c27484730c2230840f581e31ba21f8438d82d7038e04044344145809e055c06488a9025e051413583cb09fe079432a8273809e055c06488cb03c2050c0aa826d0996230c6188a8f0b5a22f420888c484db002c29987d907da106405141e5879614dc2674145860604bc0aa815302fa2f145ea8be703ca05140a9815517aa0a3c0a7812f048a09b20a2c28f029e1e840e3826c82870b742f181430a06051413943058a6e189c30942dd828a050c2d782dd060a11cc10a4305828613ec1fb42dd8402050a0a2cb95028a013c0ab830505ba013c0ab80c902aa22040f481ef18650c160a2812f009e055c064815517022de415b888103d62dfa180c12f009e05547e2414582860804180812f056a050c0278157019214dc003852d02aa0c14211832510da05a429c8411081e233c1af88bb118a22e444082fd068e22fc21688c108fa25bc0a285ad11950c161808143042a0fda0a2c301025e0ad40278157019225bc0a283a51196038418243018a06050a10ac04f001614cc28d84c913f9050e10a814302ae013c16ec83b025e055415b8300842b050c15a812e8287085402781570192002c2998153117a050c1d783b3172a22041aa839d06ca0f1419782dc873b050c005853306e313e41d94365809e14dc264832502d10cbe0e1800b0a660ebc0a98419078a105419787fc86ab002c0a986eb092220b420c81d90ff621a4197c08b090d0bd60aa8855176d050e10a8537113e0bd4197814306262092197c21512de14dc07880ef0c2d0bd629b82f501e210da10ac04f02ae03240aa821512de2e5419788bd11022a3c44f88c31862013c0ab80c903d20d52197c215065d0d565bf8bb715122f02182c30511510cbe097804f02aa055c15a82b718ae2e0461b81e9110e0f6c41d42f58a6e36442f1843685a7013c0ab889a844f013c266812f02ae03240aa8c2f11860ad47e24215809e002c2998215096a0eca10ac53300160ecc25b8007080e10b4139412f842a2694097887b009e13e426488a1044e2dc43274227825e21ec027821503c213e426488a10a66002c1d780a3028f10645b88168825f08540f0887b1142013c003800b09e61324113839d05a6028c36e846b028e0ca4097811e85a7269410a4227914221ec02784f3099210b410a822702d214dc1928007080d089e29987d913490856450804f02ae0324005853302a6085411382d3075e0bd4247882d06a90bd643d82270016228429982d3075e0bd45668bc285eb21ec113804f09e611a426442d3809e055c064821510f6089c27984c9085a22fc29b852d000e250c0aa8539053622ec45c834714dd089e027815701920854440887b114214dc11382d309ea233c26483e902d10b4e02781570192085416988cb044e2304450800b0a66054c1d788bd065e0bd41b883650abe23142d58cf318fe00746d8436582ae054c1e3835583b221a40e481cd18f9)) (q (ReplayFast.packedGroup 6 0x1ce0328155017204c40fd810711ce02f403980f102aa07ec02780070a5a055c0a9811b00c6159c5858b3d16922dbc31481e9056e06d406c8880823701ec0aa838d16ba155459e410980f6001c195832d0a2e387a083c07b0a360512078c15302aa01cc0c78065017204c40fd804f02ae239c0788bc1171211fc5ce40f1817204c4078833b0392029c3f740f182aa07ec05387f280e7055405c813103f602f403d852d0a66054c039804901de10542ce84870392029c19d87f280e702f403d8d05017204c4099815503f601ec28d8065009e055c0a9868511ce2c2c59e8b3116922dbc15b81e91102056c039887c81df20543f78043109d0376032815505ea037407d82fd07b20df446640dd820a2eba05ec0f1017204cc077807b0a36013c29b8fb2816f01ec05b8007036236d203dc0dd00f604240b481070179037608d807b0a6e0374157860f0c260c540e340dd823609dc06e807b0a5a127424d8a32823701ec24884ff02d103d607e80d9809e055c08d407b80f618a406c80dd817a05a206cca3500f502f606c80b90a6e02f206cc4b9017102f609a813b0272252c412408d89e6084203dc04f00f6141451b407b8a6e01ec307861109fe03d40b482a1011901ee05c80d900f6001c195832d027604dc1788169017a0374249823681b3013c00380d701b205a450680b90016285206cc00701b2047c28c804f0a6e183c4ad86ca80f7013c03d81470a0a1a1203dc07b0a6e18440a3807b0a6e03d40b5860f09fe295207ac537129603d4307416b809e14dc2968331053e17fc338414786360c4c03d8296811b1234110407b8c46055c0a980870172013c003800b0ce20be4176812709f214c40b4406582d60234003817700f6055c0a985f1028e019405c81db07fa28fc11441db83b6051c271807a83b705dc206833c83af2d441dc8b6282ef01ec03280b9001614cc09a811902ee27f4271417780ca02e4098820082d701ec2818dd6811b0194078806502060232063c7f5066e218a046c07b093a055c0a980c7011a021c062814702d210342098a3f10b9031e03d849d00ca02e4063816b026a05a20b5c153081a104c42e840d082201ec027852d0a6628fc2f78cac811b01ec24e8147011a05a20a3c065026a02e2046c07b0172001c06f812d009e14b429b808d0c0219cc31485330822103435a859c817f154466f408d80f602e400380df025a013c33885370a5a388424e806507aa002c2998153026204d40778117023205a430b8acf082210342098a3f1f7207640a780bf02d6051c0aa808d172505ae003852d1c42013c440888b12ed051e0f381e9041a05da05fc0070a5a38840aa8b5116762c240f4888a80f701ec03285190a3e08a405c407b80f614b405f84fb02d5046e1968333059d01ee14d80be80e7013c0ab82e7059d0196027853700ca0a6c28188a280cb01cc29b80650c2e01ec08d82ab028d046e03d800703ae046c151850303b5046e039811a83af14b40eb41db82d223dc08541c78546252a039c31b00e5046e0328dda8137072400c8ef080f701ec20980650a0605a404d85371565026e03d84130a0605a408d806501360c54182409b8a6e05540ab828b0136184a03dc11b00f601940278537000e05540ab80631c3e0cb453e85031f65046e03d806509bd02fe29b804f1ef1026e29b86170c4e390a03dc52d12e610442b68629000e055c0a985030c5605a203ac5371382185a032c52d09f6019414a848900cb01942968007129213ec03a807b092205a404d81c70556042c20684110172054c05f80c5025a3c1c15588ef009e14b4299815702a616743d181b102ca0bec0a7817712e227244b6887510c61fbc12282430235071e27d80b9001614cc2ef84bf08ed05de455889913d6235c3ff828d05be046a0a7c5330a5a16742be857e817f103415588ef000e037c701885a813713ec24880b90016031c285842d08ed01ee03a80650a5a001c27d815502a601ec0b484110826018c0fb85670c52383404cc32d029501ee03284fb000e147c247848b01ba02fc15280630b7d01164418819008a1fca03ac0650a5a13ec305856708220fda032c00702aa055c0a9806514fa182c0bb8075054220d40da407580f6019627d800700ea0c5c03a806503c213ec003809901f205a42488834813313ec29680991e1205a204cc075013202e44b481370826103405c81b102ca04b404d869710b5026e209840d0172001c0058127085a037c107885a80eb026403281e10a5a13ec05c804f0a66055c0a9809b091e181c0b4864f08ee10442068413026e25cc7068a9b0c460ccc2ce82630ce20b3c45883e70fea01d4431409b83b602661958629009e14dc6ce4073809e1402032c04f0a6e0284441809900ca026c40c8073038e053c19586291b39071e27d82e0829f013c0aa815702a63834196833304460b3c3f98881008a2d0459a407382aa055c0a98a7d0c162ac41104065800e20d401f80a1010a13ec248806502d222040f18411081a104c43f888f110a1fcc347821312ce0544358869900e621f406288388133155404c40c18aa22cf204dca97038d026605080c11106053c04d81c71032055459b804501321fca0e3c4fb009e14dc24882af02160cac71e414f8182013c0aa8157038e01944408795196104fe0e48f16818304fc06080070142) (ReplayFast.packedGroup 6 0x132a0d9ce7903f21c020d0c1c90c71047e19f811f116e115c28982a9130906462a88b2282ef154462e416b871639a207ac1eb1e5502362e9844b01ea0e14550808d0869056e21c84d882af150440f415581ce31320a9c43b0ed9001e003829282a3001c4e7414f800e24a20a5c0071c6d016e003805a8293001c3974147800e37f20a2c00713b1050e00389ae8277001c3744135800e37d2099c0071dc104be0038e6a824b001c723411f800e1c82007c007001d046e003853a8233042462e411795061d0c1244109839603f2032c47300c9041e1db82490e861d5c54183530a4a0e6421e843f07fe139c6e141058aaa154c62740fd876e00743c18439057e395c32d80fb848226d207cc1cb0c71024e239809281ef001c29f83431bfa113c0ff8649130903d61ab877d154103c6003884281df139c1bf40e783960edc00e864d0eee0e6421c84a11b7103762ab87150cb618ba06cc3b91499035e4a980f6819b098451c84570d0d013607b818f0099031e76b8a6714c624dc0d086d8818b001c7fc40bd8482148a05cc261016f115c29140b58baa02ce43287b48133008c08184571e221f5a043c007067e2a6422b872107120e1450389850a260aa40b4864108ea3f1a03dc2610a4501d621c852280e721ac4da4071800e174c1a1828908a2268c30b853b09ee192c265406984ce39e406681af0e020e2c49a86cd1bba10640344045804a09540224065863e2a5202cc37d0b0101560ce85690ebe1a52027c4dd1891012601286e0808b35d41848a8a8087001c1a08fde801711741d84007809201ec0a98007009e107c2e0808701e1001e022807b016e01940058419000e03f4051400782aa07ec022807b071a001c20c8063082e02dc0248153111e1fcc02182fb0652075443080711072031443e83cd00b201243f98151041601ec28d83fb1b9a0a341d2887e808701ec021851b0295013e02a8045009201ec29681550a66054c039888504ae013c05981fa809f27ac0a981d90172013c42d87a311b6045c08c88bb11aa18cc4c54055808601ec28d80650a5a002c2998153076a01d402a81d90b32095c17b80a30132075203ac3b500e6002c0328533075e011401f807b01720434027852d0b3a01d4210885b070e1e8c4b8887910de1fbc43a80b5010a259c08b81190d9221a4439877909a502d60248b9510c101d6299852d076a1674039800b00ca0ebc022804900f6001c0aa841d01660d7c4b881fb10c101ce022804300f6146c02781530af607640a786730f460ca442d80b30295011603d851b00ca02e4027852d02aa002c2998075008a02d42b58c97083a10541d7807303f603d46b4813701fa29ac199859d0ce6053c45881d712e203ba039c00b00ca14cc03d852d008a02d42b58415075e107403a804910a2028c66b814900b201ca05ac07500f6085c05a841d01b102d6021807b0a36019400581090146052a022c075009201ec0328155001614cc20d841f082e021c1d78887014601140a480730aa62742043c0b902aa07ec09b8af280b3010c032800b1586239a024c04900f6002c0f08065014602cc28d814501f201d4043404983c2010c03d851b009e05544d2805900ea02d403980bd0676012420e80d7032238ac67382b7018d012603a804300f6146c02480d90212052a06cc07b0a5a107c11185670c52387a024c07b0a5a15ac20f804881af010c03d851b00ca002c299841d082a0ebc0a5810901ad02f60db80b580ca078402180b51382239a05ac1ef00b2019403d80070a5a002c299841b082e0ebc1af80dc80eb010c03d851f02160abc2cb405980ca01ec005853302a6016420f84170b820ebc38081d9017a07bc241405980f60e34021851f0a5a15ac2b380b500b2021c303860900e902d6296807b071a159c03281e10a36013c0038063017a239c0f781050d0a181c311832901ce02d444b40bd80f62694021851b009e05540db8e2b018e02f415b8ce6818f019445e808b0ff502f60f481b680e7010c027815516162cf45b781b31631010e03d8073082e02e420f8131017a001c20d806302aa054c0fd8043018e012406c85c101e307644f640d983de03ea063c04300ca02e403d8073083e04c40058533082e0ebc20d815503f6052408380bd000e018c1128e1f05420a940a182bd025e08b46df88bc8087019405c807b00e6107c098800b0a66105c1d7841b02aa07ec0a48107017a001c031852d06be013c29b815702a603640218561044a387c15082a50b820cc40a186731162031c2fd88e90e6a029c653404380ca02e403d8073083e04c40aa81fb001614cc20b83af017a001c20d806300922c2c5ae8b6500860f6c40040d980f601cc0a98d2e81af010c3f54073817a041c039808780ca14cc03d8419083a14b40aa81530ad6159c1118629036a02cc0fd88e700aa0c34027800702ae054c06c814f010e1e8c06b40d982aa337c2aa8d4480ab01ec20c852d0a66054c02a4073820e02f403d83fb00ca02e40278155001614cc0ab849f026207ec4738073024a10541c683af029203640db8043026620043f587f3101a1f8c40486fd040e13bc18382990f3a37343ea82d70cf60b3c15987fa80870194021888710a2335c5ae83db16c9010e0328155011620a442c804303d22cf206cc07b017a01cc092838d02a62a6c10e833103a9))) (q (q (ReplayFast.packedGroup 6 0x162c172808288070ee45134179803205e21ffc01907fb369c31f43fb8eae2ba21fbc1c31b0a1d3a06ec01b01b90fc60e481be87df006436343ed80663dec80080030eb21c3435d832887d3022404043e79c2a08ca1e6c18102fe0fe210cc12904310f2e39587570f490f1600d89548763006c4cd43a589620aec4fb4257877210e43ba8db90482128412b8a8a8747006c15e439d8982135474d438d805e03d21c3c01b0a1d069e0d3873a86ff2d4c1938d3086e32bb47c8875486cb2bb41dc87510e7a1ea2069c0d302e10d8e6d8871d12010d762e9811a86af12fc0ff4355857636c21a9c1c91b2a099478b4351856a3fea1a3c2b71ff50cf6644801716610cee00c8c66866f0cdc00e801716510cde63a801516850cce00d801316010cc60098b12865f153c1cd417182e238e40b9425b84b61992196c53d02350cae801839886531e941dd892301163aea193c02d03ed0c9638e870d056e06fc11981c312390c7e2a18044842b072c10a4055930e015218dc447105d0c66223884a860b172418243178036204a18ac3c70b050c4e20a8350800300047a640938ba6024a187c01b0fa50c3621684e08613150c4ef424f8baa093a183c01b0cf90c162a18a8486070724350430183c236142fb42fb864e335217cc1c904210bde00f812485eb0ad404642f183921e8206bc06b01ad0bae0e182b105410b4e00e82d285c315547ca41ed93aa07b451442df83920ee472b42dd80d6001a16bc1750aaa402a169c2a902c508960e483b904490b3e7618126857f1d6430242bd8d521d641dc8e9d15d90ace21c83f0855f199c07d4211848e08420bdc01902f50aae2eb892082f705ec0bcc6a50dee2b7c0bc8a2082f705fc0bd879f108d0aa637b82a58e8636646d48581084e10a427284d108fa100c02941cf80061aec35487990776073c2c58d730106091c17242a38aa6155468e42a193f23a7c485429f956a2adc6868cf31a26045e21d8116853b34340848cf285370e5c14ccd77069d035e19f80d6852f15cc2e5866706310a567318769072a10a2149c54712c90a3e24a860e851b0ee46be428b87162a646a042718e0209c473c42778a8e0d72139ce9708720d8c1da8aba84e310e42f6426d8a8e15cc19f814684c7172c138425f87762aea112c2250005095e1588fea81bb1aa406e40eb839218e407540cf80de0d04067800e848b320c0b68bd8848715040a1423780220522114c4bd0bae371a113c4fd13cd08966b982410cf902c60588142844707a47d74221805e2c0a108cabd02c5078e036855c836f113c2c64191803a07241dc877682ef07246e54119802a00c439640d78046003a04fc5410861023606b81b7009e027c0f181770422023408c8323044212ac0c8803b0aa21cb400a8b2283230adc1918b1f002a00b43f48eaf18a209942e48623205d04665e98bc902320c8c588408d84460c8c11082b7011a04640c8408d98962c7c046802d0fd23142111cbd317962f2415b8323011a2c445e880310fd108460db82d90421088662982178aa23192103c2b7040d05de0f1809f01ae06dc2e880f1064605dc0c88b1e82ef00540bb81cb042e2f242a88bce842f39c410ac6f70e1a057c5348fae82ef05dc626409f81ae06dc0278a6700e2078410b8221018e088c10a809f044a0c8c53381e1164a3f9c1ec8b22844b00c456f409f98a620ec04f8f6b0e1a1c2c6cc85e51c8a314421c854b202d085662582150232316a111c0c70421088653381e1184e308c60f82211fce0f64612422185b2307210bc2890ba203c40f1821704420c8c0c8422181e605da10bcc4d01e60c8c58f421586462c82108c5091875055615b801502a9046615b8015020f00c40f240e7839239da06bc107009e0464073821501ae06dc16c855118ca31040f5c4ab0421046610a80d701ce06dc0f5804f003a085c2a88118843f0edc41341eb803a0b6421181eb042f15440a98c62842b3d7406bc1b701ce035c60f804f013e0b6441d8fea84230adc7f5420f89561be406ec75915d9035e60f81b7009e035c06e420d82ca19a412f89b481bb0b6461d8c4d039600746ca826515f2042462840d7836e039c60f80d717920b6461d8573003a108c29e81eb18a210ec123820d04ca0374732420d8316367c0c78ac5163d035e0db80e7183e0a24533820d01ae190c0db83270a29083600e82891b2a070c76b818f05b230ec2b9842305aa14f43c881eb0cd631442d0843b048e0ed4792420b8ba204d20f9c1f31d0d081e015801503c9080e12380150c41039e07381e683f300ec0f241eb8a7a174431182710cce17ec6c98ee283cf31642a88c4a81cf039c0834155805a0792073c0e7036e01c40f181eb02aa00740f3803b0aa2310463281f7856e07920f3c01d17a62f1c15b81e50062079c58841eb803a01c46298bc904fe20ec61d81e5005a2c7c0f3c7ab1b3d07967578eff1b61055613f81b681cf039c083cc450aa2310a073c1b703c6013c1a185d3026a0074316807101ce055408481cb1e7629d4352852506e629ec53c810718a105561a185d3026a00746268c3f02aa154437b871d02322bdc62f4155989a38b45e6407188e601c2073c04f02aa154407341e39eba307a0edc42f1e75039e0738c5c83af06fc0eacf211c15071e15b8fbe836f041451541b58ba611346e3843308de) (ReplayFast.packedGroup 6 0x9d4096812705621bc41768235136a03b638b86d30c6a012c6538247006203b460b43b399220d4c6a6437f9a9a301c0aa8b5c82c30dfc5fe40a1876601ac0b0813b0a6a0e0404a81f5014204c416a8d9f071e059450e812d0b86002437885bb09890ece0358161027614d41c081f5026204e434284cf04ca09d409681270562263c11a41618142058409c84c482c304c4237841500d6001c18782d50b3604b409382b105ce0bb44da8551076611dc123843b1b12084457183e70e2a38043a286190de614f41d389db02c1105603581f503e606240c7818d04ca3c04003830f02ca04b409382b105ce0bb411a89b50e2a1bcc2a883b302c2091c23b43b39a422fdc0aa8b4c814304c4237806b000e0d0409d830f014207d425d868500d6001c250830d0aa211dc1238ae30ed210a421d874b08310c3623a830d1f8d02860fa806b026211bc09c868507a609940fa806b000e0d0409d830f03e60b540b2812d024e0ac417382ed136a08d438a87190de635bc2a884150aea0ecc050818908f3063c51044159c0208443688d4687a7063426780a1106d068e09683d302ca10540d1856a88ef0d4c6a7446f80d6001c0258c95190604c45ec846f19161d8c21c843b192611d60fa81f305aa144c0b2446f92fe004419386a688db0a240168bec88d71d5c6cc86a51ed2260a232c5511a0d11463d98fb488971544606444980622c62223c03100762c6a222c551183110f67c08fa119e9109e15d8318884300b4363441d96320fce01886c687231be4677438f834a0e3c313856c871300ec230876080a3028c0288188867b130c0378a111c010ba616682e90fb50bd615b8eec85d700ac1c4425f80963aaa0c3c7cb1c3103960138132809b1d0c323400f8686003a025c55104be013402582eb1712322401b80e51936006c0c342eb8bae32244648c9b00360bac638803d05790bae4648c9b0686061c01d82eb17b9061e2eb818681cb0c8421c8f5101c9061e38780e59056328a025c04d083a1544655825f18fe0bd45c48c890096006c15b8fb71dda31c2025cc89067a2cc41be8037056e3edc79b869d1b6231c438e86b903c23864533826517ba061c0c786b700960394045892e85eb15446558c7f056e0bd401e803118e23bb459842f58aa232ac63f825f1912013417a8c9b0603174c1d142f580da0d0c09d82b7067a0bd45ee861f1c5a0c0463842f58686003c0cf8f3c85d701c40cf812485070e4c25084c105ea198a007c06d001d087e53383f3073d067e239895909b1013612f804d0aa2327c0cf8bdd0506087c63f855505b231c210fcc89003600ec2aa86a90d4a1a4c6388759043e1c3421d87af194632a40f082ea850701342a8825f193e067c79e8bdd1912326c14182d918fd0a0e1a0816d01c6309411e8c70833f154479e8f150099018600f81031b3e06943d782831af60182063ca671dae067c28e813103f9013612f85511912327c19e8b3100620df402680c717ba0a142c98395121d031e598837d00620e440638c7e87231a7c3548d6f0ea61d1410f83a7194632a417581e114ce3cf2175cf6b038206f41758caa809b097c2a88b31067a327c64d804d17ba0e4412f8c89127632a43df826508c200c47e84391966232245ee89b1087224ec6548c7f01c631c42898691008619cc4c241938722125a026c5511936031c12f855119122cc41be8031067a327c63f804d184a0ad435486a50e8a1c741d382331952090403a8ad8809b154412f8c8916620df419e819307aa155463880310d3a24bc35c845b0099064e2a88c7f166200c412f833d032632ac15b84270842299a213c193195631c47db8131171110860f08db0809b0a240268ed686c70d042ba853d0e25097e2a8842104be0d8c20ec55104fe3cf21b1c5511662097c1b18c7f084e3cf4009808d056a00c42e981f70632107465544278aa2097c598803106c6326c01381331712004c1ed86a90eb20e5c6c083b509420d7e2e98541086a268c6ef835f070a295212fc551193e097c210855106c6326c5988427184a031c5ee80131d4d109e2a88b3106c6326c2138f3d17ba004c23080310d521da450f87df1955109e2a880c7818e3cf212fc55118fe097c210c3231e79097e2a88c9f06c6326c598803108423094009825f1d2e2aec6518439076a282a210c55106c6326c2108c9f17ba118459884270ece32ac16e8b890ba203c44cb8ca2884f0f6c16e8b88884315445988f3d0062004c408870d14ce07dc0f08cab1246174420ec0f119450e7e23989a28713004c3624277862a0f1c13b8005089a1b3a1b1c3450aa210842138c7f07123b6c651833f12621544210842718fe1074655839f056e004c4088362883b00dc018841c873f0c8c598438986460cfc5988389195615dc2a08f26871300c415b83198da2004c6d64315878e151c2ba85d70b620c8418c80050a360c6a13bc39f078e284418a8867101e20fc1c4827686031c3415b81c106021a8a219c439137910c622b8a0a885f1134505442d8b9a2482213c2d90843154479e441f807a3d1220ecb31029e2e221cfc3c713120e7a20dc4490cd90e7e42f839e875f15d4036864f10160eba20cc1c91d41104e1da8912882308cc222863a87ff07241ff440f83de1fe208ec1e1023903ce53f826501e510360e480190df23cec1e087990d7e)) (q (ReplayFast.packedGroup 6 0x9142c982e904c509165b282451aa9079e335826305ce26d209fc0570096002c04a80990ba203c411a813e82c310e40f982d5136a0b0c1208ed315c61284754413980320be204bc36f1d11015e005804b0132025c04682b51f6a114409c8eed00ae2d8a09cc01502c1015e0798056812f079c04ac7af034a007c04a838f0272025c6da8168846b007400a8b4e83cf01ac0fa81f305aa0b0c0b28007025a0c3c093813109421544487841c827f15441f98b6480af15445b2400b8016083c00580990aee0d0409f80570af639d47934057801604fc4bf8137002202642bb83411a7a072c2e881f51e4e1a440f982d502ca39fc23180571eda084462582b11e8d07960968126827f25fc0058137002202642bb83410aa217440fa82d50d2207cc09a816508e235645028db703960ac462c80571e8d002e0f2813f12fe0044036809903ce002c675857706821be43a281f919f6031431e8cfe83f30f041a7843b0d2233fa005c97f002201b42bb834103f208d4005857b05d9002e70081f912fe0044316800b1b8a365415a8265189a18fc20641f9868207e4062827587fe347a0fcc1c912fe004468d8d9504ca002c2f941e783ce079409f897f002201b404c834104ea15ec062801f03f20c340a98b4a861b15dc1a080310d5218f40dc814685db06e4793427583ce079409f897f002201b404c801f0aee07e4348827500621e0213ac6a90d4a18f479d8d0e83f32d0c018881115be1bdc33f41e783ce079409f81f912fd09160188a0e83f307e404c4235848e2b8c31e41f983f208961a0820a83f3004400f855103f215447da87430d4a00c41b6881d16d107e65a980f31a55079e0f2813f01320d042a8820b12fe004403685770c5a002c62e8c45081a1be431e41e5827e0264025897f18ee320c008806d0aee079460f82b50d22324c2fa863c83cb0d042bb8f27001615ec33a400b898601b42bb800a827f009c4bf410780761b1a050c5511a1902764de8e4901a9026604e81070142023409f82d903ce0264699883b022a3faa04cc1e50131079e04c82bb03ca33e46998d19022a12940e489f71a820a4469e83b50861079600c82bb07e21c343ab83531a12246c68140999a8635746a88d0b0032072425283d9056a3d9c7a78d5f102e00c460883b916ce0264694413f813a04da083c09d014204dc4bf8011020e0b640f3813f06a633e209fc2bb039236542a882650e723422083ce591a85027616c80a1027e027408381e5022a20ec0fc801d06a63fac67b41f99fd634ea0f2c09d020e04fc05081f9011a00742a881e506a6341a0fcc13f014202342a88d1508a2355a083c0a1020e027209fc2d912fe007c04e80a1020e07e44bf8011003e04fc0e483530d8e36542368b44827f0d141a98551027d07e64bf801103f2340441d8dc483f307243638d950512111a0d1cfb502c300c43524111856e0fc2083c345009631dc41d8c1f192a09142578a6703c20d6c386870b1b3217944de8c93087211d204ec2d90142041c0888161011a12bc15d81a3013a079467581c907e227dc148870d19f60ed46cc8433141502762578cf719da0064003890f17de027453341e5857600641f8846b0e19068e15d84af0227044c7da41618142041c088808d204e0ad400c8dc4822325fc0088027003e0444402816103461c341f841a3895e044a0b0cb1d188600c46d683f0822334842a88d30820f0284083804b107631dc60f8c83192212bc013897f19161d8c4fb8439191e1b3c1da8de30eaa1d4c371811113dd041e0258c9481430b64050806b000e068c0838cf91a0631ec677839107721d6477e8d08820f041c035813103460284003801f02c2079400d83531a863544608803b0449079668c8bf91a520adc01d801903c905866468ca1190a2f6c15b801b03f1041e05081a300d6001c0838cf91a062d1c6778c7b06fa33bc1c887450789041e0988107014201ac003830f02c1041e050806b000e32346508b2f190a0adc00b8106834702840d1820f9e8233e20d1c0a1026e01ac003834102760c3c098816186a6350c22386c6826f012c64640db80d604dc00383ad062601444c681f305aa068c06d8d97024d03b65ff842116a902860358007014203b409d83410262058463b8d0119d6083c67b416182c208d413a803b003a1b1a13acbf5041e2fba11acc8117ae31e423083b91271058663a8cf517d633b4230803b003212ac72540ed80d6001c05080ed19fa04fe19b8c7f07e62d22076c06b000e028419b855118ee2d140e48d95051210845f640a1827e12840768131014205846488d4d045b00641a941618096367c13282ec827f01ac0fa813901da04c409d83810a6a007c0508685099e099413a812d024e0ac4173823501be1c7421c8d99082a012c4d4813e81db0284076806b000e0c3c09c813103ea1a141d9804b09420c34176832708c210ac3b4871f15c608b40b0432786a63062176c389027f04fc60c418d809632420b0cd8906a63592076c0a100d6001c098830f01da0dfc64a8b2d064e2f62076c3d30142012c03581f5000e04c40f982d502ca04b409382b105ce0bb44da830f02c203b4132818d03c20f9c01d83ee87cf30343c38b1881db03b411a43d380d604c40fa813901421a141e9826507ce1056648813f1a990f9e098804b04ca01ac003830f03e6) (ReplayFast.packedGroup 6 0x51a072c323165a04fc0728c1e827f004c015835119210396153833d036902c634880b103ce03946cf8265027e12f434681451b461ef209fc63f1a810396072813f1056079209fc1c9027e07cc0dd802b048e35ca0f9cb590d1a2c7a0f3c323016215040a281e588c620f45ac40b18d2202c20ddcb5f18a2104c15341b5876a35b209fc2b5027e08446a3413f9eda3e045af89810e1904de3f48d46816302c477682b5026e007c02d413787fe3142096cd4b094a313a058c5770486039409b802b025a1aa40588d1d1a96313c037863c8163260438681ef1f5e080c058413786820e4c3168b4d14b629645af843b0ba204d45ad8f6d054a0922096c02b002a0d445078d4a824307bc1ef82ea82370f7c1e541198aee130c153806f08b9039600e80151699036e5af8f771a8d03567d68baa80ff1a445d840638206007c1dc801907be186c359875106f21aec39e8063069e029421c821900fd03461dc82990c35032e019802d1605015e2e980da80a3034401d80090196014402580570ba6006407286a5042a20ac06a40e581e2154409f8d0c81a30024083805701c9032e00480511192015c23240518096032c0288009020e015c06840db812a1be421c87590e4d0346068803b0032174c2a882bd19e50356686813719e103465f9813717d5032e004810700ae012c072803b000e15440358c411a2a0aec04d405180ae01442328057009600240fa897f025a00440b081190076000c35286f30e1a032c06a81cb0141032e21e8d1080a3015c23280570096002428481f5025a25fc008806d0ba612fc2008ddf134610d423480cb01a207243278169024e0eb406d8417056201440f081bb0e0a1bcc816815e8233041c072c55117e5015e07280091192046c046804b00ae0ad401d809a80af041c2e98119024220ac02b419f87720c1a02bc0190ba607240cf80571e45067e6098bfb026f0f6408940578e1a1d5c355870300ae2ff2090c2b501e2371c21681c909420fd414883bb1829046646484a50232303a08dc00901ca13040f240ed80760adc04d40e581da0bd40724107833e003c09b40ed8096002400c80ed026e041c22240ed81ca00241a1806d0275039602580ed00120e4c09b812101ca0c3c0fb803b023504860048393026e111c072830f0d8d0396004839301c903b609080ed0076012c0da82350d8d06d6004812101ca03b600481f501da04b603685d3025903b64bf801100960d4c4bf80110096058401d80e101da15446b040ed8d4a3cec076416180da001a090c04b00120484225813780e2067c099412d8aea21c425b83af0d0a147c234828f0cd90486004897f033e00442a88326823700c42a88b1881cb03940da4117856a0c0a04cc3430b9a14fc08d40098012026413c85d903e6167c137812102c903ce0e5858a8017163467f40098012083c004813701e6002c69f81171a320074699809903921be40898d950eb2099457685b50942079475b808c822f02642e880f11c0234f400c82151b2a0a246018e7106462d62079c00901e604da089c6f9057d03ce08b855107fe356a04ac01d0df20a3202bc3d90f490026079800900160264089805702c2045c67f812d19d60254532808c812b07d42e88ceb087600742b981f305aa02540b282c3168a19ac098865717da12840168a4882c300240898161022e154467982631a2505860798099025b0cfc2a38930822f046404c40578012002c02b40f38012002c04c862d00ae044c096816119f633fc08b80f30119045e5558aad021a0b7408b8cea82c302640f381610119079e316810d05ba154414f412d8012044c0058057025a02340b08cfb01e700641dd80f3042905862a88d0d00320eec36383751bd504b600481130016015c0968cfb05ba0424675412d8012044c005812c827f1a9410a412d80ae0b742a8829c8227012c63b405788ca33da004c00b00120234089805681e71d5c57540578132002c004808d01e615cc2bd805719160ad47da87431f4a17440fa81f305aa1fb4776816503ce345c11a866b1a720fd421d9004801303cc02b800b013204fc0b0824504ea00742e881f50ae607cc29e82d5026a0b0c0b2866b0cae12840048da515c6070c3ac832a80130904096800884eb17440788274848b07d40f982d5058609140b2416180d6001c6418119192610ec03580071906079400d84a10a1d04fe086862d19162b2456385d101e2345c00e813f1a72091c21d8ae3054a1da43d8871d142504fe2e880f11a2e00742b9858d0cce0582079c057001604fc04680f3022712b415a8112841b0ad44fb40f3991634d47b680f31a721b945ab413f80ae002c04c862d023204fc16e820d059a0ffc6a342cd8396079425080951c62347c5a68247002a3692106c06b191e324c0038c83076e24fc25081e583ea01ac0f982d502ca0b0c0f2413f821a322c5648ac71a6a34e40e5824705ba345c21d82d2823307d40f982d50419015e005813f00ae1144046405780ae026409f81190095098e00e81528233174407881f503e60b5404a82c302ca04c42e885730cd6195c25082450aa20464741890f02a62ff208ccb6d0232305a122c5d10ae619ac32b84a10b1a26d421c82ef0852376415041e784c6079c166413f80ae02642e880f103ea012c005813f011a1544691816d181a3c54691823516ca)))) (q (q (q (ReplayFast.packedGroup 6 0x176229805d02d102562a3881e80ff002c12f40758322072412b40618baa04ba005c2d90016012c00c80db00ea025408480db016e0184005810300fe154402b8bb680ff2e9c03f81110e1a38b44b08b72820704241a185d3020604362ba832c8207002c03080b701b6025401f84870aa22f044748bbb0332044204ac1030212036c05b800b021a1a3474d84391d8e0254394410d8212036c005810d011a374c09f410d80c204242bb84bd0bae1ef46cf87af0c1a0c2c32c4109821a036c030800b15de04240a98ae0821b002c05b80db1d8d01fe03f8b7a821306946cf87af05aa0bec51440e5897a1ef4113831a816f0c8c030c01900c101c6037827c80c3002c07281b501b60434038800b016e042422080610aa22f040aa8134821304240e78551177206ec5d241cf845a2c3a084c061006204220ddc03106fa0a142c9836f0fa104262a88ba502122eec15785fc816f002c08680db00c200c405b85fc836b036c086800b0e521a442a8822d1781068e31185cd0bf2144c339416d860e1d4209fc55110562eea09ac96116ed043600580db07fe2b82038c071021a00543c0800a82370dbc725410d80e2040e00580e581b635aa047c03707c607bc0478e7a81b7002c01b86c680eb35ac00540718032002c06d8de901b6002c03a80e500e23fca072cff300622c1c2288b0480e300ec018807115f901d606d800b0206039406d800b0d223fcc0188075160e3ed46cc901c81cb036c072800a82073fcc01d8031043e2bf2072c1a3056a0be458640db8016039406d808c81cb002c081810d006e1a4410b82b7068e3bc40e580e4821b040c00580370d46000c6c286f315ee3d0a081c0db001503960218c5c81b73cdc7da40c780622bf203ac03700622c3a033c03100c31544585400b801601845c2807501b6007c02d8c8b192a31dc15b818d03de198c1ef84a10956295c64683b5018e019c5ec8c8300363ff206dc07500c231dc0058c95183e01fe15c8eec80eb018463b800b192a2cb47478063802607da030c063039200645cc8cfd081e3e6c5a2806117d9019e013835e80c7002c031822d1765018e03f82f50016019c03a807f00c60bd469d40639a9a006403182470206036a031c0191a9e03942e68063057a00cc605410387f6186a072cd4f085a3482006c00d169901fe00c800b06a601fc5b040b18f4a1b04171407581620bd403a40b180ea002c072807500161b1c0198061181501d60588075040e2d6203ac0b10016019c0818019095601d40158e3b13e21aa4386871d0f922b443b487591ed6386415b8e450732104477841039a76081c5ab40fb856e1062072c01d01b501d62558b5d01ca0f7c1208247125a01d45af40e596ba0fec3b940db86463482068cc5306ae350a033c22d001602c419181a51b3e1ebc690826503c20c4431f8d4f0a7e019c6a180990aea07f46a4821b1e061f9a033c3410f1e01bc0338c53020605b460540b180162d844c0870d039239ec6a6400d96b210b45af400b801a002c63b408980260fb2005c00d17320224675801d016233dc0058cf90bae20ac0ed8cfa801700345cc808919d602c467b80d119f6002c04a40d1839202c467b80d1087603f467f40d1878236a437c8744816333f40f780b119f220ac67d8faf06421c3421c8743078236a2058ccfd068200740e48e7b0e1a1d0c2e881f9026a33ea005c4390876002a044c00d06462d145cc807f80560054363400d80fe00340588c8b170a080464881ef07be022406288890c460a5c19a81fc811332446458c8f011222dc22b8a99130a0e144c940b1801a02c46468b8500fe322c2eb8c91050610d46e3843901a2320a058c00d00fe324c5c28c8b192202c4641843b01a3006c06840b1970a32441ef81ef06460bac596408999060edc7008a26801b01fc04480e50b962ea429f810d175a199c09a80f1001a2e7c06d80fb016104360e58109173e0c8c58180151b4a02de12080b681cb02241ff8bb081b7007400a8b9f16060cfc41940b18b1a10e433385731b4a2b8c2ab81c30eb21d1413282a107521b5a044c0b1021a01fc04480db10560ffc0da40db87fe072400c862d027e175c06d86e50392046c0158f67039d036e0e48d4701b603946cf40898392006468b8d33105607641e88d350782080469b89b903de40dc0448338836b34646a0858d0872025209fcd19080634fa08dcb4d03b62d6a072c3bb07da289c07240db87fe036a086c07f0162046c0e485dd00323694120810d0227199c4da410d83920064316813f021a06d40e781bb1b3e1ebc36381e10066211c0f2870d0772044c35f83e8839f00ac6b681cf0772346a0f2c28917ed06ee5ad840d169906d668b840d1a69046e31680190392046c6d28241048e347c1dc8d6d16be1ebc00f81e1060e1c14423411b958e2b2468b8d39048e10ec1088709056a0aa2058c07f0162172c19f8323026a072400c86c71b2a00cc01580e516ae046c5ad413f811a0ad46e240e58512301a06dc0db1a720eec6a340b18032072419183fd16be103c6a5407f81622e1403f8247003207240b186f70d7e084415882b516fa130c153806f076a0b3a058c0b10d220394641813f191a1a340a28c1f056a20ac33a8e0107823bb46b68b2c827f03946418c93068204fc5968f13047a307a09fc43b0aee0d040158f510cea) (ReplayFast.packedGroup 6 0x13a029c2bb09620a42027c04f0aaa33fc2aa804f00f233e40298f9681c312ac1c3404f80f202dc2aa804f01c2357c074c01b01b1038669c80250772038415b84ab02e20a441fb875481c302dc6a7404f80f2155402780b70036350c06cc2b7079a0adc757817d1b61013e0278053887602dc00d83b1077203642558f9f006a04545d981311815013e0128053007204b4600817f03020fe415a8131009d014e00d843b1cc61aa435186a501c20ef41df87690e8a1ec436a8d851d7a27ec21483a70bce139423e812f04d638640748052825f29c4233412d806a2ea2070c0e1003610ec73186a9077a0efc3b487450f6227ec21483a70bce139423e8ac708cd01e602e855519d6155402e8d1f00ba346408f82b7025a12ac2f287550e1605c47b581bf00f205fc351412d80ba345a08fc05d016e3482089c01b0b6d042e183870482071d0c3ab8102816f02dc08585430289042e05b85d7068601742aa8553090a0b5c68e8d4500360424381817f0d51042600d89230d561c0a082c44f1331040e00d83b91de902de05b85550aa633f42a180250a4103ee01281de81f3006c1838002816f02dc130811300ba02dc2e781a9035e09840d685430b96148c31184550eb605943408fc70c220a1c0c940eb858206bc0ee40b7816e15547de8025029203542a98d4b087634dc0758c0700360ee47cf40eb804a150c06a85531a9634dc10281310209035602e82a2816f150c0a1817503f6017410080b705ae15542b98543028e2b0401a81e9111203541ef8d1d1a9610ec00d86a9052902de02e85550aa60a8c5d78d4b1a7e351421d80351ea1017602e82ab016e05ec0f340b7816e01742aa80b31f2903365758a2f06b102de02e80b70a9e050a05bc5551f7a01742e880f105ae009c05b81e5004e0cfc0928104816f0b5c2aa81030aa62ebc6a280b716b902ce2ec80b28173153c01381730dfe361a02ec15700b901c601e803920790176038805d017101c606680b9078e22dc075802703c601c40f382e10aaa154c09640eb81720d8c066c5551f7a03342a98d3702123532066c0eb03cd02e606681590172061a066c5550aa635140f380cd0396154c2aa81a100322d740a78e5d175d036e12380fa819b03340f380db0aaa03e46a48d35021234f207cc0f919f2350c30e828a81f30e2c54c812f0e0209c404680d702160f3c1118417192e1c140c786f313b903be077839881b703340f3855501b633ec5ad8d49023e0adc017813681b7047c07c80da825f33dc69d861d1a71042e5d88b990c3a2eca06dcb5f168a18745b040cd8baa15e409740b783d2076a02ec0b7019a153c01381ad126a03d402e85190216036c4998575078e01c43fb851110ae0eac0e181d31376158c2af8cd1139a0904341861504ca155441d81bf0e1636141178f9480bb009c02e40f587920e1436f40b7816e036e066855501b502de0d683c7016e14440a089ba819b2a642e785650199036e05a893501b6350c5ac8cf9026a34fa06dc935004e0cfc8118f95056e036c0928115064a1d5c6cc84290872282c1da855902e227bc69b8d6f1acd036e15b832501ea060c06d84ab0e16154c2f28d4a81eb2c0c0f980f5175d061e2aa9032816f02dc54687c3070a114a07ac01301e905c62558398826b004c1c640b98172079c2bd81c1026a05842aa8ac082d70adc36840ff835e0e2c07f413582d604d40fc8fe50aaa154c6998d4119f2300c32e82b7064a09ac3ab8e190e721c5438c81c50f261e143e287cf0c760e5c2c284a9074104d60b581f902e21554013813505ba045441d820719ee34e40c38c00840f081c0f28bc9030e3142103ccff1876382c72d87c884071d5c6cc8399145e391209ac103026905c60b581f9035a15ec2a780270aaa302c5d98d3b1a02079462980d716c2004c554824102e107e60d6854f0af6009c12a89e302e305c4552416b82d6009c19f8fe51c1204942aa8d33074a312a0f9c03d044105ae013833f02d607e405a8555026a049408a883b13ee07cc5ab413597522c0c017813483f3009c19f80b503f204942aa8d3b18a6079468041f98aaa2eca0c3c26b030e382a0f9c02f0631079e0ba825e8307201c5ab40b9810a02e403f4135802612ca081c70105823b043a440b9817215ec0c181c1026a040c17041c188ae2a642e788b704c215941798382830707a42a780350af6009c12a89cd02e6063c0e181bd0e0e1bec0c18265106208e2081c555004e154c69f81e9056e07043858d850a9e08cc2b7824104d205cc0e18d4b03d2070438587c70e0a1e4c38386c3006a197408186370b16161c2538dd1080a1f743ae83e5012104d62aa9022817302d42aa81e9017204d40f38cf91a823dac32e87050f261f020f3cfe5026b02d405c855503d2079c255810903e63edc15b832502061d5c6cc8ad715aa04d20f9c1e903b62d120f3c1e90a9e009c68081f3181609ac76681af03cd07ce0b581e783b62d820f2c54f1d7d05ae0d7816a83b7004c2ad41d5800a0e7202ac54300a9073e2e485c28377006c19d40cb8076032a0dac00918d90146028800a835b06b412d41b382b2002a004c0090015069600e8776832307344244155809631a209fc2b30a4504d62558fe70732391450f83dd07ae135c23d83491c25042625581b2820707546d740db83d23daa05bc0270786)) (q (ReplayFast.packedGroup 6 0x43a051c0a3185a2bac087c82b198d04061dc801b1992051c1cc84a1039a04043cb87990d7e1aac19480830da22e3c094810f05623b7c6164101839a0ee41cb81010b11051e66483b90ea21d643c986ab039a248c2c485a9199504062d38cca81e3153c4b240d58502080a067c17101e2033c11280d4819f14f42b980cf014a272c0a340cf819e05c480f817101e2028e06780a31961035606a81730ae607440e9801b02a607cc2e586670201074e0b9826d1de507460b987b9040d03560ef826d02e6074406a81f31de606ec0a985511056336a06ac26d0376074c0db858d087205cc1368cc10d262f84105813101a9074e2c68439077236a41c3873f094235bc4fc82b107e107460258172830301240044173814603c629e8049014b00241a189308147060466380f118d215241368cbd003607440f9843b004a03640ef83b911fe0d3c14d845b0e7e1d143a086bd1ade1c7c3c480a3038605cc12082310bd2099430c881a81470f5404081bd014a022c0f080a315a5074633385cb0ae604062e78261147228040e881d3055a040416186810ca1060607887b918d103c61368cbd01e2331c3468e9b03be10e416f8247036e07ca078c26d197a18b407881df054e0ed40e481810682395c12380c503e503c61368cbd0ae618b407881f302fa15142e58439070e0b7c250824113f20ac43bd814a81e309b465e824708760b7a067c5d901e205c44b182cb1c0e00240bf821712c60b2c7038009019e0ee40ef421792c60b2c70380091bfe07cc06781df0f7609042b98217001206ec633895103921bdc37a86bf0eae35bc0408397108e02941ea808b03c2028c5c64217801206ec06781df0f7609042ec82cb0432128432c8657042e196c094821b036a0724746816c843710ec2f582c8843300240dd83990ea21bcc4a88009036a250463342178596049c0358937138108561a086ae842302dc5f3406980d22cf2107d025199d081e2a88cda827307cc09c8154811f33240478cde840b05c40ef42038baa00640e48653047e09041588a0883ff0aec61641fd839a075a0fcc43b149907ce0118ce483db0db435440238aa23332007c00f045209dc226893d19d2338461a84271cf22cfa007cccd006e00c45698b3f0046003a0f4c01300f1079e12380e68157073400b8f9d069e1cfc35e8d6f1d762a7c0de86d10156270c17f8a30826b175413d813483c707bc66541dd83c6077466241e387c60f6c66940d583f60d041008ad3067e32fc17e80d51111077e81d8cc483bb0f7c66541978336002a0b7c0250a9228ec4dd819702dd01ce1b1853f0496096447e807283b716e418441c192c2087a0d7c2670e460b02033c1af00ce002c569406780ce0702063c0cb018e2dd2033c5430f72076c0cd819d12fa3ae477781e1062207f410d856b06f2019c5d687e7173d076e0ed81dd173e070400587b9175a07145d485d700361c3a0eec1c112fa002a0edc5510382002c1a187e5038a2edc5dd854303362c2c1dd897d0b262e920e2c1c1035b15dc0d641c195a606be027817b00fd068e01881a2832f15240cb41ad8bae232436d800a81cb047c0724197832e26ec12e41ab8a92066a051c06b014506a66d98ea51c4d069e19284ab0405068e0158b8e834300dc354419f895628f20c9c9bf1f3103de227853f01ee068a0c3c03700662f8a0b4c41b02d2203c6ef4183997215446584181887210ec0be417f9de632f206ec36506da03720becccd0b1a333a0b8c17b01bf013c0f340ad8f7e037c48380ad003e2a5a0b6c70d0dee07241f8879b0e11037e1258259089e07fc3a680de829707241f8819f0e0904f611d823f026204f4168412380221a94354869f0e1a1d6435e8122827f008402d40e58a9e0392077c1cd0776000c34f8e290f2635bc3a9858901de248a09bc549027e094409b82c704f639ba0a0c3410aea363a09fc24d035504de2a481651376069a09ac2c5047d04be0d781ed058104b66fd8a511de103964a285d7062a03941904123800a248c1dd87a503c21ccc75d411f800a178205bc4bd073d013e027831f016d042e36881cd0782042a08ac57501f1041612087a081f70d0c09d839f024622741cf40e986860d7205bc05d054615542a98cfd016e154c2aa80e91a99038e0718a390dfe041207cc3430ba61eda075c01b0772141a071c343004a07fc0a5810481b3009402d40d587b60f7c68e404f8b2a013c2aa8fbc809f035402780d9004a05242aa80e317320b040e1801b1cb9038e012814901c602dc075801b01f503ae012814901d5036602780f9004a02dc13080d881f3154c02780f9003602dc01281491a262e7468a805b087600d43b28c4081f3013c05b802500ba03e207dc55318323edc5bb40f98aa615540a4854301f200d40178b0a81f3052407d80f9048205cc0e1801b1de103ee15b8d4c81f308cc38e87191ade36bc19986a481b3010c18240798d461a7c15b8a52809f0094027818500f2154c68480b700ba349c00d80d91ab901e603c804f1472070c130802500ba154c07c84ab01f633cc57683b902d903ee25582b7037e04fc38640f984c228e40e18555004a047c1dc80f9060e05fc38281bc80f3013c2a98a390386098405b805d04ce01e400d8d571f2e0adc778803d005e2d5a03ccced1a4a2d3c15b802f00263bc2027c54301f6) (ReplayFast.packedGroup 6 0x1a6615877f1985017e00a806900f631a4042805f080224f465e80b98036009403c405f810a01ec63480b90022006c0098cbd166e153c22684070e4a017c1b040b9810a0adc03d8c691de2073408a8cc8810b01ec6348393199e043c072868d038a32f4616801b03c6109203dc0190392026c7b382b7185a1a346674069802a00ac1a18035005a01b409d8b36802b00ac00a817103be01a4634807b185a021401a802d0cee04ca042c07b185a021459b802102662b4c05c801b01fe32f205cc3ed199215240678100810b01ec61680130d4a02141078325060232f2042c0130d4a1c340678e9b098233241f686d115a60ac42a1806b0246034c093407b80f600b4009808480f72cdc01080b90a52175c75e820f0eae01ea05cc2b501e232f40b28370810b1a947b381cd199215242e98ebd00520e8c65e4069803205c40ef8015005607246658f9b15a6021459b802d1ce201a404d86f71fb902160ac8151185a0ad41788139048210b400f814b197901a601686a90e8a1d64738871d1d5e399466781f30bae10b465e8ef7036e332200ec04f02f6063200ac5550056021400a81570aa207cc0ef803b1de6012c2e9824708be00740468dfb0e1e0adc033401583be005403480998aa23bcc59e812f035e083a034c551002a01a2042c02b0076173421681df07463bca00ac02b0076031c00a85dd085a17342aa808500061a7434f86a30aa21cf43a3875319860ddc77b837d01320d2c1a681b919be15cc1ca8439038e083a042c42d002e3baa00ac02b018e005401d80130d4a000c39e80850171040603c820e81733bcc1be83c4810b013c2a783250736083a00ac04b0aaa07cc01d8015048e1fa42a88d73141e0adc0e5808d00cf083c0678cde8057019c042844b030e02e4086801b02ea019c0158551020207dc60c410180ce061c0ba802b0172043400d86a50456014408f868d1f6a040205cc06701723ca40ba81870056065c35281bd056e0c9477881c900fd06f6033855500ce2fa42a88210832f017419840b9830e019c1158051032e06f449e80b8837b06b45ff41978456019c08e8050817300a422680b90b8e101a0bac0671192043411580510aa2047460c410d80ce15544ce8067980e061c58b810d181210b45fb8017010a30040ba88c900ce1a340cb41758aa62f8c0fa8187162e0434604842d17ee005c0428c0117b2002c4648174821b301c0ee808518020d0c0de8bd9001623242e98c0b0c3a043460241bd980e061c58b80851802004c0de8c05039a074c0fac11d1815074e464806700563e620dec187162e004c60380851802047460588c900ce033c0cbc02b06a22f220c3c187180e061c0cb804f130e2f9a0cbc187045601442aa8be6830f15440c3804f130e2f8a0c3c0850aa230045ec855317c6002c464801902eb0d4c605416f8a9e065a087c1df1192083a042c16f021e061c0cd85d3037a061c0878175010a07d40e9810f037a021422481f683eb154404241d38686306458c893100621c3c60941bd803605d20c3c54302dd05d608781751e5a02120bac97d02dd043e087899e82df02142aa822b010a01444ce410f8aaa02160b7822b02ea043c2a18084823b3bbc08e8eb8810b02140b7cbe3009e05ec5ec4085845605d4042810f821e00640e4805717ee10b41fe8c08810b02145ba85d303362c5c00981870e861d5c0b78c051dee07e20b7c1f502dd061e1a1870d0e3a061c60287e50c8a302a0c3caa71245021660381ef03a6070c0de870d010a2f8c72e801b030d0216042800b03362c5c71d801b03f3207c5fb41d383a607762a98be283a70214005892702422c5a080c04f020107461c38d3901b634ea0dfc07f05ee2c9a0d8c171197901c602b8f92806b00d40388ad2834705c4633403d807a107c01d807517c1061e02e8bf6830b004c5b0411b8956046c6c0417d8e7e0d2c0b5c36d0d3d025e25680971bda0dcc725409786ea025a05ec43b0179059625880a2826f0f04664412f825e15440b983b70b262cf2097c551004205ac09781330582099c0e1824118661e840b2412f8aa20ee409b8551025e336c0f9843b000207e209bc26704820b040e18137019e32e43d08c3282d70ee40b541738f72337a0b5cad3006e247c806875882cb278c65c41638772006c3a187570d4a0da41e2415f83ba0c72017c02f034500d601a8186828f09c40ef413581822cda087cbd500a22f62080c6e11789031e2aa81de805700ac06340e38cba073434d816a80131b8400440e1830a06ea066c02d02ed032e37b879702be058c2c4818f048e16e451481f2813b04d42978527049e007c129816503623dd42b5402b810a00dc065802b162d01ee6f183b500f6332404e83b9197902763168511085e1f0c0e18cc70872027203dc07b199a033415882b90201033603d8ccd01c6331c066870d1472070c0df40cd8eae36646bc80cd197901ee25882bb1c161f243ab8d9907320ed41db8cbd13e603346634005998e01ec05e8cc50086331c03d80bd198a00141b18cb0800b331c03d853d017a33141a0820b199e0adc09c8215000a01bc7e58c2c817b0384051407b887210ec666817d00f631a40e480bd0dea35bc0df8111056204061258cb0817b006c21c843b199a01ec63480bd12a1028e1dc801b199e040405187510e7a0d3c21c817d0876))) (q (q (ReplayFast.packedGroup 6 0x1b9c37687110d62180c0f889c30f5a02a401d831680670f0400d81cd00661fc404186bd02d500ce00683c10016006c01986ad0f2e1d0c6b8834a806700cc172403b839a00ec38687051e6e1e4c4b38588807707344918209008202bc3528e7b0f2e270c2c44033839a0f0400d803b1d7600cc18b858903da1e6201dc3c1003600de35e817c80670f0400d8033069600dc01d86d0806f006c1e08033069600dc01dcd710e1900de318863300360f04019834b06f6073449180370aa2116201bc40b0d16136c0a68e7b0116270c3d3878b03420dac278403384260f0400d873f0e8a1d0c6b7819112461b4417f817113861e7438881a103e100360e683c100360d3c7ce873f0e8a1d0c35e8ebb032205c405581a10329002e006802b000e0034010827f00a200cc01d8fd30f2e002c050403380a22fc41e0859300890036019800d000e05c41078345006e015401d803517be043c01e81630e1a1b441588e0680ab00dc0068171041e175c00d8f510e1e10e419081de806f00340038171041e175c0108cb717ca00ec7e9816d18de15440b9403382e2003410780eb016e077a006c62d006600342ed83eb050204f2006c01b08460aec00681cd07821b44383870d0e0a1b0c35f87430f2601f404080830c8e0d2c1a786ad1b92162420484db06f6197410984430ee21dbc70885a30c061cdc4b385bd07c200dc0f78090801b00cc010800d02e200ac65b400d80aa013c006405580a215540108c6f094a00e607b81f2806700e40038021057600cc5f889ff0da2014438687430c8e01164c38b1480670aec0b8801b004200ec1aa8e6d013607840e181cd18fa00cc65b403984fe0aec0b880390da21c143c986ad0cba02b40f9403982e2008405f40338a8606740b3401180220382010c033008a008401c85db0096072400c8dca808b008413f817100ca00e401d899e807305c4010827f0042176c0198c69052601940d8807502da08140b4851b0a3e3f4c1d78034806700842a48044804300840198055009e3e4c00384d908720e7c2508095197a0e1c01c4055804200cc7c98007105614f402a839f09b211cc07484a10872073c2ba81d104bd01560198021012a06c201cc53d006600840748575201500ce0108095009200ac0038ceb18ee14f4074857500e233da015c107038100860078171203e174c02880210aa206ac04a8b4906fa0504683836509423bbc0198436804302547a940158262001a007c555001b003c0068015009600ac01c8551167a0084160813f0292070c00d8c3315a600dc7b3403980560054025800f068a003404c81de8057003c1be8031002e001c354874502b60d3200ac00d001e1544003822b0392136404984391baa27d41b68f56801f003400a804b001e1554060802b03e610b4779402b80622442007c00f089a39e200ac015001d00a60ef8ad302be00dc71440158a86207a007cef3001b08ac00640078456003c003800d80920142005c1cd0782044c2c4837903b5001e003800f00560d0c00685d70052005400d8039001602944648c8f19161c0c1d186ab005a3e1c59682f7183d00e6007819d0052003c01280c28067182c02a4015801a003c01480070066005401583430fca066c0a28d1b169a345c0168013011203ba019c81f190500a600380290a8615046414029801a175c003800f0056150c0d6867519160e8c084802d03c21ebc5964015865e0036003800f005608ac0068015192a00e401980571a4224f4014883b12fe04b40b7818480af00ac007800d002a001c64a803300ae04546a440578036000c35d81cd07823d9c7788c53056201bc25f82ce806700cc0168bb316c200844bf4039800e00542a18c94802b003c003803900550036003800f0056003400a8039856e04747768b2d005a018a00ac007001e00ac64a85d3130e25f45b08d21005a0e8a006cd3b000e322c08e800e800f003c21180070072091c00682b1056a0adc00a874b1a9e015c0688d3a802b06cc0ac834311920054046400d8072091c120800f000e00ac02f81b31192108c04d802d00d22d5c02b800c80d3007c0348cdd1a3d01a61a1810b029634d40628d3880bf00e4120800f0366001c00c802b0686026c016805f0276007c03683531a42052c69d405f86a62d8201cc419001e00e4034804300be001c15b874b00ae34ea034c05f001e001c00c822b0ba610641a980e70e9620ec6a486f702060f043a18d3b069e12fc75a405f8832003c01c81b31192056415a8441011900e600781b3068600640e4841905e20d4c6ca82b104ca2be46288d4f002b07540924007801e00ac2168007031e06240c581e104ca0c8c56f863f005a2d7a003c00f036610b400a8247000e006408b806b18a10056007842d00560c8c00c81c902ba1bdc73883fd16bd003e015800f01be00e40bc400f802a00ac02f800f00ee012c076806880ef00ec1c9807700fe31bc08781cd056e08dc7784077839203b4107868d098e0fd47a781f3085a06ea007c02b00be005400782770a9201a42a8803b0172330a034c3430416083a007c02b00be00ec00a822b00d218b403d842d001e00a42a7893d0352032405f82b71df601e415b81cd0cba038c4d98077043a3c2c4bc407b80d23bcc15b803b00363bc40e680be80d300ec1c9810f041e2b4c072868d064210e40348f51017d) (ReplayFast.packedGroup 5 0x83c0f98701078e077c1da800b0482002412381c900a6023406b8ad307b6379c1588a4b001d002e003800900060c8c02e833f0e020e2c73c83b5078e2a6421c81df03e6082c107800b011a39340da81c900a5002e1918701078e077c73c8439076a0e2c01f833f037e035c56983db072e1d4437987850bd2186423c85a4801303fc001c007004e0024001800d00ba009c2a08143041e002c05a8015166e3e4c0098079029200ba00ac05d004e0034001800b016a15040a1820f0aa2005456989bf026a07a40194015804e0524001400b829201fa001c05d001a000c005820f030602cc0aa400b8006002c7c9805d001a02d4634400b80060034005805d002a2c9c05a8b34802b017400a400f80ba060a001c00b001a01740ef8003041e069c5938c69002619840074015802600c400740038016003402e833f04be04d4105805d03be009c19f81e51456000c6658121024a2b4a001c01303be15440188cdf0632000c35481cd07760ac435d87590052020c1cc806b02522bc2007c11b03bd00360e4801900ba04d400685d501aa003c2a88be3005a372a007cccb0062372a006c00d02b2002c02e81df026a003c0468019002a060c00e8ccb17ce00c43498f57087209042918dd4803b00642a8812117c600b404d80ef056e3324067820e802b01740ef81c9004e0cfc043812503e62b4c0fd820102be029c058808f01ea033c05d820f124a036c6f8400f839200642a0802700ba09cc016803117c6021c06a81f307ea3e4a006c1c900ba15040a1820f0032058456989bf1cda009c02d8a2a8017001c02e8cdb0aa2331a003c00b000e00340078171203d002e0b88007013e00342a880070042337c0058cc2801b09fc003805112fa1544003800f004234340058cf2800f0034010827f0056001c0ab8ceb01ee012467f8c77004233ec03886f9078233dc3cc80f3035a1974680400d801a0074665400d804200dc7c98007073e00e40ab8023097e005407d857901f23804187807f0aa6064c0064023807200dc7c9800701260e7c2508021107600f40278cc9004607f4667403d807200dc41d8f93000e024c2a98138807300dc7c98007073e12f410284731dca128401c803b809e05ec12f4039804233241068c2c806f00840b8803902e200dc2ca8c68806f00840b88cc9039a055c0d88075026e08140d284391b720c8425084bf199e07fc0eb403382e232e2006c1b315a5002e019800b0aa2003421f803b124600dc368403b839a0f0400d870d0e0a1afc3c98ebb01061ab42c489c30cbe288a01bc3c1003600dc17f8033001a10fc2a88555039a0f04005801b1d76020c10482db0256)) (q (ReplayFast.packedGroup 4 0x1c001800902e2077c00687bf04961534158800f197a331c634895d0145003e006824b05621efc2a687cd001205c400181df0baa0044007816302da012a007c1a317c20724481400d800605c40bf8007000600240b881f30016154466d81f3000616540dd81528017001c0ef8cbd017a331a004c009000617540b8800b197a2cdc00b859518d203540668be2801716540048171001a1544005836300e607cc21d8001001e2c9c63783c10155003e0078f511675003e2ea80590e8605b2006c00302fd002e00381710baa00240018cc11672331c1b1859519b206d4026816c8013007c0a4800913c601fa004c01f0292006406a85d5006a05da001c05d00060c8c1c58a9903e61c041da800b0a8200240068f93094a036c0f38c2d041e1bdc06b81430eae057c1cb81de801b001c004800b00ba000c1918019198e0e2c0ac80d500c217540bb8035013a053c0a3808c8013002c001832300ba0024634400b800603fc001805d001601fc0a7800c8017001c001838b15321c041da8541001601740ec85510646009c0e48cdf19b6003c00c814303be09c404680d70051003e0f9820f0cde19744db836706d6271c2c789d280170024001805d0e020f1c005800d800e0c8c0ef803f067e06d40df82710119002e02e800306460cfc1c58a990416) (q (ReplayFast.packedGroup 3 0x336c00280031de600240018001037600140a981f30a7e154412f81c90016010c0a18cdf041e0f0406581110b263cdc0cc400b8aa207240ef809701ba03f404684ab00cd00260028551001232e2000c003000a3bcc00d815303e60984291843900021daa002c00700123e4c6638003197a0034634800503be002c1dc80a303e60adc0cf4005801a31a401280091f26000c65e80d9185a003c0028cc8801f0ad40e68105021500160038004801b00247c98003197a00340ef800f056e0ad41078c2d019e0462007c007000632f40048f9303921cc4120800507e2072466481370216011c2d9400d800e331c0f580a28013) (ReplayFast.packedGroup 0 0x7030200ec00380050aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29604 : (runProg 6 (evenMask 217) (s29604,get4 s29604 0) p29604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h79 h85 h99 h110 h116 h119 h123
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have good : Claims4 f s29604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4018,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5671,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2038 48),(R Z7362 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2997⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z4378,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u123 Z1402 123),Z6348,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u48 Z2249 48),Z7521,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u123 Z3250 123)⟩,⟨⟨(R Z591 u10 10),Z4733,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1576 32),Z6738,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R Z7704 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3514⟩,⟨⟨(R u51 Z956 51),Z5314,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1843 u52 52),Z7081,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2750,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1242 96),Z5745,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z7403,Z2079,Z2079⟩,(R Z3078 u52 52)⟩,⟨⟨(R u79 Z346 79),Z4450,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1444 96),Z6424,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z7551,Z2295,Z2295⟩,Z3322⟩,⟨⟨(R u79 Z658 79),Z4800,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1636 32),Z6786,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),(R Z7740 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3564⟩,⟨⟨(R u116 Z1022 116),Z5440,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1905,Z7129,Z1905,Z1905⟩,Z2785,Z3828⟩⟩,⟨⟨⟨Z148,Z4158,Z148,Z148⟩,⟨Z1307,Z5830,Z1307,Z1307⟩,⟨(R Z2158 u10 10),(R Z7440 u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3133⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4530,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1499,Z6552,Z1499,Z1499⟩,⟨Z2340,Z7590,Z2340,Z2340⟩,Z3380⟩,⟨⟨(R u79 Z769 79),Z4916,(R u79 Z769 79),(R u79 Z769 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6817,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7779 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3637⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5479,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1943 6),(R Z7169 u119 119),(R u6 Z1943 6),(R u6 Z1943 6)⟩,(R u116 Z2878 116),Z3866⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4314,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u74 Z1353 74),(R Z6016 u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2204,Z7482,Z2204,Z2204⟩,Z3181⟩,⟨⟨Z512,Z4634,Z512,Z512⟩,⟨(R u32 Z1532 32),Z6604,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),Z7624,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3445⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5096,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1762,(R Z6855 u99 99),Z1762,Z1762⟩,⟨(R u116 Z2672 116),(R Z7845 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3699⟩,⟨⟨Z1148,Z5534,Z1148,Z1148⟩,⟨Z1994,Z7322,Z1994,Z1994⟩,Z2959,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1209 32),Z5704,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z7367 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 Z3032 123)⟩,⟨⟨Z307,Z4392,Z307,Z307⟩,⟨(R u123 Z1406 123),(R Z6368 u99 99),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2261 48),(R Z7527 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z606 74),Z4738,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1599 96),Z6743,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2460 48),(R Z7714 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3521⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5418,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u116 Z1858 116),(R Z7091 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R (R Z2757 u50 50) u53 53),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1250,Z5749,Z1250,Z1250⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7412,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨(R u6 Z357 6),Z4470,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1452 96),Z6448,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2309,(R Z7561 u119 119),Z2309,Z2309⟩,Z3327⟩,⟨⟨Z671,Z4875,Z671,Z671⟩,⟨(R u96 Z1643 96),Z6795,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2508 113),Z7753,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨(R u116 Z1028 116),Z5456,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1917,(R Z7137 u99 99),Z1917,Z1917⟩,(R u51 Z2794 51),Z3832⟩⟩,⟨⟨⟨Z161,Z4176,Z161,Z161⟩,⟨Z1325,Z5849,Z1325,Z1325⟩,⟨(R u74 Z2166 74),(R Z7453 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3139⟩,⟨⟨(R u74 Z499 74),Z4546,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1508,(R Z6571 u99 99),Z1508,Z1508⟩,⟨(R Z2344 u110 110),(R Z7600 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3392⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4956,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨Z1730,(R Z6835 u119 119),Z1730,Z1730⟩,⟨(R u113 Z2555 113),(R Z7790 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z5487,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1962,(R Z7298 u99 99),Z1962,Z1962⟩,(R u123 (R u113 Z2921 113) 123),Z3871⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4326,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1371,Z6160,Z1371,Z1371⟩,⟨(R u123 Z2218 123),(R Z7492 u99 99),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3191⟩,⟨⟨(R (R Z533 u9 9) u15 15),Z4650,(R (R Z533 u9 9) u15 15),(R (R Z533 u9 9) u15 15)⟩,⟨(R u96 Z1547 96),Z6644,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),Z7631,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3452⟩,⟨⟨Z927,Z5109,Z927,Z927⟩,⟨Z1772,(R Z6874 u119 119),Z1772,Z1772⟩,(R u116 (R Z2676 u115 115) 116),Z3706⟩,⟨⟨(R u21 Z1160 21),Z5558,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2001,Z7331,Z2001,Z2001⟩,(R (R Z2970 u50 50) u57 57),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,⟨(R u32 Z1219 32),Z5723,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z7382,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u123 (R Z3047 u115 115) 123)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4410,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨(R u32 Z1420 32),Z6384,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R (R Z7535 u99 99) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4758,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z6764,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2466 48),Z7726,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3536⟩,⟨⟨Z992,Z5432,Z992,Z992⟩,⟨(R Z1866 u99 99),Z7099,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2774,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4110,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5792,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u73 73),Z7416,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3109⟩,⟨⟨Z385,Z4494,Z385,Z385⟩,⟨Z1466,Z6508,Z1466,Z1466⟩,⟨Z2315,(R Z7579 u99 99),Z2315,Z2315⟩,Z3335⟩,⟨⟨(R u79 Z761 79),Z4906,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u96 Z1648 96),(R Z6802 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2516 113),(R Z7765 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨(R u116 Z1034 116),Z5461,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1922,(R Z7142 u99 99),Z1922,Z1922⟩,(R u51 Z2804 51),Z3849⟩⟩,⟨⟨⟨Z179,Z4258,Z179,Z179⟩,⟨Z1338,Z5870,Z1338,Z1338⟩,⟨Z2176,(R Z7458 u99 99),Z2176,Z2176⟩,Z3153⟩,⟨⟨(R u74 Z503 74),Z4578,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1516 u85 85),(R (R Z6585 u99 99) u119 119),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2350 48),Z7605,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4961,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z6843,Z1749,Z1749⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7802,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3661⟩,⟨⟨Z1134,Z5493,Z1134,Z1134⟩,⟨(R (R Z1975 u70 70) u110 110),Z7304,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,(R u123 (R u113 Z2930 113) 123),Z3876⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4346,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u123 Z1390 123),Z6261,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2228,(R Z7497 u119 119),Z2228,Z2228⟩,(R Z3207 u110 110)⟩,⟨⟨(R u79 Z545 79),Z4698,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1557 96),Z6688,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2427 u15 15),Z7692,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3458⟩,⟨⟨Z933,Z5138,Z933,Z933⟩,⟨Z1783,Z6882,Z1783,Z1783⟩,(R u116 Z2680 116),Z3715⟩,⟨⟨Z1173,Z5582,Z1173,Z1173⟩,⟨(R (R Z2024 u99 99) u119 119),Z7348,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z2985,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4066,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u96 Z1235 96),Z5731,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z7394 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3052⟩,⟨⟨(R u79 Z335 79),Z4434,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1430 32),Z6400,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),Z7541,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3317⟩,⟨⟨(R u79 Z648 79),Z4762,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1607 96),(R Z6775 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2473 112),(R Z7734 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3557⟩,⟨⟨Z1017,Z5436,Z1017,Z1017⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7119 u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2781,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1301 u73 73),Z5809,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2136,Z7434,Z2136,Z2136⟩,(R Z3128 u57 57)⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4514,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1485,(R Z6520 u119 119),Z1485,Z1485⟩,⟨Z2334,(R Z7584 u119 119),Z2334,Z2334⟩,Z3352⟩,⟨⟨(R u79 Z765 79),Z4911,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u96 Z1654 96),Z6811,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2520 113),(R Z7773 u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3619⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5473,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u6 Z1931 6),(R Z7154 u119 119),(R u6 Z1931 6),(R u6 Z1931 6)⟩,Z2840,Z3860⟩⟩,⟨⟨⟨Z184,Z4282,Z184,Z184⟩,⟨(R u74 Z1343 74),(R Z5993 u99 99),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2183 u110 110),(R Z7470 u119 119),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3157⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4610,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1520 32),(R Z6592 u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),Z7613,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3433⟩,⟨⟨Z883,Z5089,Z883,Z883⟩,⟨Z1757,(R Z6849 u99 99),Z1757,Z1757⟩,⟨(R u116 Z2668 116),(R Z7823 u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3670⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5502,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1989,(R Z7311 u99 99),Z1989,Z1989⟩,(R u113 Z2937 113),Z3882⟩⟩,⟨⟨⟨(R u6 Z266 6),Z4362,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨Z1397,(R Z6313 u99 99),Z1397,Z1397⟩,⟨Z2242,Z7514,Z2242,Z2242⟩,(R Z3234 u59 59)⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨(R u96 Z1561 96),(R Z6700 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 (R u79 Z2431 79) 112),(R Z7698 u99 99),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3496⟩,⟨⟨(R u51 Z943 51),Z5146,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1818,Z7069,Z1818,Z1818⟩,(R (R Z2731 u85 85) u119 119),Z3733⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5607,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7355,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z2993,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4022,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1201,Z5679,Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R Z7363 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2998⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z4382,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1403,Z6349,Z1403,Z1403⟩,⟨(R u48 Z2253 48),(R Z7522 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u123 Z3256 123)⟩,⟨⟨(R u74 Z593 74),Z4735,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1577 32),(R Z6739 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 (R u79 Z2436 79) 112),Z7705,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3515⟩,⟨⟨(R Z957 u17 17),Z5362,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1844 u52 52),Z7082,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2754,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1244 96),Z5746,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z7404,Z2083,Z2083⟩,(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨(R Z349 u67 67),Z4454,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1445 96),Z6432,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2301,(R Z7557 u119 119),Z2301,Z2301⟩,Z3323⟩,⟨⟨(R u79 Z659 79),Z4802,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1638 32),(R Z6789 u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2484 112),(R Z7744 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3566⟩,⟨⟨(R u116 Z1024 116),Z5442,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1907,Z7132,Z1907,Z1907⟩,Z2786,Z3829⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,⟨Z1309,Z5831,Z1309,Z1309⟩,⟨(R Z2159 u10 10),(R Z7444 u99 99),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3134⟩,⟨⟨(R u74 Z496 74),Z4534,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1502,(R Z6556 u119 119),Z1502,Z1502⟩,⟨Z2341,(R Z7593 u119 119),Z2341,Z2341⟩,Z3384⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4917,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6829,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7781 u99 99),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3639⟩,⟨⟨Z1095,Z5480,Z1095,Z1095⟩,⟨Z1951,Z7171,Z1951,Z1951⟩,(R u116 Z2879 116),Z3868⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4318,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1355,Z6020,Z1355,Z1355⟩,⟨(R Z2210 u59 59),(R Z7483 u119 119),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3182⟩,⟨⟨Z521,Z4638,Z521,Z521⟩,⟨(R u32 Z1534 32),(R Z6616 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,Z7626,Z2401,Z2401⟩,Z3446⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5098,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1763,Z6858,Z1763,Z1763⟩,⟨(R u116 Z2673 116),Z7847,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3701⟩,⟨⟨(R u21 Z1149 21),Z5538,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1996,(R Z7323 u99 99),Z1996,Z1996⟩,Z2962,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1210 32),Z5706,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z7369 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u123 Z3035 123)⟩,⟨⟨Z310,Z4394,Z310,Z310⟩,⟨Z1407,Z6372,Z1407,Z1407⟩,⟨(R u112 Z2269 112),(R Z7531 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z616 u80 80),Z4740,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1600 96),(R Z6744 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),Z7717,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3522⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5423,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u116 Z1860 116),Z7096,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z2759 u50 50) u53 53),Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4094,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z5750,Z1254,Z1254⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7413,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u6 Z365 6),Z4478,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u96 Z1456 96),(R Z6497 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z7563 u119 119),Z2312,Z2312⟩,Z3328⟩,⟨⟨(R Z694 u10 10),Z4900,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1644 96),Z6796,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2509 113),(R Z7759 u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨Z1029,Z5457,Z1029,Z1029⟩,⟨Z1918,(R Z7138 u99 99),Z1918,Z1918⟩,Z2795,Z3842⟩⟩,⟨⟨⟨Z164,Z4178,Z164,Z164⟩,⟨(R Z1333 u10 10),Z5859,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2170,(R Z7454 u99 99),Z2170,Z2170⟩,Z3145⟩,⟨⟨(R u74 Z500 74),Z4550,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1511,(R Z6572 u99 99),Z1511,Z1511⟩,⟨(R Z2345 u110 110),(R (R Z7601 u99 99) u119 119),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3394⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4957,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6836,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2556 113),(R (R Z7791 u99 99) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩,⟨⟨(R u21 Z1102 21),Z5490,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1971 u110 110),Z7300,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u113 Z2924 113),Z3872⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4330,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1374,Z6237,Z1374,Z1374⟩,⟨Z2219,Z7493,Z2219,Z2219⟩,Z3193⟩,⟨⟨(R Z536 u9 9),Z4662,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1548 96),Z6652,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),(R Z7688 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3454⟩,⟨⟨Z930,Z5111,Z930,Z930⟩,⟨(R u51 Z1773 51),Z6875,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u116 (R Z2677 u115 115) 116),Z3708⟩,⟨⟨(R u21 Z1161 21),Z5564,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2002,Z7343,Z2002,Z2002⟩,(R (R Z2971 u50 50) u57 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4058,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z7388 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨(R u79 Z328 79),Z4414,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1424 32),(R Z6385 u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2279 112),(R Z7536 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z4759,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1604 79) 96),Z6766,(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R u48 Z2467 48),(R Z7727 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3540⟩,⟨⟨(R Z1014 u52 52),Z5433,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1871,Z7102,Z1871,Z1871⟩,Z2775,Z3810⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5794,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u73 73),(R Z7419 u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3115⟩,⟨⟨Z386,Z4498,Z386,Z386⟩,⟨Z1473,Z6516,Z1473,Z1473⟩,⟨Z2318,Z7580,Z2318,Z2318⟩,Z3337⟩,⟨⟨(R u79 Z762 79),Z4907,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u96 Z1649 96),Z6803,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2517 113),(R Z7769 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨(R u116 Z1035 116),Z5462,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1923,(R Z7144 u99 99),Z1923,Z1923⟩,(R u51 Z2805 51),Z3854⟩⟩,⟨⟨⟨Z180,Z4270,Z180,Z180⟩,⟨(R u74 Z1339 74),Z5871,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2177 74),(R Z7460 u99 99),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3154⟩,⟨⟨(R u74 Z504 74),Z4582,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1517 u85 85),(R (R Z6588 u99 99) u119 119),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2351 48),(R Z7608 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3424⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5001,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R Z6844 u119 119),Z1750,Z1750⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7809,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3665⟩,⟨⟨Z1139,Z5497,Z1139,Z1139⟩,⟨(R (R Z1976 u70 70) u110 110),Z7306,(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,(R u123 (R u113 Z2933 113) 123),Z3878⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4350,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1394,(R Z6280 u119 119),Z1394,Z1394⟩,⟨(R u123 Z2231 123),Z7500,(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R Z3208 u110 110)⟩,⟨⟨Z548,Z4710,Z548,Z548⟩,⟨(R u96 Z1558 96),(R Z6689 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),(R Z7693 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3488⟩,⟨⟨Z934,Z5140,Z934,Z934⟩,⟨(R u51 Z1784 51),Z7058,(R u51 Z1784 51),(R u51 Z1784 51)⟩,(R u113 Z2712 113),Z3716⟩,⟨⟨Z1180,Z5586,Z1180,Z1180⟩,⟨(R Z2025 u99 99),(R Z7349 u119 119),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2988,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4068,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u96 Z1236 96),Z5736,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z7398,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨Z336,Z4438,Z336,Z336⟩,⟨(R u32 Z1431 32),(R Z6413 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),(R Z7542 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3318⟩,⟨⟨Z652,Z4763,Z652,Z652⟩,⟨(R u96 (R u79 Z1608 79) 96),Z6778,(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u112 Z2474 112),(R Z7736 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3559⟩,⟨⟨Z1018,Z5437,Z1018,Z1018⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7120,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2782,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1304 u73 73),Z5813,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨Z2144,(R Z7435 u99 99),Z2144,Z2144⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4518,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u21 Z1486 21),Z6524,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2336,Z7587,Z2336,Z2336⟩,Z3372⟩,⟨⟨(R u79 Z766 79),Z4912,(R u79 Z766 79),(R u79 Z766 79)⟩,⟨(R u96 Z1656 96),Z6813,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7775 u99 99),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3620⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5476,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u6 Z1934 6),(R Z7163 u119 119),(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R Z2861 u52 52),Z3861⟩⟩,⟨⟨⟨Z185,Z4290,Z185,Z185⟩,⟨(R u74 Z1347 74),(R Z5995 u99 99),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2189,Z7473,Z2189,Z2189⟩,Z3158⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4614,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1522 32),(R Z6597 u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),(R Z7614 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3434⟩,⟨⟨Z894,Z5091,Z894,Z894⟩,⟨Z1758,(R Z6851 u99 99),Z1758,Z1758⟩,⟨(R u116 Z2669 116),(R Z7827 u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3680⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5504,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1990,Z7313,Z1990,Z1990⟩,(R u113 Z2939 113),Z3883⟩⟩,⟨⟨⟨(R u6 Z267 6),Z4366,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u123 Z1399 123),(R Z6315 u99 99),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R u48 Z2243 48),Z7515,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3235⟩,⟨⟨(R Z587 u10 10),Z4722,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1572,Z6708,Z1572,Z1572⟩,⟨(R u112 Z2432 112),(R Z7700 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3500⟩,⟨⟨(R u51 Z946 51),Z5164,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1820,Z7072,Z1820,Z1820⟩,Z2734,Z3735⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5624,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2030,Z7357,Z2030,Z2030⟩,Z2994,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4026,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1203 32),Z5692,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),(R Z7365 u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u123 Z3026 123)⟩,⟨⟨Z300,Z4386,Z300,Z300⟩,⟨(R u123 Z1404 123),Z6352,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2254 48),Z7524,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3261 u119 119)⟩,⟨⟨Z600,Z4736,Z600,Z600⟩,⟨(R u32 Z1579 32),Z6740,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7707,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3517⟩,⟨⟨Z967,Z5414,Z967,Z967⟩,⟨(R u116 Z1856 116),(R Z7086 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z2755 u50 50) u53 53),Z3759⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4082,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1245 96),Z5747,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z7407 u119 119),Z2084,Z2084⟩,(R u123 Z3081 123)⟩,⟨⟨Z353,Z4458,Z353,Z353⟩,⟨(R u96 Z1450 96),(R Z6436 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,Z7558,Z2302,Z2302⟩,Z3325⟩,⟨⟨(R u79 Z660 79),Z4818,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1639 32),Z6792,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),Z7747,(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩,Z3572⟩,⟨⟨(R u116 Z1025 116),Z5453,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1911,(R Z7133 u119 119),Z1911,Z1911⟩,(R u51 Z2792 51),Z3830⟩⟩,⟨⟨⟨Z159,Z4166,Z159,Z159⟩,⟨Z1312,Z5833,Z1312,Z1312⟩,⟨(R Z2162 u10 10),(R Z7449 u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3135⟩,⟨⟨(R u74 Z497 74),Z4538,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1504,Z6568,Z1504,Z1504⟩,⟨(R Z2342 u110 110),(R Z7597 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3385⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4920,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨Z1712,(R Z6830 u99 99),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z7787 u99 99) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨(R u21 Z1099 21),Z5484,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1953,Z7294,Z1953,Z1953⟩,(R u116 Z2885 116),Z3869⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4320,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1360,(R Z6133 u99 99),Z1360,Z1360⟩,⟨(R Z2212 u59 59),(R Z7485 u119 119),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3184⟩,⟨⟨Z522,Z4642,Z522,Z522⟩,⟨(R u32 Z1535 32),Z6636,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R Z7627 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3447⟩,⟨⟨Z920,Z5105,Z920,Z920⟩,⟨Z1770,(R Z6859 u119 119),Z1770,Z1770⟩,⟨(R u116 Z2674 116),(R Z7850 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3703⟩,⟨⟨(R u21 Z1152 21),Z5540,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1998,Z7327,Z1998,Z1998⟩,Z2965,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4046,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),Z5707,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z7373 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 Z3044 123)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4398,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,⟨(R u32 Z1414 32),Z6376,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),(R Z7532 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z4754,Z618,Z618⟩,⟨(R u96 (R u79 Z1601 79) 96),Z6745,(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u48 Z2463 48),(R Z7723 u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3524⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5427,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1863 116),Z7097,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2768,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4098,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1255,Z5751,Z1255,Z1255⟩,⟨Z2110,(R Z7414 u99 99),Z2110,Z2110⟩,Z3105⟩,⟨⟨(R u6 Z366 6),Z4482,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u96 Z1457 96),(R Z6499 u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,Z7565,Z2313,Z2313⟩,Z3331⟩,⟨⟨(R u74 Z703 74),Z4903,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1645 96),(R Z6797 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2510 113),Z7760,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R u116 Z1030 116),Z5459,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1919,(R Z7140 u99 99),Z1919,Z1919⟩,Z2796,Z3847⟩⟩,⟨⟨⟨Z165,Z4182,Z165,Z165⟩,⟨Z1335,Z5864,Z1335,Z1335⟩,⟨(R u74 Z2171 74),(R Z7456 u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3147⟩,⟨⟨(R u74 Z501 74),Z4558,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1513 u85 85),(R Z6573 u99 99),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R Z2346 u110 110),(R Z7602 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4958,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6839 u99 99),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2557 113),(R (R Z7793 u99 99) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z5491,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R (R Z1972 u70 70) u110 110),Z7302,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,(R u113 Z2927 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4334,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1385 u59 59),Z6243,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u123 Z2225 123),Z7494,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3202⟩,⟨⟨(R (R Z538 u9 9) u15 15),Z4682,(R (R Z538 u9 9) u15 15),(R (R Z538 u9 9) u15 15)⟩,⟨(R u96 Z1549 96),(R Z6676 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),Z7689,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3455⟩,⟨⟨Z931,Z5114,Z931,Z931⟩,⟨(R u51 Z1775 51),(R Z6878 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u116 (R Z2678 u115 115) 116),Z3710⟩,⟨⟨(R u21 Z1163 21),Z5579,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2007,(R Z7344 u99 99),Z2007,Z2007⟩,Z2978,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1229 96),Z5728,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z7389,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z329,Z4418,Z329,Z329⟩,⟨(R u32 Z1425 32),(R Z6388 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),(R Z7538 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u79 Z646 79),Z4760,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1605 96),Z6768,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2469 48),(R Z7729 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3553⟩,⟨⟨(R Z1015 u52 52),Z5434,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1873,(R Z7103 u119 119),Z1873,Z1873⟩,Z2776,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5801,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u73 73),Z7420,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3121⟩,⟨⟨Z389,Z4510,Z389,Z389⟩,⟨(R u21 Z1483 21),(R Z6517 u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2319,Z7581,Z2319,Z2319⟩,Z3339⟩,⟨⟨(R u79 Z763 79),Z4908,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R u96 Z1651 96),Z6807,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2518 113),(R Z7771 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩,⟨⟨Z1036,Z5463,Z1036,Z1036⟩,⟨Z1924,Z7147,Z1924,Z1924⟩,(R u51 Z2806 51),Z3858⟩⟩,⟨⟨⟨Z181,Z4274,Z181,Z181⟩,⟨(R u74 Z1341 74),Z5872,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2178 74),(R Z7464 u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3155⟩,⟨⟨(R u74 Z505 74),Z4602,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1518 u85 85),(R Z6589 u99 99),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2352 48),Z7609,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5053,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z6847,Z1755,Z1755⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7812 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3666⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5499,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1977,Z7307,Z1977,Z1977⟩,(R u123 (R u113 Z2934 113) 123),Z3880⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4354,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u123 Z1395 123),Z6284,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u123 Z2234 123),Z7512,(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u79 Z557 79),Z4714,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1559 96),(R Z6691 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),Z7696,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3491⟩,⟨⟨Z936,Z5142,Z936,Z936⟩,⟨(R u51 Z1785 51),(R Z7059 u99 99),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u113 Z2713 113),Z3718⟩,⟨⟨Z1191,Z5597,Z1191,Z1191⟩,⟨(R (R Z2026 u99 99) u119 119),Z7352,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,Z2989,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1238 96),Z5737,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z7400,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3075 u59 59)⟩,⟨⟨(R u79 Z340 79),Z4442,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1432 32),(R Z6415 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),Z7545,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3319⟩,⟨⟨Z653,Z4764,Z653,Z653⟩,⟨(R u32 Z1630 32),Z6783,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2475 112),(R (R Z7737 u99 99) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3560⟩,⟨⟨(R u116 Z1019 116),Z5438,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1899,(R Z7124 u119 119),Z1899,Z1899⟩,Z2783,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1305 u73 73),Z5815,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z2150,Z7436,Z2150,Z2150⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4522,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1489,Z6532,Z1489,Z1489⟩,⟨Z2338,(R Z7588 u99 99),Z2338,Z2338⟩,Z3375⟩,⟨⟨(R u79 Z767 79),Z4913,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6814 u119 119),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7777 u99 99),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3632⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5477,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1937 6),Z7164,(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R Z2865 u52 52),Z3862⟩⟩,⟨⟨⟨Z186,Z4298,Z186,Z186⟩,⟨(R u74 Z1350 74),(R Z5996 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2193,(R Z7479 u119 119),Z2193,Z2193⟩,Z3163⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4618,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1523 32),(R Z6599 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),Z7617,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3436⟩,⟨⟨(R Z904 u17 17),Z5092,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1759,(R (R Z6852 u99 99) u119 119),Z1759,Z1759⟩,⟨(R u116 Z2670 116),(R Z7829 u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3684⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5505,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1992,(R Z7316 u119 119),Z1992,Z1992⟩,Z2946,Z3884⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z4370,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1400,Z6332,Z1400,Z1400⟩,⟨(R u48 Z2247 48),Z7517,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z588 u10 10),Z4730,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1573 32),Z6732,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R (R Z7701 u99 99) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3505⟩,⟨⟨(R u51 Z954 51),Z5189,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1822,(R Z7073 u99 99),Z1822,Z1822⟩,Z2748,Z3739⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5649,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2032 48),(R Z7358 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2995,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1206 32),Z5701,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z7366 u99 99) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u123 Z3031 123)⟩,⟨⟨Z306,Z4390,Z306,Z306⟩,⟨(R u123 Z1405 123),(R Z6365 u99 99),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2259 48),Z7526,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3264⟩,⟨⟨(R u74 Z605 74),Z4737,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1581 32),Z6741,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2456 48),(R Z7708 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3519⟩,⟨⟨(R Z984 u115 115),Z5417,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1857,Z7090,Z1857,Z1857⟩,(R (R Z2756 u50 50) u53 53),Z3760⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4086,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1247 96),Z5748,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7410,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨(R u6 Z354 6),Z4466,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1451 96),Z6440,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2307,Z7560,Z2307,Z2307⟩,Z3326⟩,⟨⟨(R Z669 u73 73),Z4848,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),Z6793,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2507 113),(R Z7750 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z1027,Z5455,Z1027,Z1027⟩,⟨Z1912,Z7136,Z1912,Z1912⟩,(R u51 Z2793 51),Z3831⟩⟩,⟨⟨⟨Z160,Z4168,Z160,Z160⟩,⟨Z1316,Z5837,Z1316,Z1316⟩,⟨Z2164,Z7452,Z2164,Z2164⟩,Z3137⟩,⟨⟨(R u74 Z498 74),Z4542,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1505,(R Z6569 u99 99),Z1505,Z1505⟩,⟨(R Z2343 u110 110),(R Z7598 u99 99),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3388⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4953,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨Z1723,Z6832,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z7788 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩,⟨⟨(R u21 Z1100 21),Z5486,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1956,Z7296,Z1956,Z1956⟩,(R Z2890 u119 119),Z3870⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4322,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1363,(R Z6156 u119 119),Z1363,Z1363⟩,⟨(R Z2214 u59 59),Z7491,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3189⟩,⟨⟨Z532,Z4646,Z532,Z532⟩,⟨(R u96 Z1546 96),(R Z6640 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R Z7629 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3451⟩,⟨⟨Z923,Z5107,Z923,Z923⟩,⟨(R u51 Z1771 51),Z6868,(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u116 (R Z2675 u115 115) 116),Z3704⟩,⟨⟨(R u21 Z1159 21),Z5541,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1999,(R Z7328 u119 119),Z1999,Z1999⟩,(R (R Z2967 u50 50) u57 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4050,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1216 32),Z5721,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z7374,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u123 (R Z3046 u115 115) 123)⟩,⟨⟨(R Z323 u5 5),Z4406,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1419 32),Z6381,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z7534 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z628,Z4757,Z628,Z628⟩,⟨(R u96 Z1602 96),Z6747,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2464 48),Z7724,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3525⟩,⟨⟨Z989,Z5430,Z989,Z989⟩,⟨(R u116 Z1864 116),(R Z7098 u99 99),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2770,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5785,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2115,Z7415,Z2115,Z2115⟩,Z3108⟩,⟨⟨Z378,Z4486,Z378,Z378⟩,⟨(R u96 Z1458 96),(R Z6500 u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,Z7578,Z2314,Z2314⟩,Z3333⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z4905,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u96 Z1647 96),Z6799,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2515 113),Z7762,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨(R u116 Z1031 116),Z5460,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1920,(R (R Z7141 u99 99) u119 119),Z1920,Z1920⟩,Z2797,Z3848⟩⟩,⟨⟨⟨Z178,Z4254,Z178,Z178⟩,⟨(R u74 Z1336 74),Z5865,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2172 74),(R (R Z7457 u99 99) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3152⟩,⟨⟨(R u74 Z502 74),Z4566,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1514 u85 85),(R Z6584 u99 99),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2349 48),(R Z7604 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4960,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6840,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R Z7795 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3658⟩,⟨⟨(R u6 Z1114 6),Z5492,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R (R Z1974 u70 70) u110 110),(R Z7303 u119 119),(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,(R u113 Z2928 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4338,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R Z6257 u99 99),Z1388,Z1388⟩,⟨(R u123 Z2227 123),Z7496,(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u79 Z544 79),Z4686,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1556 96),Z6680,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),Z7690,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3456⟩,⟨⟨Z932,Z5137,Z932,Z932⟩,⟨(R u51 Z1782 51),(R Z6880 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u116 (R Z2679 u115 115) 116),Z3712⟩,⟨⟨(R u21 Z1164 21),Z5580,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2018,Z7345,Z2018,Z2018⟩,Z2984,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1232 96),Z5730,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z7392 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨(R u79 Z334 79),Z4430,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1426 32),Z6392,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),Z7539,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u79 Z647 79),Z4761,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u79 Z1606 79) 96),(R Z6770 u99 99),(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u48 Z2471 48),(R Z7733 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3555⟩,⟨⟨Z1016,Z5435,Z1016,Z1016⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7104,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2780,Z3816⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1281,Z5807,Z1281,Z1281⟩,⟨(R Z2135 u73 73),Z7422,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z398,Z4512,Z398,Z398⟩,⟨(R u21 Z1484 21),(R Z6519 u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2332,Z7583,Z2332,Z2332⟩,Z3351⟩,⟨⟨(R u79 Z764 79),Z4910,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u96 Z1652 96),(R Z6809 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2519 113),(R (R Z7772 u99 99) u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩,⟨⟨(R u21 Z1044 21),Z5471,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,(R Z7148 u119 119),Z1930,Z1930⟩,Z2807,Z3859⟩⟩,⟨⟨⟨Z182,Z4278,Z182,Z182⟩,⟨Z1342,Z5980,Z1342,Z1342⟩,⟨(R u74 Z2182 74),Z7467,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3156⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4606,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1519,(R Z6591 u99 99),Z1519,Z1519⟩,⟨(R u48 Z2359 48),Z7611,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5056,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z6848 u99 99),Z1756,Z1756⟩,⟨(R (R (R u51 Z2600 51) u52 52) u59 59),(R Z7814 u119 119),(R (R (R u51 Z2600 51) u52 52) u59 59),(R (R (R u51 Z2600 51) u52 52) u59 59)⟩,Z3668⟩,⟨⟨(R Z1143 u85 85),Z5501,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1981,Z7309,Z1981,Z1981⟩,(R u113 Z2936 113),Z3881⟩⟩,⟨⟨⟨(R u6 Z265 6),Z4358,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R u123 Z1396 123),Z6308,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2237 u99 99),(R Z7513 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3211⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4718,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1560 96),(R Z6692 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R Z7697 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3495⟩,⟨⟨Z941,Z5144,Z941,Z941⟩,⟨(R Z1787 u33 33),(R Z7064 u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2724 113),Z3719⟩,⟨⟨(R Z1195 u85 85),Z5606,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z7353 u99 99),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z2991,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4074,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1241 96),Z5743,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z7402 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨(R u79 Z341 79),Z4446,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1440 96),(R Z6416 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2292,(R Z7548 u119 119),Z2292,Z2292⟩,Z3321⟩,⟨⟨Z654,Z4767,Z654,Z654⟩,⟨(R u32 Z1634 32),(R Z6784 u99 99),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2481 112),(R Z7738 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3561⟩,⟨⟨Z1021,Z5439,Z1021,Z1021⟩,⟨Z1900,(R Z7128 u99 99),Z1900,Z1900⟩,Z2784,Z3827⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,⟨(R Z1306 u73 73),Z5816,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2153,Z7439,Z2153,Z2153⟩,Z3132⟩,⟨⟨(R Z404 u80 80),Z4526,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1498,(R Z6536 u99 99),Z1498,Z1498⟩,⟨Z2339,Z7589,Z2339,Z2339⟩,Z3378⟩,⟨⟨(R u79 Z768 79),Z4915,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6815,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7778 u99 99) u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3635⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5478,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1942 6),(R Z7167 u119 119),(R u6 Z1942 6),(R u6 Z1942 6)⟩,(R Z2866 u52 52),Z3863⟩⟩,⟨⟨⟨Z187,Z4302,Z187,Z187⟩,⟨(R u74 Z1352 74),Z6012,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2202,Z7480,Z2202,Z2202⟩,Z3176⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4630,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1530 32),(R Z6600 u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2363 48),(R Z7623 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3437⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5094,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1761,(R Z6853 u99 99),Z1761,Z1761⟩,⟨(R u116 Z2671 116),Z7831,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3697⟩,⟨⟨(R Z1147 u70 70),Z5508,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1993,Z7321,Z1993,Z1993⟩,Z2958,Z3885⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z4374,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u123 Z1401 123),(R Z6336 u119 119),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u48 Z2248 48),(R Z7518 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u123 Z3249 123)⟩,⟨⟨Z590,Z4732,Z590,Z590⟩,⟨(R u32 Z1574 32),Z6735,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z7702 u99 99),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3510⟩,⟨⟨(R u51 Z955 51),Z5192,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1839 u52 52),(R Z7078 u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2749,Z3756⟩,⟨⟨(R Z1199 u119 119),Z5662,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2035 48),Z7361,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2996,Z4014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29604 ok29604)
