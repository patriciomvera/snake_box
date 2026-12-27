import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23623 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9150296708473952649232) (lf 548869) (lf 548869)) (node (lf 11879653521) (lf 8781289767206029213708) (lf 11879653521) (lf 11879653521)) (lf 135804116164759) (lf 1720445434923499614)) (node (node (lf 44531361898505) (lf 9371657643955939688476) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091061) (lf 945853787812806670) (lf 16980091061) (lf 16980091061)) (lf 14832803997) (lf 3178789)) (node (node (lf 1286173) (lf 7527055302971760164908) (lf 1286173) (lf 1286173)) (node (lf 120410282221707) (lf 108862657576996) (lf 120410282221707) (lf 120410282221707)) (lf 16712016041) (lf 3375457)) (node (node (lf 101716168335497) (lf 97867541782564) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 115462009143366) (lf 5436465169) (lf 5436465169)) (lf 68727329169461) (lf 1116976278525206552))) (node (node (node (lf 110512261177481) (lf 9298113855443775946768) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702859460787) (lf 945853787678588940) (lf 134702859460787) (lf 134702859460787)) (lf 5973385241) (lf 2105597)) (node (node (lf 1728659) (lf 8855355975473992138780) (lf 1728659) (lf 1728659)) (node (lf 1564833) (lf 8560235084195285319694) (lf 1564833) (lf 1564833)) (lf 14967070879) (lf 3506477)) (node (node (lf 999903581619609742) (lf 9298077846437966217268) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12249124504285802504204) (lf 8560235096289913225252) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16980517101) (lf 3309929)) (node (node (lf 7315234829) (lf 141302814883944) (lf 7315234829) (lf 7315234829)) (node (lf 16174948497) (lf 130855977467986) (lf 16174948497) (lf 16174948497)) (lf 69827109511223) (lf 1134993975838007326))) (node (node (node (lf 9887797121270329483268) (lf 7895918115857467949080) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015642841255) (lf 7453376395475658784780) (lf 105015642841255) (lf 105015642841255)) (lf 6241869907) (lf 3449251)) (node (node (lf 116560313417874) (lf 8043555122140730982430) (lf 116560313417874) (lf 116560313417874)) (node (lf 1468220762355195970) (lf 108861718052886) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 106390194915959185433296928) (lf 3211591)) (node (node (lf 1315079681447600132) (lf 9298113889528636407886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 61029271330891) (lf 8560235097389424853030) (lf 61029271330891) (lf 61029271330891)) (lf 1648386740367253582) (lf 3211639)) (node (node (lf 7449468967) (lf 2048161) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610195) (lf 8707773038774536716358) (lf 64327403610195) (lf 64327403610195)) (lf 66528440295481) (lf 1080963973643788342))) (node (node (node (lf 43433863667727) (lf 8043708241229526974488) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 9076842996352382992396) (lf 3825639449) (lf 3825639449)) (lf 1810525) (lf 3227927)) (node (node (lf 963870386419859607) (lf 7896107270340352737310) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 128107668906183) (lf 9076707893861119770646) (lf 128107668906183) (lf 128107668906183)) (lf 2007277) (lf 3539277)) (node (node (lf 1384489) (lf 10805673996) (lf 1384489) (lf 1384489)) (node (lf 131406606491851) (lf 137452242485318) (lf 131406606491851) (lf 131406606491851)) (lf 111225898279995991998988336) (lf 3473789)) (node (node (lf 1071961176664227982) (lf 11946491912) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 47834326425623) (lf 68727329366109) (lf 7526956208386795044880)))) (node (node (node (node (lf 872488965) (lf 9150359758868735950864) (lf 872488965) (lf 872488965)) (node (lf 12215287987) (lf 8781325796003048243212) (lf 12215287987) (lf 12215287987)) (lf 8191327264458147414166) (lf 140204578824415)) (node (node (lf 97316511015053) (lf 7895981168451274506268) (lf 97316511015053) (lf 97316511015053)) (node (lf 1135011022027194524) (lf 108861181181966) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 6376087639) (lf 3211559)) (node (node (lf 14832345229) (lf 9150395803058917769260) (lf 14832345229) (lf 14832345229)) (node (lf 113263389532298) (lf 129753378816036) (lf 113263389532298) (lf 113263389532298)) (lf 132506789159081) (lf 3490145)) (node (node (lf 101716168319113) (lf 17248321572) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965257) (lf 134153707094086) (lf 7583965257) (lf 7583965257)) (lf 139104933028053) (lf 918820090991370268))) (node (node (node (lf 109962438246537) (lf 6346382606463792283672) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685058213) (lf 1098976175009464332) (lf 12685058213) (lf 12685058213)) (lf 14564384981) (lf 3187075)) (node (node (lf 12147957907) (lf 8043744272225569259548) (lf 12147957907) (lf 12147957907)) (node (lf 1548449) (lf 9076870019049658892302) (lf 1548449) (lf 1548449)) (lf 17114587343) (lf 3424565)) (node (node (lf 270365) (lf 9298086853637220974644) (lf 270365) (lf 270365)) (node (lf 121509793849485) (lf 1126015366570065956) (lf 121509793849485) (lf 121509793849485)) (lf 139104396091565) (lf 3211631)) (node (node (lf 130304007577741) (lf 13556596769) (lf 130304007577741) (lf 130304007577741)) (node (lf 1522263958689046594) (lf 129757942218856) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1684412239320891446) (lf 918828887084392492))) (node (node (node (lf 112710479093899) (lf 9297870665461944008728) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968418983) (lf 8781541968785162420236) (lf 135801968418983) (lf 135801968418983)) (lf 12765570287955625001034) (lf 3178761)) (node (node (lf 47830836387863) (lf 7379508364282998194206) (lf 47830836387863) (lf 47830836387863)) (node (lf 13826064583) (lf 129752439291926) (lf 13826064583) (lf 13826064583)) (lf 1826977) (lf 3342663)) (node (node (lf 12148121765) (lf 9298276037806919712880) (lf 12148121765) (lf 12148121765)) (node (lf 61029271330831) (lf 13557448778) (lf 61029271330831) (lf 61029271330831)) (lf 140203907735759) (lf 3342711)) (node (node (lf 97318524477583) (lf 137454524047464) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531287651155116117) (lf 9076743949046417866822) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 136905775456473) (lf 1117004865827602499))) (node (node (node (lf 1216014783430770703) (lf 6420178592157042720796) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639157) (lf 82472901722126) (lf 12416639157) (lf 12416639157)) (lf 6241820749) (lf 3424537)) (node (node (lf 10330573028833030774792) (lf 8043699237328807100446) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 972891882211819656) (lf 1126035156840136726) (lf 972891882211819656) (lf 972891882211819656)) (lf 1908841) (lf 3195219)) (node (node (lf 26940786663433) (lf 137449759145996) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 1071967773934862410) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107217) (lf 3383707)) (node (node (lf 7583703087) (lf 1062947377721999368) (lf 7583703087) (lf 7583703087)) (lf 103367511432038939215151126) (lf 139105067245805) (lf 7379400270195359711248)))) (node (node (node (node (lf 13745036271621) (lf 8855247882485865283600) (lf 13745036271621) (lf 13745036271621)) (node (lf 1482805) (lf 90169349013516) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (node (lf 114908697043081) (lf 7527055294175667142684) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819226783) (lf 129751902421006) (lf 12819226783) (lf 12819226783)) (lf 8523604055) (lf 3326247)) (node (node (lf 2080563215) (lf 9150539918246993887276) (lf 2080563215) (lf 2080563215)) (node (lf 59928820162635) (lf 16778559524) (lf 59928820162635) (lf 59928820162635)) (lf 68727060930637) (lf 3195235)) (node (node (lf 8560118009301034107016) (lf 1107976778603741222) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448521) (lf 127556905664586) (lf 14027448521) (lf 14027448521)) (lf 136905641074869) (lf 810734798842003486))) (node (node (node (lf 13624254603) (lf 6346391613663047041048) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 111060070252556) (lf 65424633159703) (lf 65424633159703)) (lf 14564368585) (lf 3252619)) (node (node (lf 14295670931) (lf 9371927859933582409756) (lf 14295670931) (lf 14295670931)) (node (lf 9445588753034933305504) (lf 7453223278585886048278) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 778329) (lf 3350935)) (node (node (lf 1319069) (lf 9298239976024551850036) (lf 1319069) (lf 1319069)) (node (lf 1062970472298815690) (lf 111061815083046) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 15906480301) (lf 3342703)) (node (node (lf 1062952877965025444) (lf 14094180434) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 118211795902611) (lf 130857722298476) (lf 118211795902611) (lf 118211795902611)) (lf 136905775308983) (lf 900815587818102830))) (node (node (node (lf 918820095555379338) (lf 7527046284777389129752) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968320663) (lf 8560199054298754662412) (lf 135801968320663) (lf 135801968320663)) (lf 122610245066955) (lf 3260687)) (node (node (lf 1252047979033116695) (lf 8855247890182446678046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 57729796874311) (lf 7453376400973216923670) (lf 57729796874311) (lf 57729796874311)) (lf 1777873) (lf 3162443)) (node (node (lf 161631296618535) (lf 16778535041) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912858300615) (lf 15973367918) (lf 114912858300615) (lf 114912858300615)) (lf 139654084813006) (lf 3449251)) (node (node (lf 131404458746023) (lf 801717708612796424) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443416787) (lf 1126035160061362246) (lf 16443416787) (lf 16443416787)) (lf 9445854496202495295672) (lf 1117009263874179139))) (node (node (node (lf 783713206245908618) (lf 7526983236581629083676) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622761) (lf 7305649321597894688782) (lf 12416622761) (lf 12416622761)) (lf 6241755165) (lf 3244315)) (node (node (lf 119307280507017) (lf 9371873817837565493278) (lf 119307280507017) (lf 119307280507017)) (node (lf 1044953874766045320) (lf 7748380198661611896868) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1621361844068098120) (lf 3342675)) (node (node (lf 57728185999369) (lf 945844441963970574) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781587041621250719886) (lf 1062964972726616146) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9445818464107210014896) (lf 3506559)) (node (node (lf 7583703081) (lf 115457848393736) (lf 7583703081) (lf 7583703081)) (lf 119311441748119) (lf 139105067180221) (lf 8043483056850111528976)))) (node (node (node (node (lf 40133852274697) (lf 8043681215233716191248) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622771) (lf 91268860657676) (lf 12416622771) (lf 12416622771)) (lf 8120901719) (lf 1056893)) (node (node (lf 7674638256168252850312) (lf 8043600157037493141532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1441222253261226016) (lf 16778379278) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 8523603999) (lf 3244331)) (node (node (lf 105014031999119) (lf 8855337974269622157364) (lf 105014031999119) (lf 105014031999119)) (node (lf 59928551710733) (lf 8781541981979301953572) (lf 59928551710733) (lf 59928551710733)) (lf 1639378441600868428) (lf 3342691)) (node (node (lf 3288702989) (lf 1458305) (lf 3288702989) (lf 3288702989)) (node (lf 16174948557) (lf 135253487173706) (lf 16174948557) (lf 16174948557)) (lf 16443416757) (lf 963857187447791646))) (node (node (node (lf 24740957921293) (lf 7379409281792660979736) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957911) (lf 130851279847436) (lf 101717107957911) (lf 101717107957911)) (lf 14564270233) (lf 3318163)) (node (node (lf 14295670941) (lf 8043537107742221467678) (lf 14295670941) (lf 14295670941)) (node (lf 1630279) (lf 945853788349677590) (lf 1630279) (lf 1630279)) (lf 1056861) (lf 3473729)) (node (node (lf 24741763391493) (lf 9150539923744552026166) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535523139599) (lf 130853024677926) (lf 44535523139599) (lf 44535523139599)) (lf 69826572574799) (lf 3506545)) (node (node (lf 1433647) (lf 17248878696) (lf 1433647) (lf 1433647)) (node (lf 117661972979858) (lf 135255903092846) (lf 117661972979858) (lf 117661972979858)) (lf 136356019486902) (lf 1080959575597277230))) (node (node (node (lf 1171471) (lf 8043564126041450856472) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1126010966912876556) (lf 3825655861) (lf 3825655861)) (lf 999920078253867210) (lf 3440913)) (node (node (lf 118209782210711) (lf 7822239229252087496734) (lf 118209782210711) (lf 118209782210711)) (node (lf 99135754527527676485877768) (lf 9076689879462610255894) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2900034) (lf 3342667)) (node (node (lf 100067236446375) (lf 747686058225090572) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858267791) (lf 909835988325974086) (lf 114912858267791) (lf 114912858267791)) (lf 139654017433774) (lf 3375485)) (node (node (lf 1071961176731410598) (lf 78074452492296) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 48934106587159) (lf 9076870068527682142312) (lf 48934106587159) (lf 48934106587159)) (lf 139654890217690) (lf 1135039055815114819))) (node (node (node (lf 927837191354310794) (lf 8043492070646436053020) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622825) (lf 91268994875406) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 3473693)) (node (node (lf 6107160605) (lf 9150566932148176764958) (lf 6107160605) (lf 6107160605)) (node (lf 1486237360156401730) (lf 945853789289201700) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 16712081641) (lf 3359063)) (node (node (lf 92919941079177) (lf 10805755926) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1071986465632534636) (lf 1712209) (lf 1712209)) (lf 2007157) (lf 954842291477438480)) (node (node (lf 11879702673) (lf 135249057988616) (lf 11879702673) (lf 11879702673)) (lf 135804653068499) (lf 9445872510601273245884) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 17314627588) (lf 6420241635954756255760) (lf 17314627588) (lf 17314627588)) (node (lf 16174686377) (lf 801723206439452684) (lf 16174686377) (lf 16174686377)) (lf 122609976533143) (lf 1720445434923434078)) (node (node (lf 82209907429036952849072140) (lf 8043537106642709839900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 1044932979615137806) (lf 12684992669) (lf 12684992669)) (lf 16980353229) (lf 3309861)) (node (node (lf 6241361933) (lf 7527082324569524437036) (lf 6241361933) (lf 6241361933)) (node (lf 120410416439435) (lf 111061680865316) (lf 120410416439435) (lf 120410416439435)) (lf 15638012073) (lf 3408225)) (node (node (lf 128105521160359) (lf 11006148641) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448841) (lf 127556637229126) (lf 5436448841) (lf 5436448841)) (lf 1675407239156768852) (lf 711654507528044572))) (node (node (node (lf 110512261243017) (lf 9150666003643397701648) (lf 110512261243017) (lf 110512261243017)) (node (lf 12148170917) (lf 1044932979480920076) (lf 12148170917) (lf 12148170917)) (lf 8120901705) (lf 2105593)) (node (node (lf 12013723795) (lf 9371864809538799108124) (lf 12013723795) (lf 12013723795)) (node (lf 2105535) (lf 8707809036785230168078) (lf 2105535) (lf 2105535)) (lf 14967038159) (lf 3359023)) (node (node (lf 8191210140627843072142) (lf 7822347327737772490804) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130306155323595) (lf 8707809048879858073636) (lf 130306155323595) (lf 130306155323595)) (lf 16175177933) (lf 3342697)) (node (node (lf 59926403915789) (lf 13288128545) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855378520966094717072) (lf 134154512400466) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 66528440148023) (lf 1144001175226966046))) (node (node (node (lf 9887797121271134789636) (lf 8043492068447412797464) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015642841239) (lf 7748524300655548481548) (lf 105015642841239) (lf 105015642841239)) (lf 52232909905995) (lf 3482023)) (node (node (lf 116560313417880) (lf 7379481342685233922078) (lf 116560313417880) (lf 116560313417880)) (node (lf 1468220762757849154) (lf 111060741341206) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1827037) (lf 3227975)) (node (node (lf 99517413531813) (lf 9298276019115222040654) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197556239) (lf 8781596026274342125606) (lf 61028197556239) (lf 61028197556239)) (lf 1648386740367253550) (lf 3252619)) (node (node (lf 7449468943) (lf 2048129) (lf 7449468943) (lf 7449468943)) (node (lf 64327672045651) (lf 1126010970805190726) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955258445950812216) (lf 1080973869248479299))) (node (node (node (lf 1215997190170869775) (lf 9371873814539030609944) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639541) (lf 9076861010750892507148) (lf 8120639541) (lf 8120639541)) (lf 6241869909) (lf 3277079)) (node (node (lf 963870386419851410) (lf 8043681222930297585694) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 128106595147913) (lf 8781695096670051434518) (lf 128106595147913) (lf 128106595147913)) (lf 1941669) (lf 3359055)) (node (node (lf 31338833174565) (lf 9396297740) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717199) (lf 945866984368259146) (lf 131405532717199) (lf 131405532717199)) (lf 111225898279995991730552880) (lf 3506557)) (node (node (lf 1450033) (lf 909824990391123976) (lf 1450033) (lf 1450033)) (lf 65426781003799) (lf 1711438235534524524) (lf 5829873768000938803216)))) (node (node (node (node (lf 2483101701) (lf 9371720687753653223440) (lf 2483101701) (lf 2483101701)) (node (lf 100067639189650) (lf 9076473701182937939980) (lf 100067639189650) (lf 100067639189650)) (lf 9076798002144061571222) (lf 140204578824383)) (node (node (lf 114908697059469) (lf 8043555121041219354652) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292335) (lf 111060204470286) (lf 12819292335) (lf 12819292335)) (lf 6376087631) (lf 3227943)) (node (node (lf 14832607389) (lf 9297969755648862617644) (lf 14832607389) (lf 14832607389)) (node (lf 119860459298954) (lf 130852890460196) (lf 119860459298954) (lf 119860459298954)) (lf 136904835670185) (lf 3514795)) (node (node (lf 128104984289417) (lf 11140382753) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436416017) (lf 135253218738246) (lf 5436416017) (lf 5436416017)) (lf 139104933028021) (lf 981870486714081308))) (node (node (node (lf 109962438312073) (lf 7526974227183351070744) (lf 109962438312073) (lf 109962438312073)) (node (lf 9002857885867424759972) (lf 1107983374264221708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564384969) (lf 3195139)) (node (node (lf 14295441555) (lf 8855419025868775440412) (lf 14295441555) (lf 14295441555)) (node (lf 1515697) (lf 801730903692050454) (lf 1515697) (lf 1515697)) (lf 14966972575) (lf 3473717)) (node (node (lf 270361) (lf 8855392017465150701620) (lf 270361) (lf 270361)) (node (lf 130305886871693) (lf 1126035157779660836) (lf 130305886871693) (lf 130305886871693)) (lf 132507057627309) (lf 3244399)) (node (node (lf 103915460010125) (lf 13557309514) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157712302146) (lf 130857453863016) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1684415537855774774) (lf 981879282807103532))) (node (node (node (lf 112711552835723) (lf 9371657641756916432920) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418967) (lf 9002902897670079692812) (lf 135801968418967) (lf 135801968418967)) (lf 121510733439179) (lf 3244301)) (node (node (lf 1252030385236410391) (lf 7527082316872943042590) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 14362935495) (lf 130851950936086) (lf 14362935495) (lf 14362935495)) (lf 1810649) (lf 3375433)) (node (node (lf 98967590600869) (lf 88520082333708) (lf 98967590600869) (lf 98967590600869)) (node (lf 100949364644900102929465414) (lf 14094319698) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735727) (lf 3375481)) (node (node (lf 131403519221927) (lf 137454792482924) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564368595) (lf 8707908146763358076998) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812360920) (lf 1135019264605519939))) (node (node (node (lf 87420906365067) (lf 6641539521041959993372) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639145) (lf 8781325797102559870990) (lf 12416639145) (lf 12416639145)) (lf 8389369941) (lf 3490073)) (node (node (lf 10268893321) (lf 7896134291938117009438) (lf 10268893321) (lf 10268893321)) (node (lf 1044949476249747592) (lf 801732004143218724) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 66528037642313) (lf 3227987)) (node (node (lf 31338833174537) (lf 747686058359308302) (lf 31338833174537) (lf 31338833174537)) (node (lf 131406606491791) (lf 1107996570953891914) (lf 131406606491791) (lf 131406606491791)) (lf 132507192107185) (lf 3408255)) (node (node (lf 3288702993) (lf 1098976174741028872) (lf 3288702993) (lf 3288702993)) (lf 103367511432038939215052822) (lf 139105067245789) (lf 7526974222785304559632)))) (node (node (node (node (lf 22541129293829) (lf 9150395787665754980368) (lf 22541129293829) (lf 22541129293829)) (node (lf 169328549208100) (lf 7305649320498383061004) (lf 169328549208100) (lf 169328549208100)) (lf 1777753) (lf 9445881518900173848766)) (node (node (lf 114910844559497) (lf 7600842270470639566876) (lf 114910844559497) (lf 114910844559497)) (node (lf 17114325167) (lf 130851414065166) (lf 17114325167) (lf 17114325167)) (lf 6376054815) (lf 3506473)) (node (node (lf 6375596055) (lf 9298113870836938735660) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 7748524313849688014884) (lf 44535388921869) (lf 44535388921869)) (lf 68727060930605) (lf 3228003)) (node (node (lf 385069) (lf 137450094862374) (lf 385069) (lf 385069)) (node (lf 16174948559) (lf 129755928952906) (lf 16174948559) (lf 16174948559)) (lf 16980549845) (lf 918821190502998046))) (node (node (node (lf 13624270987) (lf 6420178589958019465240) (lf 13624270987) (lf 13624270987)) (node (lf 1396146674501730326) (lf 115458116829196) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16711885013) (lf 3260675)) (node (node (lf 12147990681) (lf 6641584558137745408030) (lf 12147990681) (lf 12147990681)) (node (lf 581699) (lf 91269531746326) (lf 581699) (lf 581699)) (lf 778321) (lf 3375425)) (node (node (lf 1319065) (lf 9298276004821570879540) (lf 1319065) (lf 1319065)) (node (lf 990906280989769868) (lf 115459861659686) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104127393965) (lf 3375473)) (node (node (lf 1062946280693858444) (lf 14093918290) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410819158163) (lf 134156257230956) (lf 120410819158163) (lf 120410819158163)) (lf 140204310192311) (lf 918829986596020270))) (node (node (node (lf 918828891648401546) (lf 6641611576436974796824) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925142) (lf 8707773006888699510796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 138003676356819) (lf 3293455)) (node (node (lf 118208171548823) (lf 9150395795362336374814) (lf 118208171548823) (lf 118208171548823)) (node (lf 57730333745223) (lf 8560181045397803286550) (lf 57730333745223) (lf 57730333745223)) (lf 1777825) (lf 3195211)) (node (node (lf 161631833489447) (lf 10805641224) (lf 161631833489447) (lf 161631833489447)) (node (lf 131405666967755) (lf 16376021108) (lf 131405666967755) (lf 131405666967755)) (lf 139654084812974) (lf 3539321)) (node (node (lf 131403384938639) (lf 76974940848136) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716114) (lf 8781596046065551425610) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140204713140443) (lf 1080983764853276739))) (node (node (node (lf 927828394321764490) (lf 7600770212876601507868) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622745) (lf 7453223274187839537166) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 3277083)) (node (node (lf 14563877001) (lf 8043735266125826129950) (lf 14563877001) (lf 14563877001)) (node (lf 1663051) (lf 11946721316) (lf 1663051) (lf 1663051)) (lf 1621361844068098088) (lf 3375445)) (node (node (lf 89464347826477860678582280) (lf 1071945231530573838) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125297806) (lf 137453047791698) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445818464107209818288) (lf 3539327)) (node (node (lf 7583703057) (lf 127552476479496) (lf 7583703057) (lf 7583703057)) (lf 135804250415303) (lf 9445872513900345131196) (lf 8855139796094808195088)))) (node (node (node (node (lf 40134926082057) (lf 7600977371862391160848) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025331) (lf 11946524684) (lf 134702591025331) (lf 134702591025331)) (lf 5973401625) (lf 1056889)) (node (node (lf 7674638256168252833928) (lf 8043681221830785957916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564861) (lf 7748524301755060109326) (lf 1564861) (lf 1564861)) (lf 14967070935) (lf 3309867)) (node (node (lf 855771900802154638) (lf 9298059832039456702516) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12249124504285802504266) (lf 1126008769500200996) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1639378441600868396) (lf 3178857)) (node (node (lf 7315267629) (lf 115460667613266) (lf 7315267629) (lf 7315267629)) (node (lf 14027432081) (lf 16778870858) (lf 14027432081) (lf 14027432081)) (lf 1135043461982617780) (lf 981871586225709086))) (node (node (node (lf 42333143965709) (lf 7526983234382605828120) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669491) (lf 134149814779916) (lf 135802102669491) (lf 135802102669491)) (lf 16711884953) (lf 3326211)) (node (node (lf 98966516727954) (lf 9150341752166807830558) (lf 98966516727954) (lf 98966516727954)) (node (lf 47834058006599) (lf 1044932980152008726) (lf 47834058006599) (lf 47834058006599)) (lf 1056857) (lf 3506497)) (node (node (lf 1315079681447624741) (lf 9298113876334496874550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 52232104534087) (lf 134151559610406) (lf 52232104534087) (lf 52232104534087)) (lf 69826572574767) (lf 3539313)) (node (node (lf 3288719399) (lf 15839010924) (lf 3288719399) (lf 3288719399)) (node (lf 119860996235410) (lf 16779165806) (lf 119860996235410) (lf 119860996235410)) (lf 139654554370230) (lf 1116988373153112110))) (node (node (node (lf 25840603766799) (lf 9371729699350954491928) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 8560235083095773691916) (lf 3825655833) (lf 3825655833)) (lf 1126021967399051474) (lf 3457297)) (node (node (lf 819742003801809042) (lf 8043600158137004769310) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12101532535098593320968) (lf 1126008768560676886) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1941737) (lf 3375437)) (node (node (lf 11678318759) (lf 97867340546060) (lf 11678318759) (lf 11678318759)) (node (lf 122609439695047) (lf 1044943977147334726) (lf 122609439695047) (lf 122609439695047)) (lf 1974385) (lf 3391869)) (node (node (lf 1071953480082833550) (lf 82472499068936) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 65427317907539) (lf 9076870070726705397868) (lf 65427317907539) (lf 65427317907539)) (lf 16913490138) (lf 1144046255204073539))) (node (node (node (lf 1187857) (lf 8855148809891132719132) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 8781397854696597929998) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 3490077)) (node (node (lf 745501) (lf 9298140884738121613342) (lf 745501) (lf 745501)) (node (lf 1486237360290619458) (lf 1062947379601047588) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 16175145161) (lf 3424599)) (node (node (lf 128104447402149) (lf 10067386390) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465229) (lf 137454926839918) (lf 5436465229) (lf 5436465229)) (lf 68727597867093) (lf 1116971880478695440)) (node (node (lf 16174686383) (lf 16778330120) (lf 16174686383) (lf 16174686383)) (lf 122609976631447) (lf 2089087) (lf 6641539514444890226704))))) (node (node (node (node (node (lf 1204363) (lf 7379472327789397770256) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 82472767504396) (lf 16174686353) (lf 16174686353)) (lf 135804116066455) (lf 140204578889967)) (node (node (lf 82209907429036952849072136) (lf 7379472334386467536924) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 1098976175143682062) (lf 16980091053) (lf 16980091053)) (lf 14832738461) (lf 3326245)) (node (node (lf 1279072873855819788) (lf 7600869300864496861228) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 119860593524939) (lf 115459727441956) (lf 119860593524939) (lf 119860593524939)) (lf 136905372803273) (lf 3440993)) (node (node (lf 128104447402121) (lf 11007172644) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 129755660517446) (lf 7583965261) (lf 7583965261)) (lf 1675407239156768820) (lf 774704902311346204))) (node (node (node (lf 92369178460297) (lf 9298275985030361579536) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443154611) (lf 1062947377990434828) (lf 16443154611) (lf 16443154611)) (lf 5973286937) (lf 2105585)) (node (node (lf 14161207443) (lf 8043708243428550230044) (lf 14161207443) (lf 14161207443)) (node (lf 1548473) (lf 8781695092272004923406) (lf 1548473) (lf 1548473)) (lf 17114587351) (lf 3375413)) (node (node (lf 1318945) (lf 8855364995867386429492) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 9002956954059747770404) (lf 114912724082829) (lf 114912724082829)) (lf 16175177901) (lf 3178861)) (node (node (lf 11068532859376786243596) (lf 13288874054) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 135254024044626) (lf 1728595) (lf 1728595)) (lf 1684415537923154006) (lf 1080956277062393896))) (node (node (node (lf 95117487743115) (lf 8855148807692109463576) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802505322675) (lf 8560181039900245147660) (lf 135802505322675) (lf 135802505322675)) (lf 6376087627) (lf 3514795)) (node (node (lf 1237015) (lf 7600842271570151194654) (lf 1237015) (lf 1237015)) (node (lf 118211393167559) (lf 115458787917846) (lf 118211393167559) (lf 118211393167559)) (lf 1827033) (lf 3260743)) (node (node (lf 11611218085) (lf 9150666041026793046100) (lf 11611218085) (lf 11611218085)) (node (lf 52232104501263) (lf 8781695105466144456742) (lf 52232104501263) (lf 52232104501263)) (lf 1648379043718479918) (lf 3277175)) (node (node (lf 61026049777679) (lf 2105594) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531274456747122770) (lf 8560235114981610897478) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 113643749955258445145505848) (lf 1117002666804314179))) (node (node (node (lf 1216014782356914191) (lf 6198817663272125448220) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825541145) (lf 9076870017950147264524) (lf 3825541145) (lf 3825541145)) (lf 6241869901) (lf 3293463)) (node (node (lf 1253401) (lf 9150485867354883948574) (lf 1253401) (lf 1253401)) (node (lf 128107132035209) (lf 9076861016248450646038) (lf 128107132035209) (lf 128107132035209)) (lf 2007205) (lf 3457359)) (node (node (lf 22542605918217) (lf 17248124940) (lf 22542605918217) (lf 22542605918217)) (node (lf 131406606491847) (lf 1044946176170590282) (lf 131406606491847) (lf 131406606491847)) (lf 111225898279994892218925104) (lf 3539325)) (node (node (lf 3288719401) (lf 945853787410153480) (lf 3288719401) (lf 3288719401)) (lf 65427317907479) (lf 1711438235534524508) (lf 6346382602065745772560)))) (node (node (node (node (lf 2483134469) (lf 7527055287578597376016) (lf 2483134469) (lf 2483134469)) (node (lf 12081062034) (lf 6125057699778824273932) (lf 12081062034) (lf 12081062034)) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (node (lf 97316511015049) (lf 9150359765465805717532) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292319) (lf 115458251046926) (lf 12819292319) (lf 12819292319)) (lf 8523604059) (lf 3260711)) (node (node (lf 990895282853224588) (lf 7600878308063751618604) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119860593516682) (lf 134151425392676) (lf 119860593516682) (lf 119860593516682)) (lf 1117024664621220008) (lf 3539297)) (node (node (lf 6789194545579406164104) (lf 11141390374) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965201) (lf 16778838086) (lf 7583965201) (lf 7583965201)) (lf 16712114389) (lf 774706001822973982))) (node (node (node (lf 900812294652559497) (lf 8043483061248158040088) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1499191) (lf 137450899996684) (lf 1499191) (lf 1499191)) (lf 16711885015) (lf 3219847)) (node (node (lf 12147990675) (lf 9150566931048665137180) (lf 12147990675) (lf 12147990675)) (node (lf 1515681) (lf 90170020102166) (lf 1515681) (lf 1515681)) (lf 17114587295) (lf 3359031)) (node (node (lf 270353) (lf 9298113875234985246772) (lf 270353) (lf 270353)) (node (lf 130306155323533) (lf 11946737702) (lf 130306155323533) (lf 130306155323533)) (lf 16980484301) (lf 3285391)) (node (node (lf 130304812884109) (lf 13557047370) (lf 130304812884109) (lf 130304812884109)) (node (lf 1522266157846519874) (lf 135255500439656) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 140204444672215) (lf 1080958476085649452))) (node (node (node (lf 112711552966797) (lf 6420223625954293252120) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 9076689873965052117004) (lf 105015642742935) (lf 105015642742935)) (lf 138003542139091) (lf 3211535)) (node (node (lf 1252047977422454807) (lf 7822230222052832739358) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 14362984647) (lf 135249997512726) (lf 14362984647) (lf 14362984647)) (lf 1810641) (lf 3457353)) (node (node (lf 1368103) (lf 88520216551438) (lf 1368103) (lf 1368103)) (node (lf 100948774286038799349235726) (lf 15570714728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507191861423) (lf 3408249)) (node (node (lf 131403519221903) (lf 137454926700654) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206611) (lf 8781695123058330501190) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812229816) (lf 1080977167783411779))) (node (node (node (lf 96216999387275) (lf 6715326497336932417564) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639129) (lf 801730903155179534) (lf 12416639129) (lf 12416639129)) (lf 6241820701) (lf 3522841)) (node (node (lf 12416393367) (lf 8043708244528061857822) (lf 12416393367) (lf 12416393367)) (node (lf 1044953874296258696) (lf 91270471270436) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 66528037642281) (lf 3277139)) (node (node (lf 57727112241161) (lf 9529729038) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 137452510920778) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074417) (lf 3441023)) (node (node (lf 7583703085) (lf 108860778528776) (lf 7583703085) (lf 7583703085)) (lf 119311441748167) (lf 139105067245757) (lf 7600761199080276983824)))) (node (node (node (node (lf 40133315338245) (lf 9297969740255699828752) (lf 40133315338245) (lf 40133315338245)) (node (lf 1387172460663054372) (lf 7748371178268217606156) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 5973401685) (lf 2105473)) (node (node (lf 6493974569610265067656) (lf 8043564128240474112028) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17114325151) (lf 134149948997646) (lf 17114325151) (lf 17114325151)) (lf 8523604047) (lf 3162411)) (node (node (lf 6375596047) (lf 9298276000423524368428) (lf 6375596047) (lf 6375596047)) (node (lf 59929625469003) (lf 8560181053094384680996) (lf 59929625469003) (lf 59929625469003)) (lf 62129722466349) (lf 3260771)) (node (node (lf 19998818348) (lf 1458209) (lf 19998818348) (lf 19998818348)) (node (lf 14027448465) (lf 130855440597066) (lf 14027448465) (lf 14027448465)) (lf 16980549813) (lf 927828389891956766))) (node (node (node (lf 111060205011083) (lf 6641539518842936737816) (lf 111060205011083) (lf 111060205011083)) (node (lf 1396180759429439510) (lf 127552744914956) (lf 1396180759429439510) (lf 1396180759429439510)) (lf 14564368537) (lf 3285391)) (node (node (lf 14295474329) (lf 7379454321087469649950) (lf 14295474329) (lf 14295474329)) (node (lf 614467) (lf 11946606614) (lf 614467) (lf 614467)) (lf 761945) (lf 3408193)) (node (node (lf 1319057) (lf 8855364996966898057270) (lf 1319057) (lf 1319057)) (node (lf 1062970472298815628) (lf 127554489745446) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1135039063399170220) (lf 3457393)) (node (node (lf 1062952877965025420) (lf 17248698450) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 120410953375891) (lf 16779149420) (lf 120410953375891) (lf 120410953375891)) (lf 139654621749462) (lf 963865983540813870))) (node (node (node (lf 918828892453707914) (lf 6715398552731947221016) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651826838) (lf 9002920912068589207564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 138003676356811) (lf 3375377)) (node (node (lf 118209782161559) (lf 9297969747952281223198) (lf 118209782161559) (lf 118209782161559)) (node (lf 57729259986953) (lf 8707754997987748134934) (lf 57729259986953) (lf 57729259986953)) (lf 1712289) (lf 3244363)) (node (node (lf 161631833538599) (lf 1071945231127920648) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912858300559) (lf 16510238838) (lf 114912858300559) (lf 114912858300559)) (lf 131957436039342) (lf 3187075)) (node (node (lf 131404458745999) (lf 7748263089678137262088) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 9076861044835752968266) (lf 1761367) (lf 1761367)) (lf 139654890217690) (lf 1117012562409111619))) (node (node (node (lf 927837190414786698) (lf 7822131141761518780444) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622837) (lf 7748371179367729233934) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 3391773)) (node (node (lf 7969822190145161576584) (lf 8043744273325080887326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 50033081294923) (lf 891810593760657444) (lf 50033081294923) (lf 50033081294923)) (lf 1621357445551554600) (lf 3391829)) (node (node (lf 97318121824421) (lf 1107974028549603342) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125265038) (lf 1062977067354521704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464106941382832) (lf 711647910458277904)) (node (node (lf 11879702701) (lf 129751499767816) (lf 11879702701) (lf 11879702701)) (lf 119311441649815) (lf 9445872513900345000124) (lf 9150287701274697891856)))) (node (node (node (node (lf 9740205152083120300036) (lf 9371864802941729341456) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915996995749) (lf 891810592150044684) (lf 103915996995749) (lf 103915996995749)) (lf 5973385289) (lf 1056881)) (node (node (lf 1237139) (lf 7896125283639350624284) (lf 1237139) (lf 1237139)) (node (lf 1564857) (lf 8560181040999756775438) (lf 1564857) (lf 1564857)) (lf 14967070927) (lf 3326251)) (node (node (lf 999887088878010510) (lf 7822338320538517733428) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12249052440094493458444) (lf 7748542328248197529636) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1639371844329504812) (lf 3211625)) (node (node (lf 3020201997) (lf 141301338488914) (lf 3020201997) (lf 3020201997)) (node (lf 16174948553) (lf 127557442535506) (lf 16174948553) (lf 16174948553)) (lf 2023543) (lf 1080950779504255006))) (node (node (node (lf 42334217707533) (lf 7600770210677578252312) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107859607) (lf 135249326424076) (lf 101717107859607) (lf 101717107859607)) (lf 1794139) (lf 3350935)) (node (node (lf 116558702772370) (lf 6641602572536254922782) (lf 116558702772370) (lf 116558702772370)) (node (lf 12027664488512367419458) (lf 1062947378661523478) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 729121) (lf 3522881)) (node (node (lf 1315075283132653572) (lf 9298276005921082507318) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 61028197556295) (lf 135251071254566) (lf 61028197556295) (lf 61028197556295)) (lf 62129856700463) (lf 3178869)) (node (node (lf 7449485359) (lf 16375881844) (lf 7449485359) (lf 7449485359)) (node (lf 119861130453138) (lf 16779214964) (lf 119861130453138) (lf 119861130453138)) (lf 66528440393833) (lf 1135002771931029550))) (node (node (node (lf 43432789811215) (lf 7600869289869380583448) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 8707809035685718540300) (lf 8120639543) (lf 8120639543)) (lf 1126021967399051466) (lf 3490065)) (node (node (lf 963857191877664914) (lf 9297978755151535980574) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 128107132035271) (lf 8707773012386257649686) (lf 128107132035271) (lf 128107132035271)) (lf 2007273) (lf 3457357)) (node (node (lf 12215189671) (lf 141299190693900) (lf 12215189671) (lf 12215189671)) (node (lf 131405532717255) (lf 1062958375656849478) (lf 131405532717255) (lf 131405532717255)) (lf 62129856946281) (lf 3416479)) (node (node (lf 1071961176731410574) (lf 90169080578056) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641470487) (lf 1126035162745716846) (lf 52232641470487) (lf 52232641470487)) (lf 17047707866) (lf 1144050653250650179))) (node (node (node (lf 9346855575561) (lf 9150296715071022415900) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 11946541070) (lf 12685058221) (lf 12685058221)) (lf 14832804045) (lf 3359007)) (node (node (lf 745503) (lf 9371927861033094037534) (lf 745503) (lf 745503)) (node (lf 120410416455883) (lf 1071954578855804964) (lf 120410416455883) (lf 120410416455883)) (lf 16175145129) (lf 3359067)) (node (node (lf 97318121824393) (lf 137449759227926) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465225) (lf 137455463710838) (lf 5436465225) (lf 5436465225)) (lf 68727597867061) (lf 1134986279256612880)) (node (node (lf 11879686313) (lf 78074720927756) (lf 11879686313) (lf 11879686313)) (lf 135804116164807) (lf 69826975227999) (lf 7526983229984559317008))))) (node (node (node (node (node (lf 1196170) (lf 7600833256674315042832) (lf 1196170) (lf 1196170)) (node (lf 8855234388183685070992) (lf 7305586270103599759372) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9076798002144061571270) (lf 140204578889919)) (node (node (lf 79724190736521) (lf 7527046286976412385308) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091037) (lf 137450900013070) (lf 16980091037) (lf 16980091037)) (lf 16980353181) (lf 3162407)) (node (node (lf 12684861581) (lf 7822230229749414133804) (lf 12684861581) (lf 12684861581)) (node (lf 981897982156300426) (lf 127554355527716) (lf 981897982156300426) (lf 981897982156300426)) (lf 136905372803241) (lf 3473761)) (node (node (lf 97318121808009) (lf 11006910500) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448785) (lf 130855172161606) (lf 5436448785) (lf 5436448785)) (lf 1675405039931916340) (lf 783712101566103580))) (node (node (node (lf 109961364504713) (lf 5829873772398985314328) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622757) (lf 1071954577245192204) (lf 12416622757) (lf 12416622757)) (lf 8120901657) (lf 3162371)) (node (node (lf 14161436819) (lf 8043735265026314502172) (lf 14161436819) (lf 14161436819)) (node (lf 1548465) (lf 9003083042754686468110) (lf 1548465) (lf 1548465)) (lf 14967038111) (lf 3391797)) (node (node (lf 270367) (lf 9150512901047276126260) (lf 270367) (lf 270367)) (node (lf 130306960629963) (lf 9076743930354720194596) (lf 130306960629963) (lf 130306960629963)) (lf 139104396091597) (lf 3244397)) (node (node (lf 97318390243469) (lf 13288611910) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 16778936402) (lf 50033618231379) (lf 50033618231379)) (lf 1684415537923153974) (lf 783720897659125804))) (node (node (node (lf 95118293049483) (lf 9150296712871999160344) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617327796375) (lf 8707754992490189996044) (lf 100617327796375) (lf 100617327796375)) (lf 6107586635) (lf 3547567)) (node (node (lf 30238650343447) (lf 8043564129339985739806) (lf 30238650343447) (lf 30238650343447)) (node (lf 117661570236615) (lf 127553416003606) (lf 117661570236615) (lf 117661570236615)) (lf 1827025) (lf 3293511)) (node (node (lf 12148088997) (lf 9298239993616737894484) (lf 12148088997) (lf 12148088997)) (node (lf 61028197523471) (lf 13289013318) (lf 61028197523471) (lf 61028197523471)) (lf 1648386740299874350) (lf 3309943)) (node (node (lf 11142328842871013425166) (lf 1108000967859552338) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1531287651155091538) (lf 9002956972751445442630) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 113643749955257345633878072) (lf 1080976068271767619))) (node (node (node (lf 1216014783430656015) (lf 6346391615862070296604) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639513) (lf 1126035156169048076) (lf 8120639513) (lf 8120639513)) (lf 8389369947) (lf 3326231)) (node (node (lf 84628054252200188107210760) (lf 7600977379558972555294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1044953874766045382) (lf 9076870023447705403414) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 134156258181284) (lf 3490127)) (node (node (lf 57727112241189) (lf 945844441829752844) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609439662223) (lf 1062960574680105034) (lf 122609439662223) (lf 122609439662223)) (lf 132507192107241) (lf 3359103)) (node (node (lf 3288719377) (lf 1044932979212484616) (lf 3288719377) (lf 3288719377)) (lf 65426780905495) (lf 1711438235534458972) (lf 6420169578360718196752)))) (node (node (node (node (lf 1122313) (lf 7822230214356251344912) (lf 1122313) (lf 1122313)) (node (lf 12215279762) (lf 801730903020961804) (lf 12215279762) (lf 12215279762)) (lf 9076798002144061472918) (lf 9445881521099733975230)) (node (node (lf 97316510998665) (lf 9371720694350722990108) (lf 97316510998665) (lf 97316510998665)) (node (lf 17114325175) (lf 127552879132686) (lf 17114325175) (lf 17114325175)) (lf 6376054863) (lf 3309863)) (node (node (lf 1302559) (lf 9371864818334892130348) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 135250937036836) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3162467)) (node (node (lf 8560118009301034123428) (lf 17248337958) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448525) (lf 115462277578826) (lf 14027448525) (lf 14027448525)) (lf 16712114357) (lf 783713201077731358))) (node (node (node (lf 9597722763) (lf 6198817661073102192664) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 108861046964236) (lf 65424767508519) (lf 65424767508519)) (lf 14564384921) (lf 3227907)) (node (node (lf 14295474323) (lf 9298140883638609985564) (lf 14295474323) (lf 14295474323)) (node (lf 1450145) (lf 7305649325995941199894) (lf 1450145) (lf 1450145)) (lf 778333) (lf 3424567)) (node (node (lf 1319071) (lf 9150666023434607001652) (lf 1319071) (lf 1319071)) (node (lf 130306960629901) (lf 108862791794726) (lf 130306960629901) (lf 130306960629901)) (lf 16980484269) (lf 3309935)) (node (node (lf 846773498580074636) (lf 14093533217) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410953392339) (lf 16779116648) (lf 120410953392339) (lf 120410953392339)) (lf 140204444672183) (lf 1135001672419401772))) (node (node (node (lf 774704907479523466) (lf 7600815246673852039192) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135802505322663) (lf 1126008767889588236) (lf 135802505322663) (lf 135802505322663)) (lf 138003542139083) (lf 3244303)) (node (node (lf 1252047979033067543) (lf 8043591150937750011934) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1646665) (lf 16778444822) (lf 1646665) (lf 1646665)) (lf 1810593) (lf 3490121)) (node (node (lf 30239724216359) (lf 1319041) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 15839150188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773255855) (lf 3424633)) (node (node (lf 105015105872015) (lf 137455463571574) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832804051) (lf 9076870049835984470086) (lf 14832804051) (lf 14832804051)) (lf 9445854497302006923448) (lf 1117005965339246659))) (node (node (node (lf 113811198713999) (lf 7379409283991684235292) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 90169483231246) (lf 16711622839) (lf 16711622839)) (lf 8389369933) (lf 3195163)) (node (node (lf 14563877015) (lf 9150512888952648220702) (lf 14563877015) (lf 14563877015)) (node (lf 8560262142083443769480) (lf 7305658340891777351716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66527500509225) (lf 3293523)) (node (node (lf 57727112224777) (lf 10805690382) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 1044950574217101394) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445818464107210014928) (lf 3473791)) (node (node (lf 3288670225) (lf 111059801817096) (lf 3288670225) (lf 3288670225)) (lf 135804250415315) (lf 139105067180253) (lf 7895909104260166680592)))) (node (node (node (node (lf 22541666230281) (lf 9150404794865009737744) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716973740197) (lf 801732002532605964) (lf 101716973740197) (lf 101716973740197)) (lf 5973401673) (lf 1056895)) (node (node (lf 7674638256168252850316) (lf 8043591149838238384156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1144019320927797406) (lf 135249460641806) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 6375989279) (lf 3195179)) (node (node (lf 10551960966121102950414) (lf 9297978767246163886132) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 51132458688525) (lf 8707755005684329529380) (lf 51132458688525) (lf 51132458688525)) (lf 68726792233005) (lf 3309923)) (node (node (lf 1417261) (lf 1458337) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 134153975529546) (lf 14027432137) (lf 14027432137)) (lf 139104664330421) (lf 954849988058832926))) (node (node (node (lf 1155085) (lf 6715326495137909162008) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 129751768203276) (lf 101717107957927) (lf 101717107957927)) (lf 16711885001) (lf 3293443)) (node (node (lf 14295670937) (lf 7822176178857304195102) (lf 14295670937) (lf 14295670937)) (node (lf 680003) (lf 909824991330648086) (lf 680003) (lf 680003)) (lf 761937) (lf 3440961)) (node (node (lf 1351717) (lf 9298086854736732602422) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 129753513033766) (lf 1695823) (lf 1695823)) (lf 1957999) (lf 3482023)) (node (node (lf 1062952877763625100) (lf 15570575464) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119861130461395) (lf 134156391448686) (lf 119861130461395) (lf 119861130461395)) (lf 139654621749430) (lf 981880382318731310))) (node (node (node (lf 918828892453732493) (lf 7600842268271616311320) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 9076707888363561631756) (lf 1515577) (lf 1515577)) (lf 138003407855819) (lf 3408145)) (node (node (lf 100615985488019) (lf 7527091324072197799966) (lf 100615985488019) (lf 100615985488019)) (node (lf 12101460473106039095304) (lf 8781541974282720559126) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9445732885817342951584) (lf 3293515)) (node (node (lf 100617059377319) (lf 137449759113224) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 2048178) (lf 131405666967751) (lf 131405666967751)) (lf 1144046262788145326) (lf 3219847)) (node (node (lf 855780697969049742) (lf 9076428662987640897544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 65426915254355) (lf 8781695129655400267858) (lf 65426915254355) (lf 65426915254355)) (lf 17047716091) (lf 1117024657037197379))) (node (node (node (lf 927837191354318991) (lf 7895918118056491204636) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 8781388847497343172622) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 3440925)) (node (node (lf 253981) (lf 8855419026968287068190) (lf 253981) (lf 253981)) (node (lf 1486230763086635074) (lf 909824992270172196) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 1621361843598065704) (lf 3424597)) (node (node (lf 101716168335525) (lf 10066599958) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 1071984266609279080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818463007429755056) (lf 810727102260609040)) (node (node (lf 11879702697) (lf 130851011411976) (lf 11879702697) (lf 11879702697)) (lf 122609976631495) (lf 9445872513899808129212) (lf 9371648630159615164432)))) (node (node (node (node (lf 110511187435657) (lf 9150539902853831098384) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058227) (lf 909824990659559436) (lf 12685058227) (lf 12685058227)) (lf 8120901717) (lf 2105599)) (node (node (lf 1466515) (lf 8043699236229295472668) (lf 1466515) (lf 1466515)) (node (lf 1564849) (lf 8781541969884674048014) (lf 1564849) (lf 1564849)) (lf 17114587355) (lf 3440941)) (node (node (lf 999903581619609750) (lf 9150503893848021368884) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 100344827939109294114947084) (lf 1126010968523489316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1639378441399271468) (lf 3228009)) (node (node (lf 7315234853) (lf 127555295518824) (lf 7315234853) (lf 7315234853)) (node (lf 14027399313) (lf 129756465823826) (lf 14027399313) (lf 14027399313)) (lf 69827109511255) (lf 1116979577060089886))) (node (node (node (lf 42334217805837) (lf 7822131139562495524888) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 16778362892) (lf 135802102669479) (lf 135802102669479)) (lf 51133398278219) (lf 3416479)) (node (node (lf 116560313385106) (lf 7527046288075924013086) (lf 116560313385106) (lf 116560313385106)) (node (lf 1468216364308684866) (lf 137450900078614) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1056849) (lf 3547567)) (node (node (lf 1315079681179164676) (lf 9150539936938691559502) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 43435743043599) (lf 16778575910) (lf 43435743043599) (lf 43435743043599)) (lf 69826438094895) (lf 3162487)) (node (node (lf 3154436111) (lf 2048033) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 16779231350) (lf 1744981) (lf 1744981)) (lf 66528440295513) (lf 1144009971319988270))) (node (node (node (lf 43433863553039) (lf 7600878297068635340824) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 1126015364959453196) (lf 3825639465) (lf 3825639465)) (lf 1126020867820241098) (lf 3211543)) (node (node (lf 963870386017198226) (lf 7822320294045380313118) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 114912455614601) (lf 8781559988681230073878) (lf 114912455614601) (lf 114912455614601)) (lf 1908901) (lf 3490125)) (node (node (lf 12215238823) (lf 9395511308) (lf 12215238823) (lf 12215238823)) (node (lf 113813078204559) (lf 1071965574911606854) (lf 113813078204559) (lf 113813078204559)) (lf 62129856946257) (lf 3441021)) (node (node (lf 8781505959783715618958) (lf 91268592222216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 65426781003847) (lf 2072701) (lf 5756068777307456864272))) (node (node (node (lf 26939175854089) (lf 9297870667660967264284) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058205) (lf 891810592284262414) (lf 12685058205) (lf 12685058205)) (lf 16980353237) (lf 3490079)) (node (node (lf 155037179559964) (lf 7896134297435675148328) (lf 155037179559964) (lf 155037179559964)) (node (lf 113813212455051) (lf 137450900193316) (lf 113813212455051) (lf 113813212455051)) (lf 16712016073) (lf 3318163)) (node (node (lf 128104984289447) (lf 97867541020705) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965263) (lf 111063962566726) (lf 7583965263) (lf 7583965263)) (lf 66528305913909) (lf 783709902542848024)) (node (node (lf 16174686381) (lf 7748272099076415275020) (lf 16174686381) (lf 16174686381)) (lf 118211661586583) (lf 1720445434923499630) (lf 8043492064049366286352))))))
set_option maxRecDepth 524288 in
private def p23623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x210421584a309ad0e9e20a83a709820f14381875d0de918561c882a3051e12a441b84d7042610dc30d8846815f191438484c0808f069414d81110022003c005812d00fe005400086710236209c0988481015e0434023800685070a2c14988371096185c10941a582220044007800b001204b4040807f0026005400086710236209c141827f026220e441780ad017220fc30a8831034a0ac410188450d6a20ec024c4850092043235ac4690a2a1a82024c049000d1a7e262836e834b188431186251092211c422846b0af6107c28983c9034a1bdc3a8869e8c2b07f41f2c1430a060642141c1110022003c0058009025a020403f8013002a0004338811b106a20e441788270c2a0a0c143883110921ad441d83970156104c215843708622104423883f04c615fc23583e48d6b11bc28b86a1834a0c84350870b0dbd1856096807f00220444000800f0016004c00a8671023620d430a8827026220bc06282b103fa07dc418819310651a9e359863f8ed21d9a30ac00b0c2a18843118849108e15f431f46778eae197a08dc00f001604b403f80130022005408880010ce2031402c812f023604741468291052a12ac35386b50c2e084c33b874d109a017c427474d853e003c0a3815f031911b65948447163d084e12c829908da084a35ac85b00be218a353c85500be217a33bc85300be2172338c0c500b204cc63584c5086a10e421d811d11be2394437861b016623242bf863f84c60f62236c6a70eba1ad21f2c61b07921bd431f87030e9a13041f285c287b30854353863f044f1ad414c40a98e8619c2000cc5302220314008801300b20024005800101520a7463b8227105e28640bb8a10844f0aac152827304ee09b4113814b02ba2832113c1af0163138c0da40a98002314c0808111018a00540088013010204b4004800b001e21641ec829b053e089c054882f1072238404f80b1107e11b408286770c821bdc0a381910456142c2bc8847083e0f22113c00f0016002409680810026004400a8001018a21640888227105e040405d8147142112e6120820e87b3040408880c507b202a44178839013e12e4470ca1109be139405080c308620bc426683d28ceb142c2e843d98202089c41780bb07b212e625c8229141d12e64ae8a1712b60ac40ba8a0e87b302ec1118a10844f03146358413086a10e421d842f11c2237c472846d0c36041433a86770c7e190438186f707b20f12000c111018a0054008801300fe04b402c80090016003c0008227097201ec080800500a2013c0968859020202a4417883903fa31d40a18c4f18f131d61cb80c3086202ae28182f0815331ac05480ab087210ec46488df11ca098c236857f020a085433b86a98ea21aa242cc059025e216408d44b984ae0a7463b8c75105e09c425c883490b303ec42c4c79828609f41154c7584ae09cc13b88b3097312e41094227844e00040058af2989f13740c848b589b60bc2430c4db0361089e0008c530202044406280150022004c03d8059001e089c02b804f0062218427188b490c3040403d804f0062015c0808111018a016446180fb189e216443080bd107210c41cb8b2d05e205ec4174861816e31ac21783b9098a132c21c845911c521661508059023a0a4426284a1095631ac42c805f10c1313e63b8c75189d31de097811a98eb051c46142278002314c080800f18ea089c05d827704da05745964c75818a04040a488c2916b0a741568227023602ec060827708fa22d41cb833098e3182c2a94c4f916a03d441748c3817631c40604833918603d44194001813e04440088001041e08b40658c4f0cbd31ce111820c98e310d46354c6f861e015a636c223017503d6099843901e931ae09980f48c9b19343ab86d28dd71b543754c6980d20f743614c6780d21a2c1eec7430c9d0f661ee83d909813196111820a98c718142dd4c618142001a62fc2f5063931763ae867498b718742b18c5985321cd439b86b898af186430e851a8df31da437c4c558ed21b8a392c7550e49314e00981bf000231466128150989f18b4626c71109b112e635386a90c7e190435a8677053212e40824c4b8d1a198e39686629893029c00346c78dfe1b1a609cc1305f518be31780028c7b1a441d6863d0de1311e60a8686988b027c003469d8c7a1a72621c69b1883000c31cc6390c6d30fe31e8690987b18f43644c2f856e30ba61dc7570c9930e61ff80e2986f0acc19f8630986b1b1c37f868e98630adc6184c338c4a187c2a84c3187be30be16183ad0d821d5c37446d58e861b52313c62700051a1631e8684985b0adc1d54bf780062fdc0a04c2b8dfe1bba614c72d0dd9309e0e08194984b136434487570e21308e04e800698430eac31ac6ed0c6a1c5260fc301000d307604e80e2983707140aa4c198c42187c2eb4c1782ce054a38ac71509b130563aa868098130ad460442f985f2304e00186d518231d0c3174c0f805e01d2606c2b505f118c631882fa98171bfc36b4c098c620be2603c6970c5a1a240a846318c621b52602c22d02a9300e5f886d2980300bc043807497ff029c1074bfd8146001a5fdc13f17f3000c5fbc6810eaa189a5fac02f000d2fce3888bf18eae1b025f7c7430d3118c63188bed8e2613625f5c3ff07792fa626c8be78d321d0c3894be582aa2f8e34b8be18eae1a225efc157031d) (q (ReplayFast.packedGroup 6 0x1d5c38e46d78eaa1cf2365c7550e35136638b84d889831c3426046bf8e0e130235ec70509811aee38184c08d731c0426042998d760a6231dc6b90531000e31d80028c5718ac00143a9856e0ea21d6c2b707590216096808485870acc1614117824e045a176c61f05d9165e31085968d3304d44234689825a1fda324c61d0c910c76218831c878b04c41e2411b872e046a312c27118f1026e09a809a812b04d404a4099826a026204bc135012d0436098810c824704bc091411f825e047a2bac6250ae915ce31285728ae318942b8456f8c4a15ba2fcc6210bf1174631185d08c27187c30945cf8c46173a2e6c6230b99172e31185ca824304bc09046118c3e1842307c61f0c1d183630f860c8bef18842fb45f58c4217d22f9c6210be51a1e2ad83370aa9005614c84c1002a1af2340c4f50c83156c2aa438987122d8c5b28af716ce0adc0b3819f09b21c4438b870f0eae1bfc3aa86890dde1a0460b813d027608b4118800b04222adc4f1809d01d6037c05f83d5077e0ea231bc85b0d0d168e320813c875716ac1d685fb087a22c21c4c38916ea2bec5b88167056a136438b86ff0dde18dc38887570d12054c1168231157a0ad4001800b13d21a9c1ea85a287130ad41c48b6f1336267457c8167033e136438887130e1e1d5c3a187550d121a643408195182e04f409d81b9037e08b4118800d001608445408ab914421b2c4f24389856a0e241d5819f01710eae15a897f1302136438b87130dfe1d0c36b86ef0d3206540cd86e3045e0a6435e86bf0e1a111c1d683ab181a0f6c1eb846906221302371c2b507c90e2615a81b9037e22ec0cf84d90e221c5c38787570dfe1d54344871d0dae1bbc34088df045a08c40a7813d0276003400582110712267c4d08a831576288c4f386cb813a03ac01780870d4e02ec03a8027021220fa1c4c2b50712168e22383ac87130ad41ed83df07ae168c27b84f307120b5c36587690dc60d3c22382fa91bf305c5a648bb837e0ad457e8a6d09b21c5c37f86ef1176232622382b507591ace359829891770f541ef837115e922de14c86bf0d7922ce2ef85da916317642ef851b06ef156c2a9437186d20b320f0c377098e0dc20edc1db053e07821ecc2b307b11a8e3b486a2911f0acc3484881822231a2329c6ff0ca5218e111822509cd217e1f382c28c9f1d0c088864f00d121762de85a88d8b1b143a2c72d0e890afe15982be8e571d0c395485b8eaa1a0409e4859888e30c231cc0030c721a3a42ac4d9000618e438b4853848e038a360c2b30586000c36087570c55213e15983df103718d41d647298eae1ca2406c80d103601843fe484d80ba017c463484b822201a40018c110c9d0bb624f86128487090c10742eb85d613441764849872e11dc26b45638c3a158a423c39f012d165e2cb847f0be9211631082750b161732420c0a7077920fe21584a30722135a41ec3830641196e260865b022d0416096803b08e2041241dc1290072041241cc0a107a20eea41bc031060d20d60468187005120ce27181ae87b30f640a94831984a054a38cc71909b120be018805090171ce432ec70b0cb91fde0f9838d01051d9e2328c5e8cf71c2c33d474d8e9a22c407e88808ebb0894106475b86be0c323a7c0a517d5159662c85648e9b03ec07b88fc8e831d043fb803f10151d0601d803d111d1cd609481048d6f0a6407386b70cd31d4433447098d6e0a6237bc6690ea21962356c7690d5919ae385866a8deb00cc00346ed81aa31aa36fc0a107711916322812b0cd603a232dc67d0e01190e321865a8cfb1da433e46298c521a02366c7570e811ad611685aa8c5318a433846338c66000a353c0eb013a037a350c02f18891a465f984d88ce31c3c26c466f8c861cd2336c045000d197e39b86cc8097012c003464983e60e342b246478eba1d6a320cc4702a518b6323866c8287050c0c74615875a000c376872d0c6515de3aa864887cb30940aa43d98d2230f416043c787fe0b321e2c47b02190e9e28385d0863b0e5c17442a38062001a14bc28b03ee055c0eb4283813e082a12bc1f503690696312839d0aed04764b089650561046e23e8332819718942bb40b989b22f9c0ca40ad87ee0b32040c55d0a8901fe0d582b0809b1a9c14c404988ea02f2023c12f02390056323870c802719043a74001825a01fc00980110222000400a8059018a0a7463b8047105e09e4423800b04e220d413588370c36084a023c257001609cc13b827b10ca22cc45d80b5116e15fc30d83d8802b011c0d282a3053e0444008800f00160024096808100fe004c00a80010ce2046c4138839105e02e441f804d1062012441d84690d6a21141ce85090aee143c350404982220044007800b025a01fc00a80010ce2046c41381a50536011c05681310091013608883e51071011e007800b025a01fc008801502220004338811b018a069441a82831066011c0c98830808f069414d81110022003c0058009025a020403f8015000219c408d88270262011c41f804d021a118423d8485090e210c41d88490c3216042f2875f0ec2190432186f70dba0f1c223831c809b0444008811b001e002c096808100fe00540008671008e20fc41c80c5034a0a0c419805f107a0e44151882702620424026883b08d2185442582970c2e08b4065865f0c5a19bc07f848d074e) (ReplayFast.packedGroup 6 0xb2c0158365085e102a28cc4470dd5097e0cf82b507aa0f7c1f184d917da19c46058bef182a06540dc870f15822e1c57c800b13da02740c280eb02b6037401281b903a6043c03d81951512018c329869a83cb1cf434d416998fa079412f8519161631d44c1898703820f541ef83d707b62c046468b0705960b8c0b489dc8a330ad426c8c0b188e067c0f282b517da2fbc0ca81c1037e06e43388c15141a1364605825f063228e454989f7005e021c386807483cb2bb412f82b5033e2ce426c8bed18162fbc37781950a7a0ad46268bf103ca2cbc19e83df18ed07960cf82b517da1bbc62b84d91856232415c898b056a136460582d717da1bbc5f78c4d0dc60f541eb817103ca2cd20b5c2b50aba313426c8bed0e52302c3778543181a14642fd843d0bbe17620b4c2b5189a31445f0816902d5323615a8c4d17da1b8c5f786ef02e1322e1338014991314642a185df0bf6176263ac1c1056a2fb45f7819509b230ac62687290a2a31d42a24a0d82ca28322e0ca9d0711110e0e1819485af110c1a082fa82e315740de819b062a05c20dec55d032a146c28e81bd08de05c618880150d7e170432f84f109e605c416b4c81867a0b0a29ec2f70a7a1472557c00b1881147e0cf851e93cf06fc1a7c23102a9097e4f3825f16ea32041a782b5189a2f841ef83d502aa08b439b8337059a2abc3938af48e6f0ad439b4c878cfe0a62640c34f19022dd2642c4fb0aa932060df83d507be32045804c83887a0bea640c2cd18ff0da45374c0398060bea55ecbf10d9a2af41614c7d856a136463dcc0b188d2f960df8154845f2f940ca416b862a0c44117815302d60052117c22f00290d3e15a84d917da1c646058c2b17de1bbc464819f0d0e0c4418a8195037e315c29b83d507be0f5c1ed834f18f60b2a1a7c9a30d7231541a7870a98f70f5415a82cd05c60da44ec800b000531e61a786e50d7d31de1618b2e98eb0bd41d6425f84be2dd2634c42d0b9910fe21e83ac84bf279c1ef83d707b62cbc1ea81e585960b341718337056a13645f6867115da302c5f786ef182a067c63282fb05ee065462b8141027a10fc188898b03ca097c00a4c658016277a4f3c83d056a279c26c8c2b0a6e143c17983a50712302c6268be10ce2305454e88c907aa0f7c3878b00962b08b41074a9d82ce067c60b813b045a2916108820893cf2bec29b850f05e60e941c48b75056a0f7c4f38b150146067c26c8bed18162fbc377819518be06fc5228bf51539317e0d083190a3f147c21e8c0c98b306fc0ca4c538b4a185c3b48602989f03ac0154c3d85aa0b0228fc8b30a3d1c461e4871116e91d0e2d48743045a05840ae471187be0f8c3888c3c988f111c6064c3d958202745a3824718c930460bc814a97e716f42c34beb8e7a13625f3c3df16eb0adc31a4b718bba176c30585ed05612d9e19b8b5f859a0f544644b198c12154257ec1cb02ea056a50bc21102950f2650b83c8941f067c50743c9856e2eac26c8c2b07922bec58c83df11912bee15b86f389b230ac605871d11910f2615b8bed17de13646158c0b189a1b340cf819503721bcc57d815f045a0f2257dc1b907be0f8c56b815f048e2d7a379c15f045a1c741e4c5ab0b520ea41d685bd0b7e110c21f83c90c0618fc3794af9933604f2557c3df07c62aba3a1c5a509e617ec2ad85150e861542569c15f02b608b42d585fb0ab2154c540c39315012af619b85ab157317ec2ac4a17856e13646158a1711912a0e2d4822d02ba058427b84f3059e14543a182c89503080c06546b5832a06e435a4a17942e29b61ef87111601285e50b83ab833e0eaa35ac71b02be17ec35a4a17856e067c5f68bef032a06e426c8c0b07aa0f7c1f1870f02be2d1c1238ac086ef169c27985fb06ed283e0b78a0d801604f21d5c2b7189a13645f686cd18562fbc377819503720eac4f4c22d02bd279e1ef83e315a5279646482fb13430f543aa499f888e0b24165833707aa1bae17d86eb1191189e3138c15133b1c1c0a0499b82c2056a4c0c1d302b51a1e0ca82f70a3a06e4343497f850a17e22f5c5eb0bb519060dc864092cb01f4004862f0c960102472cc410d061a6c472495d848e057a4adc0a311fb091c10748e5827a23860ca88df82c206e40ad48bb801a04f2423c5bd189a1b342d4483d856e1364615883d119120fe04f8c64907b0adc26c8c0b07be1c7459747f781d602f23b4c0af0ee11d5e16782c88eab0cdc166475183420c6428f4743866e0bda39ecc2b075118d631a88c88e6f1364396cc0b0e151c9e051820e8e3b0f54387471b9162156438bc43d0e270cdc17d471187aa0adc26c8c0b0e1f0b34386c3370e17111c17d470784220832382cc0b05f51c0e19f82c28e0317ec37fc43d0bb91b9e21e88b28c7b0adc31e42438146090a311c46910790e9e31183a68ceb188c33a45c78c36171a2e2c61b0b89180630b86008c07185c30145ff8c2e17fa2e1c61b0b85178e30c85e2857b0acc15e42c185660b02041c12d010503a609580e881cf04ac07345e58c3217922f3c6190bcd0bde15a82f685f70ad417d45618c3a1582367c70b0dcd1ac638586ce8cff1c2c33f40038d62000a333c6b10ccd199637f86648dcb1cdc37246dd8e6e1b7237dc7510df51abe3a886ae8dfb1da437e46738e5a19ca377c7430e4d192e3a1864a8dc7))) (q (ReplayFast.packedGroup 6 0x56c0af83e702c206040be8ac5027603ac126809d04220ac438bc10701751ad60cf82b5173a2fb46268671170226c44da8ba317de1b5437786cd182a065435a8a0f03720f544f8815b059a06040be833719062dc2343c5bd06ef056c0af8161045a0dda0ddc22d0375156e2fd822d0b4d0af615a88e480830af4020855b16162c043438701814e2bca343c2b517da2fbc36a86ef0766284426c86c702c6197e5fa8a6e8ab701041c443b383420c6434342bd857a01041d9451f858e106638b83bc87670e2458582b5189a1b345f083b3078e0b3455683d5046205542d581b915710ece15a8bed0daa0f7419b8c7f05f606fc07e8068871305a458242bd80822bb20f4c0a1079e0eea0ddc3e71579058e19f8c37029f0b0c094c43d07aa0ef2020c2b50c5205a40a78129057a067c15a81e917da13643258bef0daa1bbc3638195037206fc0dd804102c6326c51c8a93170e300419b82c305f6217c1ea843d159602941de4163856a2fb432586d50dde067c5f78195037601040df81b918ae31343668be109b21b1c506851f062a0c4432f855b087a0ecc17d8337071217ec651820f045a16ac2d38153091e10640b1801512be2fd44b6455b837222c42ed85fb0c12177c28d855b0aaa0cdc6428c928cbf067c15a8bed17de06540df81b9189a1b3437786d50cbe10f422982fb066e0e242fd860b194a001405280a7023e01e453e465f916217ec5f441e982d2053c09482bd09d2067c15a8b3913162cbc5f68c4d17de1b5437786cd032a147c62f81b90622286464e85c1077a22c42ed83d50bf6177c2d285ab0a3609740f48c5a8b83067c15a8bed17de32740ca81b9087a1c04632899d16590af6274819f056a2fb426c86710c962fbc36a86ef0d8e30540ca8c5703722e8464a8b33135e2e0450681bb0d0e27c40208315062228cc600833705f60b0c15f841709120b6c32f86be82530ad42e082bd189a19c45f08c15153a3242020c19f06320034021804111760bdc28e81290702059c0b18c5a953b067c15a8bed17de06540df81b90ce230546268be10dde1b5462f8c97087a0bec19b8ca719422a745478c011469329e0cf8a0d13e62a744f043898712175a652c3b907aa16ac116820f1945325e15a8bed0dde2fbc0cf819503723134366850f116217ec64b4ca393c2328650d8c0114f9325e5f485db0b26139a642c59d07aa10a42d5840f045a1c9c1618b4697d30eec1db80a5014e0f542d58b4384622ad215ec2b5189a19c45f08c15057a32425a0c44d08a6135a15ec19f056a053c5f68bef032a06e43388c15189a1b3426c86c70dde1b542e0851f18be2cd45978a19141e277c380843d05ea22c42ed885f0bf6177c559851b014a0ef41ea85a509d60af2380c2b517da1b5417d8c37066e300453c45c182d2143c15a82f3189a19c45f08c15173a170459943898bbe155c2ad851a829f2d045a1819f02d20ad41c4814f17420ffc59c8c9b15960b8c1188bed189a0b2436a86cd066e0bec38085aa829f0ad464b8be9029d1c6e05083ba84132abc4ef414f87fe067c15a8195037232145f68c4d0ce21b5437786cd182a1c6c2fd85ab045a08c40a7813b0422082455a4c8587ee0fb464282c906ae26344c78c9f89ae11342ed847f077632760538b2c990b0b146424c97856a2fa40cf82b5032a19c460a8b33141a30cc1648369192930ce17189f087130e2415a8671182a31345f08c908bd7176c2fc829b0c250e2615a8be916822d0c2f582c9085630cc0cf850f056a06540dc85550ab2156c0d2839d0bf6182415784d7071211342ed85df0a3631d63928670871310ac0b4850f056a0bcc2ce840b189a1b342d5822d0e4e0e2459945eb856a2fa41b483570946067c15a8195037231d41f683ff17da313436a86ef0d9a1c6c2fd85ab0b4a17ac0df823114d117ae59a85bd0bd531d60cf819502d232525a0c19f02d20ad416682cb0722325c1668b43056a31343388be1182a324419b82b517da1b5417d843d033e2fbc0ca81b9189a1b3437788b10bf61694649836902d231d42de8aa1037e2d025a1c19f02d20ad41ea8b43059a0b2c1c88c9785c20b8c64d8be9056a325c0ca4c9b967227dc3148a0c992f0d941b48c95192e26344c784d7089a0edc64cc47f0bb5325e0df867113b2305450645eb967626344c784d7089a17aa64acb33037e2a32648cb3917562a745a84b43856a0f545f686d5059a2fbc3388c15189a2f841ea8c911685324e05083bc992315e428784e696870cdc17d843d033e06540b48c751686323e1de80a716a12d0e0b4850f05e62d0c2e08bd698eb0cdc17d843d06d2323c0df8a950bb631d45464c8f9676176c5998c758b260eda5bac33f15071b1c16149e993d22af20b4c16916e929b615a885482d305a4536470f8b7a2a0a1e4c2b517da31345f786d50dde1b340ca81b902be08b42d585fb0a7e14ec1e482fa84bf1b1c160416982d20ad40cf825f189a13645f686cd181630ac5f786ef032a31d41ea83df07c61c3c560895b168d31d60dc815f045a31d263ec09d17e931d62d583ad0bf614ec1e4c43d0bb2177c28d43ab8aba13d212fc19f02d20ad41e4825f17da19c45f78c15032a06e40cf83ab02b605840c2813d001627da57cc1cb0e7b05fc0ad470d830a0b8c0ad815d0592153411e85cd0a191bae0c282e30592) (q (ReplayFast.packedGroup 6 0x65c15a8c4d0d9a143c0a584e5166605741168b9d0e1e17ec2d385bd17451c3e2ee85d708f22ae235ac70f0b7a0f5435a49e983a231c23abcbe70eae27a2607cc43032927a603f8001056a27a45f68c4d0ce22bec5f786d50dc61b5c0ca8b71988e16160cb85170a2a2e0c5c485bd09e6161450bc161142d2aae2de858493d3139400043db899e135409881350662014210ec3191435062610e820c80ff000426f807e823307fc2b940d38b52022e3a2868c811310bc203407f81a606e400082b507b62fb426c8bef0daa1bbc3638ba107662e045ce89e9037e306403f8a8d066e143c5198c0f01160224065855480ff0ad417b885f131e0afc4d88a33151a2b141878087059e00bc038802900a620d408c818900fd27a65ce8b330d030ad462686cd0dc61364363850f15a6056c0b081790d02263e4f882d5057d1a0619b82bb0d0120f60b0822d02a51c46075802687b71c4441e81bf056a136461588c9056a2fb436a83df07ae0f6c2238c0d05f60c5418889a3134e31e24c6c2310b5526261ef82c081a71d5c06949878ae6260e1c982c88eaf137c00040d395f6034c5d0404d809a180a069c1b90a1e16743ab814d01a632523abc2b50002139462686cd0dc62ccc5ce868717451cc65a880a31595034e1b482c9059a15542ac842b034a0e7430482f104060814205802501a601da32fc3d50599150610181a487130da416481a50aa9082616783d5059505a61ea82c28003000415a8bed0e561b545f78209071205a42a081950342197c380c2f70a2a151232fc33d0686197a2a0c001056a2fb437786d504120e240b481c30a820bdc29e833d0342197e5388a1317ea029c57a420984120e240b48001056a2fb462686d50dde1cac366865f05ee303419b843d059a32241ea85390b5608b45ff8af28cbf0ad45f68bef032a068439585150e0228442a283430cbd082610481b902be08b400082b517da313436a86cd0e62150600081c3071205a418c8a1114de00bc380800688470ad462686e317da1cac15c855d075613cc16784230592323419b85fd0a811cc617b85c1866e14fc166851b87aa16aa104c38902d2000415a8bed189a1b54377872b17c21b3410482f7181a10f42e08c890a722bb428d83bd07aa0ffc2d5822d0462083c55545c183822bb2104c001056a31345f08bed0e562fbc1c4816915da26144c487010382065428a8545066e0d041048b0700820d3c55642099306261c15a8c4d0dc60ae4104451f8b7e1d5c278451b814a029c1a78aaa88331a74398438982d20e22104c2c9191a0b3c2df84f082d305a4050800102d2082415a8bed0daa067c3778bef032a14f418c81c3037219c460a83c902b60af41ea816100160ef409d843d04220bec37583371945082610482b517da1b540cf86ef17de065429e8319038219c460a84d90d8e286459785c1067a0ef41ea8c768413028415a8bed0daa067c3778bef032a14f418c81c3038206e43388c1509b2106453c8a190a362cd44c7898d056a08241718c010a3e0d641b383ed193d146e0cf855d141e146c4ef85df13d1290e21e83bd07aa32024f4cc01066e320c2ed441987920f5420c82cc82d3000415a84d90d8e05a44f48a4317020cf442f8aaf958a028c5a54a4380020ad45f6819f17de06540b481c1166606e462686e30792056c15e83d502c2002c16582cf18660eac5ce49e980020ad45f686d5033e1bbc5f781950a7a0c640e18169151a1b7e5fa8a3283772fd4521400180021b7c585404187fe0f1c165839118fd00060dd80a1000201040dd86df056a136462686c7155e2dc421e83bd07aa2c040b18a6f03a627a25b8c2b509b21b1c5f686d505f60cdc580816314de074c0ad84fd0aa92abe28784e707a20ad462686cd09b21b1c28783b907aa2b4c0e98b0102c629ba000c1bb0dbe000405089b516e2317a000c1bb0142143c02081bb09ce0ad45f686d50dbe00042c98aaf0bb5000615a8c4d0d9a2fb436a83dd09b2143c1dd83b9087a0f541ff82fb15a60cdc0dc81d318be2ab41648a6f05be044403189dd000231025b8c9b516e131fe16583bd05c22d025b8c3cf079626144c48b7098bf26144c48c3787760ee41f68b4097d32fe409e4b719682135c1fb83bc8dbf1b7c0cf81bb00820ad45f6867117de30540ca81b902b6058409d82110dd62d42458c5db0bae0a3c17646df8376010436f819f056a2fb433882bd17de30544584abd82ae143255cc2810bf12abe21e83af0eaa0bea54ec26f0b9926d61ab896d85ba0b22458c00b032a06e40ad8161030a04ec10886eb13c11b7e02081bb033e143c15a8bed189a2fbc366819503722b4c1ea84e707a21b7a386c33706ae0b1417d82f1087a10c41db46eb814e08320ddc04102d206ec58246b5859a0b2c19b82cf05ee145427841bb9742067c15a859d0d6a22c43758bed189a2fbc0ca81b91696027c4ad820f03762b12375c57917021bac0cf870d0d2a30540a082111696239604f820c8e1b067c15a81950372056c0b08185027a27c455786828dd7002c61989f105961bac1fa870c91631ad40cf82b517da31345ce8bef0dc61b340ca81b90d0d1ad60cf82b50d6a2fb45f7819503720af40ad800b030a27c235ac19f0a1e0ad435a8bed189a19c44d889b5173a2fbc36a86ef0d9a30540ca83b3141e06e451989f115a6) (ReplayFast.packedGroup 6 0x19dc03489a101a108fe11f815c8c3f187c34040418c3e010261bc61f186d2d0630f8b409093187c42444d78c3e135a158c61f05612d9e5b388fa986705e40ae4c2d8342065244fc89f01ee23a2443c88701ee22fa460c86701f6230260dc3af08b124ae04380269207144428989028e4b1c944954bb782da05425b8c5bd0aba1f5a5b3c0f7115d1c9628989068da31c943684b5f848e036a5a1c44718592b4e15a84d8955700c46114a17866e02024f4c2b710352716019807890a7028c42949bd984a306a4dcc3e3103526de0198c60934f194c03449a38d2e30ec35a498f8606001a4c5c24717fd1d5e0128503004d1d0e0d8804e8e3b1b5c338470d82ce0542380c22d0422082a35ac11100d1196636382be8c4307140a8461f8c3e18842eb89c48c8b1c1434d43e583820f922d3c5a70e8a1c522e0c5bd189a1b8c27b40b9838202e215ec00d033a0af22dfc66f0edd150e32c85418cd203a229ec6450531147e018832b061113ce0ce87190d0a22ea06bc0d7023d108e2a7861284ff043413f80be87af11d422e43c9813e31ca0c1c18302b90d060fd857285ef076c0ee81f702b90bd6148812085af10c421482c6837b157463a851c82c70d0c0e182b517da2fbc36a872b02c506260fc809a82e330ac1d6416b8002137c0c4807f056a06f462686e317da1cac3778bef00022e744d989af0aba0b5c2a2816b066e0cf41a081710a3e2e0216bc2b5135e26cc26c86c703720b5c5c0833d1886263a16bc1b9056a31343668bed0daa057c0ad822d02c2170421182f6831301fc0de82b5189a1b8c5f681890e561bbc5f78b9d136626bc5998a8d0aba07042a1854502d606542fe833d061e0c640b88197146616fc017805309e6021c0b689f0837b150403f82b517da1b540de8c47056a2fb436a870b056a2fb436a82d7189a1b8c26c8c2b0dde2fbc19e82f51706268c4d383d6837b06f403f82b509b230ac5f6872b0daa0f245b3870087930ad462686cd0372057c11685c10e6d06f603f82b517da1b5416b8c4d0dc6136461586ef17de065462b853d07921c2c19e82f51706268c0de83ac879301fc15a8bed0daa1c741e44585898e102a2a0c07f0002150403f82b517da1b540e0872b17de0654380833d0ce21b5c62686e30002139435a858502d62e0a35ac2b517da1b540e0872b17de0654380833709b230ac5af4541856a19c436b8c4d0dc613646158bed0daa1c2c19b833d0a8213945af8b708b4b0cf417b458382c2052a2adc3df0585150615a8bed0daa0b5c62686e309b230ac3778bef032a315c29e82f513162cd41ebc3ad07ae05c21d9c28b04a50ea60e08c5086ef17943238226842f0f8c1d441bd87ae06f20c4c72b0daa2fbc1a181c302c71c040ca414f82f6057203fc00109be01fa08ec23102a501fe0a782b50ce21b5c62686cd023a01fc0008b51014e1394375820f176e084411685bd0b52161c1ea83bf0771053e08e807f00022ddc0a3c2230dd5047600084df023a01fc15a814717da2fbc0ca814f00020ad45f686d5189a1b8c36686710dae2fbc0ca816317c213945a98c0517fd058e0cb85bd02c610f460685150a2e13cc50b8aaa82c716f40b1414f8002139415a8c4d0d9a143c0a780a703122ffc37582690e1e187c305855b0b7a2cec4de8afd0561053e00084e5056a2fb436a86710dae313436686e316a616f40a78163087a0bec6068b2d0a2a16143a182bb09e1058e2ee85db0bf6177c2d2858307aa0efc1db414f856a313436686e317da1b5435a8b2c828f051c08e807f056a31345f08155045a2ffc5a6414780fe00042878b3515fa051c0e8860b13d215641c980ca828f26e44db8b4d014e062437582170561047603f81470002139408e81bf056a2fb436a8bef0dde0ecc62686cd09b21b1c0dc8377014e001c0b18541005e28bc51d85bd0ab6053a343c22d17fd15065448a950b7a15040a7c559066e053c17d45418bf6182430585a50b4e1d5c09083d5045a038c53441638002139408e81bf056a313436681b90a1e058c6198a9486ef000415a8bed0daa2fbc37783b309ca31343668a7d16a616f41bb85fb0b4e2d0c50d80a517e90dde2ac83370dfe0bea0b1c3690ab215541e382c90c12182c08f81a5040a01da08ec0010e1a029c003818909ca0ad45f686d517de1bbc1d98c4d0d9a1b8c0dc81630a822bf40ad837702ee12e42de811d005e2a522a0ca19005e29e20b1c70d014e000427282b5189a1b3437184d90d8e06e40b1854115a61a1c5c4454180020ad45f686d5189a1b342878541167630ce2de8c330ab7156c5ff4c4382f2056a386c1b90002139415a8c4d0d9a1b8c3864ad3965e058c38183e7014a2aca386cb2d06ee16f45a9414780fe051c0df82b517da2fbc36a86ef076628d4547802f000e029c5a6414780fe00040dc8b3502b6051c3758b4c8a83056c56981790a820f5438682ca8a8315542a082c8986715642a985dd0bae0d5c22680cb054e17e24c6c11f00f11d5e1f3898c8d0309f40fa82b080ff01fc3ab8ba080ff1d5c34082b500fe31345f08155045a08c45628c198e4e2d2a340c00109be1d5c03f8001056a30645f68bef032a2ccc0bc8c33056a13645ce86c717021a044c7833f03a62a32619c2b5189a1b343718bed0daa13945ce86b5174530663ab807f00020ad45f68bef032a)))) (q (q (ReplayFast.packedGroup 6 0x49442285cf153a11cc47d85d909d215e44e785e50ec21d8c33780af0bfa1bda2d7c4d3055a16bc2e784dd1539125626a82af0a9615ca055c01301ee13b409a812f0ffe049409882a909aa133c15780ab03ce07cc46388f70ae6170c29b854d0a96238c476874d0bba0e2c24a85f70c0611cc3b445c58bca23ea055c125002603dc27687090cd2210c05580e88b8713541578509019514f600c80e889db04bc30e861b11ee34b447c40ab802604bc07b8843026a1ffc00c88e3001e134c26a80aa838f0f841d6401382620aa42678133002622bc2fc81c70b1616240614423802e07bc29e41c7899e0aa40988013115e17e442184d5055e22b411a80cb1156170c09881350fe20e340f9842704ce186c2bc84c9024a0a8445b86b305321d4c39d867d0d4619742e38cff09d613b42ce889b0c2614dc2b081c7026204d43f8812f10f2134c26a84970926045445288a9010a0b1400782ee838f04c43c5871909920a842ce86130a6e04c409a87f103e604bc43c8c3f0d3a071c44a819508460684452805d0d11071e680805b023a071a2e1c131002622bc26782a90bba17da11ac4cf055231da009c131108608d44568267084e22cc30c8131026a1fc409788790992049426a82af0542272c2e1860f0e9a126400984e9019622ac0f9855d0099004e097813110f2126430c81350fe2049400988ab03e60e3445b80150ea617842e34013825e04c443c84990c3204d43f8812509aa0abc2b985370c061db43b88773002622dc2e381e70bc22254057854d070222922e1c619026204d43f8812f024a13542ce85c309d217143a587530c7e22dc0f581e703e6222c44a88ab0232152c29b85ff0e99170e2ce89cb0c3204c409a87f109a604bc09284d5099e0abc06589c9115615740f984ed0a2622dc441888b0ee61d4c2ff85c31a4231fc3a68579114e225c31283d30a17029c10785b3108108d630c85df025e04c409a87f11086134c156812509aa0abc11a85d90e9a272c28580cb0b9e17444e488ab0b3a15e42ae81f30bfe1dac3b98647116e1794130846b112e1bee2c888a68a1704c409a87f10df6255c00c80171136142c44146fb826a04cc686850b004908d62ef84c9054208d42ed860e846b1864097813110f204d43f88843024a135415781330b3a16bc2d6889901c2031c12d897d0c0a15cc45581f30d661ab411a43e98d7a1bec1f44d2f915a03dc47c447381ee11cc47d4843825e04c4099884301ee20b2696c4d5055e141c0654d2b810a190c31d4c87818e096c64381168507092414182490c0a16dc13a815d0b1e092430285b718c610b428085d09a5309a412a43b7800a115c64d83b708fa349e22f84d68e870abc1548131026a1d0a692c19d0279339668e8ce49a4702a407f4d21883e15ec2e14d1f84a2333a326c343038a193268ec2cb07220b3268dc30b071e0c3268cc5e90bb5345e15a8343182534561068269041d32861c78c57077a32841dd4d13848a2ffa688cbed0e560202610c2b7184122ee0d188ba80a304d409880509a1f18142a84d0d826a04cc0134d0b87aa0372684c135025e01ca683c135025e0d7c039406f872a01ba682c27104d2057260dc4750936306a0dbc2e3059106ce0d982a7036d0aae19f86c081630aac15282690162052a681c02b004a10ac1cf84d68def07cc1c685628823099c21380e70dee0212206c411098a1032680c05b022d33fe13385c299fb0ad45bf4cfb814e083c053828d01b2048425083bc88bf10c421482ca815b117c22e849d015933e626184cd06e533de0d381ab056133d614784a50b66184a679c885059933c61408596930700cc1af83088aeb33444c18574834b06944c180ca99df0b24166842b05e133b60fd8cad19a20b22675c42d0b950936126815e99d30e4c2b749a7934e1cba673c26d02b9339617882ca99c70a54256812099c311e42fb4c11982209a4619406f83f201bc04b4cdf8526108a254c4a919bb0a3c3074cdb8aa233662ac81fb0195335e16482cd1093126c424439b8736026a2f7c5ef0ba914762ae851c99ab129c17a4cd38852103a668c39d0ae9333e0e9815e999b00c4029471784521c5a665c40501bd084e0f6821299930e3c1b94cc78b6e16ec21685d0998b12a430846af8d5e1c22211c4a908451c862de872109ed330e24e84a30779330622b83bc997f06140ad4cbd87ba1982424c42b109132ee1a182fa824709bc27085d081b30a3406c84a7024532e61a1864d85f619340344cb7895612b42ac4cb5858a0dba659c12f02662d7a636c1310266027c6364cb187c230ba657c1310266027c05e4cad872615340fd85748e431b1c3904cab898e13345ff845899530e742b74ca7894e011a652c0d10586328e33386c8994310a464fc4a309ad327630285b49503154c2ac8a8102b5326e22b830a8c630ad43184c9780660c2a648c5b1153931e62898c78991b10b42e744bd88520ebc205427d84fa0a9414d82530dd6102a1bbc4b5097612f41bb4c89814a10041dc467584f219d2642c4730c8e179a63fc2630afa170a63cc1ed0ac120162528804910b01dc25380d9051a047a402c28f0b66183a3f4c7e9007600fc40247e9910a00f43f44c7789ba17e263ac43b0ba131c622b8c5f861600141dd4c5788ee11f41dd49a1899604241e780c1017a09cc63546819876) (q (ReplayFast.packedGroup 6 0x20b409a87f1024a017464388990b5e170c133863b0c861b940428083001e006401b889b02360c7417982b90699040e2ef8131002a186400d812f10f204cc41680130a1e134c15681250bce1d643b187650c7e22dc12d826704c222642e188970b5e1d3424c8601015e167421086fb0b99006e0988015025e04cc41681350fe2004c28784d3024a12fc25b8387071a227c2fb85270bbe179c3b288b704ca096c13388831132170c2838122802b006c0818014820b055c0ec4103826a04bc07b87ff002604c430e86190bee23ec293852911d2015c01d894a803704d409780f70ffe07cc2fb8013026207ac460852b11d214a423985df0a1e179c3b1867b0209005609780f7108604940988015096212d420d8421084e109447a88f30b86238c24a85c50e9a22dc2764015825e03dc42180130a1e04c400a825b04ce098446d85c3119e16bc3a680ab0bbe11cc2ec85e70ec61d6431f8103092223d42d8801b0b8e17da081c135025e03dc3ff8125015e0e3430085f70b3a006a055c2a9099e162c2ee85f4802b04d409780f70ffe210c009850f09a6049409884d50c7622dc11382990dba19bc3b28c5d0cd602ac47185ff02060d2400a847308e2227c0748527001e17dc17884e90ac90d2607b812f11c6004c28784af069215842fb8625026a04bc07b87ff002604c4294883b11810d262578059025e03dc09a87ff0026143c264813109aa0a8429b834911da0dcc1ba82f3058a23d4248874d0c22176c29688e900760c7a081c125044e17fc45b87650c76190c09a812f01ee1ffc009850f0262040c04184af007200ec460889f0a6618962f385de8bff04d409780f70ffe004c2878131070e0e3444f85f70a4e32142ef41038c7600543218103010515960f9838d0ac917de0978131115603dc47b401b89a60ab42e78843026a04cc2838505005a17dc4ab8017003620622fbc12f0262220c07b88b88bbf04bc0988b668b8704bc0988d2e8b2f184c2ec4591802614b42ed45638ace154a2a0c3fd077914f604f820e89ff07cc2b04463884e322a1bbc4e10025079e018832b0615030e11288e4809b029c37585970775004e26982ad026a04bc09281310552133c099801301fa03ec41387e3009a21ec30e81f3071a079c061853706ee1d342ee85f70c0621fc3b5876f0c7e119c323866f0d7217942b184270af213a42e8887c86ef030c29b81e70262004c07e8135025e03ec3f1804d10f60e3430e81250552133c11a83770dee1ce423180ae86ef004c07e80fb046a030c0f38131026a04bc3f1804d10f60e340f9861d0266209c26982ad024a0aa426784e906ee18142fb887f08ce1aec05786470bca15e42e8887d0977099c14c437789d204c40978133104e134c15682a9099e173c43e826706ee13fc231c46708c621fc25d887489ff08d40988135025e1f8c1c6861d0266209c09285410d790dde0988135025e1f8c09988270f061782061c1e70262004c07e8135025e03ec3f1804d10f60e340f9861d0266209c15484cf018617e443f846706ee1d342ec89cb139a15744e4853d084a109c43784ff10f914f609781330262209c26981250d72005431f825b04ce1804436887d0b3a2a721bbc4cf055217e426482a105df176c3084235826204bc09988270836109c43b849510f9030e0f38131002603f409a812f01f61f8c026887b071a07cc30e8133104e04942bc80c310fe119c2f28763015e1084213887510fa1644435826106ed030e2ca81310266164c06141e7802604c4097813309920aa426782a1091a1d340f386110bb617e42c985950185079e00980fd01f604bc098848d0e9a122c43985370266209c2448877092a21f413384b1026a1f8c026887b071a07cc30e84d3024a135462d829909d213ac335886f058a0bbc00780e8809b004c07d80fd025e04c426a82af0ae60134246848b0e9a1524439404d802603f407d81e7009a04bc09884d5055e15cc065823510fe119c30c81350fc604cc41384d3055a049405784c10ec618b42f285790a7a21bc00c85c310fa34b42e6802d12ae18142ec45c3825e04cc098882704ce03a229ec1e7025e04c409a87e30266209c29e85c310fa2194133801701d1079e09781330262209c212842710de14f443e404d825e004c07e80fb026213541578573019608d443f86190a6e04d43f18133104e04942598381071621cc43785df0a9a14f43a6886910fa079c133804c8bc3004442a45df89aa0abc2a485728a7b13541578505019512ee2c985f8815719ac212853c802704d409781250262210c00980f70ffe02ac25884bb096a108420d8425084e23cc47a88e311f212543a684ed0b8a22dc0f781f31172170c47b45c589a604bc13282611172233c2c8867489db134c156812f0ee61d94300859d0b9a15e42c485c4892b134c15685ad0b9e108e26e85cc815704bc00980f7026a1ffc4218125026202ac45c801703de0994276874d092a23dc30e82650845125609a812f0ffe049426a82af0ae6152424a88ed00ee0e04426894d1a5513b64218265026a04bc07b87ff024a185c21140ab825e004c07b81350ffe210c09281310552133c27680ab04b6099c13088db11f2233c69688f7071a16bc3a685c70b3a16c447a84910c021dc405784730b1617e22e3c12f026203dc2d7874d026a1ffc1c684d3055a) (ReplayFast.packedGroup 6 0x3364687456187c20b0a2a7c1c1181d1526148811e8a870f8431a42c187c20b02299c23702bd14ae26184cb08110cbe19784d68a5309cc05e4525893a0f5a283c0eb0d4e335406d41ad836e06140ad815d018e06b2282c08509e907fe018831d09ae0d44184405383fe081402944ff86b60c72276c2750ba109ce139842f18d5013e0988135009d130612781d102bd12fe0c2809105ca00a2192c5b30bb90c76192831c81db0b7c01340d581d603b406a815d02be07dc0c844bd861a346c64f44bb8302057225bc5510a42175225ac4a1008d12ce2b581cb0aa9042605083cf02120302258c133026202ea0d6c2c5035a0b1428683930a9a15ca170c3ed05c20b2a0d6c1fb0a1906a60d681a9056102ae12380aa895f07041a7449585be0b22246c1c10e1911ce053820a887f0f2c21f447187c208d2233c47508fa0c2a222c1670889119600186f11191118e1dc84751a4d111611881530116217221fc3ed0771109e1ae82cc884b0b8427d84d7093e1542210c0a507e20f2c1dc441b86ba0c3466b8308874f00c41a9832506110e3638a84d918521b1c1c5c2c3066e10fc1864377814233021a4c45719363284186432985c60b2a18fc55109f216da18ec32909ad0bbe424830c85b70b5c1e942d980623112156c42f058d09860958462846b0adc5f5408583e60212113c00d1a4907be1598002816309ac05841df86f61d9a0b9c2b310bd04961c684fe8237126c25e4117814632ca00ac0a3002904560198d0682070acc67e40e784f631d2063c42d192102be05383b88157028c1054085871a020c40584fe809b0f9c160401b84a2057a00ac24b0415004e0fa81d68023132409781310542004c287801101f603f400d874d009a12bc259848b10e6005443f85e70ec219bc1778131026a04bc3f185370a9213fc43d4015825e04c400880fd01f6004c0268445096612bc00a8133104e099c09a87e30c36143c092852d10e214bc460803d063e02ac370404d825e04c400a801101f604cc07e8827084e186c0098085009a119c232887f0a5a21c2026c7650a1e04bc09281310982179c026887e810b005400880fb025e04cc09880fd104e099c09a87e30c36004c09280ab11820214233846510fe14cc4384085826204bc00880fd024a005430d80fb026a1f8c099882704ce02ac4608013010a14bc43f40ab83d622da042c015002203ec0978133026203f44138267084e04d43f1861b0026143c09285e7116e1d8c0f981eb015e21ec46083870a5621c200dc015002203ec0978133026203f44138267084e04d43f1861b0026143c092848d003621fc23385e70ec61d9405788b7070e0e340f5887110f614ac460401b8022123400a80fb025e04cc09880fd104e099c09a87e30c36004c28784d3024a135400d846510e2149c43d81f30aca22dc27484eb0ee621bc30186010a72167c1738873058a21da00dc013002203ec07e804d091a17ec00a812f026604c44138267084e1e0c09a87e30c360ab409282a905421ae4260863f0c5a18042ce85a10b3e21b443b80850bc2039c062801a810b04bc0998131104e1e0c09a87e309a6132420580c5018d01360988135025e1f8c1c3838d10e2149c43d401b84a617740264015802203ec00880ab002a0ab4269801106ee1744274801b0b3a004c09a812f026204cc07e87e3104e040c432826503de005c08a887b0a0a159c016886f12aa10941c581170d2605cc08d85430109046e0a6812f02620abc1508059038a077c4344117826204d409787e3071604cc41384250992135432e86b1010a0b6402c82b9068e0dd44394115825e04cc098801101fa209c09a87e3002e004c28786490e661ce431f8115046a18043a641158cd609940744015802202ac2698377002a19d415684d300220ddc2e884e90026143c09a812f026204cc07e87e3104e21ec437838d0c92109400c87390d620b6a081c011025e04c424684890e9a125443b40ab825e04c407e887c8037134c15683770b99005600884d3055a04bc09880fd10fa0ddc1d34011802604d409880150fe200440f581f3111614942fb4011825e04c400a81030036016443c81350fe2016c44a805d114a045c3a68617022a0444099882d09a60ab409280110236170c05586b30e1218fc334860101ce167421085cd0b12229a08dc42704ce1ada08bc2af0542153c0ee40118262005409a87f10266004441640c78bc2039a00dc1330262005441681350fe2006c008c78b0022310409880150f16136200dc103003604c400a81350fe2004c26982ad024a021432e80c7022e170c2e680ab1a32254414c4117826204d400a87f10036021432e8133105a049430d84ba818f04c409a80150fe2006c04286550c7e19740978879026620b42ce81170b86104406380c90226226445486010b661d3208bc103024a02ac14c80130c3a14842fb40ab826604c400a882d04b6098444c88970b5e02aa081c1030bb22702081c131025e177c081846f113e005443c81350fe21324150811b114a045c02d88950a9e16443084117802a04c408d88a50bbe040c23588a7025e11bc44f84af0c32006c43c8133105a04d43f88125190e22642d785c304ce18ec14c86430cfe021408b800f0032032444d88a9058a0c7208dc131002a177c081846b114e04bc237889f095e186400d88790266))) (q (ReplayFast.packedGroup 6 0x4cc41581350266214401c87e08eaf04d409781310eae21c401c87fc8eaf04d40978131007e00f43f1463d84222fda31cc0331a110f6e09a812f026222fc433803b0ff10c060068c6d13090abe005895285430444691862e83b304d4098882f12c1016e02d897882e304d4099875682930acc08bc63902a1016e0088135025e0abc1508997022e201c0ec896f0292265c05183db022e201c150820f045a0abc0eb800700620c041818be50d162fbc0b8805b032e31621edc9970292045c4038457132505c622b89688293265c051812f0266342c4cb80a3025e04cc449899701460f6c4cb880701460a8c15789970552052463681ae8293265c05182af0542045c0eb8807029225ac4ac898f0146307c02d414982e2265c05182af0542045c0eb8807087a001c1808303029225c41d686e917c21b342d585fb02aa07042ac89728293016c31e896680b704d409781310292203402d89010072224202dc05b00be239a0b8c997022e271c4c8897502e22f92403c4c9099e201c22c463d8c7a2f92449c22d01b521ce22b801083b300cc03981d900e1201e052812f026204cc46043d982c20b3c1ec4803856a26aa1edc12f02660f6a3f6c1bf18a1052609a812f02921fb4403803f0ff201844014807826a04bc09887e700c21f8a3f6c12f026200f402e803b10cd05263f6803b02911fb609a8131100e00fc3f643db8496036a0dacc5917c62f920a4c12f0262224c02d887280a301440da8005029106d602882a9055e138c1ed81b48c8b19140ca4637837e18da298c33f057d014629882af055206bc0d8819700a2001400884b193560ad44c284db132e189c21e89ab130a134c09a813109aa04cc0058953004e009425880bd05ce05841088c1b02760b3434183370e09230606e83af017922e61a382c283b30d8c0ec48b3837e05420a4c149096114c615482af0a6206c2457c4a308150a46454815f05220ac2070c43501c122b6420887f0852128c20745f38be617e4226847f10fd173e2e78c8d115710cc1dc48a982ba07dc0af48a782fa07240ad48a58396056c1018554913f154c1b2860e9137184c17684a51081226621784350771225e16f802889db10b427648958402026a445c42908fe135a442c28d01be011a2fac2810be9180e2e380068b7f16fc301486983f2155a2c4c28b0b110e861d0886884db0f341dd409384da024a126c2b7188108ee11d8219041507460e8824c910702ec05f848102191bb6123815c812710bc376402d8126062c172802c86eb349c1ba487f814e0eea25ec467097921f61c9854d068121ee111801490f3092c2dd487797fe34a43754875881a102c437c42b059112ae03884ab00e921b6243810c90d703ac06e4869840a025a432c4370b95217e1b28b18897b10a425e484d88ea10a424d84d6876f0edc660430b80620c2a30ac2b70c2910e605089a0855b10e4156458b867e162a425c087005e0dc41b480731802129c2a445df8062106a197c32f0bbd17a62f485d4835b137426d81ac908b2fe4506484398d6132c086406f836e0b8c0c2806e85df0d7c166424f80660bba0e7c24f039e057a41dc447178520b61ef8827867a1462037c15b00de00a240dc2010131202e252860c852b0a5430947ff8bbe159c3ff468182221a0237cc16510610fae37c83ea82e31a3c21e81708c67044440586328e771cec2da481986d226042ef87ff0a120b22257cc4d17c212ba405c66301a1187e682861e8fff0da40e985548fe309d4646474d82221d323c5c4050b711e0e0df884a871306b4273432f89be138c57e81d307110cb6196832e8ee7067c0ca47718386212a1b3c36706b2135a1dbc2cd1a3a0d6c1db476f837e1c323b6cc2517c91dae1a186308de3111c37886d913c91da61b282cc8c2f310430b47678b2a175a3b2c00505dd1d8e1d2816a83ff0c2c22a844f03fd1d4e0e18c0e8e9b269c04041ad835a0ca22efc37106d2074c66789810e9a177c442474d86e20da40e98ccf1302221401082c889ff0b8c4cf430b861a13fc185474b8516075a177c11505dd1cee2dc828f19890bbe4c1835f05920bbc16646e59592028c5a74675813e1b922e3c5c70cbb027c33a45c78c92150c2e3865c8e7309bc2e8473382ce2fa2384cac301462d2237dc0a1155d1bde19f8c030e051b960508b628cbb027c5a4456587aa1c0a1ccc3990ac916be2d784df0cb91aee36e86be8a870acc2a146b787c22322359cb9709ba2e4202ac055020203fa1ccc3991a1d1ac650884e3146d171e05085c68c872c242708b0c8b8f171c3214635822218d2351cba309ca2c12349c00d033a2fda344c4e1146d19fe1598a33001a2152255c4ab023d05a619b81688b8f027c2e3467d801a16ca33dc6050bb9171e2e38675813a2ad231bc1670c6e1c32335c1d3150119762d784e31751195615984d88c930284321c09f169518fe15987188c770acc1a381c5109518d61f380d08c5b1b2c27b462580f600a230bc69b18b118461ee80688c0306e400d45ff856631022fbc1b9069d178615983e11035177e10085c2871b0f841c645c787c200141c6c2b307191716447856084b708b407280ce81d30334068825b01d1170e0ad815f04d606422d9c2b310a916be58384db16111646302831e88cb0f8415984648b170f842238c2e8b1307e415845658c0a) (q (ReplayFast.packedGroup 6 0x2d1c00284e309be26945a4899705621d9419b8b5114fa070c4cf49a58b8e2d1c15a86f30c9126861168680933f2d4453e874d969a1d345a746e58dca267c6888730933f2d340518ac6932f0b2400282cd061a094418449559326255453c4993837e070c59c45298a5203020f5c44b0269035e14680d6810707ac01e80829323128c65a45bf93fe067453a41258b7e04920c6c1f702ae06324c7c0cf189605522c7c58f09d9253e263894e91cb0acc472414383fa050a063c4e1018d01060528040930b027c434423b813e08ea4bec369059123a604f88e88caf10c432b49798146016a14ac4ad05290c0616e830092eb0ad4609481b873e008440d49738e321a7422149718fde165a4b7c33b083925ae0d18a0c92d327ac542807d1451259e25184a50ab1021602e808492c3128c252855092b30e4c2ac49578c0a331a4aac1c11525254e215839f026925465528a7714f62a9c53584451551253e26880eb05be10224a6c19f14290aee24782ba810b00f428a80848d7306fc0e18b44882f05c41de42bb882e0aec1be83eb87d61ae24a5c477093604d2480c2b7137123ee31189f302ce277a24ec49d089e0d4409a42c787fa0b1a12fc25f0ca923e6053805a91ef09245ff48f5867a300c64048f38936103c265845c91db111c68b45298a520ee210dc21b044204ca1a7c1c5069d223e22b8304886f0ff41ad843705951b7601982b0837b0ad418c81bc8d7f02dc013418782660aa40c3814a8a9300bc04384aa820b07dc145810488332f8c613407580e6152403a40818386110c20c80808c472774583816d15d90136447804c883b11a420e86bf0dba188a455cc9d09c2031c6314375860a0dd41664123814a20aa063c4db018e22ac09148e9843e083218bc033062d1c7638e8bf291cf115c41c48e589b20d1c54145b98b72163c10548e386aa0c22457c2cb115e0b222c4c0eb01b50d961b2858891b711f409a48cf8cee0332463c22504151d2e687855903f61d2a460c405084d22fe088889390ba0344445c6670e91221608388c290e7088c055486b8462134a34fc4d10d3d128625082f48eb700cc3ad48698492083a428c3fd026107fe01881fe8e870e7c3a1484d80620c5a424c00113e920be1dd83b908960fbc09a4095840202522efc485017901c603885df00f10b9e075802b004a0e7c17346598aaa1e6c2a84401867a1964569412f880204bc644482b87fe04c22c3c71d0b0d09fe13f80bc826304c41de480d88ae0eea28dc559059a17ec28d4807840609ac09948038c0a154a3f7c5dd051e083a3f1c02f02411f8614d82a703b9095e12b81f50536077204bc1f9012d1e6e149860e8ed30a7c3074509840614246684205840a21a23aac1f309d6316a3a1c2a5054e007c07a809b18fa0262348c35f060d196e093838100ba125c32d465788fa10ee1cb813484f710ec13d85cc884716b421684228c8f191c58b81a11425191e0cf819d148d108e2118c8c87f30fe41de463d8516004231cc9b505c204d41fb87688c3f0acc34889888bbf0e5444a4437886e0e4409a43218dba0c822e8c9e1169a0b545a3458d85ba04d22c4c357026905260b2800b02910e1e0ce800d181d020e1c3846f0106179c32386568a4b22140904501893a0b32022c04500490d3e1a784d78222319a020c3c707fe010425844d58942129c42044d382aa312c06844cf813a21aa264c17d030204ca25ec4a5081d12c61dc85250779118e17180288587054461a82c2884b0e441ce8d0e8023004430f441b802216221edc01111150ede00884bc86eb0044426436780220dd2148c01105210cb6008832c869300441b341ff802207fa18ec011076d0c2e008830a862f00441a4431380220c72180c01108490be600885de8563004420d41a9802206a2157c01119ad0aa60088cf684f30044681425180222122020c011008107660088c3682e300445a041358022135a099c011056104c600882cd093a3474231412f84a205742dc850104f2163421985d0822708b41ea885c80b7092c10740519982115c002830c809f0f8419e86c0802304bc0ec89b106020044089830f10060be44d54011809e00444b7404f85522584017804f06260142008c1d91362044c187805b09a604d409884d5099e04cc08880a1062602f44d58331181a1b4c61d8011132e0ebc636898509620abc0c9802702e201a43aa82e6862707644d8830190e62702154c9c103b226c426784d5022600dc439833283b3076401b83a5132e027c1548cae83b3004426781d9074a132422c41d992c200c4089832b0e8631b44cb4199837e301c62c4115856e2152089c11303b20454097c43d0021045602d89c1022604544b78111025e066415b879b08ae26c20ccc9970332065c180809f18da083431e8984822b044c4e0811500b506664e0811300b60f6c088896f022b00cc08a8639192e326c4d28337087a32c44d84113932e1324267801108b2029c21e813502621f8c4b7805100ae2584180805b07b6044c4d58803129e04bc0018c4101ee1b6434d820f0fc2303417d80c906320c4c18b8337137601dc27081b9032a066401e82610fde031c3fa47e1826a04c409987e1105200f43ef47e380b6044402883db826a04c402b83db12c10aa626982a9099e04cc1e9822511051d5e602820e87b71d5c1ed47e18262) (ReplayFast.packedGroup 6 0x1d8462a866f01be241463c892481c3235446887fb119622f4481803d03f102161c0808504c6085435286ab0d523154356866f0ebe038411988dd11ae236423485e481c3037c119890d126e31e449a40df892e0d2a042c9691002049c40488170426208a041c29305da074c24f809d19be055c23a80830942036c07180e101120214203830109ca035202ec29305da074c04e81570af2017404184a1010b11d407083d281070ebc14a80e280bb055c04e857901be0a4c176854b03a6127c2e980c519be0534025805d010a020a04ac157013a127c66f829305da074c042c81b059209ea041c381010a02542c08939128a020c40f4095870224f44a488250107096404140858afe15f413188211276251c041c233025a07cc357405d813a02fc0ab809d0af2037c66f85d305ea07b4025829305da152c0e98537093e07dc09980ef01d612840718089080e0abc281874303220514483805d0af6234c4978813010a247a02ec8cd0e4a203c48e805d0105012e14982ed0a96074c2e9809d03ee04cc66f815707720fc44068123052a05c406d80eb0c3a012c1d18095020e0302025c04b006a001a025c10700960a220f6c29305da074c2a5837d0ba60e0429b809d02ae24b44988933122e097430d841f052a2354093812301d6187448d84eb0eaa316c40a81ed012a19b4485461d8a060baa20fc15703ee0a4c099809d0ba60bb40e9861b083e127c0628cdf01de1284071808911aa101c157874312422054234865a8c37128406d427b8942022206fc5cd04f610b406f408981b6022407144ad8182042c22c43818c3a186430d894886fb0dfc1be83811232206c40840e18852038217ac2f51246249c2bd892885eb12b417a893e895b15fc2c0894285eb15f44a04295895a0a540e982f4915f07dc5ef44d3822206fc2694767814e0c5a3a4cbff0dd60a3c3b3870e8de70f7c38146d7856e0ad45c746b180aa330a276c467086204d2124c9a512210136026815b02fa14f41208cbf0792092209dc19f027509260fc850f00aa1a24273404d80aa01341064225886602ba026c53d02ae07e428783c9046e089410f841b00520b3c1c4853d0492256c5028a3d009a28ba10bc4ed0b6d07e603686b081eb07a409a406d80da271c50d80f5146614f415b89851432059c116883081eb096c3c5806d943607e44e380f502ce05bc0b086d713a601540038a3d143216f44ad853d140a08b41f185a90e8e199403640f58dae03d44e3825b03f228f410b895b056e1d2412786f314611d2615b8a190bee27f210bc5bd00aa28141f1853d045a21743a3873f18561b2c10b84f7077e0b3c16588af099619e6217827e86430c8433c46d781ea28ca089c39d059103d64e389cb147a0f5407a816102de059c12d8123138e07e45028a1913a6044c3a3866500aa01b400340f5938e272c36b8a3d00aa0eec1ea80f5089627344e740f5947a03d43a48a1904b6048c1188a048e9303d44e589c7147a0f540fc885d0e9230fc0a98a1881eb096c4e583f707da04d44e38a3d07aa14f411680f506a2273e0fc8847056a28c207ac25b0a7a08dc4e583f707da04d436b812300aa0b2416f80f504fd1b5e51e825b077e271c02a81f902261cfc36b870717e50cce1c783329397096c3f6c0550261039e12580e68bef059c3f6451b8bee146a31fc5f10bad096e4e3863f1396286c12d82491479272e51789c1056607e45198a1b07be272a4e6c22d0a7927064e0863f03f2286c4ad8a05146e136c5178a35147a0acc1f389cb8a7a08b442349c18c7e23dc50d463f943228bc4e389c1182e30fc31f49c98be617524e3ca3709b628d24e0c22d04b714f450d406b85e600d2015c0eb0e2200ac100806b031e0a74090406d82b6057412d806c90db17fc347478b80aa2142073c0551996039c3c54699850e21b2344c21b041907e63448a3a80db00ac012806d03f21a62489c0a705360a9c48945f3814e17cc140820c93772c545f244a9900a12a244fc133114a072c0ad8807113d12a625482cc9373108417345699156181468783ef096e15a40b849b180aa0a8a422c19d108926ae02a80068b9f015437a45b18e02054a137c0a7077211cc2cd826f0b62173a4d3c0150496163a089c0550a7a044c09844078592101a4d2c26b04e211ca0c6c26b031912ae14f84aa934713240ad4117837e045a4cfc3d109cd169e2de85a68b1f1814631858f0b6d265e1a38172922b0cf40b94913841e176c106828104d204ca11cc8e90266086411c820a9223062c099490987c622fa1b0c361026912ae10084aa920f241c48489110b022452484c57f0afa244a483c90b121215ec483476b93461dca3b2c00b001a274213bc27719cd1cc65b9844716d914661a185188e1332a467482c88cbb197458146e5888e1daa196c32d0a69190e32184e509c62eca339cb0109c62e1232ec4e5172d194600589da865700344fe4055813e0152034c34301010156034813700aa1972034c06915e506f60d081bc80d3192415b85c7168e01a453e899f06562bec384432b89be138c002899705620cdc39881c30dc901a62e38b470eca2bec5a4405595e6192402a8b49056a171c3798b4680ab171c5a38005132e0ac43b2833716a229f40e1811100d2194461d86730d2e1dcc2218b4f032e067450d81e7065610f402a499f8b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1862bc800f056e1b5c0ff8b9f174228cc26e8b9d0aba139438486a3034606cc3d6400f801e1384030400f810e03d40078145094a042c06c888f08ae31c41a883db0bb503660a280f5001e1294085898319c6021c0088cf5056e2e8454681c301b210143038ac505ee05d6088878e81b3051407a800f094a0adc0088cf51832102a030c14501ea003c00882b700c2042c191894b06b6129c1fb84030eb62e845468ac502221e8c3ca85390a461e72030c08701ea003c15b898303ca07c40308c71008e036460c4061801e07940a2808703e201841bc8175026907c600781e5010e03d40f8888f08ae0d441ed85d483e3051400781f1010d03e607c878683e30f4c0bac44f0bdd018600780f5130605140438011056e31c45d08a8d038601842028ac502221e3c5a5898503b5018615b8c7100222e844c18a8d03862e8c2878ba502ea004415a82b709d216f403085cb0f921e7c3e884990f7611a4676831b0fae1b6c29c86fd0f9e112424e87d4810f051407a800f010e07c41ff83f707fa042c4c18ca709c213a42e58208842716f43cf4209977e2ef45678a990b7a04443cf41f1856e2e9a043c4db175d003e007808682af1aec18d400f801e1b5c04bc44d03d1003e00782b501ea1b5c1fe8b9907fe2b0c0a283d509c22e5c26d8b9105920d240f988bf1515021e15a8b9a80c313a42de85cb0fb9003e27080f5056a1b5c1ff8ac307fa2e640f982c5059e0f545cb800f13de06dc16f8b9110ca16f4449885d0f9e055c39f80e50d9613dc278816104ca0dfc0f88087004a082402c8061012e1eea104c497056a26a44d682b3069a1b3c14c4087856a009404381111515003e15a80f50dae0ffc56183fd03e60f540078017856a2e5c1678b9905ba0e7c5c888650b7a21740ab877b0e7e005c316400f801e051445a41f38dae0ad41168bff169107b60f6803900761ea20f6c789007a1e1207ac0f503d70acc15b8b8083cb126c251830483af00cc47140f582060acc07a832303ae2b045c68b4708ae223c2ee872706a633d20ebc10301ea131c0a280c5081e06961598b8d168e115c28585dc81eb040c0a282b301de03d408584a50bba2e3207ac103028a03bc18284a301e9055e067888b0b5105160ab82b7028a0fb41fa82b5171e0fcc5d2842d034a093c65341a5856e13845d1879f0b7a05d626d8b9c82af0adc0a283ed07ea0ad45c78ac502ae0d7c0888a8c82af21bc0a2c4c509960adc15981031702055c0a2845705662e320abc10302ae0acc08182b7170210a46388b8c82af0bf421482b3056e1c6c5c0414583ce0c341828005021610a433c412d930611dc3ad4089800207e2024c13502e20fec1de4023987e26ea008c35d0022012416488c1059a100c044839d004613ec096402386ba012416683f508060b244608089073a04d401184db064e0c141ba847b0fee0bc206dc8fb0c46036c0b78b3480930be41ae8049060a0b24213842b01c6037c1ae80110092109c18282c9072e0c3c15b80230dba28fc54c8bb5034225944fd81b719b620141078b56809310f406f80110dba109c1ea804901ca0eb454c8acf0dd20444467404981be0e9400880230936116c23d8048825b336c3b481a4817f2edc32080be811300441ae85550aa202243cd40ef88a207aa071c10b0a46258206fc0e301be00441ae82c9084e10ac1fe83f702160c1422580ef0269042e19383230269038e06f801106ba038c18483050062114422582c9084e10ac1fe809501df0e7432c40e3884e0d7416483f70046094432b83ba81bf2e9c008c0230021022e118811d011616aa04ac135066a126c1824023800a0ac2008c35d0dba008c04a830508aa113c1648427085604d41ce82dd0aaa154430585d3002214d4431835d012a0c241648305089e1154213842b026a223c01882df07aa10f450d8b4b0c2a00244f040138026003400489dc8027284400589d28023004400940958546025206dc1650c45035653e81bf165902fe0b684f4812b02fc04a802306ba109c06f82730bbe09fa05fc35d059a0fd406d82af0906176a04ac35d036e0be41648427055e10ac1cb80df101a025409a8327090a0e6405e80eb08150256261885f094a0cd429385d880470d7404a829b054e0a9406a80bf01820ab4143810b00460b2415783970bb2182409a40db85920b34201843a80470d7415686dd060a11541648427026a0e7416f84250aaa1544635809303ae008c0ae40d5841a0d7416b81ff0592109c1ea80df111e0c141ba843d08ea0b7c1e984e516962bcc3b28614812b02541ae82d703fe036c21383d50592220c1df80df111e0c141ba845508ea0e744a7842510ea0f4c2aa809309c213940dc820b01aa2d2c15b80e313ea2cdc5848a3700162112071c1e5032a03860d0819f1421037e16482d7072e0abc32b847d07ee129419a85e907a5036e1ae84db136a0dd423e8334812b0d7405f80c1055a07fc08683c5090a0c12044c961084d02160ba81770265020e46f822680bb1704104884680971344263832c8047020c025829305da074c25080950106017414982ed0a96074c29b849f0ba6055c04e820b018a07dc0998cdf029a036c071808908460ae416482af0b36140c01180d5026e03040a28cef095a041c1bc82f3010a038406f81ed1251037e06f85e50bc611ac39240df8eb2) (q (ReplayFast.packedGroup 6 0x1d463882b701be034c096830900620b340078bb50226062467087e1050a1ecc3d385150f7106260698017020a095c0c44113818207b42258451025a0b341f68113026904b600b81ed018231c41a880ef07da04b20f6c01718bd07ae1ce813483cb20bc22883ba83bf0c141a98360834b167c064838307d1030615980c08347136c6564105802e04140d185130a2e1f1a0d1c0170f9614543ec41898f661ef428887b8820b005c3d781050f5105d602a8bf481a7034c29b81b902ea25540c4815b00421fb406982b703862a320c4c0d30566070c54441758312005c15b82b3130605d20c4c0d303720ad40d1802102b6070459840d3856a0adc159818916fe2e3c06987ec83470ad408ec2b3023a2dfa0cdc0a7026106660528c388313062415b8ba10332115c5dd407586be0bbc1e3807483330acc0c48b87002e066454980330d2106660c482b7174206e44c9815b0042323a0c4c2b701be0acc0bacb81018303045c64145886210ac057412d815e2d5a060c0170182001664d80051981014602a843e802f014415a82b316fe005c08ec2b70fda2e3a045c02f18c101460458017023a01441598b8d0116005c166411d856e022c00b82b3059a2e0207ac4370e75022e17f89aa802f0adc00b8ba701ea022c00b83f707da04d44a5847d10fe2d5a045c0f5071e022a082c5110f59040e0818a5d033a2c8a081c1a112990086010810301e9036601980ef060e0c4c06c4103802e0adc5d383ff159d03d615980171719008600b82b3171a008400b82b707fa2e9a010c01700422efa045c397059100860698161002e003c15b82b307aa2e345da8ba701be0fb41fb880b1776040c082813501de11840458b3f01ea06e40e1815f153200cc1af802119e503d600b83d502c2034c0078bb505662e3415b8ba707da0fdc06f810301de04d4230808b167e2eec07a8a3f185a1a5c34a8729182a22ec588817902f633bc50b8bae81eb0acc00b8b8d056e2e9c1fb83ed01a6037c062803106260c1c1af8a99194e03d40ba408b856e0acc5c680df177626fc4e1811d011608c40e0868b0d1a17f44c78bef0e561d140ca8c2d0b52066c51f826704c222dc189855f0dc21f1c2a281df0fa504161598b8d02c20d4416482b3171a0d4415b80df17760b3c1cb82dd073e2ebc2ae83ab0fb61f3438f853f17de06546168197199a28fa081c2b3171a080c28489868137130c26384c50936128c185809480eb00cc03a89530591008618382c904020084189809a81eb04145ff8b5681a70ad403ecb9b002f019c00b86d680c3067c0cc401780ce030403083d507da0ffc1fb83fd00fa025c09a8357056a0b2416f8ac303e6005a03ec09700f9017e08887950eea017c3c74017802e27ba04cc27518d101f606083ed07ee04d41fe806700c2003c15a808100fa33d46558b4880fb175c007806100ce0ad42f98b4880cf0304030800f056e037c033807d07ee0ff422b80818bd6177203ec06701820adc06f8061001e2e845d1808100fa2e94202824f05b62b146538a8d022202643cf87950b5a1e8c29c853f0f3a1e3c0fd84f90ae101f6060824f01a6167415b808100ce03040078a8d00fa2b1465381110f3e10b40ff8585012901f6069859d01020adc060806708060fd40ff813514660b240608061056e254c16f82dd13e233ac03e877a81a70adc04080611746019c06085bd173a093c16d8a8d01322b1420183f50b1a0b2204cc00f018a044465387970afe15ec3c88ab90f41020615b80611746030406f8ba1001e019c1ea833709460d441af82c506ce04d4546842d085e0fd41f98ac5174a02040698099069e2cca04cc055056e037c26f8389013214341a0815a81330adc4f88a8d174605fc04c80f500fa0a8c51940f58ef215fc2bd877715721df2069c4df056e2a345d087c50f0203d4286816101a62ccc1c4817f13e2026400c877a81a7188411880d281eb0adc5d084fd0682056c3dd81c51665020615b8ba1173e33a45b88b9c80cf113c2ed80c1099607fc096844f056e037c0078487090611fc1828c71066e2e7c5d08a8d146606840e1844301021a5c5ce8c3b09be019c0d981ec818303042ee81eb056a0acc22b8b7e81830adc1598b8100aa0ad41598b7f018201840078457101a213418b842919c60acc07a810309be2e245c58b830b9616f407e87d482070acc0d9864701fa1eaa07ac2b301ea06cc323878c81eb0acc26f8b8917162e0c2e5821281830adc1598103034a2e02030c0c1020613740608579056a1acc03080c101ea0ff41ff84a50bf60ad41ea81890c262e645618145065e07cc54585ab0e8e199408880d08313018406080f507fa0ffc2fd83d5051e0a4c0af81458af20ad432e8b9915862cc40b3808a81eb1b5c060c8e700c20adc1598b8101be33d402a820f1695018603088e7056a15e432e84dd0d660154030810307fe2b0c060800f07aa07cc07a8bf5151503d608880d10cc2198c5f7868d182e2cc45c9819f0ee6110c0dc8a81172903062eb806110720ed41d785ed078a16540604061856e0acc03086d700222e02030c1eb0dae01841f9842d0856134400782b709ba15bc5cf8ba1174a2e742ae87db0f861f5c2d084ef0f821e94164826b056e13745ce800f173e15741af8a8d09ca22bc0e187b881b301d404d8189053e2632043c23109a5) (ReplayFast.packedGroup 6 0x2a245c18b8502ce01821bac0311846147c5448b8315820cdc0df84d70e190d9e54484db170a0d860cf834a86bb07c41adc00d145d0d5e02a826286930704069427b833a09ea0b2c85b04b1045e0b28116852b059c12682b50d1e16c20efc00d033a0a52085ccc101360fdc1f6810a8323028442640e381420c5a06ec0e301ba064426d89b1020602e20c8c1df01b9026e4068cc108ae026a06ec0e306922e0412780dd154206444d885be81bb07044d882a114b6059c06e806103f10d2602a884d06910d4e02a8cc107ee115c2a0880d12e2164c2f983db0a5a0d44447434983820a840fc819f032228d2071c0e3170200445d040e381c6077e26e845709b60154660880d03be004404dc09b0a82326404041df80aa0c5c5448055109a191c517800d0529038e07181df00222e84127801102ce115c0918055063a21342a083d506922aa45358a01046200340ce85a2869b08c4146434981ba29940438a0883bf038c0ef8055056e2a6c0dd82db82ce0b5a0efc055062e21340ef8a9f01ba29220efc055101a213418b81df05b6059c0bf822d1716163c23941df82ce096460a81df02fe08b423982db856e29fa0efc3bf0422166409f82db001a292a071c349179a2f1422b80551982203421480e30a1e267a071cbcb03d2038c0ef434b85ea31621a4c14d0022093c5eb8aa508ae048c5718055063a04442a083d517b21ae44354341801a25d20fdc00d033a26720a0c1fb028101260528048803b094436382590d9630542bb800b02de0b54507801d08020b5c2988504866b0cf4128832f8c621b1c5214129867a04a2196c19d04c50c9e057832710fd0aae1f382aa864f0f5421e88f486472dd432a431b8b7a05bc27b43138b7a314a187c00d03e10c360e4873c82531b040948974861704a4318430989fa200a183c2f7190103b604880ec85ff029c10f8107021203ec46142fd86ca229217cc2f712290b7609a82dd00e9085e0cf821682d3002c0f8415197c22fc4302815302a208b40dc8c6302d2156217bcbf104650bd634e81ec85e3059c06942ed87fa066a125c19f04c50176202824b0b710016002805c85b7001438e42d7800a13ca15bc0050bed045e0028116856b00145fd42b3800a169a158c005108d0abe0028972855b00142e042a5800a26f2150c005070d0a7600282a0853300142574295800a185a146c0050c650a1e0028770850b00143a9427b800a1cca13ac0050f0509ce002869284db00142a74265800a3442131c0050c4d0986002862a84bb00143174259800a19c212bc00517d9094600284d8846700146264227800a3102001c0050005085e0028bf6802b0054125821710f108560028167075107fe02a8605115607fc1ea83ef066e0b0c10481b91005084e0b381c1067a1234161868f07aa302c6418840841314841c981710ba907fe02a856883231064246402b8322162435384a70055055e00287190d0a059400581570e0204fa0fdc2110dd501d603a82ca83bb059c0ee41f389721a220f8c00510a907b6002871883bb08c40bf41a587be0b543908c3c83470014314896a811f023c0c5802483231c440c88c4e83131c44627818903230804135818e8313001c3538589080600aa0bfc0051061055e00286f882430efc090412d97e230f2093c00507c904860028586823b136c01684bd139100b605383f1009208e4075802c80eb01d41644119814e20aa05cc0050171044e00283df108d0416226826c81f704d41b28494817f0cdc05f40f9800a1c5207ac38f11b5037e099817f04a903760ce800d0c6d034e0028c50818314ec62d407d894613441ac840e80eb0fb41a440678a4a037202fc3bb076e0ef2021c04301f63032023c0050ed9005e16f8134800b005c15a80050239005e15a800500f9003e2da87390b75001600282b3056e2e0400b8983001d00860c8829d05ed003e00282b7174e019c166835b066e003c03382b701be00145d08021008e04841468c18808f011c06282b701a603dc5a586fb10a6037410681db01661e1a023c2b701a61e3c0ed895b1695008615b8a8d136626bc0698017056a011c56281110d6a1e4c3cc87971876194c23484150d2e1cbc0ca85450a8e0e1428a849102ad003e15b80df002e003c184846706a20d6c1b3400f80ce003c18182cc801f00c400b8067056e037c002830506a20d6c1b3846108fe003c3f0802100be07d4419405f834614d2010c2b710fa06245cf400f81a6005c15a82b70f661ef43da87b70912112437e87590bce143c28b818902321e9a002c017018201d4010800f00ce0012010c2ef06be00cc1d78306801f003c03a8cf10dd62d5a007cb5701a6008406082b701be005c03a87bd001e0d441ad805f0f6a1ecc2378619108233ec225830301de1e3c07a84ed082610cc21a8127092618343d887bb0efe06943df405f81a60ffc1d78ca70f6e0d9c3c7848101f1003e06980210f7a01d400b80c1001e044c1ff83af194e041441b87b9159e0e8402f8a9882270b340604105802e034c3d985111769003e060800f05990086010800f0fda0302010c02110fa2ed408281f500ea030415b80df03b61f840c481dd03620a2c22f82a309be05741d8817919c9008603a801701820adc06f81db059a00841d7815d106e0a2c12b81dd03f604145da4075802e07b422580c108a2))) (q (ReplayFast.packedGroup 6 0x23a426d81b3146e1d8c51e823b04e604cc0c5808d811a07342b68206858727dc01285e115950ade00681da84eb0034030801503b6096c5fa84ff0025096e0068bf5145d090e11d82730a920734099422f86fa0d2210acbf51481076e5fa8a30804b03ac12182390316023401241c197ea287a07ec3d5059e03f20dfc00d1465033e06781b58cc603e20b4c1bf05a5045e0008a3681fb313c41e86a6808f08c402340f185ee1bca06dc9e717c60d72043c33d0c61010619e870a802b015400a402b95f62d2a00ac015010e055c53e40158082021c00a802b01b629f40308a8b01862a3c5348a9502ce00b41098a9703fe2a4a06dc08714fa00ac043801514d20184545804111d2036c54984db15221d240cf8001152e08ec302867b026610f42b688030aa206e419b864481b733ec15c814d0a6e0cf41938149038208340f081db04b61b1c05b8c810192215a016c3e7088900ae0438a7d002a01040438cfb005a00ac4ec40d3859e0ab2016c02d13b101060b4808713b2021c00a8061029a01045448097069e2a3c4aa82f080830534544832909b601045348a9107ee0fb41fe809701f62a5c0cf8955046208ba043c015010e03c400580d313c2002c030821513dd034e0788087002a03f40a680db01a503f604b8061001627bc4f6804113b6136c4fa81bf06ba1dac34b833706862f844fb89e713f2150418082c681e3021c08b838713c1037630289591005021e078801500c206d406e8b49067e03f40df8087087a0ef41ea8b4d02ce0b0a07ec14d05ca035455a876b09b62d3a06ec0f101fa005403080f1036a0374436838e81bb0b9455b863b16d2136c06e41b581e200541c38215036907fe0ff84e684b707840ed8955118906d600a8cfb00c206d401581bf17222b0c0b3870d022209e43458b9517de0d745c984e1172e096c0ff8b9884b70f9c1188892836b23a41728ac3037e09e45ca84db0e922e4c0cf876b041a06d419b8219046204cc1ce8b9881fb0cfc07e402b857205342678c230b1226e41ea802b045a0f6206ec26104ba2f845f78be506ba08b456e80dd04ea096c5ea4215810e0d8421e86c70aca0ef2078c015029a0c7c07883a3042a0adc5a6421589b606dc06a8ab506ae2d3a078c061002a025c1a783a3073e05344aa8215056e2eac563834301e20d8210ac097069e2e4410a8b9481a706fc069439f800e00d426d809711d20d3c1b9874904910c7e5a3801500c20e7c67d814d005a2b040df8111075e136c5c2876b0ee60cdc34b8be113ce2e2c302874b063d0ebe5bf81e103b62e1c1a188c487471d3c1ff80eb0716114c292438b87fe133a1a7c43f02620fdc07d40fd80061b6417d80fd07150d1607e897485cb025c6118421006a012417280910e210c4e1a1834e805b025c121802d099d005600a8a8d002a07c400589d9002a07c40068061068a0c4a1bac33d0e5a05221a2ca7d13fa0d145478167162a05fa1a2ca8b088e023c2f08a68862700541898afb15110c4e00a80611515005600a81f1029a3254169c37501a5021e19f81bf010d005603081f1002a0e8a093cbef088500560a680151692035419f8447010f191417d81390da62f844594015802a0cfc223870506c10056005800d146227bc47481bf024e2e540438b910e1a1a3c345868d0d8e30ac5f787450ee62e4c1698b990c0a08ec13981330ad6343c2708337002a158456142d3972226a41ef89890ab613841d682d305a20d145cb84410625021e47482b9011e2b0c1f0808709a62e641168605047609cc63185b7026617242b6896108110eae302867b0753175c23c85f887470e8c1c08afb168d0e8e1c083a180c22d221cfc2b717050e762b68d0e8733302c32a43978056308a1c7c76f16c90ad611382b486e706dc1948463094602441b942b58d1e0ad2047c0eb0486023c11c42b582ce054c38082b4850b0674142438b837e184412e438582da034a030c061070a00cc30143898caa30ac36383df071501861c280610712093c57a4389823a0e121c3c22706c10e160308af300c229bc1c1c05507010d2e0d0834a870308cc5f089ba824f2c54093437f80222c021b0c68f13750d5e19b876a84f306fc0a4834701e3194c35a406181e200c4301806084e7091429e425b866e1642126caab1569052634781c10ead03c60a48a1b023a03c20efc5c704c5052633e8060823b00cc62240f1823a03c454782db13f903c60a480f113fa068e0ce800d06ad03c603082b901e2096a08ec11d14fa04740a4c1df143504760a4811d13b227f426d81a315210476030824d02922a344fe800d033a029c4068cc108520f5422b87ef0572089c360869b066e309c4478a9308fa137433d811c829309cc0a440f1801a089c078414980c2004c0df8149044e274c078c68f17ca08b40784273849a0184139800d013e28cc22b8cc1101a23a40f487ef07aa09240168a05010e134c51e822d07f2082c05b827884e706fc15c82270d1e1a6c139434d894a1772126c061069a0cac1a6824d0d06171c0fd89fc869b0ae41a6800d04b70d8412d437d827202e21a6c2b9049a1a3c34d81bf04e72f943b9822d04b603c6522827281bb0f9c1a6406781e2019a030c9b100c203741278011001a27f451c834906eb04e41a540dd822a03721b3c00d14690d760df877280c3173c1ae836706ea) (q (ReplayFast.packedGroup 6 0xdc38981b6806f063c2ac8337058a1894032401f82c6029c09883ed07ee007c43f81e9028604d200fc163014e04c41fb83d5004e02cc17980c319f60e2c4288037087a0f5c22e846118ae11ec67c80bd036e0b24072801f09ce015c2878197015a02a456740ad94f202e44a840a98222033433080a90daa03fc60682fb06720c8439a402782c633ec1c580a705e6066c10783ed07ee090411b802704d6072a013c163014e083c11b824103360fdc1f680b3018633ec1c58851015a21fc0f4813505be12fc04882c909ce009c07a8157016a015a056c163014e083c120819b07ee0bcc05683d718ae11ec0848cf9017a087c164801f134618f402b40b382c61bac1118163012e06641fb83ed026a0b7c3758091004e02dc059887e8333029c05783cb082e050e16f80910d7e1baa059c45302c623a404b831f0332029c179813107da05c416f80910dd60b2401380290166332402b81fd10c2050a18fc0a70336083c25c83ed07ee08dc4d184c9026a106c44b41638f16058a180c1c30c9d01ae035800685fb329c25a83bc82c729f4050816316ae066404b813102460f541f683f7026a0b7c1648337072a009c07282f1956a2d4408881c3019a32f435a421395da003450c416394fa2d5c17884e3169e058c10941b5836a0342178c2b514d90b963288aac85972c4400589fa856b2bcc00589e085033194576427d93fa00244ec4277865629ba129ca6f001627620ffc9e10012286a022c179188626ac0ae828b04a6304413b8044838b003451e419980aa07fa087c1c519761934369810f17c230140cc427b814e0e02138c237048208340998281116104160f9810505f90886053820f046e090413882210dd509c6428889e84db139c053820f046e09040cd83ed11d2025c0998365096509ae053800705fe00d20e5c1330396268a12dc1c31971090e16582c907da0d9211ac15f02b608b40b08004842701fc5aa41ff812e0d3a0fdc19b17fe0f54116828c827b089c085c19f0d061a6c09e88df0ee5028e008810a811f028c04740df84d6037a0fbc1f709550546261815083eb00441a941eb893614020edc50f03f106be04e8588828709c40a1418b87222642063c055018d062604f88c6802b04dc00a4183814214a2073c3ed048502360538bff05c221440cd84dd011a039a0b3c15718ae054429a415784fa06a40d781f51345054623c83db10fd039e07382c502a2153455e415182b613f42a940e7859213ec2a8408d8b9a2a740c1406d85622c3202dc015160900b609981cd0ad6200a00ac055002a00b40ed8156805b01b40738157001a0544061805b002a00b40178c48805b059c0468061147628c40168213147a07fc51c4151802a02340a841578b6601b20a8cbf51469016e00a827500b619fa036c01502a2076c0a88015047209ec036415180da054415a8157002a2fd4006809705860d3c1178a3882af096c00a415180da016c00a82f1056901b602d808d002a01b45b7809717ea288c0ce800d16b60a8413681b916ee25f41b883690aaa10fc1fb81ea80db023400a81890496089c0fd806c81cf016c37d80e7011a054455d801505b608d20a8c0e702a20b6c00a8c7d143505460a880e7802a055c16380e682af062c16382e502ce23e40468015029a030c63e8a3b147a0ab40ab82cf072e274a172c06111f2023400a82e5058e31f45308001138d0b965fa82c714a1062e172805b002a062c02d808d05b62dba172c05b002a0b1c36f429597ea287211acbf51405081e04f8b5480b7015402d40d397ea2942036cbf500d9016e00a805b01a6076e006823881a729b41d0805b80b6034c2a181db056a00545fa800d15f628ba0edc08d002a07c40c4cbf506cd016e00a805b03120b6c11c418980b605460468b4c80b7016c00a80d3058e062414a800b02a2276c4bb8a0512f6111c1ba8acb040e2b3430f82d103b5054602d8189002a0a540a88c7d0025076e1ef8001046a30c44b78c0882a3016c06982c703120054223816706ea2fd44b1895f147223a407588830422302412c8631046630841bd8c1506762fc40a8813b083a262451e4189811a00542d9836718fa2b1a069c2c7002a01840ed405d97ea281a02dc1f1001a023400a823901a6016c02e80e797ea281202dc0d300b62b02069c061002a00340ed800b058602340a680e717ea0d9c502875d147a059c0c480d314750b8e5fa82d71439039e046801517062b045c589ed02ce000407582d7170a28bc270892b01a62e2202ec05d01cd0b76223808685a7027c5a84249813e2d1a046c0550119090e1fb82dc836706dc17182d283172fd4510408d80c200540c581f105e2002c0068301011a27bc4f0814911d2136c4fb82e51a2608ec1218132811b00540f8800d17ea286c0f8800d00c200540c582f117ea28c418082b9029223a451c84db13821d240d98001049228f411d808d02650c061618bf5145e0b8c04b807485e3003436f41fb8d0607ea024c0970091052619e832f02910b9642489f885a70d6403a81d9089a3262163c1ed0d0a07ea161cbf500250ade5fa8a528317045400a800d031608e213ac02f0c0508e65fa8a1a8317045413a800b001a018400a82b7088e0dd4161818b047217844ed423989b627d43b189f904e608e4121c1cd0ada200a0c5cbf50315081e47482428317) (ReplayFast.packedGroup 6 0x43e16b81c081ff2e5c5c880ff1731034e5fa80d314aa03fc52b4103801627ba07fc3df10b9020e341808281f70f7c1f08a0a8123015404840d783a6333c1b189c5196e035a048c09101f62fd41878a5e81f7024458240e7805e15240fb8133043e2212048cbf50dea039c0488b9a81cf03ec57d80e681f703ec37a810f01fe26040b08ccf048e21a45fa810282330f8c082410382060b5c527410382322f9c533810315d1046633e8a5881ff21a45fa80ff10762f44480895b15b503fe08c844717ce03fa08cc30f14b1043e37a80fb10d211b4595884f163503ee07d86f515f62db207dcaff0dea2fd407d810f1a3e2d845b68a2d02062afa087cb6116da2f9c5be40fb821e1cc45b08b6d145a2dec006819d067a03ec3008644821f2d845b68b7d105a2dea084c0b9162504165fa8a4c8207003423240ff810e2f7207dcb7b009e2afa07ac001164d03b6123802112b9039e37a8b1e81730154054cb0b015202e407380ed15e6052457640ed96222bcc47b84b911362ab458783e70dfe23d2073c0a901722bcc0a4898b15d902ee43f8cd3108102de11580ba815302e458180b7155a2bcc37a8a6f0386039c0548aec81cf1bd4537834710d22c3c440899681cb0d1c14340b795e602e44c580b681b707c4151801281732c2c58280db155a0f8405c8827160502e6556809b0171036e58282dd16062bcc47e80b681b3018458840cf867a0c1c1ea8841087a0e6417d409b868e026a066c247031102fe0b681a4816f02fc05b40af85aa02ba05fcaed00aa0e0405cc6f514dd02de575806115fd02d607780b387960792057c0bf057d02b635a83dd04ad02a60538aad04f229ba051c2f71879026e2b083010d85024615e8a3e811b067c0818bf5154501d617a819480df0674157405180562d2201bc681046500ae003802a804f08cc0dc8680800f048c003401786323022003c78b002e001c01380a70262039c0378017000e009c053813101ce07a421e8037011a2fd402881b7066e2c3c51e83411731005e0468051161e005c4fc800b004e029c0038bf5065a28f200bc051161e2eb401380a7000e2fd400b8a3d05b62cf200bc027002e01d2046c147004d0146013814700a2009c053800717ea011a037c3cf03d211ec0c1406d80da2c1a02bc1f702b5014601380a7000e01440d98b11014e001c0d98bf5014e0b1c51f405180de015c01380a7000e0b1c556829900a22c2a037c057004e029c0038bf5140a28d40ee8a1080af009c053800700ae06cc59f80a7000e2fd4037405780ae005c01380a7011a0b1c576408d800e015c01380a717ea076a00bc027014e001c0cd8bff0ffe229c2ba801707da0fdc11b8241099a059a03ac0a7000e066c5ff88a7002e0904266815109ce086c1e6826e80af009c06184e680a30da411880f903da1d1461f851a808f004c0f8403785c2001c1af82ef00a206dc1fb80d8802f04c41fb83ed000e005c03a402796ae001c050809717ea04c403a83ed07ee04d416f81ff03e1001e01b8006803f2ebc1328bb4800f2d5c00f80270022001c02a84e3013500de1e48006804f001c1e48026803f1394003c007014e007c01b81f1054609da01bc047003e00dc588405186a225b2023c047003e001c053805703e1011e023801f00a2001a035c2a3147901464c58acf014e07ec00682a3147d011e00f81f5000d007e00f8b03003e2a2c00f800700d6011c00f800700a2136c08c8ac31662036c5c94051808e007c003811915862cc40ee8b90808f007c00388f71732007c003804700a2029c107819b100a0234110822d07aa2e441588b9680a3005459880a7041e12e411b80510c722be42268913026501461368051014e0412023c0070232007c5818007003e011c035c0a710a22e62023c01f151601ac00f8b951586011c598406b800e007c47b8b99003e2a2c003801f00d6001c00f8ac303f600a400589ef030a0dca035c19b07aa029c107822d17220ac40618b96800f007c003806580222d2202bc2a302d2084a003c057000e2bfc5a880a1054629f40e182a11435015e003801f16d9011e11882a4804f007c5a440078142001c22b8026806f115c02a8027863a20341fb85db0b260f6c05183510609001e0508007004e00d2014ca31001a2c0a013c0a1004e07c2010c8a900420572013c78b1056007c0c880271662005457b402782620ad4013811b07a20fdc1f68191012e04d416f809101da0b2401480b5199205f402b80370a5e176a01bc1b112fe0a6c2cb4027803e064415a813107aa076454582df01da0b24072833705e1007e0b180a700d6058c0138147003d009e1768162803f29b40b1801f004e00dc12982cb0502046400a8aad008e2c3a01bc01f02c6046421c80a705e6066c107824307da0fdc120823703160bfc4528132804f009c0a38162804f009c00f816314da094c14080a705e6214401b83ff0e9e02bc21e81eb07ae043c00a8b0a806f0a0401b800b002a2b3c4fc831313ed00de5568b0b06262c3a013c01f02c6029c536819b041e0f244ad83d5045a094c17281110369007e0b1814702c602cc67d838b014e009c00f813107da0fdc07d81e9079e11ec084843d017a08640728acf02c6029c09883d510a200dc53c8a970462033a01bc0a702620f544288111019a19841ee86d5041e21dc254829f0516)))) (q (q (ReplayFast.packedGroup 6 0x9da026c02b130a008401581f1001a01ac0268109802600c41c4410587ce265c1918bd281f70f7c4e6828c804300ac0f8802101120d6c5c0824905462dfc05b8a890dca2e1a056cafb1515008601581f10042004405680f580aa02de25c820f046e0452056c00b015a27c2010c1f1001600ac01081ad002627c404f82a3015b2bec08140218056261405b81f1005600840568277151a29a454b809f054624042238a8a815b03d432481bf17422b1415181c3171e0d0c056406b840e01aa07ac00d009a08cc57d8b951586070c04f89a1041d013602a803785460132010c0b70016094c4fb802105ca070c116803681db015412540d7930a00aa05bc02b01da257412384bb0fc20a440d7404f87c60a32015caf314fa02dc015804f01ae318401880e71691035e5a5802b01ea035c5a440f5805602dc027824d00620e32073c0a10169035e19f8736819b028409440b78b6600aa05ac33f06160c8a037c2d51721017e05a805e80cb0b5418d4051972a2e842c58aca80572bcc5a3802b00ca29f40288b5100de26c450d40218042057a044c00b13d9020e00280a10106001400e80b70112033405c4083800a02dc07183a50cea001405b80e30382007400280b7011202e400682a1044e020a05bc00501422bcc05b80cd97ea013c53640b78dea2db2048c00d140902260e989811006181418485c71502156445583ef0411021e0068a3e803b00140508005000e00745a3404f801a286a00ecbf516ae013c00e898102c22bcc16b8089145500760278005003a2fd45ab8b55000e00045a784db04a21b1c5a88087122a10f455a85db137203ac68c86990be2060405b401d809e2d5c00e800116a900760278af317ea2d3c26d801d05ae27840b78b4c803b288c00e89d0809f0014050804f021e2bda02bc0d70de9013e4db80058122013c40c8057019a039c4c284db0a7a08b402a82710392056c0b080f5174a00145ce40f580ae13840668ba281cf2d2c066c04f15f6033402780911032015c29e898500aa09c40e4815b02c208b426d84e1049e2e445cb8005173103360668afb009d033602780ab849e2d2202bc055009e093c02b886900a1017604f8af280af015c5cf80570122013c1278b8f02d62e9202bc04f15f6013c1278051013e013c127805100ba2fd4014805680bb2c24048804f049e2c0c0008b0e80af092c1638a52809f02440858057199e09040e9898100ba034c2fd828309c208b426d804f01562f145e482b3178d02ae048805509b60a0c667822d1302138412081d301a617ec066895b0a6602ac0b0820d042204fc2ff8682819b2c9c59082b31649015e085809f009e04240858057058e06ea02bc10b10d2015c02780cd174a2e8417c8b8e819b042c027808d92b62b1202bc10b013e042c048886900ad017602e810b009e0232055c00d01ce28ca046c0911302015437a80ab02c201645fa808d02ca0034005804d13a902ae1418b1d01ea2c8a02ec10b013e013c085810917ea02ac1638a5c809f0334085804f026203ec434811912b6017409d82c7020904ee1f1825118560eb422382c704290176163805c823321a44ad811902760b1c1518a4c82770f8c1288c2b075a10f40f382c7145d046616382a3140d03ee027810b10d204c404886f504a230ac163895b01f604640558bc08233046446440fb95a22b640008ad480af083c02b8270809f013c066c09f0215013e0858091009e256c4c08161199e074c25c8131019a034c2fd80fb0286096460a8707027d03ee667822d07be03ea08ac8e90395034e2a9863f100d03360858131009e0454066886917ea256c0e98981027605f4069413b97ea170c163804c822b333c11681d307be033454085fb01f716ac3a280f8819b2604667895b10d212e447480de809f042c048804f0dea21a4066895b04a2302c61580fb0d6e2e6207dcae100822b9a069c251058e1b1c07d8a61187a275a066c869027a138407c874504a230ac1ef88c9162a03fa027c10b10d204c404880cd0dea034c027800d029202ae0cf81ed0d0a1a740ca820d037208444cd813a809f21a412580ab009d034e1ef815104a203e46158745022a003406988c9056d034e4348763041e08b4069415189720c34107823711d204ca055c0ab042221a410b82c702932fd4531413d90d20c34138820e819b042c43484b9026207cc0e4813d019a256c0a1824b009f2f6c5ea804f15c9050e434800d001627e42a48a3c819b02440668143176220b45c9414383e6072425c87630496040c2a48028827b042c0f98057806607244ad805682632c0405c80910216333c120895b03a60a0c4c08aad161e0f8411680b911d2201c2a985550bf60cdc2d586c50ac1042e02a810a8247002c4f8411b8a3a1b442d2410b96961bd4048810b02362bcc2708131024626040b082e28263260466781d3039e347c40186050ace201c2ac85f106d6175422c84cb0a56003a091cbf513020584087844705ae213c515411b968e046c16e8b508237048c37a810f84ae2fbc5fa8a1f033a238416b410b8dea0244085810f15e6046c4c0816117ea0b5c512411b9302074c08d86051502061415a813c82371d8c5aa410f930205840878af68217048c37a811b02622d7414a800d063231ec085413197ea111c16e8b79002e289a091c0b915e9046e57b830f0381) (q (ReplayFast.packedGroup 6 0x192c021406f80de27ba055c1cd040a01da04ec02f17f902660b682d50559017607980a10996017202fc3a70142017a011c05518e62d5c1e480228103177425280808047138c011809901420c5c42680b68133008c0a380990046026e0038b468133138c01180a1169202d45a7809b14f90256305809480470f245a5809915f6008a04cc3c9004602642718b4f00aa026e04882388133008c5a38a7d067e137c2e2809d01322ad2008cb4900222d42011c09b00460f2405540238136138c0628223013e082c116814d03da30fc011801112aa0552011c0231515026e06a809b00aa139426f80bb0446082c116805504661b3437a80d08177015405d40d589c60f2406240d181fe2dfa062c055018a02da04dc4e30136015412881ed0d8e30fc05d883f044623a443d823b04e608b409980d1106a173c1678b7f05822b0a068c8c302a605840a581a71086220a05dc6f51691026e04d80550176031411188e9047609cc0c340c585462d2205dc3c9016f2d3c53e834b1435026e04d84df03da30fc04e883f044608ec139822d02a60aa42c1409d829a03544f083851699026e0f6805503e209f401181fe813308cc5f082510d8e0c8c07e853080130a5c4ab40038012000a007c60501ba156434f836f0946003a04ac3a90bb9024612b86ef063230243738750811b259c207408982d207c2012c09d0049021e14180948107001c05d406b810e2c42031c0071159018604e87f680b7020c010401d803a0082026c4df0041002e09b800a800b0014010402b94de0134015802115e2016c0268b29005700ac0108aec805700ac030838315e901865888afb00c20e0c57b402b80422bcc2e3802a80bb0f2c13f404d80420132028c4570cf50136003804d15de09ec57a404d809a0144576806101ce2bda028caff009b029c015c1ed00462bb2010c00b14de002c0108b050056002c0038b008057035c010800b00562c144c58aad014e2c3c0f686670099013e10f8132809b2c5431a4021805626140058a6f00162c3c1d2800b004201340788b02809b0e9401580210016256c55683e302222c0429e822d01a22c0c33386f08043002c015895b155a00ac005802100aa02dc1bf810901f5009e11983e70259008600580b9004229c453a806b15f629ca010c00b01722c040058b050042002c5854021809e002c015804d00a2008404f84b911d2083c4d1822d004d01460058b0f009e00ac005809f054601340d6820f045a2c1c1578aad01c22424321404d813e091c026404f80162c14015895b001601440158b0b00ba2c3c58a804f05ca2c0c1f18518809f013c4768ab080a300ac04f80da80431b94558400b80560084044800b014e01442d980b704a5014601580210016014404480a700c50226010800700162a22031ca8b066a2a4a028c00b00d500de0068062801700ac01088f7005600844c58051014e002c01b80b5158500de4c580a7006e07c2031c19d028100de1518090801700ac010808900a200dc00580c502220262005c08d07ce002c0318b988017002c081408d8222262c072808d013500de04a8037018b0f9c5df4037812a029c072800d001600dc4fd409997fe08b40da408d867e001c37b8ca5087a08b443f80bb115a11cc2cc8609096e2722044c02b004223dc028808d0056008404480991316029c062409992b6029c04c408d80560084044808d13162b3a062c0b515bd026619a8ac2811300ac01088f7018a0144010802b01120f541f38841087a2ee4088825b17310226028809917720144062809900422e5419f870319460222072c68705190316028802b004203141f38bb907aa029c66083e701ca0034624803114cd03160468bbb01330d1c0e188811171023605384b908ae226c2ee4089800e07841f380c50056029c25c82fd1136044431a88f111d608b42d0847311de1fc426e809880a30144085407b814e0b1a028c02b00420234015802100a2041407580a7000e018c05b808880c7029c125832d04c607e4343819704ba0f7400186d902220a341ea81931082018c21e807b053a30340808c6e81d7167404a800716fd02564c580a7000e115c406884d198202ec45684290986131c30484b70129014601081050042014401580a7022a03ac434800712b62b62075c02b00420144003811501d6256c56b40eb8056008467d8051000e0454053810f01122b040758b5e821f0144010802b0b3a029c25c889b06860d140874115814e12e4088811510d2001c5e7889b021d045608880a70972001c2ce889b170e043e37f825a821700ac010800713162b02046c0a701190146015802100a204160038b8c811b21a40038b8a80a3001c5bf80a7000e2134517835b050a2e1a026c50712b900860158021009a01445468105021e023432480b702450236046810b174904160108051151a013415c802b03c20414087c64910d104165d2810f0c92048c25c88e9099202345d28ba1171e0cfc15c80c507ce041420688ff0d8604e4093410f811a042e1558b8e80a30134010802b00a2042c4c28a9682172a2c015882d152616cc07a825280a300ac4c281f100160084026802b00a2026c19f88590207015405b89f88137015405b810280a30134010802b00a2256c56680f115850146010804d018a026c028404d809a07c432482a3037d01ae0f8802b05b2) (ReplayFast.packedGroup 6 0x28640d184e3017501b6001801500cb02dc0554047807a000c0a3804680a70264635403d8072000c0598013004e039c06d8b308073004c013803d0b9e014c28f8039066e2cf432a86c702e62aac55940538026029450c403d8b9e00f4006805280b3009c06780028073138c01c403f81ce02ca01ec2510bfe009a01dc003002a17d4375403981160082013c0150209000e04d8027000e000c06b84e315d5009e009813700b62cb200cc007004d00562718007003200540018aec802b00e400c801500f62cb201cc039002a006450c81911662001c597803b01ce005a01dc175143100e6015817514210066003801911ee02f200cc021003a025400c889b09c203d40324019803a008429e80190392074c0564019803a14f411b80c712b6025401080e300b2136c287800702b6034c03680ad05d6078c15381f703fa080c100802f015e076c08f8083013a01dc22683c506da0ccc1bc84d100fa31ac01c87e9007a006401d80f70ff100664448867111a20a43f280c90032104201ec03f007a1f7c3f987f50fce04ac13384eb018100e6443803910e21fac4508891113a124c29d8124807300e407b87fc815f13543588076813b038c08f808300ee11341e283330e82243c45180391039019604a898103a6333c06984e309b618243028065003a022402b8021010631244c081d3089a174c01785c3096607f410183330a69019604e8b3b167a001c5768b2f04661b8c59a806513bd027604e80af03e1036e0ba80a4816305e4621815d01620eca06cc4df00b5035e271805a81ab001c59740d19662038c59f40c5800e02fe0098b2e817b016c5a340bb80262bb205bc00711e6018a05ac4d5023d02160428a7c816705d4042408f800e021453f4027956e278c5b28b6b004e2d6202ac055011d018602a8060815f015416140ad80aa09c2055c0550961027e02a87168133015444c409580aa12e2033c05501790136262806680870264044404180aa3452018c05517ea0132016c0071371000657d8b2f15da00b4020803100022cdc0f3843d0bc2010a020caed04262864596819d03bd00b65968b2f1662111c0168a790b160cfc6188ab312f22cf2016cb31165e00b459c8041067a1b4c42c8bf1167a15844bc8ab2805b2cfc5768001166e2f9c0168b3c811f31cc576800180022cec0618b2c80032cb404f824b165a067c09b82130502025459f8aab1662027c5fa8a79011e00044d382af1671025659f8b2d013e04dc1098bf50af2067c287820d041e087c13482f5032a25541d5809504a9000659e8001167d02a60738b3080e70e6c03940a782f21bb2052c4e30041028e12281a88143005c0428a86810f31a411285cc810b004c53c808187920082029c4e30055005e0038017014a00841e48a7e802f020400b8053152502060408a8a802f029401084e30102001c042843d15222a2c29b801713fa01fc0048a96810b008426f8a8f09ca2a542e3867b077a2a5c1ea82b1014608b461989d881030294040808714f902060038a8908ae029401080850142203466085db08fe13942718080810b115c01085c719820c940af815d0bba1f841498084814b29e404ec023002a00aa02bc05700410226044898b0009026657e81d1026608f40e8808502b902260108d1f0039003e53e85311691002e09b800b0ece0012004c02109be13940078089004205dc00440898982139411f860505521c3c0a54067814a0fc4033406d800a007405380210a7a229c138406188ae001c1de880d08520d34207405f8142079405983cf026a03bc1fc405381420cd2021cc231565004e021801516ae010c001805f0026014c0f88169013e0a8c05640538006010c009806117ea014c0f8822f05a5018635081f1004605a412940138026010a02fc003008600540038ba680a70274425404380462bcc02980230085014e001805300462bec58140538006001c0118b0480870474015402d91d208ec139802c804b00c402f40038006008c0158089004600ac00a8a988007000c021802315e6000e04f8003004a0c3c11c40258006008c579400380062fd4009c023002a01ac0f840038046004c00180d900462c145808b0f07be02dc02980b500c22774107822d004a030c036406180462c0c5878b0500022c240618b0d017e136c583405380462c0c587814d155a08c458880011612083c106826904aa030c0ea828f161a158c0898b068027000c009897900462c145818b010a862ab2001c0a10046014c06180030046014e5798043802a2d5a001c6f500062fd402182c7002a28fa021c023161e2c0c5808b0d016a000458484db160e08cc04c85bd0d9a27745fa88e9012e0434021817f0b5205841f389b91559010e011822d046211cc556821102420182001c3a50c921bd4001401380460362001c023015e00545798b010006029c0548d1317ea08ec474809700ba04cc02181cd01b9000e011801511f2029c0548b031a26000c0178439047623a409981cd100603742b5833100a5000e01189dd0026284405580030b5d02de0548b00815f022c01180af0a1e136c0fc80b7169a0b6c57940b780aa143c0fc82c7016b008c58840af96ae029c01180af004601aa057cb1104962ed2055c1ef04c21b243918be1015d010e053813502e213541b586090fde02ac099400386320684001825d0db2))) (q (ReplayFast.packedGroup 5 0x5400b819102ea0084013800d0031008600a801d0016010c04f8021002e005400e81370322002c29b80070ce62e2c03f8b7e8043005c00a800b004e02640e889ab0092131c3f18021183a0f5400385d104bd008600a801d0016010c0d58027002e08a40a5817500060a5c0498a811926174c0104027802a00740ba800702f2011402682e68043005400e800b008606ac11481070511005e5ab801597fe0904005898b11ee000c05a83c900ae00844c081d3002e019403b8201002a009c65f80cb0aae2014307849f1925005e00583c9004226045ff8241131608dc47b800301ea05d404b88e900a6037c086899f00cd005626684c708ba020a005c01517fe004c00a800b002e2cb40a7805a802b004c00a8b2d0026000c00a8b3700aa005600b800b01b21bac120823700160054010830d009d005e00b8bff00520314005814f003900a6062801f91ee026a00bc0c5000e005c47b8b46802f0314005801709be007200bc00b018a000c0038015002e00c465f8647037201d200bc0c3018a08dc043824100160054010830d131602b400f8017099a131c0418175016a1174019835500e6075a00bc00b0006001c2b980170a19007e00580c5002a0084186898b048202b40c6801f000e0314010898b016a009c358806306da0c0c0ba8070804f01dc03c802f1129007e26684c70106117405a83551389005e0a282e8802b137c005c00b000e2d1c00b80810d42005c0058003000e007c0478021004e2e0c5c28b87145e06840348b8d002a2dfa013c00b0135007e0058007170e002c001800717062e145c68a2f01c606f45bf401780160312006c0e70141002e013800b001a005c01c801f068e070c00188f7025e1d3455a401f804e002c0068017068e00e4010801f0caa039c47286c707aa0f9c15f837715862d24053806e803f002c01c802107922d52006c00b004e000c04281c3068e007a005c0270006002c0ba8b4f169a286c5ab81a101c62d2410e811a801700e401383c9017205d4001800b176a01ac076400b82ea000c47b800b0076002c00681c5022e00a201dc00301da03345c940398006004c01bcb3700aa2cb2013c0031762009c5a88037017200840ba8a39001a03b201bc3c916a1009e0098b38802b23dc4398060800700540618002802b000c00a88f70026009c598803703ce112c01d80410a3e017c1c9804b014614f2013c003006e00fc01340378006005447b807a802b01f4023803d09c6008401c8003002a001c02e80370112333c0e9806d011a1564420849f19b900de01e84e3004e02e401c8259182a00dc5188059147100de01b800280fb00f403dc0030026) (q (ReplayFast.packedGroup 4 0x16743858c4711922d0c00483150622123c20a82bb07d609d40074019969e286c0488b5680131c2c35b88c9066e197c00440078006001c5a540118792139426f8b49169e2d4c00c8ab5169a006c00889b114360684157824f14f9006e00180f9185208cc33b8bf1169626544cc800907c2171423882c1038e30f41e083c305a2122c35e85cf0cd229f408880e88033000c5a68b4b1362286c12b823317de2fc461681b900362d5411a800902260f7c1168c3d02b205e44f0401789c6002a00acb55088e18c44f4833707aa0f7c1668008801b002c271800b004600da005c003000a02ea000c001026e07c44d8821280032cc4001813700022cca004c0030012001405f400987922d1a003c00307920012001c013000e2cfc00581f1001204dc003800314f2084c0c880a88017001c06a4009800600ac0a380230011000e00980028013001c5964003800e03440038003166e001c0458a1901222cfa003c01702ea0034005801700060054012800700122d5a00bc0150016005c00e898100b605ec00c8b56803b007c0064019801a002c00186050cd5005e0058017001a014401a89aa801b005400e84df002a0074272800d03da1a7400380190ba2000c5a78b53169a286c5aa8c2d11be0ab200cc00d002a00740bc802d0161003600a8007168e) (ReplayFast.packedGroup 1 0x26000c0008006800700240018004801304dc003c00d0016005c1e4800700220bcc4cc8995169e095c11980f90daa2fc46148019002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23623 : (runProg 6 (evenMask 217) (s23623,get4 s23623 0) p23623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h29 h34 h50 h51 h53 h57 h66 h67 h74 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u29 (R u21 (R u13 Z1474 13) 21) 29)
  have u31 := (R u29 (R u21 (R u13 Z1480 13) 21) 29)
  have u25 := (R u29 (R u21 (R u13 Z1483 13) 21) 29)
  have u61 := (R u29 (R u21 (R u13 Z1486 13) 21) 29)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s23623 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4781,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1244 96),Z6897,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2231,(R (R Z3234 u31 31) u61 61)⟩,⟨⟨Z360,Z5072,Z360,Z360⟩,⟨(R u96 Z1558 96),(R Z7121 u25 25),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2387 112),Z3488⟩,⟨⟨Z671,Z5422,Z671,Z671⟩,⟨Z1906,(R (R Z7522 u34 34) u98 98),Z1906,Z1906⟩,(R u114 Z2669 114),Z3758⟩,⟨⟨Z1023,(R Z6359 u25 25),Z1023,Z1023⟩,⟨(R u48 Z2039 48),(R (R Z7734 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2965,Z4111⟩⟩,⟨⟨⟨Z186,Z4887,Z186,Z186⟩,⟨Z1340,(R Z6985 u25 25),Z1340,Z1340⟩,(R u48 Z2255 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5161,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1646 96),Z7152,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2431 112),Z3533⟩,⟨⟨(R Z774 u77 77),Z5623,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1950 u34 34),Z7546,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u114 Z2771 114),Z3799⟩,⟨⟨(R u21 Z1105 21),(R Z6512 u25 25),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2076 112),(R (R Z7750 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3006,Z4247⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4931,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1397,Z7001,Z1397,Z1397⟩,(R u13 Z2302 13),Z3333⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5217,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7353 u34 34) u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u48 Z2471 48),Z3644⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5821,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1991,Z7612,Z1991,Z1991⟩,(R (R Z2808 u51 51) u53 53),Z3852⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z6566 u34 34) u61 61) u98 98),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2139,Z7771,Z2139,Z2139⟩,Z3061,Z4499⟩⟩,⟨⟨⟨Z320,Z5031,Z320,Z320⟩,⟨(R u32 Z1425 32),Z7025,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2348,Z3425⟩,⟨⟨(R Z563 u67 67),Z5271,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1852,Z7375,Z1852,Z1852⟩,(R u114 (R u113 Z2553 113) 114),Z3679⟩,⟨⟨Z989,(R (R Z6062 u34 34) u98 98),Z989,Z989⟩,⟨Z2017,(R (R Z7704 u25 25) u61 61),Z2017,Z2017⟩,Z2864,Z3877⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z6829 u25 25) u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2204,Z3175,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1302 u81 81) u93 93) u121 121),Z6928,(R (R (R Z1302 u81 81) u93 93) u121 121),(R (R (R Z1302 u81 81) u93 93) u121 121)⟩,Z2237,Z3251⟩,⟨⟨Z382,Z5096,Z382,Z382⟩,⟨(R Z1570 u93 93),(R (R Z7128 u34 34) u98 98),(R Z1570 u93 93),(R Z1570 u93 93)⟩,(R u48 Z2402 48),Z3500⟩,⟨⟨(R u74 Z715 74),Z5440,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7526 u34 34) u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2673,Z3762⟩,⟨⟨Z1029,(R (R Z6364 u34 34) u98 98),Z1029,Z1029⟩,⟨(R u48 Z2047 48),(R (R Z7738 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2984,Z4155⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4906,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),(R Z6989 u25 25),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2269 112),Z3318⟩,⟨⟨(R u74 Z488 74),Z5178,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1650 96),Z7168,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2435 112),Z3566⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5630,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1959,(R Z7551 u61 61),Z1959,Z1959⟩,Z2775,Z3820⟩,⟨⟨Z1137,(R (R Z6537 u34 34) u98 98),Z1137,Z1137⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7754 u34 34) u98 98),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R (R Z3023 u51 51) u57 57),Z4335⟩⟩,⟨⟨⟨Z282,Z4935,Z282,Z282⟩,⟨Z1401,Z7005,Z1401,Z1401⟩,(R Z2316 u61 61),Z3351⟩,⟨⟨Z519,Z5237,Z519,Z519⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7357 u34 34) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u112 Z2476 112),Z3651⟩,⟨⟨(R u114 Z927 114),Z5869,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1997,(R (R (R Z7689 u25 25) u34 34) u98 98),Z1997,Z1997⟩,Z2821,Z3857⟩,⟨⟨Z1180,(R Z6670 u61 61),Z1180,Z1180⟩,⟨(R (R Z2162 u10 10) u34 34),Z7780,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3086,Z4611⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5059,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),(R (R Z7058 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2359 48),Z3434⟩,⟨⟨(R Z591 u10 10),Z5280,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1866 u98 98),(R Z7397 u61 61),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2628,Z3699⟩,⟨⟨Z995,(R Z6098 u61 61),Z995,Z995⟩,⟨Z2022,(R Z7708 u25 25),Z2022,Z2022⟩,Z2869,Z3881⟩,⟨⟨(R u32 Z1210 32),(R Z6834 u25 25),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2212,Z3189,Z4758⟩⟩⟩,⟨⟨⟨⟨Z152,Z4834,Z152,Z152⟩,⟨Z1307,(R (R Z6949 u34 34) u98 98),Z1307,Z1307⟩,Z2241,Z3261⟩,⟨⟨Z392,Z5106,Z392,Z392⟩,⟨(R u96 Z1606 96),(R (R Z7132 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2407 48),Z3506⟩,⟨⟨(R u13 Z735 13),Z5491,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1927,(R (R (R Z7530 u34 34) u61 61) u98 98),Z1927,Z1927⟩,Z2748,Z3767⟩,⟨⟨Z1041,Z6442,Z1041,Z1041⟩,⟨(R u112 Z2061 112),(R (R Z7742 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2988,Z4203⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4922,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R (R Z6993 u34 34) u98 98),Z1380,Z1380⟩,(R u112 Z2279 112),Z3322⟩,⟨⟨(R u74 Z495 74),Z5186,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1658 96),Z7312,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 Z2457 48),Z3613⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5648,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1971 u98 98),(R (R Z7589 u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u114 Z2779 114),Z3825⟩,⟨⟨(R Z1143 u85 85),(R (R Z6542 u34 34) u98 98),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2113,(R (R Z7759 u34 34) u98 98),Z2113,Z2113⟩,Z3035,Z4383⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4957,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1406,Z7010,Z1406,Z1406⟩,Z2332,Z3386⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5243,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1824,Z7362,Z1824,Z1824⟩,(R u112 Z2481 112),Z3661⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5951 u61 61),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2004,(R (R (R Z7693 u25 25) u34 34) u98 98),Z2004,Z2004⟩,(R (R Z2834 u115 115) u117 117),Z3861⟩,⟨⟨Z1192,(R Z6720 u25 25),Z1192,Z1192⟩,⟨(R u74 Z2172 74),(R Z7796 u61 61),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3104,Z4663⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5064,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1450 96),Z7086,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2363 48),Z3445⟩,⟨⟨Z600,Z5291,Z600,Z600⟩,⟨(R Z1870 u98 98),Z7494,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R (R Z2649 u50 50) u51 51),Z3706⟩,⟨⟨Z1009,Z6142,Z1009,Z1009⟩,⟨Z2026,(R Z7713 u25 25),Z2026,Z2026⟩,Z2888,Z3885⟩,⟨⟨(R u32 Z1219 32),(R (R Z6841 u34 34) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2219,Z3193,Z4763⟩⟩⟩,⟨⟨⟨⟨Z159,Z4863,Z159,Z159⟩,⟨(R u74 Z1336 74),(R (R Z6961 u34 34) u98 98),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2248 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z404,Z5133,Z404,Z404⟩,⟨(R u32 (R (R Z1642 u30 30) u31 31) 32),(R (R (R Z7136 u34 34) u61 61) u98 98),(R u32 (R (R Z1642 u30 30) u31 31) 32),(R u32 (R (R Z1642 u30 30) u31 31) 32)⟩,(R u48 Z2411 48),Z3521⟩,⟨⟨Z767,Z5613,Z767,Z767⟩,⟨Z1934,Z7535,Z1934,Z1934⟩,(R (R Z2755 u50 50) u53 53),Z3774⟩,⟨⟨(R u21 Z1098 21),(R (R (R Z6495 u25 25) u34 34) u98 98),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u112 Z2070 112),(R (R Z7746 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u114 Z2992 114),Z4231⟩⟩,⟨⟨⟨Z261,Z4927,Z261,Z261⟩,⟨Z1389,(R (R Z6997 u34 34) u98 98),Z1389,Z1389⟩,(R u112 Z2286 112),Z3326⟩,⟨⟨(R u74 Z504 74),Z5203,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1765,(R Z7346 u25 25),Z1765,Z1765⟩,(R u48 Z2463 48),Z3617⟩,⟨⟨Z895,Z5690,Z895,Z895⟩,⟨Z1981,(R (R Z7593 u34 34) u98 98),Z1981,Z1981⟩,Z2795,Z3831⟩,⟨⟨Z1148,(R (R Z6548 u34 34) u98 98),Z1148,Z1148⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7764 u34 34) u98 98),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R (R Z3049 u115 115) u121 121),Z4407⟩⟩,⟨⟨⟨Z300,Z4974,Z300,Z300⟩,⟨(R u32 Z1414 32),(R Z7015 u61 61),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2343 u77 77),Z3394⟩,⟨⟨Z557,Z5251,Z557,Z557⟩,⟨Z1843,Z7368,Z1843,Z1843⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3670⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6050,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2010,(R Z7697 u25 25),Z2010,Z2010⟩,(R (R Z2839 u115 115) u117 117),Z3873⟩,⟨⟨(R Z1196 u85 85),(R (R Z6738 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2193,Z7838,Z2193,Z2193⟩,(R (R Z3155 u93 93) u117 117),Z4715⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5068,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z3455⟩,⟨⟨(R u13 Z622 13),Z5304,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R (R Z1896 u5 5) u53 53),(R Z7515 u25 25),(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,(R u114 Z2665 114),Z3716⟩,⟨⟨Z1018,(R (R Z6254 u34 34) u98 98),Z1018,Z1018⟩,⟨Z2030,(R Z7723 u25 25),Z2030,Z2030⟩,Z2946,Z4023⟩,⟨⟨(R u96 Z1235 96),(R (R Z6846 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2227,Z3210,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z4799,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u96 Z1245 96),(R Z6921 u25 25),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2233,(R (R Z3235 u31 31) u61 61)⟩,⟨⟨Z377,Z5083,Z377,Z377⟩,⟨(R u96 Z1559 96),(R Z7122 u25 25),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2388 112),Z3495⟩,⟨⟨(R u13 Z680 13),Z5434,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1912,(R (R Z7523 u34 34) u98 98),Z1912,Z1912⟩,(R u114 Z2670 114),Z3759⟩,⟨⟨Z1024,(R (R Z6361 u34 34) u98 98),Z1024,Z1024⟩,⟨(R u48 Z2041 48),(R (R Z7735 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z2967 u50 50) u57 57),Z4123⟩⟩,⟨⟨⟨Z187,Z4898,Z187,Z187⟩,⟨(R u74 Z1341 74),(R Z6986 u25 25),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2259 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u65 Z446 65),Z5164,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1647 96),Z7153,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2432 112),Z3536⟩,⟨⟨Z775,Z5625,Z775,Z775⟩,⟨Z1953,Z7547,Z1953,Z1953⟩,(R u114 Z2772 114),Z3800⟩,⟨⟨Z1114,(R (R Z6533 u34 34) u98 98),Z1114,Z1114⟩,⟨Z2079,(R (R Z7751 u34 34) u98 98),Z2079,Z2079⟩,Z3009,Z4251⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4932,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1398,Z7002,Z1398,Z1398⟩,Z2306,Z3335⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5225,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7354 u34 34) u98 98),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u112 Z2472 112),Z3645⟩,⟨⟨Z920,Z5835,Z920,Z920⟩,⟨Z1993,Z7614,Z1993,Z1993⟩,(R (R Z2809 u51 51) u53 53),Z3854⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z6567 u34 34) u61 61) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2142,(R Z7775 u61 61),Z2142,Z2142⟩,Z3075,Z4575⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5035,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z7029,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2349 48),Z3427⟩,⟨⟨(R Z564 u67 67),Z5272,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1854,Z7384,Z1854,Z1854⟩,(R u114 (R u113 Z2555 113) 114),Z3680⟩,⟨⟨Z991,(R (R Z6063 u34 34) u98 98),Z991,Z991⟩,⟨Z2019,(R Z7705 u25 25),Z2019,Z2019⟩,Z2865,Z3878⟩,⟨⟨Z1201,(R Z6831 u25 25),Z1201,Z1201⟩,Z2205,(R (R Z3180 u30 30) u61 61),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4812,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1304 u81 81) u121 121),Z6930,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,Z2238,Z3252⟩,⟨⟨Z383,Z5097,Z383,Z383⟩,⟨(R u96 Z1603 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2403 48),Z3501⟩,⟨⟨(R u74 Z716 74),Z5441,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7527 u34 34) u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2674,Z3763⟩,⟨⟨Z1034,(R (R Z6409 u34 34) u98 98),Z1034,Z1034⟩,⟨(R u48 Z2048 48),(R (R Z7739 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2985,Z4171⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4912,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1355,(R Z6990 u25 25),Z1355,Z1355⟩,(R u112 Z2273 112),Z3319⟩,⟨⟨(R u74 Z489 74),Z5183,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1652 96),(R Z7309 u25 25),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2436 112),Z3568⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5634,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1960,(R Z7566 u61 61),Z1960,Z1960⟩,Z2776,Z3821⟩,⟨⟨Z1138,(R (R Z6538 u34 34) u98 98),Z1138,Z1138⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7755 u34 34) u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R (R Z3025 u51 51) u57 57),Z4351⟩⟩,⟨⟨⟨Z283,Z4936,Z283,Z283⟩,⟨Z1402,Z7006,Z1402,Z1402⟩,Z2326,Z3375⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5238,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7358 u34 34) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u112 Z2477 112),Z3652⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5879,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1998,(R (R (R Z7690 u25 25) u34 34) u98 98),Z1998,Z1998⟩,Z2822,Z3858⟩,⟨⟨Z1181,(R Z6686 u61 61),Z1181,Z1181⟩,⟨(R u74 Z2166 74),Z7782,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3099,Z4615⟩⟩,⟨⟨⟨Z328,Z5060,Z328,Z328⟩,⟨(R u96 Z1444 96),Z7064,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2360 48),Z3437⟩,⟨⟨(R u74 Z593 74),Z5286,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1867 u98 98),(R Z7490 u25 25),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2645,Z3701⟩,⟨⟨Z997,Z6118,Z997,Z997⟩,⟨Z2023,(R Z7710 u25 25),Z2023,Z2023⟩,Z2870,Z3882⟩,⟨⟨(R u32 Z1215 32),(R Z6836 u25 25),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2214,Z3190,Z4759⟩⟩⟩,⟨⟨⟨⟨Z153,Z4835,Z153,Z153⟩,⟨(R (R (R Z1328 u10 10) u25 25) u30 30),Z6950,(R (R (R Z1328 u10 10) u25 25) u30 30),(R (R (R Z1328 u10 10) u25 25) u30 30)⟩,Z2242,Z3262⟩,⟨⟨Z398,Z5107,Z398,Z398⟩,⟨(R u96 Z1607 96),(R (R Z7133 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2408 48),Z3514⟩,⟨⟨(R u13 Z737 13),Z5492,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1928,Z7532,Z1928,Z1928⟩,Z2749,Z3769⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),(R Z6446 u61 61),(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨(R u112 Z2064 112),(R (R Z7743 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u114 Z2989 114),Z4219⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4923,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1381 u25 25) u31 31),(R (R Z6994 u34 34) u98 98),(R (R Z1381 u25 25) u31 31),(R (R Z1381 u25 25) u31 31)⟩,(R u112 Z2280 112),Z3323⟩,⟨⟨(R u74 Z497 74),Z5195,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7322 u34 34) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u48 Z2458 48),Z3614⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5650,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1972 u98 98),(R (R Z7590 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2780,Z3826⟩,⟨⟨(R Z1144 u85 85),(R (R Z6543 u34 34) u98 98),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2116,(R (R Z7760 u34 34) u98 98),Z2116,Z2116⟩,Z3044,Z4387⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4966,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1409,Z7011,Z1409,Z1409⟩,Z2333,Z3388⟩,⟨⟨Z545,Z5244,Z545,Z545⟩,⟨Z1826,Z7364,Z1826,Z1826⟩,(R u112 Z2483 112),Z3663⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z5990 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2006,(R (R (R Z7694 u25 25) u34 34) u98 98),Z2006,Z2006⟩,(R (R Z2835 u115 115) u117 117),Z3864⟩,⟨⟨Z1193,(R (R Z6721 u34 34) u98 98),Z1193,Z1193⟩,⟨(R Z2183 u98 98),Z7799,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3134,Z4695⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5065,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1451 96),Z7087,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2364 48),Z3446⟩,⟨⟨(R u74 Z606 74),Z5293,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1871,(R (R (R Z7512 u25 25) u34 34) u98 98),Z1871,Z1871⟩,(R (R Z2650 u50 50) u51 51),Z3707⟩,⟨⟨Z1014,Z6154,Z1014,Z1014⟩,⟨Z2027,(R (R Z7717 u25 25) u61 61),Z2027,Z2027⟩,Z2890,Z3886⟩,⟨⟨(R u32 Z1221 32),(R (R Z6842 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2223,Z3206,Z4764⟩⟩⟩,⟨⟨⟨⟨Z161,Z4868,Z161,Z161⟩,⟨Z1337,(R (R (R Z6982 u25 25) u34 34) u98 98),Z1337,Z1337⟩,(R u48 Z2249 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z405,Z5152,Z405,Z405⟩,⟨(R u96 Z1643 96),Z7138,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2428 112),Z3524⟩,⟨⟨(R Z771 u77 77),Z5615,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1945 u34 34),(R Z7538 u61 61),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R (R Z2756 u50 50) u53 53),Z3793⟩,⟨⟨(R u21 Z1099 21),(R Z6506 u25 25),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 Z2071 112),(R (R (R Z7747 u34 34) u61 61) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z2995 u121 121),Z4235⟩⟩,⟨⟨⟨Z262,Z4928,Z262,Z262⟩,⟨Z1390,(R (R Z6998 u34 34) u98 98),Z1390,Z1390⟩,(R u112 Z2287 112),Z3327⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5205,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1770,(R Z7347 u25 25),Z1770,Z1770⟩,(R u48 Z2466 48),Z3618⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5691,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1988,(R (R Z7594 u34 34) u98 98),Z1988,Z1988⟩,Z2796,Z3832⟩,⟨⟨(R u21 Z1149 21),(R (R Z6550 u34 34) u98 98),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R Z7765 u34 34) u61 61) u98 98),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R (R Z3051 u115 115) u121 121),Z4411⟩⟩,⟨⟨⟨Z308,Z4978,Z308,Z308⟩,⟨(R u32 Z1419 32),Z7016,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2344 u77 77),Z3395⟩,⟨⟨(R Z559 u67 67),Z5253,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1844 u34 34),(R Z7369 u61 61),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u114 (R u113 Z2549 113) 114),Z3671⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6058 u25 25),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2014,(R Z7699 u25 25),Z2014,Z2014⟩,Z2840,Z3874⟩,⟨⟨(R Z1197 u85 85),(R (R Z6769 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2201,Z7844,Z2201,Z2201⟩,(R (R (R Z3156 u93 93) u117 117) u121 121),Z4719⟩⟩,⟨⟨⟨Z353,Z5069,Z353,Z353⟩,⟨(R u96 Z1458 96),Z7103,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z3456⟩,⟨⟨(R u29 (R u13 Z628 13) 29),Z5305,(R u29 (R u13 Z628 13) 29),(R u29 (R u13 Z628 13) 29)⟩,⟨(R (R Z1897 u5 5) u53 53),(R Z7517 u25 25),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u114 Z2666 114),Z3719⟩,⟨⟨Z1019,(R (R Z6255 u34 34) u98 98),Z1019,Z1019⟩,⟨(R u48 Z2032 48),(R (R Z7729 u25 25) u61 61),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2958,Z4039⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z6847 u34 34) u61 61) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2228,Z3211,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1247 96),(R (R Z6922 u34 34) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2235,Z3248⟩,⟨⟨Z378,Z5092,Z378,Z378⟩,⟨(R u96 Z1560 96),(R Z7125 u25 25),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2389 112),Z3496⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z5435,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7524 u34 34) u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2671,Z3760⟩,⟨⟨Z1025,(R (R Z6362 u34 34) u98 98),Z1025,Z1025⟩,⟨(R u48 Z2044 48),(R (R Z7736 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z2968 u50 50) u57 57),Z4131⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4901,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1343 74),(R Z6987 u25 25),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2260 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u65 Z447 65),Z5167,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1648 96),Z7159,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2433 112),Z3563⟩,⟨⟨Z777,Z5628,Z777,Z777⟩,⟨Z1954,Z7549,Z1954,Z1954⟩,(R u114 Z2773 114),Z3810⟩,⟨⟨(R Z1121 u30 30),(R (R Z6534 u34 34) u98 98),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2083,(R (R Z7752 u34 34) u98 98),Z2083,Z2083⟩,(R (R Z3020 u51 51) u57 57),Z4299⟩⟩,⟨⟨⟨Z276,Z4933,Z276,Z276⟩,⟨Z1399,Z7003,Z1399,Z1399⟩,(R u13 Z2310 13),Z3337⟩,⟨⟨Z512,Z5227,Z512,Z512⟩,⟨Z1796,(R (R Z7355 u34 34) u98 98),Z1796,Z1796⟩,(R u112 Z2473 112),Z3647⟩,⟨⟨(R u114 Z922 114),Z5847,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1995,Z7619,Z1995,Z1995⟩,(R (R Z2810 u51 51) u53 53),Z3855⟩,⟨⟨Z1167,(R (R (R Z6568 u34 34) u61 61) u98 98),Z1167,Z1167⟩,⟨(R (R Z2158 u10 10) u34 34),Z7776,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3077,Z4579⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5057,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z7032,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2350 48),Z3428⟩,⟨⟨Z565,Z5274,Z565,Z565⟩,⟨Z1863,Z7390,Z1863,Z1863⟩,(R u114 (R u113 Z2557 113) 114),Z3684⟩,⟨⟨Z992,(R (R Z6064 u34 34) u98 98),Z992,Z992⟩,⟨Z2020,(R Z7706 u25 25),Z2020,Z2020⟩,Z2866,Z3879⟩,⟨⟨(R u32 Z1206 32),(R Z6832 u25 25),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2208,(R (R Z3181 u30 30) u61 61),Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1305 u81 81) u93 93) u121 121),Z6946,(R (R (R Z1305 u81 81) u93 93) u121 121),(R (R (R Z1305 u81 81) u93 93) u121 121)⟩,Z2239,Z3258⟩,⟨⟨Z385,Z5099,Z385,Z385⟩,⟨(R u96 Z1604 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2404 48),Z3503⟩,⟨⟨(R Z721 u77 77),Z5446,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7528 u34 34) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R Z2679 u115 115),Z3764⟩,⟨⟨Z1036,(R (R Z6410 u34 34) u98 98),Z1036,Z1036⟩,⟨(R u48 Z2050 48),(R (R (R Z7740 u34 34) u61 61) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u114 Z2986 114),Z4195⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4916,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1360,(R (R Z6991 u25 25) u61 61),Z1360,Z1360⟩,(R u112 Z2274 112),Z3320⟩,⟨⟨(R u74 Z491 74),Z5184,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1653 96),(R (R Z7310 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2437 112),Z3572⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5636,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1966,(R (R (R Z7578 u25 25) u34 34) u98 98),Z1966,Z1966⟩,(R u114 Z2777 114),Z3823⟩,⟨⟨Z1141,(R (R Z6539 u34 34) u98 98),Z1141,Z1141⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7757 u34 34) u98 98),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3031,Z4355⟩⟩,⟨⟨⟨Z293,Z4938,Z293,Z293⟩,⟨Z1403,Z7007,Z1403,Z1403⟩,Z2327,Z3384⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5240,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7360 u34 34) u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u112 Z2478 112),Z3656⟩,⟨⟨Z936,Z5883,Z936,Z936⟩,⟨Z1999,(R (R (R Z7691 u25 25) u34 34) u98 98),Z1999,Z1999⟩,Z2823,Z3859⟩,⟨⟨Z1184,(R Z6698 u61 61),Z1184,Z1184⟩,⟨Z2168,Z7783,Z2168,Z2168⟩,Z3101,Z4635⟩⟩,⟨⟨⟨Z329,Z5061,Z329,Z329⟩,⟨(R u96 Z1445 96),(R Z7084 u25 25),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2361 48),Z3439⟩,⟨⟨(R u74 Z594 74),Z5287,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1868 u98 98),(R (R Z7491 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2646,Z3703⟩,⟨⟨Z999,(R (R Z6129 u34 34) u98 98),Z999,Z999⟩,⟨Z2024,(R (R Z7711 u25 25) u61 61),Z2024,Z2024⟩,Z2873,Z3883⟩,⟨⟨(R u32 Z1216 32),(R (R Z6839 u34 34) u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2217,Z3191,Z4760⟩⟩⟩,⟨⟨⟨⟨Z154,Z4836,Z154,Z154⟩,⟨(R (R Z1333 u10 10) u30 30),Z6952,(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,(R u48 Z2243 48),Z3264⟩,⟨⟨Z400,Z5110,Z400,Z400⟩,⟨(R u96 Z1608 96),(R (R Z7134 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2409 48),Z3517⟩,⟨⟨(R u13 Z739 13),Z5506,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1932,Z7533,Z1932,Z1932⟩,Z2750,Z3771⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R (R Z6493 u25 25) u34 34) u98 98),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2065 112),(R (R Z7744 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u114 Z2990 114),Z4223⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4924,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1383 u25 25) u31 31),(R (R Z6995 u34 34) u98 98),(R (R Z1383 u25 25) u31 31),(R (R Z1383 u25 25) u31 31)⟩,(R u112 Z2281 112),Z3324⟩,⟨⟨(R u74 Z498 74),Z5198,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7343 u25 25) u34 34) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u48 Z2461 48),Z3615⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5683,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1976 u98 98),(R (R Z7591 u34 34) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R Z2784 u117 117),Z3829⟩,⟨⟨(R Z1145 u85 85),(R (R Z6544 u34 34) u98 98),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2122,(R (R (R Z7762 u34 34) u61 61) u98 98),Z2122,Z2122⟩,(R (R Z3046 u115 115) u121 121),Z4399⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4967,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1411,Z7013,Z1411,Z1411⟩,Z2335,Z3392⟩,⟨⟨Z548,Z5245,Z548,Z548⟩,⟨Z1828,Z7365,Z1828,Z1828⟩,(R u112 Z2485 112),Z3665⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6014,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2007,(R (R (R Z7695 u25 25) u34 34) u98 98),Z2007,Z2007⟩,(R (R Z2836 u115 115) u117 117),Z3866⟩,⟨⟨Z1194,Z6724,Z1194,Z1194⟩,⟨Z2189,Z7810,Z2189,Z2189⟩,(R (R Z3152 u117 117) u121 121),Z4699⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5066,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),Z7088,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2375 112),Z3452⟩,⟨⟨Z616,Z5298,Z616,Z616⟩,⟨Z1873,(R Z7513 u25 25),Z1873,Z1873⟩,(R (R Z2651 u50 50) u51 51),Z3708⟩,⟨⟨Z1016,Z6162,Z1016,Z1016⟩,⟨Z2028,(R Z7718 u25 25),Z2028,Z2028⟩,Z2891,Z3983⟩,⟨⟨(R u96 Z1229 96),(R (R Z6843 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2224,Z3207,Z4765⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4875,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1338,(R Z6983 u25 25),Z1338,Z1338⟩,(R u48 Z2253 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5159,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1644 96),Z7139,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2429 112),Z3525⟩,⟨⟨(R Z772 u77 77),Z5618,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1946 u34 34),Z7539,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R (R Z2757 u50 50) u53 53),Z3794⟩,⟨⟨(R u21 Z1101 21),(R Z6508 u25 25),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2073 112),(R (R Z7748 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2999,Z4239⟩⟩,⟨⟨⟨Z263,Z4929,Z263,Z263⟩,⟨Z1394,(R (R Z6999 u34 34) u98 98),Z1394,Z1394⟩,Z2295,Z3328⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5209,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1787 u3 3),(R Z7348 u25 25),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u48 Z2467 48),Z3619⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5705,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1989,(R (R Z7595 u34 34) u98 98),Z1989,Z1989⟩,Z2797,Z3842⟩,⟨⟨(R u21 Z1152 21),(R (R Z6558 u34 34) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7767 u34 34) u61 61) u98 98),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3054,Z4415⟩⟩,⟨⟨⟨Z309,Z4983,Z309,Z309⟩,⟨(R u32 Z1420 32),Z7017,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2345 u77 77),Z3397⟩,⟨⟨(R Z560 u67 67),Z5256,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1850,Z7372,Z1850,Z1850⟩,(R u114 (R u113 Z2550 113) 114),Z3675⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6060 u25 25),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2015,(R Z7700 u25 25),Z2015,Z2015⟩,Z2841,Z3875⟩,⟨⟨(R Z1198 u85 85),(R (R Z6796 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2202,(R Z7851 u61 61),Z2202,Z2202⟩,(R (R (R Z3157 u93 93) u117 117) u121 121),Z4727⟩⟩,⟨⟨⟨Z354,Z5070,Z354,Z354⟩,⟨(R u96 Z1556 96),(R (R (R Z7118 u25 25) u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2385 112),Z3460⟩,⟨⟨(R u29 (R u13 Z634 13) 29),Z5306,(R u29 (R u13 Z634 13) 29),(R u29 (R u13 Z634 13) 29)⟩,⟨Z1899,(R Z7518 u25 25),Z1899,Z1899⟩,(R u114 Z2667 114),Z3733⟩,⟨⟨Z1021,(R Z6290 u61 61),Z1021,Z1021⟩,⟨(R u48 Z2035 48),(R (R Z7732 u25 25) u61 61),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2959,Z4043⟩,⟨⟨(R u96 Z1238 96),(R (R Z6891 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2229,Z3228,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4805,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1250,Z6923,Z1250,Z1250⟩,Z2236,Z3250⟩,⟨⟨Z380,Z5093,Z380,Z380⟩,⟨(R u96 Z1561 96),(R (R Z7127 u25 25) u61 61),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2390 112),Z3498⟩,⟨⟨(R u74 Z714 74),Z5436,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1919 u97 97),(R (R Z7525 u34 34) u98 98),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2672,Z3761⟩,⟨⟨Z1027,(R (R Z6363 u34 34) u98 98),Z1027,Z1027⟩,⟨(R u48 Z2045 48),(R (R Z7737 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z2970 u50 50) u57 57),Z4135⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4904,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),(R Z6988 u25 25),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2261 48),Z3317⟩,⟨⟨(R u65 Z452 65),Z5173,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1649 96),Z7167,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2434 112),Z3564⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5629,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1958,Z7550,Z1958,Z1958⟩,Z2774,Z3813⟩,⟨⟨Z1133,(R (R Z6535 u34 34) u98 98),Z1133,Z1133⟩,⟨Z2084,(R (R (R Z7753 u34 34) u61 61) u98 98),Z2084,Z2084⟩,(R (R Z3021 u51 51) u57 57),Z4315⟩⟩,⟨⟨⟨Z281,Z4934,Z281,Z281⟩,⟨Z1400,Z7004,Z1400,Z1400⟩,(R u13 Z2313 13),Z3339⟩,⟨⟨Z518,Z5230,Z518,Z518⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7356 u34 34) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u112 Z2474 112),Z3649⟩,⟨⟨(R u114 Z924 114),Z5848,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1996,(R (R (R Z7688 u25 25) u34 34) u98 98),Z1996,Z1996⟩,(R (R Z2813 u51 51) u53 53),Z3856⟩,⟨⟨(R Z1173 u31 31),Z6646,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R (R Z2161 u10 10) u34 34),Z7779,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,Z3078,Z4607⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5058,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R Z7036 u61 61),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2351 48),Z3430⟩,⟨⟨Z590,Z5277,Z590,Z590⟩,⟨(R Z1865 u98 98),Z7393,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u114 (R Z2574 u98 98) 114),Z3686⟩,⟨⟨Z993,Z6074,Z993,Z993⟩,⟨Z2021,(R Z7707 u25 25),Z2021,Z2021⟩,Z2867,Z3880⟩,⟨⟨(R u32 Z1209 32),(R Z6833 u25 25),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2209,(R (R Z3182 u30 30) u61 61),Z4754⟩⟩⟩,⟨⟨⟨⟨Z141,Z4831,Z141,Z141⟩,⟨(R (R (R Z1306 u81 81) u93 93) u121 121),(R Z6948 u25 25),(R (R (R Z1306 u81 81) u93 93) u121 121),(R (R (R Z1306 u81 81) u93 93) u121 121)⟩,Z2240,Z3260⟩,⟨⟨Z391,Z5101,Z391,Z391⟩,⟨(R u96 Z1605 96),(R (R Z7131 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2406 48),Z3505⟩,⟨⟨Z724,Z5480,Z724,Z724⟩,⟨Z1924,(R (R Z7529 u34 34) u98 98),Z1924,Z1924⟩,Z2734,Z3765⟩,⟨⟨Z1037,(R (R Z6412 u34 34) u98 98),Z1037,Z1037⟩,⟨(R u112 Z2058 112),(R (R Z7741 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u114 Z2987 114),Z4199⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4921,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R (R Z6992 u34 34) u98 98),Z1369,Z1369⟩,(R u112 Z2275 112),Z3321⟩,⟨⟨(R u74 Z492 74),Z5185,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1655 96),Z7311,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2456 48),Z3575⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5647,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1970,(R (R Z7588 u34 34) u98 98),Z1970,Z1970⟩,(R u114 Z2778 114),Z3824⟩,⟨⟨(R Z1142 u85 85),(R (R Z6541 u34 34) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2110,(R (R (R Z7758 u34 34) u61 61) u98 98),Z2110,Z2110⟩,Z3032,Z4363⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4944,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1404,(R Z7008 u61 61),Z1404,Z1404⟩,Z2329,Z3385⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5242,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1818,(R (R (R Z7361 u34 34) u61 61) u98 98),Z1818,Z1818⟩,(R u112 Z2480 112),Z3658⟩,⟨⟨Z941,(R (R Z5915 u34 34) u98 98),Z941,Z941⟩,⟨Z2002,(R (R (R Z7692 u25 25) u34 34) u98 98),Z2002,Z2002⟩,Z2833,Z3860⟩,⟨⟨Z1191,(R Z6710 u61 61),Z1191,Z1191⟩,⟨(R u74 Z2169 74),Z7792,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3103,Z4639⟩⟩,⟨⟨⟨Z336,Z5063,Z336,Z336⟩,⟨(R u96 Z1446 96),(R (R Z7085 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2362 48),Z3443⟩,⟨⟨(R u74 Z595 74),Z5289,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1869,Z7492,Z1869,Z1869⟩,Z2648,Z3704⟩,⟨⟨Z1005,(R (R Z6130 u34 34) u98 98),Z1005,Z1005⟩,⟨Z2025,(R Z7712 u25 25),Z2025,Z2025⟩,Z2887,Z3884⟩,⟨⟨(R u32 Z1218 32),(R (R Z6840 u34 34) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2218,Z3192,Z4762⟩⟩⟩,⟨⟨⟨⟨Z158,Z4846,Z158,Z158⟩,⟨Z1335,(R Z6960 u25 25),Z1335,Z1335⟩,(R u48 Z2247 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z403,Z5122,Z403,Z403⟩,⟨(R Z1624 u93 93),(R (R Z7135 u34 34) u98 98),(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u48 Z2410 48),Z3519⟩,⟨⟨(R Z749 u31 31),Z5596,(R Z749 u31 31),(R Z749 u31 31)⟩,⟨Z1933,Z7534,Z1933,Z1933⟩,Z2754,Z3773⟩,⟨⟨Z1095,(R (R (R Z6494 u25 25) u34 34) u98 98),Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R (R Z7745 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2991,Z4227⟩⟩,⟨⟨⟨Z247,Z4925,Z247,Z247⟩,⟨Z1388,(R (R Z6996 u34 34) u98 98),Z1388,Z1388⟩,(R u112 Z2285 112),Z3325⟩,⟨⟨(R u74 Z501 74),Z5201,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7345 u25 25),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u48 Z2462 48),Z3616⟩,⟨⟨Z883,Z5685,Z883,Z883⟩,⟨Z1977,(R (R Z7592 u34 34) u98 98),Z1977,Z1977⟩,Z2787,Z3830⟩,⟨⟨(R Z1146 u85 85),(R (R Z6546 u34 34) u98 98),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7763 u34 34) u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3047 u115 115) u121 121),Z4403⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4971,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1413,Z7014,Z1413,Z1413⟩,Z2338,Z3393⟩,⟨⟨Z550,Z5249,Z550,Z550⟩,⟨(R Z1840 u34 34),Z7366,(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u112 Z2487 112),Z3668⟩,⟨⟨Z967,(R Z6026 u61 61),Z967,Z967⟩,⟨Z2009,(R (R (R (R Z7696 u25 25) u34 34) u61 61) u98 98),Z2009,Z2009⟩,(R Z2838 u115 115),Z3868⟩,⟨⟨(R Z1195 u85 85),Z6729,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2192,Z7819,Z2192,Z2192⟩,(R (R (R Z3153 u93 93) u117 117) u121 121),Z4711⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5067,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),Z7091,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z3454⟩,⟨⟨(R u29 (R u13 Z621 13) 29),Z5303,(R u29 (R u13 Z621 13) 29),(R u29 (R u13 Z621 13) 29)⟩,⟨(R (R Z1894 u5 5) u53 53),(R Z7514 u25 25),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R (R Z2652 u50 50) u51 51),Z3710⟩,⟨⟨Z1017,(R (R Z6253 u34 34) u98 98),Z1017,Z1017⟩,⟨Z2029,(R Z7719 u25 25),Z2029,Z2029⟩,Z2892,Z3999⟩,⟨⟨(R u96 Z1232 96),(R (R Z6844 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2226,Z3208,Z4767⟩⟩⟩,⟨⟨⟨⟨Z185,Z4886,Z185,Z185⟩,⟨(R u74 Z1339 74),(R Z6984 u25 25),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u48 Z2254 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5160,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1645 96),Z7141,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2430 112),Z3530⟩,⟨⟨(R Z773 u77 77),Z5622,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1948,(R Z7545 u61 61),Z1948,Z1948⟩,(R (R Z2759 u50 50) u53 53),Z3795⟩,⟨⟨(R u21 Z1102 21),(R Z6510 u25 25),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2074 112),(R (R Z7749 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3005,Z4243⟩⟩,⟨⟨⟨Z267,Z4930,Z267,Z267⟩,⟨Z1395,(R (R (R Z7000 u34 34) u61 61) u98 98),Z1395,Z1395⟩,Z2300,Z3331⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5213,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7352 u25 25) u61 61),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u48 Z2468 48),Z3620⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5820,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1990,(R (R (R Z7596 u34 34) u61 61) u98 98),Z1990,Z1990⟩,Z2807,Z3850⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z6565 u34 34) u61 61) u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2136,(R (R (R Z7768 u34 34) u61 61) u98 98),Z2136,Z2136⟩,Z3060,Z4419⟩⟩,⟨⟨⟨Z310,Z4994,Z310,Z310⟩,⟨(R u32 Z1424 32),(R Z7021 u61 61),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R Z2346 u77 77),Z3424⟩,⟨⟨(R Z562 u67 67),Z5270,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1851,Z7373,Z1851,Z1851⟩,(R u114 (R u113 Z2552 113) 114),Z3677⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6061 u34 34) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2016,(R Z7701 u25 25),Z2016,Z2016⟩,Z2843,Z3876⟩,⟨⟨Z1199,(R (R Z6808 u34 34) u98 98),Z1199,Z1199⟩,Z2203,Z3158,Z4733⟩⟩,⟨⟨⟨Z359,Z5071,Z359,Z359⟩,⟨(R u96 Z1557 96),(R Z7119 u25 25),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2386 112),Z3465⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5391,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1901,(R (R Z7521 u25 25) u61 61),Z1901,Z1901⟩,(R u114 Z2668 114),Z3756⟩,⟨⟨Z1022,(R Z6357 u25 25),Z1022,Z1022⟩,⟨(R u48 Z2038 48),(R (R Z7733 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2962,Z4067⟩,⟨⟨(R u96 Z1242 96),Z6894,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2230,(R (R Z3233 u31 31) u61 61),Z4779⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23623 ok23623)
