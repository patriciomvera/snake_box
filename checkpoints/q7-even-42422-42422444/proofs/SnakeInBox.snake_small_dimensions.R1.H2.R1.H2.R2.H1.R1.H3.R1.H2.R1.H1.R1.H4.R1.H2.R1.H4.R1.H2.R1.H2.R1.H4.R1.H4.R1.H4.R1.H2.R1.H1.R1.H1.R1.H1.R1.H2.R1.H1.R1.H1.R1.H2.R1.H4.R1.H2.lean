import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30596 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 9150485880549023481910) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485861384) (lf 9076437670186895654920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 8560199061995336056858) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787525) (lf 9372026932528314974224) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 9372026973210245202010) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7305586270103599759372) (lf 1695823) (lf 1695823)) (node (lf 69827109511255) (lf 13288128562) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 7527091322972686172188) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 1157532865903755278) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 7231817309306648477710) (lf 14430036119) (lf 14430036119)) (lf 140204578889919)) (node (node (lf 103914386186381) (lf 9372080983420424912926) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 1044926383820439590) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 747680004871340054) (lf 8523603999) (lf 8523603999)) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 9372062982216054931510) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7969930299079227113608) (lf 7231871349203642138632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266891) (lf 7453232293481722200100) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 8043492068447412797464) (lf 3154255887) (lf 3154255887)) (node (lf 11879702673) (lf 725164211529007112) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 9076536751577721241612) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371592886) (lf 1126035154961088562) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118208171532423) (lf 8855419025868775440412) (lf 118208171532423) (lf 118208171532423)) (node (lf 11585104750433446281242) (lf 891801246972297238) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564384921) (lf 91268994875406) (lf 14564384921) (lf 14564384921)) (lf 3318163)) (node (node (lf 86441664369572614550798350) (lf 7600959370658021179432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 141303753916466) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 9076689879462610255894) (lf 1056857) (lf 1056857)) (lf 3375425))) (node (node (node (lf 110512261111943) (lf 7379400270195359711248) (lf 110512261111943) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 9372026955618059157562) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14631403723) (lf 7453376393276635529224) (lf 14631403723) (lf 14631403723)) (node (lf 139104127590605) (lf 8707908128071660404772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113811198697607) (lf 8043681219631762702360) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622757) (lf 1125988426656464904) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 7453367388276404027404) (lf 14027399313) (lf 14027399313)) (node (lf 68727732002875) (lf 129755660517446) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 7969822190145161576584) (lf 6862999530218191224862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 882794047985975322) (lf 12685107381) (lf 12685107381)) (node (lf 14967070875) (lf 8560181040999756775438) (lf 14967070875) (lf 14967070875)) (lf 3457297)) (node (node (lf 270353) (lf 9372080988917983051816) (lf 270353) (lf 270353)) (node (lf 1026937276964864197) (lf 1062960573539254346) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1712289) (lf 7231862351899992031258) (lf 1712289) (lf 1712289)) (lf 3457353))) (node (node (node (lf 7379454317793767399556) (lf 7379517363785671557136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90673421238059478307602444) (lf 9372026965513663807564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 5682236762817187397644) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445818463007429755056) (lf 108862791794726) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 97316511015049) (lf 9297870667660967264284) (lf 97316511015049) (lf 97316511015049)) (node (lf 135801968320663) (lf 1157552656979132428) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 129751768203276) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227553884) (lf 9224480052113669275756) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 120407060603027) (lf 9371783745845017919518) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 882795697723179044) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 137448483930126) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 125905424130181) (lf 9150512897748741242926) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023109831) (lf 5682227753418909384712) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 891797393312727066) (lf 15638257863) (lf 15638257863)) (lf 3228003)))) (node (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427527) (lf 7896134305132256542774) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 82472499068936) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 8707908122574102265882) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95118293049477) (lf 6715317487938654404632) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780697969049742) (lf 9372081028500401651824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 6051225687487578062860) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684412239320891446) (lf 1062960569982206002) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252030385236410391) (lf 7822257242551085383708) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 9530515470) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 84671925010446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105473)) (node (node (lf 990895282853224588) (lf 9150368779262130241576) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 1107976778603741222) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 882787994900512790) (lf 14967070879) (lf 14967070879)) (lf 3440941))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 9150485882748046737466) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 891787497708077064) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 59930564993069) (lf 1062939679261081636) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 43433863553039) (lf 7895963151853741735960) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 141296371384328) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 7453232280287582666764) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 111063828348996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7896026205551489900690) (lf 9372026939125384740892) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845889723) (lf 1157552657650221078) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 1044913185855258638) (lf 16711885001) (lf 16711885001)) (lf 3482023)) (node (node (lf 122606218076303) (lf 9371846801737359360040) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 1157552660737228868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 111060741341206) (lf 1827033) (lf 1827033)) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 6715326490739862650896) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550791341) (lf 8855365006862502707272) (lf 12550791341) (lf 12550791341)) (node (lf 51132458688581) (lf 8560199052099731406856) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399366860) (lf 135250937036836) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 927837190414786694) (lf 6198817663272125448220) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772796951) (lf 725164211797442572) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698586259) (lf 108861046964236) (lf 14698586259) (lf 14698586259)) (node (lf 69827243499579) (lf 127556905664586) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673631771) (lf 7896026205547059920926) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 1157536165243994138) (lf 12685058221) (lf 12685058221)) (node (lf 16846119067) (lf 8707773007988211138574) (lf 16846119067) (lf 16846119067)) (lf 3277077)) (node (node (lf 1319057) (lf 9371864818334892130348) (lf 1319057) (lf 1319057)) (node (lf 1026937276964839556) (lf 1126010968322555978) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1884388) (lf 8707601877799440515098) (lf 1884388) (lf 1884388)) (lf 3391821))) (node (node (node (lf 221199) (lf 7896044212248988041232) (lf 221199) (lf 221199)) (node (lf 11611185293) (lf 9150548944137946316878) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 7231763265011608305676) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711852213) (lf 9224281855247157641254) (lf 16711852213) (lf 16711852213))) (node (node (lf 7674638256168252833928) (lf 8043537106642709839900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107986675685179542) (lf 1107974028415385612) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106488855) (lf 6051207674188580175886) (lf 48934106488855) (lf 48934106488855)) (lf 14020102025498287898684)) (node (node (lf 120409073868947) (lf 8043699237328807100446) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 1157552658589745188) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 7231817313704694988822) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 1026919682631073957) (lf 9372080992216517935150) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035941177416278150) (lf 8559919828922833928200) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15503777959) (lf 10335174682) (lf 15503777959) (lf 15503777959)) (lf 3178857)))) (node (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981128999046) (lf 8855401025763917086774) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119310502125705) (lf 7305604282303086018568) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063176) (lf 129752707727386) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774704907479523460) (lf 8043483061248158040088) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288703017) (lf 141303082745889) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 7305604284502109274124) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204444672183) (lf 1062977062656868402) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615582834835) (lf 9150422815860589019164) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 725164212468531222) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 7231862345302922264590) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 52228882915351) (lf 8855256902879259574312) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 108862456250418) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 1062931982679687190) (lf 17114587343) (lf 17114587343)) (lf 3359023))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168335497) (lf 8043735281518988918842) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 9127215112) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 107763145932836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 7896017195049270280216) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 1157533965012746248) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 882782497342373900) (lf 14027448525) (lf 14027448525)) (node (lf 16712016089) (lf 129755526299716) (lf 16712016089) (lf 16712016089))) (node (node (lf 1253401) (lf 6862945487022662680606) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1107974029086474262) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 1125977980355887118) (lf 67626072629275) (lf 67626072629275)) (lf 3178761)) (node (node (lf 8191075032088930599054) (lf 9150512894450206359592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 909835987185123398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 9076843001849941131286) (lf 1810649) (lf 1810649)) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 8043492064049366286352) (lf 110511187435657) (lf 110511187435657)) (node (lf 1523884) (lf 9298239987019668127816) (lf 1523884) (lf 1523884)) (node (lf 59928820162629) (lf 9224281838754483224584) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 1044926379994791974) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 26939175854093) (lf 6862900449926877265948) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258023) (lf 747686058225090572) (lf 65424633258023) (lf 65424633258023)) (node (lf 14363033746) (lf 8707773006888699510796) (lf 14363033746) (lf 14363033746)) (node (lf 140204578660539) (lf 135253487173706) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738724379) (lf 7527109338470707314718) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 10805788698) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 8707908115977032499214) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 1315079681447624741) (lf 7379508373079091216430) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 1157562558757945448) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241445) (lf 747682203894595610) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 1946296333) (lf 7896107262643771342864) (lf 1946296333) (lf 1946296333)) (node (lf 15906218125) (lf 9372062995410194464846) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 78074720927756) (lf 121509793800333) (lf 121509793800333)) (node (lf 15369674933) (lf 135251071254566) (lf 15369674933) (lf 15369674933))) (node (node (lf 3557007385) (lf 9371720694350722990108) (lf 3557007385) (lf 3557007385)) (node (lf 3825655849) (lf 1157507577135939598) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 8559964868217642598414) (lf 16577667287) (lf 16577667287)) (lf 16980484317)) (node (node (lf 981886983818403986) (lf 9371873817837565493278) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325175) (lf 1157560355171254308) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 84672461881366) (lf 14832738461) (lf 14832738461)) (lf 3260709)) (node (node (lf 1368103) (lf 9371864822732938641460) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 6051171642093026263048) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 8707745992987516633114) (lf 66528037642281) (lf 66528037642281)) (lf 3178861)))) (node (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 9298140897932261146678) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 8560027915313891016712) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 137449289236506) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828892453707908) (lf 6715326495137909162008) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703081) (lf 725157614459142152) (lf 7583703081) (lf 7583703081)) (node (lf 936862535504150670) (lf 6125057699778824273932) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204310323383) (lf 15838576690) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879239) (lf 8043699236229295472668) (lf 118207768879239) (lf 118207768879239)) (node (lf 67624059232307) (lf 1157516373765963798) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 90169483231246) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 52228882882575) (lf 8043618178033072422952) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 141303082745906) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 8707745990788493377558) (lf 778329) (lf 778329)) (lf 3309875))) (node (node (node (lf 1188989886728896521) (lf 5829873768000938803216) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101716168319113) (lf 9150566947541339553850) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063703115) (lf 8560172030501967134728) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139104396091621) (lf 9224263839749136498724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938927759) (lf 8043618169236979400728) (lf 96217938927759) (lf 96217938927759)) (node (lf 168229171806259) (lf 1157554855733985288) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 9395650572) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979499) (lf 9076707920249398837318) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 84628054252200188107210760) (lf 8043555122140730982430) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 1157515274522755098) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 107761669537806) (lf 138003542139083) (lf 138003542139083)) (lf 3326217)) (node (node (lf 1318945) (lf 9298239969427482083368) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 13288874054) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777873) (lf 137449020801046) (lf 1777873) (lf 1777873)) (lf 3211591))) (node (node (node (lf 7379382255801213173892) (lf 7527028265980833103888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 8855419052257054507084) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 135249057988616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279994892218925104) (lf 8707745999584586399782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 7895918118056491204636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 1157532865769537548) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385285) (lf 8707908114877520871436) (lf 5973385285) (lf 5973385285)) (node (lf 1144052860663316666) (lf 135255500439656) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 87421711769747) (lf 8043618172535514284062) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 1157562553523453978) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 129751902421006) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 99517413531813) (lf 7600959373956556062766) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986823) (lf 17248993398) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 8707610884998695272474) (lf 1876165) (lf 1876165)) (lf 3514795))) (node (node (node (lf 42334217707533) (lf 9371864802941729341456) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 9150666042126304673878) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 6051207673089068548108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136354744402100) (lf 1062957271447273522) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 151736094523416) (lf 7379508363183486566428) (lf 151736094523416) (lf 151736094523416)) (node (lf 8120639541) (lf 1157509776159227918) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 9224047654872394416142) (lf 14967038151) (lf 14967038151)) (lf 14093889002893577470014)) (node (node (lf 4093878299) (lf 9150566932148176764958) (lf 4093878299) (lf 4093878299)) (node (lf 516157) (lf 882796797234806822) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 7231862349700968775702) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 161631833489447) (lf 9297996782744185028662) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259986953) (lf 7453124191697502322696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598065704) (lf 8707755000186771390490) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 9371846809433940754486) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 9224011622776840503304) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 8707773014585280905242) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293082253) (lf 9372080975723843518480) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419407) (lf 9372081016405773746266) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139655) (lf 8559964867118130970636) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511223) (lf 1107994367903711282) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 7896026204447548293148) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 909815644944941070) (lf 12416639145) (lf 12416639145)) (node (lf 16577650839) (lf 7305604285601620901902) (lf 16577650839) (lf 16577650839)) (lf 9445881521099733975230)) (node (node (lf 846764701413228684) (lf 7379481348182792060968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 1157554857747251238) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 7231871356900223533078) (lf 14967070935) (lf 14967070935)) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 9372080996614564446262) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 8707610875103090622472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 6715371531134182948888) (lf 5301739535) (lf 5301739535)) (node (lf 16174686383) (lf 738678858701897736) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 747674507313201164) (lf 7583965263) (lf 7583965263)) (node (lf 1117028512710705334) (lf 108864805060676) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 9150566931048665137180) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107355) (lf 909815645481811990) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 882783596854001678) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 7822320299542938452008) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 891820489163980868) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 9224263832052555104278) (lf 729121) (lf 729121)) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 8043483056850111528976) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 9372062984415078187066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14631420107) (lf 8560181037701221892104) (lf 14631420107) (lf 14631420107)) (node (lf 139104127590573) (lf 127554355527716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113811198828687) (lf 9371864807339775852568) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 725157614727577612) (lf 12685058213) (lf 12685058213)) (node (lf 16174948497) (lf 107761535320076) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 137452242026566) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454280) (lf 7379508364282998194206) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 1157532866709061658) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 108861181181966) (lf 138003676356811) (lf 138003676356811)) (lf 3490065)) (node (node (lf 1319071) (lf 9371765739143089799212) (lf 1319071) (lf 1319071)) (node (lf 954875284611965060) (lf 1157554860163170378) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9445732885817342951584) (lf 7305649328194964455450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195211))) (node (node (node (lf 122893) (lf 7527091316375616405520) (lf 122893) (lf 122893)) (node (lf 11879686309) (lf 9372062994310682837068) (lf 11879686309) (lf 11879686309)) (node (lf 130305886871749) (lf 6051171644292049518604) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980582613) (lf 8560199068592405823526) (lf 16980582613) (lf 16980582613))) (node (node (lf 114908697059465) (lf 9371657643955939688476) (lf 114908697059465) (lf 114908697059465)) (node (lf 855785096552431766) (lf 1157554856002420748) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1810645) (lf 137448349712396) (lf 1810645) (lf 1810645)) (node (lf 14020102025499227553852) (lf 137455463252086) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 120409073885339) (lf 7600959365160463040542) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 891802896977936420) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 6051225692985136201750) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 99517413499013) (lf 9371873826633658515502) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151111) (lf 6124949611188743929864) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 909811792090644506) (lf 15638257831) (lf 15638257831)) (lf 3260771)))) (node (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 819750800968704134) (lf 9150512902146787754038) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107132035271) (lf 9224047651573859532808) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 127553684439066) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112710479093893) (lf 6862891440528599253016) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 9372081032898448162936) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 6125012663782550487052) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684415537855774774) (lf 13556596786) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047979033067543) (lf 7896044218846057807900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622745) (lf 17248141326) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 9076491716680959082510) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 1302559) (lf 7379508369780556333096) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 1157560355305472038) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 891795194289471510) (lf 14967038159) (lf 14967038159)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 8043699252721969889338) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 909801896485994504) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 11006263332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154370575) (lf 7379472332187444281368) (lf 3154370575) (lf 3154370575)) (node (lf 11879653521) (lf 882794046778015752) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 8560036924712169029644) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070709319761976) (lf 9076707919149887209540) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7896026202252887867526) (lf 9372062967922403770396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856923) (lf 1157554856673509398) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 1062927584633176078) (lf 14564270233) (lf 14564270233)) (lf 3514795)) (node (node (lf 105014031999119) (lf 9371864816135868874792) (lf 105014031999119) (lf 105014031999119)) (node (lf 178125984563269) (lf 1157554859760517188) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 9076707893861119770646) (lf 1827025) (lf 1827025)) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 6862900443329807499280) (lf 110511187370117) (lf 110511187370117)) (node (lf 12483674284) (lf 9150512912042392404040) (lf 12483674284) (lf 12483674284)) (node (lf 59928551710789) (lf 8707773004689676255240) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399366828) (lf 137449960325156) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 927837191354318991) (lf 6346391615862070296604) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638307680279) (lf 1157509776025010188) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698602643) (lf 9076689873965052117004) (lf 14698602643) (lf 14698602643)) (node (lf 67627146502203) (lf 9076843030437243453514) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 50029859676187) (lf 8043600158137004769310) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 1044923634571608090) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 111060204470286) (lf 138003407790235) (lf 138003407790235)) (lf 3293461)) (node (node (lf 1351717) (lf 9298140892434703007788) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1157554862176436328) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 90170288537626) (lf 15906709733) (lf 15906709733)) (lf 3457357))) (node (node (node (lf 614415) (lf 8043618164838932889616) (lf 614415) (lf 614415)) (node (lf 15906218149) (lf 9371909873022863589454) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871693) (lf 7305550241306580729868) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980418773) (lf 8707908129171172032550) (lf 16980418773) (lf 16980418773))) (node (node (lf 10403111059) (lf 9371702679952213475356) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1125988426924900364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 675618012786769934) (lf 52232641372183) (lf 52232641372183)) (lf 16980599021)) (node (node (lf 837756402579759250) (lf 9371864810638310735902) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 1062939682818326564) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 7305604289999667413014) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 1026915284316102788) (lf 7896026217641687826484) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035945575462789254) (lf 76974940848136) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1108013067185733798) (lf 1107970178647736346) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3211625)))) (node (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 9150548930943806783542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 8559982879317617229832) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 9076861018447473901594) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918820095555379332) (lf 9371648634557661675544) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288702993) (lf 725156514947497992) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 8559982881516640485388) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775440087) (lf 15570108466) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118207768879251) (lf 9297996768450533867548) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 738678859641421846) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 7305649321597894688782) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 34636696870927) (lf 9150404808059149271080) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 111061479538738) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 10066739222) (lf 14966972575) (lf 14966972575)) (lf 3162419))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 8043744288718243676218) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979623499) (lf 1107960283043086344) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314408012) (lf 7453376408669798318116) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 87420906365063) (lf 7379517368183718068248) (lf 87420906365063) (lf 87420906365063)) (node (lf 1378133375436881971) (lf 909815644542287880) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 909804095509250060) (lf 14027448521) (lf 14027448521)) (node (lf 16712016057) (lf 137452107808836) (lf 16712016057) (lf 16712016057))) (node (node (lf 1677910025) (lf 7379454321087469649950) (lf 1677910025) (lf 1677910025)) (node (lf 4094124061) (lf 1157560354231730198) (lf 4094124061) (lf 4094124061)) (node (lf 14832853195) (lf 7305793436785970806798) (lf 14832853195) (lf 14832853195)) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 8855401018067335692328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 1044943976006484038) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 129752439291926) (lf 1810641) (lf 1810641)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 8855148803294062952464) (lf 110512261177481) (lf 110512261177481)) (node (lf 1523886) (lf 9372026963314640552008) (lf 1523886) (lf 1523886)) (node (lf 59928551661581) (lf 8707908112678497615880) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 11140481062) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 7379409283991684235292) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258007) (lf 88520081686540) (lf 65424633258007) (lf 65424633258007)) (node (lf 14631469202) (lf 111060070252556) (lf 14631469202) (lf 14631469202)) (node (lf 139654890217690) (lf 137452510462026) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 3959676955) (lf 7600896314765679738910) (lf 3959676955) (lf 3959676955)) (node (lf 16980091037) (lf 17248239642) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 127552879132686) (lf 8389369947) (lf 8389369947)) (lf 3293463)) (node (node (lf 160531650773029) (lf 7600878309163263246382) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167328839) (lf 17248911468) (lf 179226167328839) (lf 179226167328839)) (node (lf 1941733) (lf 7231871359099246788634) (lf 1941733) (lf 1941733)) (lf 3440993))) (node (node (node (lf 5167521805) (lf 8043681215233716191248) (lf 5167521805) (lf 5167521805)) (node (lf 97318390243469) (lf 9372081009808703979598) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 9076437672385918910476) (lf 130305886822541) (lf 130305886822541)) (node (lf 138555109966036) (lf 137450094542886) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 5704491033) (lf 6862972507520915324956) (lf 5704491033) (lf 5704491033)) (node (lf 3825655833) (lf 693632410155433998) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 8707538820807587446798) (lf 14564384919) (lf 14564384919)) (lf 16980484285)) (node (node (lf 981886983952621714) (lf 8043735266125826129950) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 1125990077601628196) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 9076491721079005593622) (lf 16980353181) (lf 16980353181)) (lf 3309861)) (node (node (lf 30239724216359) (lf 9372026952319524274228) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 639585917232857096) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 107762474844186) (lf 62129453998121) (lf 62129453998121)) (lf 3244397)))) (node (node (node (node (lf 11208302727) (lf 3244411) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 9371927874227233570870) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 90169080578056) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052578913616040) (lf 747687701452734500) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7527046286980976582788) (lf 6862900447727854010392) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 639585922534457352) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728590) (lf 738667308058443788) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 135805189939383) (lf 1126029657402867762) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 9371864809538799108124) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450035) (lf 88520752775190) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384981) (lf 9224110705267177717774) (lf 14564384981) (lf 14564384981)) (lf 3187075)) (node (node (lf 52231030431767) (lf 8855274917277769089064) (lf 52231030431767) (lf 52231030431767)) (node (lf 1450145) (lf 1318962) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 107762206408726) (lf 778321) (lf 778321)) (lf 3326259))) (node (node (node (lf 1188989886728962057) (lf 6198808649475800924176) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128105521160357) (lf 9298140900131284402234) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416455883) (lf 8707745983091911983112) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 8560199067492894195748) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113811198713999) (lf 7527172385566955733016) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 10805641224) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1107962482066341900) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979483) (lf 8707908146763358076998) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094462601) (lf 7379481342685233922078) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 747686059164614682) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 9076680867865308987406) (lf 121510733373595) (lf 121510733373595)) (lf 3375377)) (node (node (lf 270367) (lf 9372026945722454507560) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 17248600134) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105561) (lf 9224480004834669281302) (lf 2105561) (lf 2105561)) (lf 3260743))) (node (node (node (lf 7379454313395251101828) (lf 9371720687753653223440) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 9298140910026889052236) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 137448081276936) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011597586640) (lf 107763280150566) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907429036952849072136) (lf 8043492070646436053020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 891801246301208588) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820741) (lf 127552744914956) (lf 6241820741) (lf 6241820741)) (node (lf 138555311210682) (lf 137454523727976) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 102815008792731) (lf 8855274911780210950174) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 747687708901818404) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 9076861011850404134926) (lf 8389369933) (lf 8389369933)) (lf 3490073)) (node (node (lf 95119098552453) (lf 8855337970971087274030) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 16778535034) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 91269800181786) (lf 1876133) (lf 1876133)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 8855364976076177129488) (lf 42334217805837) (lf 42334217805837)) (node (lf 1360121175547961358) (lf 9372026971011221946454) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8707854109071898132620) (lf 6124994649384040972300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138553767657652) (lf 13153894450) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 151738242203672) (lf 8043591149838238384156) (lf 151738242203672) (lf 151738242203672)) (node (lf 3825541145) (lf 738678859104550926) (lf 3825541145) (lf 3825541145)) (node (lf 16577716439) (lf 6051225688587089690638) (lf 16577716439) (lf 16577716439)) (lf 115457138711704186634616894)) (node (node (lf 6241361947) (lf 9298140884738121613342) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 1157532867514368038) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 90170020102166) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 161631833538599) (lf 9371783759039157452854) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729796874309) (lf 8559928836122088685576) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 108861986488346) (lf 136905372803303) (lf 136905372803303)) (lf 3441009))))) (node (node (node (node (node (lf 1204359) (lf 3211639) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 7896125297933001785398) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502125765) (lf 675614714251886600) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 111061009776666) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112710479126669) (lf 5829873772398985314328) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226767) (lf 9298276037806919712880) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 82472767504396) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440148023) (lf 1126008766681628722) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 8043600157037493141532) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 1157552657113350158) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 8559982882616152113166) (lf 135804653068487) (lf 135804653068487)) (lf 1153061709118423230)) (node (node (lf 990895282853224602) (lf 7600842277067709333544) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 11141390374) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 8560036930209727168534) (lf 14967070927) (lf 14967070927)) (lf 3375405))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 8043681238323460374586) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 91268592222216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 91270471270436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603766799) (lf 7379454317788934766616) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 747686057956655112) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 7231871351402665394188) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 9224263857341322543172) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 9298140883638609985564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845873339) (lf 1157536164975558678) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 891790796242960398) (lf 16711885013) (lf 16711885013)) (lf 3416479)) (node (node (lf 87421577519247) (lf 7896107275837910876200) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 1157533969039278148) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 8560199059796312801302) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 9371648630159615164432) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 9372080998813587701818) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 9076689871766028861448) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 9224416962136467374116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206245908614) (lf 9372026936926361485336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103366442524836) (lf 725162012774154252) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698602709) (lf 8560181039900245147660) (lf 14698602709) (lf 14698602709)) (node (lf 69827243630683) (lf 9224480031222948347974) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1269787) (lf 7896017198347805163550) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 891801247240732698) (lf 12685107357) (lf 12685107357)) (node (lf 16846119115) (lf 9224263827654508593166) (lf 16846119115) (lf 16846119115)) (lf 3522833)) (node (node (lf 1319069) (lf 8043618180232095678508) (lf 1319069) (lf 1319069)) (node (lf 1026932878649892996) (lf 13557309514) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2900074) (lf 7453223280784909303834) (lf 2900074) (lf 2900074)) (lf 3244363))) (node (node (node (lf 221197) (lf 7896026197850478526480) (lf 221197) (lf 221197)) (node (lf 15906250925) (lf 9372081008709192351820) (lf 15906250925) (lf 15906250925)) (node (lf 112713566560397) (lf 6124958620587021942796) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582581) (lf 8707773021182350671910) (lf 16980582581) (lf 16980582581))) (node (node (lf 7674638256168252850316) (lf 6862945485923151052828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 10805673996) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1745093) (lf 9224479999337111142412) (lf 1745093) (lf 1745093)) (lf 14020102025499227422780)) (node (node (lf 102815008776339) (lf 8043681222930297585694) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 909817295487451172) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 6125012669280108625942) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 125905692565637) (lf 9150666020136072118318) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575865450695) (lf 630578717978099720) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781959) (lf 1044919782925025306) (lf 16577781959) (lf 16577781959)) (lf 3309923)))) (node (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531660455) (lf 9371873831031705026614) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614601) (lf 6125012661583527231496) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 9076843004048964386842) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835717) (lf 7379400274593406222360) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719377) (lf 88519813898248) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 693631311784656908) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672231) (lf 1107996566926999602) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1252047979033116695) (lf 8043618171436002656284) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622837) (lf 1157560353694859278) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 9224065669270903930894) (lf 8120901719) (lf 8120901719)) (lf 1056893)) (node (node (lf 17044242358287) (lf 7379517376979811090472) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 1125991177113255974) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 909809593067388950) (lf 17114587351) (lf 17114587351)) (lf 3506477))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824393) (lf 9371864826031473524794) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 1044909887320375304) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 1125990074983792676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301854223) (lf 6715425574329711493144) (lf 5301854223) (lf 5301854223)) (node (lf 16174686377) (lf 1157532865501102088) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 8707610877302113878028) (lf 5436416017) (lf 5436416017)) (node (lf 16712130793) (lf 8707908145663846449220) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551489900678) (lf 9372080982320913285148) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004373065261210) (lf 10805755926) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 9529868302) (lf 16711884953) (lf 16711884953)) (lf 3547567)) (node (node (lf 122606218043535) (lf 7896134297435675148328) (lf 122606218043535) (lf 122606218043535)) (node (lf 178126521434181) (lf 13154656324) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 8707908120375079010326) (lf 2105567) (lf 2105567)) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 7379409277394614468624) (lf 110512261111941) (lf 110512261111941)) (node (lf 12483674284) (lf 8855401035659521736776) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 111059801817096) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994217999302828) (lf 9224480012531250675748) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927837191354310790) (lf 6641539521041959993372) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 65425170161715) (lf 738678858970333196) (lf 65425170161715) (lf 65425170161715)) (node (lf 14631485652) (lf 9224263826554996965388) (lf 14631485652) (lf 14631485652)) (node (lf 13946297033705294348346) (lf 9224416983027188301898) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 3959660571) (lf 9371765731446508404766) (lf 3959660571) (lf 3959660571)) (node (lf 16980091061) (lf 1157552657918656538) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 9076707889463073259534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229)) (node (node (lf 29140078370853) (lf 9372026947921477763116) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 15570575464) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908965) (lf 9076536759274302636058) (lf 1908965) (lf 1908965)) (lf 3490125))) (node (node (node (lf 614427) (lf 7600959357463881646096) (lf 614427) (lf 614427)) (node (lf 12684992653) (lf 9150666037728258162766) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323589) (lf 7453124193896525578252) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980418741) (lf 127554489745446) (lf 16980418741) (lf 16980418741))) (node (node (lf 1237139) (lf 6862963500321660567580) (lf 1237139) (lf 1237139)) (node (lf 1107989974220062870) (lf 1157562552583929868) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426780905495) (lf 7231799294908138962958) (lf 65426780905495) (lf 65426780905495)) (lf 16980599005)) (node (node (lf 981871590655615122) (lf 8855364983772758523934) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292335) (lf 1157554857613033508) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 8559982887014198624278) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 1026919682362613892) (lf 9371765743541136310324) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575865442438) (lf 9076428662987640897544) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 1125984577425653786) (lf 1908841) (lf 1908841)) (lf 3309929)))) (node (node (node (node (lf 882795696314450053) (lf 3539321) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1384489) (lf 9298122883533751631926) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 84671522357256) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 9224434971037418749978) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891648401540) (lf 6198817661073102192664) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703085) (lf 1157502079175065608) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728646) (lf 84671790792716) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905775308983) (lf 1108013059601662002) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985504407) (lf 9371783744745506291740) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 1157515274254319638) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7453223274187839537166) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 52228882915343) (lf 9371765736944066543656) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 127554154201138) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 1125982378402398230) (lf 17114587295) (lf 17114587295)) (lf 3195187))) (node (node (node (lf 1188972293469110281) (lf 7379382255796850196496) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104447402121) (lf 9371909862027747311674) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181279307) (lf 1125974681821003784) (lf 7181279307) (lf 7181279307)) (node (lf 13429734148749316948012) (lf 8560181053094384680996) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 96216999387271) (lf 7896026202248525037592) (lf 96216999387271) (lf 96216999387271)) (node (lf 168228903354419) (lf 1044923633363648520) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 1044912086343630860) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302006923448) (lf 8560199086184591867974) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3825410071) (lf 8043537107742221467678) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 1125988427595989014) (lf 8389107771) (lf 8389107771)) (node (lf 16846135515) (lf 7453367389375915655182) (lf 16846135515) (lf 16846135515)) (lf 3260681)) (node (node (lf 8191210140627843104910) (lf 9150548923247225389096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 1157552660871446598) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105565) (lf 9076861016248450646038) (lf 2105565) (lf 2105565)) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 6715371526736136437776) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 9372062992111659581512) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 9224416946743304585224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132188794928) (lf 7453367402570055188518) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 26939175854089) (lf 7526983236581629083676) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307581975) (lf 141296639819788) (lf 34638307581975) (lf 34638307581975)) (node (lf 14631485586) (lf 9076707888363561631756) (lf 14631485586) (lf 14631485586)) (node (lf 139654890217658) (lf 9224480033421971603530) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6107160603) (lf 7822257243650597011486) (lf 6107160603) (lf 6107160603)) (node (lf 4228341815) (lf 1107974029354909722) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 9076842997451894620174) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 160532187643941) (lf 7896026214343152943150) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 1157560360003092588) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 7305658335394219212826) (lf 15906676933) (lf 15906676933)) (lf 3473761))) (node (node (node (lf 24740957921293) (lf 9150485859658302554128) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 9372026969911710318676) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 9224011624975863758860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 138555109966004) (lf 909834881834975282) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 5704687641) (lf 7379481341585722294300) (lf 5704687641) (lf 5704687641)) (node (lf 8120639543) (lf 725164211931660302) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 82472901722126) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 8043744273325080887326) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 91270270042150) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 9224065673668950442006) (lf 6376087639) (lf 6376087639)) (lf 3326245)) (node (node (lf 1324087980348211239) (lf 9372080995515052818484) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 7231763262812585050120) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 9076680874462378754074) (lf 66527500509225) (lf 66527500509225)) (lf 3285391)))) (node (node (node (node (lf 13355786375) (lf 3277179) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 9150666024534118629430) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 9224110701968642834440) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 7231871364596804927524) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 7379409281792660979736) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 1157503178686709768) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 8560027917512914272268) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050661371723990) (lf 16509747250) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 100615985488019) (lf 9371873816738053865500) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624193450011) (lf 141297310908438) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 7453232281387094294542) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 86440483642843358226989070) (lf 9150422822457658785832) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105521) (lf 2105394) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 7453376400973216923670) (lf 761945) (lf 761945)) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 6715317483540607893520) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 9371927876426256826426) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593524939) (lf 107761266884616) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091565) (lf 8707773020082839044132) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 7822320290746845429784) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538661834789) (lf 17248092168) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 1125976880844259340) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979451) (lf 127556637229126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 828750302635278472) (lf 8043564129339985739806) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107757) (lf 1157516374034399258) (lf 8389107757) (lf 8389107757)) (node (lf 14967070923) (lf 9224254820455253835790) (lf 14967070923) (lf 14967070923)) (lf 3408145)) (node (node (lf 270365) (lf 9298275998224501112872) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 1126008769299300422) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777825) (lf 6125057707475405668378) (lf 1777825) (lf 1777825)) (lf 3293511))) (node (node (node (lf 7379454317793297612932) (lf 7379481334988652527632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068316686594672459788) (lf 9371927886321861476428) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323595) (lf 9224479997138087886856) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153054011597390000) (lf 9224254833649393369126) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 82209907429036952849055752) (lf 8855148809891132719132) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015642742935) (lf 909815644810723340) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368581) (lf 9076842996352382992396) (lf 14564368581) (lf 14564368581)) (node (lf 139654822838458) (lf 9224480049914646020200) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 120407194837147) (lf 9150422816960100646942) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 90170758414372) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 9224434964440348983310) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 125905692598437) (lf 9150485876150976970798) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 17249026170) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 9076545766473557393434) (lf 15369543845) (lf 15369543845)) (lf 3162467))) (node (node (node (lf 86321394720901) (lf 9150512881256066826256) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702695) (lf 9372062999808240975958) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 675616913275142156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135043460841767092) (lf 1107993268392067122) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 151738242203676) (lf 6863008536317934354460) (lf 151738242203676) (lf 151738242203676)) (node (lf 8120639529) (lf 88520215904270) (lf 8120639529) (lf 8120639529)) (node (lf 14967038103) (lf 6125012664882062114830) (lf 14967038103) (lf 14967038103)) (lf 14093889002893577273406)) (node (node (lf 6241361933) (lf 9371927861033094037534) (lf 6241361933) (lf 6241361933)) (node (lf 516145) (lf 891803996489564198) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 9076536757075279380502) (lf 6376054815) (lf 6376054815)) (lf 3309863)) (node (node (lf 100617059377319) (lf 7896107283534492270646) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 8707502788712033533960) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 9076689881661633511450) (lf 132506789404873) (lf 132506789404873)) (lf 3457393))))) (node (node (node (node (node (lf 9798992004) (lf 3252619) (lf 9798992004) (lf 9798992004)) (node (lf 127005875364007) (lf 9371864823832450269238) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 7453160220494521352200) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 9076707896060143026202) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 6198808653873847435288) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 9372063014101892137072) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 9076473701182937939980) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826975031351) (lf 1044946171204288562) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 9371765730346996776988) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 10805690382) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 8707556835206096961550) (lf 135804116066455) (lf 135804116066455)) (lf 1153061708849987774)) (node (node (lf 8117414157133615939724) (lf 8855220874082240544808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 17248337958) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 91269531746326) (lf 17114587355) (lf 17114587355)) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 8855337977568157040698) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 882780298319118344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722712141) (lf 909817289648783396) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43432789811215) (lf 7527028270378879615000) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 88519813251080) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 7305658327697637818380) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710259286072) (lf 8560199085085080240196) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7895918115861830975622) (lf 9371927859933582409756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 1044923634303172630) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 909805195020877838) (lf 14564368537) (lf 14564368537)) (lf 3449251)) (node (node (lf 105014032031895) (lf 9298059825442386935848) (lf 105014032031895) (lf 105014032031895)) (node (lf 1459212463857270853) (lf 1044942876494856260) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 8707773012386257649686) (lf 1827037) (lf 1827037)) (lf 3473729))) (node (node (node (lf 110510650499205) (lf 6198817656675055681552) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034107016) (lf 9371864833728054919240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921925) (lf 9224263824355973709832) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 129753378816036) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927828394321764486) (lf 9372080980121890029592) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1499191) (lf 1157507577001721868) (lf 1499191) (lf 1499191)) (node (lf 14430150803) (lf 8707754992490189996044) (lf 14430150803) (lf 14430150803)) (node (lf 69827243630651) (lf 8707908148962381332554) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 2080612379) (lf 8043591150937750011934) (lf 2080612379) (lf 2080612379)) (node (lf 16980091067) (lf 909815645750247450) (lf 16980091067) (lf 16980091067)) (node (lf 14698504347) (lf 8560199055398266290190) (lf 14698504347) (lf 14698504347)) (lf 3195157)) (node (node (lf 1319065) (lf 8043699245025388494892) (lf 1319065) (lf 1319065)) (node (lf 1026937276696404100) (lf 17248632906) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892581) (lf 8560027925209495666714) (lf 1892581) (lf 1892581)) (lf 3293515))) (node (node (node (lf 614413) (lf 9371765723749927010320) (lf 614413) (lf 614413)) (node (lf 12684992677) (lf 8855401038958056620110) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629963) (lf 639588116256112652) (lf 130306960629963) (lf 130306960629963)) (node (lf 16711983317) (lf 111061815083046) (lf 16711983317) (lf 16711983317))) (node (node (lf 7674638256168252850312) (lf 7379454319987958022172) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287310998) (lf 17248124940) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1761367) (lf 5682272792713718054926) (lf 1761367) (lf 1761367)) (lf 114852675792889672121417788)) (node (node (lf 120409073901723) (lf 9150485867354883948574) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 1044925284308811812) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 693636809342795798) (lf 14832853149) (lf 14832853149)) (lf 3408159)) (node (node (lf 810742502202318980) (lf 9372026949020989390894) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 963883583378350214) (lf 7305541231908302716936) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577781927) (lf 1062934181702942746) (lf 16577781927) (lf 16577781927)) (lf 3342691)))) (node (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583082487942) (lf 9371900852629469298742) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906183) (lf 7231817306008113594376) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 9224416956638909235226) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552966797) (lf 7895909108658213191704) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703087) (lf 88520082333708) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 7231817308207136849932) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672215) (lf 1126010965704917042) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421443301523) (lf 8855274910680699322396) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416524441) (lf 1125988427059118094) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 6125057700878335901710) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 34636696870935) (lf 7896026211044618059816) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 107762944606258) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 1044917583901769750) (lf 14967038111) (lf 14967038111)) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289447) (lf 7896134307331279798330) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829174317131) (lf 1062924286098292744) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722466349) (lf 7453367401470543560740) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5301985295) (lf 7379508360984463310872) (lf 5301985295) (lf 5301985295)) (node (lf 16174686353) (lf 891801246032773128) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 91268860657676) (lf 7583965201) (lf 7583965201)) (node (lf 16712130777) (lf 127556503011396) (lf 16712130777) (lf 16712130777))) (node (node (lf 7896026205551422750854) (lf 6715371534432717832222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 17248206870) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 1107963581577969678) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 7010483411371519295630) (lf 8855364989270316662824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 178126521466949) (lf 17248583748) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 127553416003606) (lf 1826977) (lf 1826977)) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 7895918111459421437968) (lf 92919001391241) (lf 92919001391241)) (node (lf 1425580) (lf 9150548940839411433544) (lf 1425580) (lf 1425580)) (node (lf 59928551710733) (lf 9076707886164538376200) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 909818389160411174) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1187857) (lf 6715326497336932417564) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1157515273583230988) (lf 30239992635415) (lf 30239992635415)) (node (lf 119861130461330) (lf 8560199054298754662412) (lf 119861130461330) (lf 119861130461330)) (node (lf 139105067032763) (lf 129755928952906) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6107144219) (lf 7379535385880762466334) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 1062938033081122842) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 9224281842053018107918) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 1315079681447624741) (lf 9372080991117006307372) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179225630408775) (lf 17248878696) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241477) (lf 9224110711864247484442) (lf 15638241477) (lf 15638241477)) (lf 3318163))) (node (node (node (lf 1155085) (lf 7822320286348798918672) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 9372026966613175435342) (lf 15906349229) (lf 15906349229)) (node (lf 114912724033677) (lf 8559928838321111941132) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980287669) (lf 129753513033766) (lf 16980287669) (lf 16980287669))) (node (node (lf 1269907) (lf 8043555121041219354652) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 725162012908371982) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 7453160223793056235534) (lf 14564384967) (lf 14564384967)) (lf 16980598973)) (node (node (lf 981886983952629915) (lf 9150512888952648220702) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 17248321572) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 8707556839604143472662) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 1026919682631049348) (lf 8043618184630142189620) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 5682236760618164142088) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8560172040397571784730) (lf 66528037642313) (lf 66528037642313)) (lf 3342697)))) (node (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 9371909859828724056118) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 9076491713382424199176) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 135250265948186) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828892453732493) (lf 6641539518842936737816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670225) (lf 639585916092006408) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 9076491715581447454732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310323415) (lf 1126027458379579442) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171548823) (lf 8043681221830785957916) (lf 118208171548823) (lf 118208171548823)) (node (lf 33539064487963) (lf 747686058896179222) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 8560027918612425900046) (lf 5973286937) (lf 5973286937)) (lf 2105593)) (node (node (lf 52231030431771) (lf 7379535391378320605224) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 141302814277682) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 8560172038198548529174) (lf 778333) (lf 778333)) (lf 3277107))) (node (node (node (lf 1188989885655154697) (lf 7895891089861657165840) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318121808009) (lf 8855419042361449857082) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181295691) (lf 7453367386077380771848) (lf 7181295691) (lf 7181295691)) (node (lf 13429788191944845393964) (lf 108862657576996) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 113809185431687) (lf 9371765728147973521432) (lf 113809185431687) (lf 113809185431687)) (node (lf 168229171789875) (lf 1157552656710696968) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 1062926485121548300) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 111063962566726) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 6862963501421172195358) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 738678859909857306) (lf 4094074909) (lf 4094074909)) (node (lf 14832853147) (lf 8560172033800502018062) (lf 14832853147) (lf 14832853147)) (lf 3293449)) (node (node (lf 8191210140627843072142) (lf 9371909852132142661672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 1157554859894734918) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810593) (lf 135249997512726) (lf 1810593) (lf 1810593)) (lf 3162439))) (node (node (node (lf 6198790635083801870468) (lf 7379454313390888255504) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 9372081006510169096264) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 129751499767816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161131920359472) (lf 8560172046994641551398) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82208726765350394861289480) (lf 7822131141761518780444) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633159703) (lf 882794047046451212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9224281840953506480140) (lf 1744981) (lf 1744981)) (node (lf 1144052860663316666) (lf 129757942218856) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738740763) (lf 7896044219945569435678) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1107970179386490906) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 9224416950041839468558) (lf 8389369941) (lf 8389369941)) (lf 3408153)) (node (node (lf 160532187676709) (lf 8043618181331607306286) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007486189767) (lf 1126029660020228204) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676901) (lf 8560036932408750424090) (lf 15906676901) (lf 15906676901)) (lf 3490145))) (node (node (node (lf 42333143965709) (lf 9298059812248247402512) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 9372081013107238862932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 5682272791614206427148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138555109834932) (lf 1044942872669356082) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 5704687645) (lf 6862999529118679597084) (lf 5704687645) (lf 5704687645)) (node (lf 3825639449) (lf 693632416597884942) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 9076473702282449567758) (lf 119311441649815) (lf 119311441649815)) (lf 69827243728959)) (node (node (lf 1946378253) (lf 8855419026968287068190) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 141298384650278) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 738672805616582678) (lf 8523604059) (lf 8523604059)) (lf 3162407)) (node (node (lf 161631296618535) (lf 8043618185729653817398) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 7305550239107557474312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 8560181047596826542106) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375473)))) (node (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 9372026953419035902006) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 747672308289945608) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 7305658340891777351716) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080514063) (lf 7895918115857467949080) (lf 2080514063) (lf 2080514063)) (node (lf 11879702697) (lf 725162012505718792) (lf 11879702697) (lf 11879702697)) (node (lf 999912930287337614) (lf 90169349013516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1144050661371723958) (lf 16778215474) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 118209782145171) (lf 8043735265026314502172) (lf 118209782145171) (lf 118209782145171)) (node (lf 67623924949019) (lf 882794047717539862) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 8560036925811680657422) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 86441664234464075638292494) (lf 9371783751342576058408) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105505) (lf 135250735710258) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 108861718052886) (lf 761937) (lf 761937)) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 6862891436130552741904) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160329) (lf 9150666026733141884986) (lf 128105521160329) (lf 128105521160329)) (node (lf 13826097355) (lf 9224254817156718952456) (lf 13826097355) (lf 13826097355)) (node (lf 132507057627309) (lf 111061680865316) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955783) (lf 7896107267041817853976) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557187621) (lf 1157560353292206088) (lf 3557187621) (lf 3557187621)) (node (lf 16174948553) (lf 7305793435686459179020) (lf 16174948553) (lf 16174948553)) (node (lf 68727732002907) (lf 9224416980828165046342) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 972878685320454294) (lf 6715425577628246376478) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107741) (lf 88521021210650) (lf 8389107741) (lf 8389107741)) (node (lf 16846151899) (lf 7453376396575170412558) (lf 16846151899) (lf 16846151899)) (lf 3440913)) (node (node (lf 270361) (lf 9372062974519473537064) (lf 270361) (lf 270361)) (node (lf 125908377182341) (lf 1044946175029739594) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105553) (lf 738675004639838234) (lf 2105553) (lf 2105553)) (lf 3342663))) (node (node (node (lf 7379454317793767399558) (lf 7379508356586416799760) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865974057410572) (lf 9150666036628746534988) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724082829) (lf 5534662810227242549260) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011328954544) (lf 8560181054193896308774) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 79724190736521) (lf 9150296715071022415900) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 1044923633632083980) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777877) (lf 9224416948942327840780) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 137454792163436) (lf 2072701) (lf 2072701))) (node (node (lf 102814874558611) (lf 9297996769550045495326) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 141298250432548) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 135249460641806) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 99517145063557) (lf 8855364992568851546158) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007083520135) (lf 5239505895649074839560) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 882790193923768346) (lf 16577798375) (lf 16577798375)) (lf 3195235))) (node (node (node (lf 95117487743109) (lf 9371873810140984098832) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702671) (lf 9372081014206750490710) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898083468) (lf 7231799293808627335180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 909835981346619442) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 882794047180668942) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 693632411296284686) (lf 16577650887) (lf 16577650887)) (lf 14093889002893308837950)) (node (node (lf 85837127663781805736280076) (lf 9372026940224896368670) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 909818394999078950) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 9224110709665224228886) (lf 6375989279) (lf 6375989279)) (lf 3326247)) (node (node (lf 96218610196615) (lf 8855337975369133785142) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 78074452492296) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 9224263834251578359834) (lf 132506789404841) (lf 132506789404841)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf412f419b81fe1c543898a230e1216b41cf838b0abe0cfc2d2817f0702066c0a281b3129928362cf87130e2e288438c8a1f0e2a288c2df85bb0b6a0e7c1cc8a0d0c5a18ac4e18a071f963ee47df847f00de021c0478867120e070414d855f067e2edc39e87250eba05fc7de850d0a32285c45b84c71f833f04365813e9f971c4c38b8a210b760e7c1cc82ff1f8e3eca7dcc7170e2a3ee455b8fc58b9a19ca7dcc7130e2e288450785110e2a288c38486ab10221ca43c1880d0e4e1cfc38c8a1f141a18ac503862d1386167c2df85b5073a0e4c7e18bb708fe09dc1d981cb044619f40ec8994976f01bc043886703823ee2506c59f0e261c5c5108719143e1c2455c8bcb082610747e18a0d0ff61c9c4068fc7176e283c28886aa976f1c4c38b8a210b3e2ae47e38bcb082610745d58bb707de135c7e2850d07a20eb47e4cef90f6d3f1e17e82ff132a015445b4fc58b3e2ae45e58413083a1c4c38c8a1f1f8628343fd8727101a1c5c51087090d5528362cf87130e32287c38485bf0b6a16b432c84a7094612bc5038a0d10ce11fc06f849c9f870a6414d899500a6219a7e0c5bb073e0e640a14fbf8b3e1c4c38c8a1f0e2a288c1d88a070c562ae420e8bca9f7b05142cf87130e2e288438c8a1f0e2a288c38485bf0b6a0e7c1c98185120e1aac7cd8177101a18b431587271386281c39f847f010e219c7ddc29b1f7312bc06e459f8ba6167a7dbc29b095e196219cc3390dd13ebe483808f03113e6e19f855f0d561ba44058721904620822cfc7190e2a19243258faf0c461c4c38b8a21143e288c38485b5073e0e4c390899505fa0a647db86ab10162034392872710421fec32c859f095e1ba4433833f010e3e6a7dbc7130e2e28842dd839f0732143428885150a32285c5078a03116e131c0a18f9f0096001a7dacb7b10ce00b47d9c143116d2dee2df839f073a021c07447b3874e1ed479981d68e431c6438a8649088a192c12a8faf0e2e085433986750b92135c27282bb03b21c8c2f18b6f039e1dac3b9871b0e421ddc3d983af03f22dea391cb6917521c8c0e74fb18ee61dd63e787b28e471dd439183ae9f5f1c4c38b8a210e32287c38a85bf0b7617b42f885ef132a280c2e9864b0c9219cc7d783b1083d3ebe38b8715073a0e642e486750bd207641214fad83b20b127d5c04d000d3ea6506857f12993e9e1d58fa58b8a1ebc7d1c8170fb93e862eb864a9f3f16ec1cf8399027e00640a14f9d8b6a0e7c1c981889f3706244834f9987260e2c7cbcf0306593e560d2816c9f2716fc2dd8011001210a27c8c0391f1f1ddc398c8170e613e3679481fa9f17000c2da839f072605b403e81889f131c543898f418da61524781477f8efe3d041e84f87859e3cf27c2c50107d93e0e01383ec9f0303bc0034f7f8e321c543244f7d8e2616442e14f7b854a07641204f7189723dc27bcc5ad093927ee3428681120e27ec0a88a1a9eef0e2c2d681b482bf057c0034f75838a06127b9c34b038a05840c24f71876210827b1c4b30b0a3db47b185c30876148c1e44f6f95ae2b641d046618e3219827b6c5610ac60f227b5c43b092d3da63d183809ec712cc7b185c29ecf10ec23d493b9ece02a4053893a9ecf258c05289d89ecb178c10947a18f420e027b1c405092d0f661ec80069e471cb43ed474f9e461d3a7b0c72710193d7e41187868faf1cac3eb85a48f9b156c318826108b21e343ec87cc8f431e84415c82d10553d7640c874e9eb709140148426959f173c1e34acd959e2b341d04f59838e3d442dd83a09eaf183c3394f558b9617227a9c349054a0e8209ec1c702793d460e38140835f070c1b481ae8dff1c2c37f4f4f87021ff43ff87a69e9b208c3fc481b900e206a7a5c269012126762ed85c88fe3205c3f8499b9e5207da3bdc7df0b891d463bd87f50ea1265e07681b28d9716fc2da8019000e0034363c00908fd1b161ce83930026004413b46c18b7e0e7c1ce808701c91ae638a87130d721b0436386cb15051afe38c8717133a265c2f7899a8d731c5438986b9147a1afc52246b98d8a1ae451d4f498f9e1ef27a3c017018d3d1678387769e6f1c6438b8f368e471c8c3da4f438e461dfa7a0c7230f7d3cfe2808027025d3cf678b81fa9e270b447898f0a9e771ef43e7877c9e730034003471d8e3a1ee250ec7190e2e17cc2fa8a1c9e6f17cc2fa8a789e6b03b40034f038e2a1c4c78186d29e671c8c3ba4f258e321c547924f31802211941e44f2d8e321c547964f2f8032001a796c26b0c953cae14482529e5317143bc88190fbd3c9e1688bd89e4b118c3244f2390321e52790c21903f13c7e5ec8f1d85a23bfe2e28eff05713c6e00880069e331c5c389839907161a7434f850305c53c0e2a28f029e2f1de438ec71d0f2a0ae278ac5c70e321c5c2df85bb0bc2108430d4f1383f63ba43ca4f11856a1e54787c71d0ef207e2786c2cf16653c2e16882b88fc71f8c2e24f098f263c1e40b876a9e0b0b1433a4f0396a601b45e34f018b8a0adc77fc7e30f2f1fd43cb4efd81be005c0644efb8bbe2f62538c68514e11f1e3e787c68f8b008c003471f8e3e1f1277cc8170f5d3bde38b871309fe1a7277ac04b02853bce00b80069de317141e98eef8fbe3bb640c87b88e3f1c7c3f0c7e10b893bae28084d49dd320643bc4ee787ea2eba772c3d5083d) (ReplayFast.packedGroup 6 0x98432c8f4d0f0d165e389859700a619f443c4785803e039a2cbc625001e1c4c2dd839f073219f443c8597123602640ec8a0713e1165e2df839d073e039c04e862500de072c3e087130e2a299438c8a610e1216ec2da83990726020c4e482950c5a0cf45488ab904c21e143c5872f0e521d944128143030a1ba44618133028a165c595819f034a25aa33ec0cf0c4a003c78a46258e2e1c4c531871914c216ec2da839f07320e4c31285ef0be2291c4d5867d03b227c40c487fc940f050c07888c2940716fc2dd839d073201047ad49ed8052091233ec7130e2e298c38c8a610c4a17bc52385f11356253443c87c10e2a29942da839f072627243168ae300ea19f24a6c5bf073e0e7402980e88cfb062448d46258c4a1c4c0e5871714c61c642da839f0726062448d894d1356156c17e8713073e16ec1cc89ed10f2280c015867c94071c643898a61095e0a6438482230f021c9c3fd865693db1c643898a6105321c5c53187090b7e0e7c1ce80e90056014411188c30f06146439488110d552536389894d13e218943e0871514ca1c6453085bf073e0e740ec81df047a2724074809b10f1270e2e887190e2e178c1158612932b1c5c38a82bb0ce9241e4838b82929b1c5c38a82bb0c4a174433a490785ca0b4405c46258bb61f04389871914c21c545328bcb0c4a1c5c33984d709ca2ea445bcfa5075d219e3ee85c48ffb246c07888c300aa050a3e5c50d0d5519f6016867c8f831c6438a85d30c911c8e39487fc8cfb050c461461b873a0e4c00381e30b3f002413b409b82ea0954316807501362b8a2adc61b0b8e1862288cab1155a0fd455b44018d56100440887ff0f81129e007800688b30e741cc8243048a0e960058ef2833708f40f540b98e261c6450f8717144202e450185ef0a2a12ac2cf871514461c242dd85b5073e0e640cd85cd0cea0e944e182950c5a0cf432c87f90ff61c943938821101a1ba4355855f0aa6156c17f89071436281c45b8f731f810e960cd85cd0e2e1c5438c80b90cea186c1cc83931f59066e0cd84d70e261c6450f8717144202e450185ef0a2a167c38a8a230b7e16d45e5862d0c56270c50383a508fe01bc043808f10ce241c7d782fd05f226544f681d90e450e96272819b8e261c6450f8717144202e450185ef0b3e1c54511819b074a1b144e18b7b0c5a2f2a1d2c5d9078d066e3898a0f16f616d42df859f0e261c545118719143e02e4501819b140e11fc0378717144217bc1cc8393179618b44e18087011e219c483851105fa0be44ca8fad13d9066e31583a5175502e638b87150b7e16ec0cd802b141a02e422c8fc50851116638b871507320e4c2ec867d0792004c16240b98b7e066c01585bb0172109c2f68a1707461c4c38c8a1f141a281c2538715144618ac2ad8709176e01bc22c87c90f961c9439487f9104a19641bf86e88173285c1dc83a30b3e1c4c38c8a1f0e2a288c5068a070c562a44253855b033600ac38b8a210e120e741cc8407129a2f2c2f88995048e09142f48213176e01bc22c8fb30f921c943e885a501723c56134809481731c4c2df839f073a039c05d80b91f512ede3898a0d140e066c01585bf073e0e740748bb710cd285e0cd802b0b7616fc210894d0e261c6450f871514462834503862b0b3e0e7c1cc8143116e04cc59580ed0a0204aa4a6c7130e32287c38a8a23141a281c315819b0056167c2d6839f073a0e641c9838b0046009c1ee81b71eb22cac50b894d020622da506c19b00561c6438b85bf0b7628347da83b108523c547dcc5cd0c253ed63898719143e28344ca819b00561c5451185bb073e0e647dc862d1f6a270a7dcc7130e2e288438c8a1f141a26542f8859f17962dee2e68fb8941b066c015859f0e2616fc2dd85b5073e0e741cc8393141a2dec2f68429084e09141d883b50052283c0a188b701e604cc4838b2b030a3ef607580069f731c5c38a867296f7167c5068bcb0c0b181c30285c8941b066c015859f0e261c6450f8715144616fc2dd85b50c5a3f2c4e18b7b10ce283423f842900de023c2f689071f5e3ece0cd802b0e261c5c51085bb073e0e6428c8fb29f5f1c543898a23067e157c38c8a1f095e0a6c0e0871714421c241cf8fae8a231c543898a23067e157c38c8a1f095e0a6c0e0871714421c241cf85111f5f1aac405880d0e4a1c9c3ae873f0fa605fc06c85a5028a065404e8f77129928363898719143e1c54511862d1386066c01585bb0b6a0e7c1cc83930762283c0a188b701e63eba0cdc59f0e261c5c5108719143e1c5451185bf0b760e741cc8a0d0bda17c44ca819b157210a4123862d0c5617744e18a0703b20ec433e419b8e261c6450f8717144228342f889950e2a288c3848fc300aa014c45b8867037e12bc0cd8a070c562edc03780dd0e861cac4008654976f1c4c38c8a1f0e2a288c315859f15c601dc7de419b8e261c6450f8717144228342f8899500a6219c02a88b71f8e3f0c2cf85bf0b6a066c23f83b107662edc7dc89c300ea3ef67ce89069f731c4c38c8a1f0e2e28842f889950b3e1c541ce839304ee076433e4bb78e2a1c4c51187170b3e1c6450f839d07262b8c316867d1386076413b419b8e261c6450f84af0e2e288428c81bf0e2a288c03780dd0e7a1cfc3a087250e4e1ca43ae87870eb21e9c3ea81390336241c04789c30c5a)) (q (ReplayFast.packedGroup 6 0xe7c1c5899682b316d41cf839302b206122bfc32d14810a3618f8a40817f02fc14680b31e6902fe14680b30e261c6452388c5165e001c05f83d98e321c5c38a871307320e2c2ed82e30ce602e408284c714f502fe52387130e3202fc059828d000e1d141ec8717150e1c542da839f073a0e641c9838b0cee19d42e385cd0486015c26480ef098e3c6406f86d3030a0cb453d82e315f227ec58643d98e2a1c5c2df85bb073a0e64120896b0cee19d42e683b708510a3638c8a470e2e16fc2dd839d0732003c0048011048203064b58f93084217847dc40bf965e1c4c38c8a47118a16b41cf8399071602740db8ab112fd02ce3898719148e231405f80c1003e2cbc3898719017e291c46280c1016625fc010801f07320e2c55840c18e261c5c38c8a870b7e16b41cf839d07320e2c0738019003600fc01e81b70e82156c4bf8ab1165102fe3898719073a0e2c4408a5d017e00ac00b8019003a006c0208a53095a03042f6828d0512279a146c7130e3216b41c5839f036e25fc38b8a87148e231417f8519037e01bc384828d014a0374578873f14c61c9c33f880d0d51030638987191102297405f804114a612b400d802b073a0e6412181cb0e261c6452388c5037e01bc38a8a8904d2273419e829304ba03743c388230e7902fe38987191102291c46280bf14a600bc55e40bf94ba1c4c38c88810e2e2a1c52388c505fe14640df87090b6a0e7c1cc8393140617b41ec809d004202fc53784a50b36279c05e897f0afe03041be8293139a3dec4f980f10d5624a440481850e5e051451640c18e261c6452388c5037e01bc060459b8e261c6452388c5037e01bc14680c1953a036205fc3d9013a297450185ed0e261c6452388c511021c5c54382ff0a3206fc0378709017e03044bf89e706be0a3454e80d901ae166c09981a30eca1cbc40486aa953b1c4c38b8719150e0bfc28c87090e7e1c9c40686aa87b31c4c38c8a47118a220452e83d90b7e3de452e87130e32220453783dd13ce02a458543dd873a0e2c0ff828887b3001400087190e261c5c2d6839f073a0e641c58027004600a40db8245048225fc2f085d107ba184453d83d9020629bc0538af094bb1c4c38c8881000a000452388c5037e01bc4dd802d052e2ab44b58a9d0e4e1cfc06e80d7094a027453783d914b92a7614b802d0e261c5c38c8a8705fe14640df87090b7e16ec3ac8781101a04e407f8a9d084e17b411086a903e219fc5314a9d800a000438c87130b5a0e7c1c583d9004629bc54e81b7014e25fa556c7130e3222044dd8297148e23140168717150e0bfc28c81bf00de16b41cf83990716005c00c801d003606dc4bf8aad01ba1cfc393875902722ac608082e301712ab638987190b7e16b4252849d14dd2a463ac880f0e7d298e38c87130b7616b41cc838b0a120bac53d8105017129862988a8087bb1c6438985bf073e0e741f1801d07ba29bc0738a53110200bc0538a9c94bb1c4c38c85bf073a0e7c07388810b7616b425284ad095229bc529809b092e11942104a479f3e27c40768007141b16ec1cf83990012050a4f8c39f073216ec09f49ab8be627c24d4c021000d14464d58511174a0fe45d447418e321c4c3a085ef14191d0638c87131352294a312c5f10c491ca63948740945b1d940d04a21905a1d92402c8191009287e18f8efe943708a45034a178bb619d2283c7170e260e641c582e305ca1794283869c93930e741c9809304ed26ae28883ff135518c638c87150e2618c44e48a88839f073c507cfb10759241e5cc8bd507320e2c4834a0d8bea26ea503c5db03d9246e4e085ef123526a62f889a893e300c455b47d38e2a1c4c38b8a8b0e322a242df85bb0852295c2f7802f156d0fce38b87150e262a2c3428a7e83331c5438985ad07160e7c0db89810e2e2a2c38485bf0b76107c5828ba9176a2ca452b819907e616943558f610fa5272631789ce8c631c64389863093570fdc5da496b8e321c5c2ad8713150e23144dd8a530bea246e0198ab691872e847868b8a8c6318ac31889cc84c31c6438b85bf0b760e741cc82410842178c308409b81361734130887987260e643fec2c505291e761cc839307160b9c0fe80eb0f170cb4129474587320e4c162473b8e321c5c2f182350c250c8638987c10e32298438a8a6507260e741308277139218b45b6839906422e6233ec72d0e8918960168ab681371c5c3898a630e32298404d89ab0be22e5c1308b6907320e4c190c2c50c49026e13087170e26298c38c8a6101360e741cc82470486006c1908a470bde2da41c982c5172e189615f89f086431f041c9839d04c209dc0048713000e01bc015871714c61c54532871914c21c242da839f07320e2c029805510f2024c46181c1053612bc06e851905fe1cec39f872f0e4e1e743ac880d02721a9c07f867f030a05140af8161058a0b9c5168a5d13e202e419a82b10d860c8204dc2610f821c4c38b8a630e2a299438c8a61073a0e644e4862d179617bc2f88a471356091c029804d10f2026c48d80951f3909863e087130e2e298c38a8a650e322984312800f04c226ac2f8867d139207ac31685d1179519f61348624879b0f342cbceef0b890986312806f03961c4c38b8a630e2a299438c8a610e12165c52384ab0bde09844e481d903ba0a5638b87150ce9098614a862d067a) (ReplayFast.packedGroup 6 0x9dc4e685bf02260e7c03a825b11022c5407486cb04a203ac7cc41178e261c6405f872510421c54544833f0abe1c243744113818202cc38c8713073a0e4c04d87c104ee2734318807b15c5030638c87130e2a2a2419f80bf0e4a20842af87090182043e31186e88183043c06087130e3202cc2df85bb0b6a0e7c1cc811708fe0ec453a80f3118a04fc08986ca82331c643898077110200fc0034117818202fc392811710421d7438a87130e322a2419f855f0e121b9408c86b70e2a1c4c38c8a89067e157c0de80b307260e2c0bf8145065a0a3456a41198e2a1c4c38c8a8901360cfc05f87251042157c38486e9021e0304005817700ee113c440803f000e046408dc4c9088104665a480eb1649045e00587130e3229d438c871301e6045a088c5dd078d043e060800b0e261c64088810f13e603c408bc8c51f3e001c089c39f073216ec076813e8223030400580b30e321c4c38b8a870e82156c5948ae1003205dc7de8b4c821f030400581cb017e1c9441087870e2a1c4c38c8a89067e157c05987090b7e16ec2da839f07320e4c1c581d9139a043c00b86e50dd21adc3118631064211ec003824f04a20cb40758169027e110c05d8058821f1c54389871915120cfc05985bf073e0e74072888100ea0a4c12e40c18e321c4c05f872501a229d42df839d073e02cc074888110421c54544833f0abe1c242dd83990dd2050c46280f113e6043c06084290762026c03b8631152a076401689ba821f1c4c38c839f073216ec0a188c501e227cc2df839d016603a44408a5312d6034c0ec80751399034638c87130b760e7c1cc80f301a1034e38987190b7e0e741cf80b301d222042dd8399152a00bc068c1431189030638987190b7e0e741cf80b301d2220405f87250f921d7438a8a89067e157c0de85b50b5a03041d183b1013601dc254817f08aa0514781842b15da153453040c18ba2270c38987190b7e0e741cf80b301d2220405f872510421c54544855f0e2e1c242dd85b50842178430980c100ea01dc4e6832103b211fc4f98623067103062dd839f07322b1c013814301da1404283812a817f1c54389871915120cfc0de80b30e2e2a1c38485bf0b760e7c1ce8757101602fc4f980c1118a146417f8139005603cc0748a75110200b401789bb14a6034c0e581d9139a01d408780d10851043e14983a30762026c25487cc81a71c241ce8399048e03462f686aa818316ec1cf8399027e202c05987130e2e1c6454387090b7e0e7c1ce80d114f61434060888101d2047402780511376156c17e8ae10d5205dc06940c18e261c5c38c8a8701a229ec06082fd021e26ea060c7130e32034453d87130e321c244058717150e14342dd839f0732050c08880c10d5504467cf87130e2e1c64543850d0e12001c08886a6821f0e7c1cc85bb02863e7c38987170e322a1c28687d10e2a2a242af81bd0e1201540248a53095a16942be897f021e001a068c7130e321e8c38a8a89067e06f438b8a870e12045c089811b023225fc05c82f506ba0e0438987190ece06f40598717150e16fc2dd839f073a0e640a180d102ba220402780e5023a156c04e8ae102ee06720aec7190e260a5c4dd815b8092001a068c7190e26014402a8881052e26ea05fc7a30ece1c54389871915120cfc0de80b30e2e2a1c38485bf073e0e7417c80f1118a02fc2cc850d0a2a29ec52989f1022e046c4bf80b906ba0e040d1809d01ca22040ad87190e2616ec1cc837d052e03444dd81a300aa25fc08b8f5082b71c4c38c8717150e02fc28a8a530a1a29ec2cc80f1118a0be43d187670e2a2a2419f81bd01661c245638117023625fc05c835d0702068c14b80d51376015454a411d809e01443a040d38fa21d9c38a87130e322a242af81bd01661c5c54387090b7e0e7c1ce8685017204544bf857d0b4a067c04e80d301ca2202088c7130e2e1c640888a86817f1c4c38b8719150e0be4384880b0d4e1aac07888c50b760e7c1cc8143027e030405f81118226044453d86850171030602580490e8102fe7cf800681671c4c38c80bf13e603040598a47118a03c44948f810b6a0e7c1c98184817f02fc060839907260b142ed826903d502fe05f839907260b144e185db0452076408e811f8e2e1c542728672823b1c5438987191512273419e80c1023a25fc05f80b30e2e2a1c52388c505fe14640df87090b7e16ec1cc838b0852294c28885e907d20fac0ad81fd13ce0d7c14583810f4a1c9c40686a70cfe0b9c08f800682b71c54389871915120cf408e897f017e02cc38b8a87148e231417f8519037e1c2405c821302020d740ad8881052600bc1c081390f4a203c3ac415b8b7e0e7c1ce80bb01cd03061ce83990726003c00480c1048e17343fe40c18022002452387190e2e16fc2dd80c0823b02cc523839d07320e4c1c5815b02ba0b9c08e8007001e002416282950b9a3e4c123896a82bb02fc05987130e32291c2df85bb0bce05740038f1b001e002477b842114a625ac28885cd04c105761c585ad073e056c05f82e10e5d056e05c80b30e261c6452388c50b6a0e7c1cc83930b36001c00782c513e6056c0c280f11251056e38c87130166166c00383930732003c16289f3148e231438a8a8901e224a4044808b02b6057404d864f14822a0436b86310d860ac474d472f81de06ca2cdc0ef0b5a))) (q (q (ReplayFast.packedGroup 6 0xac04189f501660e641c989c10532088c0e582c4839f0024003415b8056047c38a8713125a06f438b8a8b01661c241cf85bf0b760e64463813f02b6107c02880550136220c4e0806f053612bc2f882fd01ba1d0c28087d914fe204c3e5415b873e0e642dd87130e2a231c09f808313ea1c5c54580b30e12295c25585ef0a2a03b40ad89c105320bf4355880d101e1fec32c86230c3618c43658a6482b71c4c38a815b118d02fe38a8713076203cc53b4083809e265203dc4ab0bde1454200404f8e2a1c4c38b839f0b760e641c585c70bb6173403d83d9067a19c44fa804f139e020c49680bf000e03b4263813f0d3a231c1738168817f1c543898f9f01e2231a041c3d90e2a1c4c1cf85b50726020c0478185110603bc00380bf0227151c220404f8e261c5419e867113ea176c2e6807b07b2176438b8a8b073e16fc2dd85b5073a0e641c981cf009e06140778007003a006c20f82430225073e38a87130e2e2a2c2df85bb073a0e641238429022727043a08112809f01ec2ed85cd07b2095404887150e2624b419e867113ea1c5c54580b3039e295c2f78b69039a03c44e0804f118d073e2ed85cd0e2a1c4c38b8a8b0166014c19e89c10ce217c44fa8113839a2da203dc5d90e2a1c4c1cf85b50726073c1468189139e2994089807b12590f6638a87130e2e2a2c059839d07323e4c506800914ae231c123891a867b0e4c1cc85db0e2a1c5c1ec4169830e288a0a0c5cd0183177c2e440bf8e2a1c4c38b8a8b01660e7c2df85ad073a0e641c580bf0182006c00c80170486125c0db89c114e626042f880a71609030605987150e2616fc2dd839d0732091c21389c11356295a05fc7150e261c5c54580b3073e16ec1ce83990052009c00e82430282270431288c6813705a406087130b7e16d41cf839d0726062419e80eb07e6026c08980bf01ca03a40d280070e2602fc02184558a02049a1f9c3f30519044e38c87150226026a1f9c7170e2a0e641c98007077a004c1ecc2c50ced0cf61c985b5073e06240b480c10e321c542d6839f071603bc08f828d0136193c3188ae3175611345e1854702da0bd40db428d8b7e16d4146847e823f176408f41878e2a1c4c1f9818714fd0ce62df85bb06430fb41f385e1085105a60e780c102d23e040f18294830f04145994169839e21e2060c39307163e5c06041198bb2172208bc117124e24540ab88e2822f04644b0814b1479030608b80c10b6a0e4c1cf818701661c5c38a87130b7e0e741c5825104a6073c33a85c90bca17a414482f50e8a09ac23d8907013618ac0b4892d1506054452241cf873a0e4c2ed815d8ba609da08bc7150e261b52060c5bf0b6a16b42a6825104a6045c0ae85d9018105762da85ad0a9a094412981170876111412a8393073e061c05987170e2a1c4c38485bf0b760e741cc86750ce6047c2e482bb09ae1314264847f0bd217841f380070c4609ac12183ef0852012c0ae81cf125624b448e88eb11260cd425182990be206fc5a68bd1063a09720e7c32105f205dc59c8b3d168608640e74321873a0e641c9838b15b21ecc56642f995c205dc5a6415d8e2e1c543898709148a290c48a8a3502ba267c28682fd1f35045e1ce838b022e10fc2ed848f0b9217a414442f5891e110a170c0ed1dd50ac63968768851b1c6438a828b8ba6192a12ec5f105fa06767a7865882bb02cc38b8713148617c44cf411982a205244be4117873a0e4c3e08276817f02fc422807b10b502fe03b807911e102ce38c87130b6a0e7c1c980b3017e062449440d18812016205fc0b30e261c642df839f073a0e641c9838b017e03fc06880e91eb22204462815d013601dc0998a948227193c3188ae281a73dfc13b40d181a61c4c38c80b30b7e16d40688a7502260c842728476822706f438a87130e322a242af833f01a229d4089811902fe045c46280f113e602fc07f80b30b7e0e7c1ce839300ee01ec44089cd01ca005c0ce82770016076400383d90506083c0cfc10f0415067622287c082331d8c39588270eba1c9440587130e32034453a8117118a1c54544855f067e1c5c543851905fe03c44f980d301661c242df85b5073a0e641c9838b0d561b9437486230c3a171423d87dd01361c6c31887af04ee07644dd87410bea0eb408c84e51edd046605980d30e321c4c0688a75022616d42df862308f6026c0b48393073a18c413b800b01de04620b4cb49089e2b2a089c0bf01fe1c6438985bb0b5a0e7c1cc838b028a06cc4bf814b02262a02068c7130e3202fc07f85bb073e0e6406840d381a61c6438981690a8e2a020b4c52f0882057605f80ff01661c6438985bf0b7616d41cf8399072604fc46280f101e627cc53a82c50bb63cb408ec4e508fd043e1cc838b05c6179c17340d3817e03fc38c87150e2616b41cf838b036625fc0698a810296043c3698b58821f1c54389871915120e4c1c586b70d8615fa069c0bf01fe1c4c38c85bb073e0e6408787130e32034c0798a74822f02fc07f89f08227034c087c13f1189034e3898719071616b405f80ff073e06cc4bf8103098a29ea068c13f01e62312060c5d308fd02fe38a87130e322a2419f855f0e1202fc3928821021e044c05987190e2616fc2da847f01822b1c08b86cb01a2034c53a83b114a5045e05980ed158d030608b87130e3202cc1c9839d0182) (ReplayFast.packedGroup 6 0x1c6436b473d8e7a2c6446182d316ed1d0605987190e2e15fc35e86bf147e17d4513457f8e321c5c38a857e8daf26cc79b8a4c81671c5c38980b30e821b5c2f98a548eff17c42f989dc8ed327944c385f513b51d9e2a38f8a8ecb151c26a472b834a007c39581848ec703ac0d2812e8ebb1c5c38980b314fa17c44db475b81d606940b947598d063bfa3abc39f0b7e0e7400f8127000e031c5068745808603a2397c7190e2e1cbc50e89ff0be228023a1c74305a22d7c0058aa88e872dc40058abe8e7b230c16882d716391cbe38c87171322264c2f7898c8e5b3ca40fc472b800e1c9e1cf85bb0732049402181428e4b28444c785f114251c6e4d789b10bde268236bc7170e261d044df46318e321c5c4f089df0bde2762312c01f034a033230dc5ef1369166e3f385c48b33002c003457f950a26e42fa8a508afb16fc2dd841f084e145600b8f388a231c5405c89f70d7627e201fc6c90d8600fa286c14b1389141e2df85ad0bd21252263cae7089e2f4a261c9c50d7a272a255cb530a622f72212ca5b14b218b44e344238b8a3bbc1e74061927621b202fc0610002017a200c66b0b910fce1a7818887e30a9c07243d98b0e1c1a19ec17309aa163c0db42af89860abc07342fd884616e421242f989623daa14cc4b90ac6170a14ac7110cad0a3626080e4831307140c44223867e1b9a0ccc5a70b5611ea0c3c51d0b1612cc2e14185803e03120bec521027d047e00f8fbc817f1dfc0fc40b78506094a05ac5d71e5901ee2328092809f1f643a1403f8e2a1c4c38b8a8b01661c2403d85ed009e3e7c46382ff0a321aac406880f0ff602d401e8883053602fa01ec7190e2e0e7c2df839d01ce00fc01e855a816b047c03787150e261c5c545804f1f3e231c17f807b0bda1c2428c86ab101a203c3fd873f037e02cc04e8169110602d405b89e914e60a3c251865682d30a6c25780d8823f02cc3898715009e020c441829b0e121c5c5458f9f118e0bfc03d85ed0a321aac406880f0ff602fe257865681070e7c2df839d01d2005c072404f80f617b402787150e261c5c54587190e120e7c2dd85b50b5a0e641c9838b010600ac39d811f02fa104c0c28189125a06f40c388c705fe1464355880d1026203c3ec873f0ff61d6c09c80ff017e253430985df0a120bac0b440bf837a00ac2f680b30e2a1c4c384839d0726220c02b829b095e3edc11e80bf01b9061e1cf811f0b760e640c34185823e1c54389839f0b760e640c288c7030f3cd409f418580de020c015807b0bda1c543898717151602cc38481bf05fe1464355880d101e1cfc0c28fbb1105061638a87130e2e2a2c28c82ff010600ac0df807b0bda1c2435588130fb21d6c09c80ff02fa104c0278719073e16ec2d6838b01be014c0db86131302177c081850914fd05f61c9839900f6020c38c87170ab608f402787151e09047e041802b00f617b402787150e261c5c54580b30e321c241cf85b50726000c0048295031224b40de811f14ae156c255851500920114463888305fe0a6c355880d101e1cfc3fd80dd1f6e01d4311861b139d047e38a8713072616d41cf8009031224b40de800b005601ec2f68717151602cc384839d0096011c463888305fe146414d84af0d562034407873f0ff603747db80bf80ea188c13b89ce810701ec04185e1009e1722041c0830b7616fc08f842081071c543898717073e0e642dd8143118e01ec02787190b5a0e741c5855b0c22177c2f085e30cea09040ef82e514463cd4284818680f71c543898717151602cc1cf85bb0b6a0e641c98083030a062403d80bf0286231c0be8a570bde2adc017813311062ca403e8fbc82fb16ec05f85bf023e10a205fc07b072616d41cf80830312061404dc0091f0101ee1cf87150e261c5c54580b30b5a0e641c58f9f118e01ec00d8019002e06dc4c0809b14ae17bc594810105c6288a04dc07b003a02fa03dc7130e2a3e7c4638717151602cc1cf85bf0b760e7403d8a571406109c4e080230c4a039c44140838e2a1c4c38b8a8b01660e7c2df839d01063e7c463817d00f6026c52b80e91406220c31289c082fb1c5438987171516020c7cf88c7000a24b4059839f0b5a0e2c00e8019002e06dc4c080bf14ae17bc5948b0501e6040c0c68a7714fe2d340adc4c502d902fe2df85bb023e107a04dc7130e2a020c7cf88c7000224b41cf85bf0b760e7404d807b14ae109c05f802301ce024a03dc7130e2a3e7c463809b07461c5c54582ff01661c241cf85bf073a17bc03d802f0266220c3c28b2881371c54389839f0b7e16ec1ce84290fa6295c44185110046039a041c7130e2a020c4fa8717151602cc1cf85bf0b760e741cc811f0136050c21488c714ae17bc55b803302662704594824701da077c003409b823e1c4c38a808313ea1c5c54580b30b7e16ec0ad85ef0be2295c4e0841f009a014c04d839907263eb4048415b8e2a1c4c38b8a8b02b6146417f802b125a06f4384839f0b5a0e2c35580f3102629dc3ec875b027203fc0be8009000e03bc26481b3169a2a0c0a5898082fb088c38a87130e2e2a2c0ad851905fe00ac49681bd0e121aac40987d90eb604e407f811f1752020c4fa85bf0b760e641c9809b05f22b8420f8bb501de05f452b83f10332116411482c484471c5438987171516056c17f85190e121aac40887ff0f06)) (q (ReplayFast.packedGroup 6 0xe7414483df0152085438b8713048200f4104c209040e1a0c0fc8b86807b02a4024809d007a0114003461b8716012404e839d01cb0a247cc82528083012404e838b073a0a24129824f0b5a16fc24e80a9073e0e6412182450d0e09a40ed80e51f3203bc00380410c3618c45e7461b8e321c5c30d82068d0f02a4024809d073e16b41c581b70ff61da230dcbcf06730ce4052886d0bde21ea19cc96d0bde258a104c971014a21fa103c96f014a21f20cfc7170e26067c53880b8833f1a043438a0a821f0e7c2df839d01ce002407240a9821e178c0548bce8167178c5e740a9821e179c5ec810f0152082410385e90b5a16fc024809d093a1c5c1cf83930716067c05981f30e5e141c3438683087e110c40887dd0c360cb47bb84cb04a2001c36086c506723b9c5dd419f821e02a410482070bd216b42df8049013a12742f385e3073e16ec1ce8399083e109c38d800d01da04fc02b80e5033e141c36bc465087d067e2d685bb0a121c5c5dd83610eba1e1439240a9821e17a42f185bf0b7602a4213871b003603b40cf40a9873e012404e810f0bd216b42df849d03e6141c3ee8f77087e1c6412786d70d8202a40588853109a17cc423471b8bd2178c2df85bb083e109c350c01b1e71043e024809d073a0e2c144810e8d371d0405987170e2a0ce43b585f10d7a269a19cc967014e21d20f9c7190e3607cc2fa85f1149107ce38c871714da17cc525410f8672043c2f28bd8821f043c19c8253009202742df85ad1f3212743ee85070ffa3bec5e7410f970e0ce4129824f009202742df85ad1df63e6407785eb093a2f3c0f9810f0d361d5c3b285070efe1c6a0f9cb9d177617ac7cc80ef062a1c5c38981f30d420fbc3ab84e707a21f4c38e47dd8a8e110a1efc9d30e2e1c4c4f1868313c10ce61298339170e19fc1c5839905ca1c5c38c855b07de178418a8f9917762e7416883df09ce202c1e843df817203bc2d685bf0092027424e87170eca141c5048681141502d62df85b5016a09a423f433984a620745c3867f07160e641728f990fba2f3c5ce80ef09a20b4439783df0672001a40ec67f0bd5204638a8713101b1514369480b8f7220643ca8f0a8fff1fd440e46c58b8e3c9436247fd8e321c5c4c289e10be2277a3fdc39f0b5a0e2c0da80eb036d1f9e2f385e30e321c5c3898a6714d629a45ec8bcf0d0617c4504820313591f365ec8b9d05a62cba3c3c78714d51f062df85bb076a107a3bfc21b04322af43b38b6e8daf1c5c36b41f38b5a16fc024809d093a177c5e7872f03e61c6c28380a9016210fc22186c102ce211a38dc7190e2e1c6a392c7190e2e1c923b5c7170f821afa3b4c39d0732090c122876780163cba3abc5bf0b76107c213872b801a3cba283c50717751b5e3b4877f131217bc4c1461b8e2e1dac38b86d71e6e186a283c485178d012658587130e2a1cac36980490bd20e7c2df839d050600841278767000e151428387570192002c13480e88ecf012401082830e561c4c38a86d506561b4c1cf85ad07161514076850703660332395c0490bce17a42df85ad07320e4c1c58b0b050600843e6824f04a6001c196872b05ce069431280c50ece1252395c021000e179c2f485bb0b5a082c39581db0a121d943ab4745824e1d1406247cd80920e4c1c5828304a603bc19647b380fe09da3b5c6d7149e17c44d2445983ae0ee62e28fa30ed5012638a87131e8201242f285e10b6a16b41cc838b0f660b94585802308b2001c3ee84d109aa0ce41f383b9091e1d8c2a643b987160e6417287cc8673171c1eb83b90672002c43c47dd8bca0e2c1cc82e50bc20f6c28087cd8e7a1f32393c1a50e4e031a3ecc48f16151ece02485c70e2e1c543d984c90ce514462da85ad01de153201fc511007e1f623d9c5e50f651f6638a80b90a221af450c47b387160e64172839317ba2e1c5ec8b9d05a203bc1968b53063e1442024cf8900911ebe00981ea8eaf171c38c8715073e16fc2da85ad073a0e4c24a80c900fe03a413b800d08ee1922263cee90f6110962da85ad0a9a1c6438a8bd3178e12ac26384248afb0f4c3db88170f5e0ebc5d74049961615f40244745941a0e7c2df839d0e8915f62ef87170e261ecc07784590afa1d5c35085030fa61f323b4c7190e2e1da23e9cb87173a0b3c59747cd8e5e2f3a3abc0ef0b7e16b434d810f0eca069424a87568f67177c38b87130f661a8408780ed07260e2c1968bdd179e2e745a9831f0f991ece1c9838b065a094c13c85030f651f3638b84590afa1afc3a085f30f8317c451447b397ba2e1c5ce8b53165e0c7c7c3404980922c2a3b1c01f0ec5020e19687b304a501265dd85eb07160e6417285bb0b5a020c13c87c101de012428487cb87160e64172873d01721c545ee8b87173a0d8450a86bd1e7901261cf85bb0732007c0d28007024a1f2c02481428f971c6438b839f0b760e6477a855a8f83020c3d9c27904bb2f745c38bd9173a2d4c168831f1e79020e1c5839905ca16fc2dd85ad073a0e4c1278253065a03bc39585090e7a1d9426a849502ce058c06580cd0106005c134808704820974251cbbb06c32f642768b2e84bb02e438c87170e2a1c2450a8a0913aa284c5088949120628144c784a306c20a3c0dd833f0c5609723d1c2791e791e1e50487858d0629a23c1c7190e2e29e43418a108daf) (ReplayFast.packedGroup 6 0x7240734183838a060a0dbc1c3036d06ce0e181b287bf1c6432f43dd8e3219721b0c7190cb5050e0e38142827f071c09f42af8e261c1a147c7170d6906c60e181b0836b070c0da427b8e261c12130c7130e05088638a86f48413072415742078ace3dca0cfc22107021e944078780821f0e042d28f230f55034e1c087ad0f5502e60d280c68107037c04a404981be031a020c49f0b56126201fc03f0282012201fcf89177616b42df80b9093a020c024839907260e2c01f87dd087e0cb412980d305ce07f4076804081a70124041803f0b5a16fc05c849d087e0e744e1863107260e2c3ee832d04a209dc23280d3011a094c0cf83dd000e03b4087419f809200f438c87170b7e16ec30c821100361082087c39307161f741968bdd173a1f3410340d3938600f438c87170c261cec130403f81060e641c5803f05ce01242e6802501da001c02489c3007a1c6438b839d07261844309873b04c2043c0fe80111efe1a1a01fc03d0106034c0128049042208d401f819f09ce02e45ee8b0b07be141c778419f873e16ec1cc81430255034e2d680b90b7614242d685bf093a067a01fc393071603b40778511065a2f743e6803e8173020c024803d07320e2c010833905ce03b4003803d06720a0c2be81230d05020e5dd85bf0b5a0e741c9838b0172020c24e82890fba1e2a041c0b907260e2c06985470105034e5c3820917ba0e2c1cc82e50172012401e87190e2e0e4c220803f065a03bc06986110c260fbc10a80bf09ce1d8c1b040b981722c2c2838bdd07be09ec2738ef084f716fc2d6849507160e6405c82e5033f2c2c283819f17b108261048b86817316fc2d68495009217b42dd85b507320e2c17286b90a9a144434f8509178e2f645ee838b07320b945c3820901721bdc04e87090ec6067c3e5836109061e0c147865704f61fdc41687908d730e2c1cc82e5170e2f741048b9d07be00fc18a8f1e8d3f007c39380068d373bb43b6468784ee093a341c03d0e321c5c1cf85bf073a093c0c2807f01d2011402386188c8b0b1c15c4631807a1c6438b85bf0b76172c23186110e761082087c5bf0b760814087404980922eea0f9c31504aa0942024c7130e2a3d0402440b3850600840664049809200f478c85c90e2e1c4c34e84e70d3e0b1c2df85ad179e2f745ce80b3016e127458581f3040f09443ee843f16a6191418f82071dfd07ce0358bc681672f745ce839307160c541968eff01de0f7c2a380b280931c5438981f3101a01245ee457d8506094c1c9838b0afa0cb2255c00d084d07ce02487150e262f745e386d30a9201b45a9419f833e1c5c3898786814f09c412840498d6e012401e85bf0b7616b41ce839307162e1c2558631065a094c1288283093a110c21f80a70a12132c01285c9000e0794322808d04ed029e0248b87179e12ac35b8393071618c41968253050609442d685bf093a10fc360839f036a2c2c5ce8b53063e029c1b0802501da04bc00381fd0f821afc3a081f30be61a6a053c957145e029c4344631807a16fc2d6839d07320e2c07787dd093a0a0c01083390afa093c107800705ce048c0ed861a89572e745ec86b70e2e1c4c2da85ad07260e2c1ef8bc70c6215341968b5309560c7c51e8759147118c65e385bf0b5a1254318806b161518c601e839907160ce425182e68c37091c02280c48afb00f41cc838b0506008419c820f05ce1e740d28745000d128e1418624874f09dc046800686730a0c0108212809301247c48bdc84bb0cac1294049977607c401e8f19009207c41ce838b0672094c13c828904ba0e9c5e7425d8d6e1ae42a3825c867301247cc80ef0a8e0ce2059c4430882134c24084450776135c1e980b3175d0ce602483b70886110426984d50902111426b83bb09ce15f2024cbbb03e200f478c8339076e0f7c2e287df10321ee40f8838b07320b942df85ad092a03bc02484a307a6067c5ec44a38b7e16b424a8507179e2c2c1d382790c490f7e3108bc680930e2c1cc82e50b5a1c6438b85bb0e7a14245e784d100920d844fe8a110bde284a1dbc03d0b910e9e0f885c513361f7c10c821b10321de40fd873d01da007c3a1800686733c0c5ee85b51e0616b42a681f11f320e2c1cc82e5007e08267938b9c840f18745e9420580323eaa087c3b508410396776879481a716ec2d685d10b961354284839d07320104365824081670fd43db8ef9074d02a627683d2809316fc2dd83b7083d010601e87190e2e16fc2dd86190c26172c2e786cb084100f601e83990bd202a41ce85e1048a0074121800b000e03bc1c58049013a039201ec5ad0b7e012404e803d093a02a410082050bc6171c2da839d07320e4c1278253008203bc3ee800703b6091c006800908ee034a020c5ad0b7e012404e803d093a02a410082050e321c5c38a8713073e0e4c1c58f7701660cb436988110a0e0104003871b021e18c419c8206808316b42df8049013a00f424e85e701da132c25187e6807b012404e85bf0b5a0e741c5849d0512094c01e85070fba3e6201ec049013a0e2c1ce828904a6093c2d685bf093a02a42e3839f0082186c0778bbb1df600f40db816709aa048400381db10f100f6024838b0732177c172809d073a0a2405482150e2e1c4c1cf85bf07be067c1e987bd0f9e1df401e823d01ce082201ec38b0732177c1728049013a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5438983930716093c1288007136a03bc1f687d9065916d62bf81590c0e264c1cc839d048e014c0268a03076616d41c989c91f023dd2041c009010516b63e3877282b3173405a857f132616fc2da839d073217642ed8475048620442bf80b50b7e16b40ac803f093626c20acc99307260e7413b839904860a0c0ac48118afe02d401f89b1136a093a1d9c0b5132616fc2da83b308e91f6626586d28e3f1c7c21c47458052084238cc7e30e2f1e5c15a45f58eea0eb22bfc5d90bb602d45e3899317a62ebc22585bf0b6a11d43a28bcf0c3e1c6438b871516de219c7838ef90e4e0eac26b857f0cee0aec22c81d50c5a17d452f47458b9e2ebc38c87170ab60fbc05a8bc713262f4c2f9c44b07561dd430f85c4877f17cc0e943bb8e8a0eb21d3c3f508450e7e13c824e867b005c7c0415f8036001a05ac0b502be044c1d340b5816a1f6401f415f816a20440af848f007d057e2df85b5132602d421d80ef09a60eec23f84d5077e0e7c2d6838b036e0cf40b6808b02be0f8c01f4811902200fa4b0c6bb12c1204605a848f16160e9e0348b52816b20441c9838b0fba0cb44c9839d072602d42ee86d704ee094205ac03d007e0944129843f016a265c1f68993073a0e4c2218251087e132c1d343bf807a0efc24f803e877f0efc280803e877f03b426889bd000e0efc07684d5007a26f400385470b7e16ec2d6838b0b9a00fc24783eb036a10a40258126937b009c01f468180ae181c02c43cd8d020f324ddc02907d526e6134800f03d526de1698688936b16fc2d68283093526ce00d800b045201724d5c00b135526c601e839d07320fa400e89ec935f0ac42d249ad843207da2bfc3ef0e2e1c542bf85f30bde26f24d5c22903d5269e10c81d3134b3d140fb480f842a203a4d0c01d039d267e1738210932f0e741c5802300520a224cac4450755264e01e89918ba617224c4c271049d261e7d283ac930b175c2e44983803a001a023c04701d12606390861892ff0b3c77f497183a625be787876c92db09c423b465d8cba17e24b5c3cf0d7e1efa4b3c2291299258e235843e929b006c107494987ea24aa496cfc9079d24ae1e787c18f821eda494c3f51f4d05661ce8399048e090c00d800901be024c00381590189249e183828e923b15842a648f184a610fc06188f09237004c1e2491585460f72483c029042523c61b981b480ab0154187814291d7148c28d83e491c72bfc58085c2918f1524462c0ef09a5230e06680c711270a84074488396522c9c1d048818dca1c847b4487f89ae14bc269487d858e08423fbc5d1047a104c3fb81eb07d20aa43d6487b85a207e243cc0ed1b2521b616b81f890d3139c42dc4d709a1214e26b84cc908f152407784d4908b0b4c15c482d83660332411c349053a0e82410c2d103e9207616882b4889f113c2258cb09033149c09f481785520f72407c2bb03d91ef616881f9042a1ef40f647a18bc61e82406cd0107ee2fba405cd2307ee2fca403c3f718251e86115820e8df31e8437c470787fe1c1a3fec30904891fee1608a0687e312f41f847f78ba208f420986148feb139c1f547f385ca04923c5c41d0f151fae280849f07d612cc1f584d5081e1f423f4c2d30e751f9e1d587459f62074a176c4d3099a000c273874485d30bb41c282e88fcb0fd41d547df862a3c2a3edc27903f51f5610d81f88fa7176427283c88f931f2426947d18a6a14fc2e147cf9e0e1e3a3e6c4e50f9713443e4c00307911f0677c83aa8f7b0aec15a47b989760f723d6c4b507b91eae1c3839505cd1ea62e685c88f4f0afc3cb82b68f4b00a43c1479f801a10241e3479d88060fa23cdc5e1080e0fa23c8c4b709291e3e10b81d28f170034567478789620f123c1c5e10f051e1616b81fa8f07101c1f547818b2e0f423bfc5cf00222b3c1e2851b0ad2170a3bcc5cf0b911dae1fa83d08ed3194c37c476587f20f423aec2c7042a08423acc3ff18211d5e0d281848eab0c0c17347538582089c50347258bba1c923a7c4bd01cd1d362b9835303111d2e23883c88e930aec15b4745878e0fbc1e84743857619e23a0c3f707a11cf610e81d28e770afc39cc2b50e6f3c240eb46898ef6201434446538fae20c2319c6df0ca618ca399c5dd07911cbe2ee801307911c9e22583ae8e4b004c0f7471d9dda0f4238dc2b50e9e042a384c409003a0162383c44b07551c163918630867b03bc19e47038e1a3e6a111c70d04451bf61848f528d571c3c35546a98e1e1aa20bfc1bd02fd1bee38586fa8df31c2c37e46f78e161be206bc1c101ad1a9e38786a68dc71c3437140dd8382037206cc1c101b119663888658827306fc09c46e58e1a1b92374c70d0dd11b8638686e08dcf1c3437346558e22195237ac7ad0f1d1b2e3cf879a8d8b1e7c3aa46c18f3e1d3235fc79f0e711ae63e787528d6b1f3c3a5469f8f9e1cda343c8230f911a0e3fa87488cbf201c3f9465d90321faa32dc8190e65195e40b87e88b8b1f942e245a58fb61692318c7d50b4918663e885a487031ea41c0457d8f4e0e020d0c1bb0341036e0e080da834706ec0d143f381120fca17cc58505f10f6638983d887e307241f8428d83920a3203dc01100f505f60e3817c8223004c0884169838205a2288c7111f6d141e0058a1a893f009c7c244998a463dc2241c00f1e9503a60e480e881cf) (ReplayFast.packedGroup 6 0xe6c1c481c702b6004c0088acd04822a4c568821711ce268e45280f1058a262a0adc00300020e5c0e181c507220e6c1c481c71ede2de4555800f16c2090410b88e7126622940a3813301e62d0458f815b13452b561ff83f5155d2b2e1848301042129062e382390742099c5204a91834a1d6c075884f82d6159c0c44837909e040441b4139853612bc14a40db85fe146409c8a9101b52b1e052835f03452afe181829f03fa091255ec2ff0d4d16562ca81b6957306bc1b481b509fa162426a4ab78a46146c1f542758b4e16cc24d427384e609d41d04ab1891e10fa556c5e70b910b7601282dd04252aa622084b70b0a127251ec21106da0c0401e428d8036002c146830b060a28f40f64a9d84d20942146c057051a26ca54acd2d1d1612147404a8b8aca0882544c4b701d124ae1fb892a950f0b040f44a85844219ea541c28f110214942684a7d84c629f2536c27d049229b2540c25104a6099c1318a7f85020e82524c5e3045617441868307149207b253ec2670bc608ac2e882490f420834000836503da0c041d04a6d845617441278251149604b4140830114d924de13489368fef17842e8800b047a00740f5826b0fed24de1278251126e299a521c56f148529ee1ba836b04a529e62948525022127b61b689ec94ef004c2ee8a60948726c452182208e6710fc00985dd0e66110448d85230b0a158425985c294eb10fc539c44307d20fb4508c583142129c613585d70ca129be49b828894cf003c13489b914b2299c0f74a6d86820e824c0c9810dc929a60008a6184a2093c0f581ef14c20d045344a678682299a535c251049e29a61b38a67853e0e82532c5710311298e3d883ac94c307bc18481ea94bf002c11c81ea94bb002c11c81ec94b70ffc1d54a5984d2003c4dc830903dd295e002801f14ab1354269851b0a11294e51f81e893bb00a44ee4a51897e0f7a526c00b04522932527c5690b8529360f5834903d9292e11585e303d629260008210948f00a41f64a4584ce0942521c34704a129060f78a3f8682094251ec5c7042111f6258849a88f311f42d98478946b0d140484a2f8d7e1ed2516c3f7075528ae2c882ae9453006c118820a920f17a44834a2787f2288e099803a80ab14ac02a4a1d8bc61ea250dc54509a928661298343049d2856268891d09a9284e2c8827a929b0d3c1284235846a2532508c51d053128361378a0b864a0942504c271014e025c0b1c34502c63dd2502c461080a170a500c5e900522802501c24f06ca0c0c4fc4a01841e0c0c129836513f727ec12949ff8b1e06da020c04100520dbc2c98041093606dc2f484b302460faa4fec26d04a127ee12789f9854a0d0c1d049f5845627ce2f1861693e3082c4f6c36504a527a6131824e93cf00844f0415b82b6049a4f2c1c9038e006c005822900ad278e0e481c313c30a0c06240d181a22bf40348b3f01de07140358b9300d22cfc0e189e281a307240e181c501a203144f0800509062b4c0328067167e2e4c4f1c54702d9034612481c9038607144f180d109062b4c0328067167e2e4c2a3816e93c70a0c5ba824904f211144f28b9313c62b4c0328113167d278e12a81c9038a09a40498b5d0012278a4f2c1c903860714033806d15a62cfc049800302d5278612a81c90386032c24089e081a309545ae81c90386034424080b30196031c5ba8279002e278e55387cf842e07dc3e0c7cf0eed034612a8b5d0392071c4f08279050609245ba80d10eda3bb477481f7135a085410b8b95154e017c1f78413079e2e42068cb7504aa07240e181c50b8216dc0e387c11722008c063848f1726019c0368ad3167e09c40b5800301261e3c23a80d1154d1f065ba81c9038e074c10a8219042e2e54553805f07de10741e787c1171d27865ae83970392070c1cd80c5030a008c00b802116362e44553824116ea277e10b88950eda1e3a44ac1c3038e3bb477483d303f204140838894854712d415183de8fdb3d243f649dd8bd20fa24edc5c70ca2276632589d589760f7a4e9c10d07a6273e36287be939b146c4e5c58b0b8527261b4858902ce06ca3d9c2a70f65020e06f80090106271e04989c3869e3dd24e0c0e90542093a440c51f051d168e2ce85a10b461af41ad8880937f03b428184d0937b3d7c12f4115822a04fa4dac463087d26c61a886470441265e29683130285264e296813e825b17440f441298252001409649398a8a110249bc24f06ce094248cc5630ad2134a411c09901260a9c073403d807a208a3f5c03d0fd51dfe01e877e8fa300f43e84299807a0a620c3c03d030d232e01e8f628dfb00f437e45c3807a170a1d0c03d07410d861ef83610546223e132824e902300f4127820f0426099418183a08fb311143e3c481087d1d8610a81f48e2b0c541294713807e25ea303c14b122516fe36582b68b770eb42dacfb103a915fe23d8425802211d21dbc8d90202223a1d9c8cf020622221cec91912d20524515439981de15240b64393919624e40a889368717037c02c41e1865609420acc17f02d202d6394876080a7086c0fb403d807a0eda026c4ed05ae02fa01fca3b0292249201ec57f02b2181c501803d03c23e047c48159076615fc01e81e10b76181c2df85dd0852014c0ee8095016a264c212403d82b215fc1cc839d0c0e091c0268243140616d401f80b5007a)) (q (ReplayFast.packedGroup 6 0x2b6a0bfc397073609045bf8ab317622c8c5b281df02fd0cee00081c5039202441388021004600140e281c302d6000400b81c90122095418a801f088a14bc24180d106560924065848106762ef45d88b6316fa2abc310878f0b5a10e219dc2d516fe2c8c5e08bc9059e187477f42d5872e0e6c12082d5039b07345c642d5839a2cd45b989df1581077e10b88950ed90736310871e82ff2dfc559878f16c9056e0e481c3038a031406580010876024a06cc3970736091c00d8242813f07240e181c5038e000400189a303be003c004809f108220d442680f301e221bc42f86690cde19c443a887705fe146419f855f01b213140b68873029605fc5a08aa1166e1d7c5768f61043a1aaa06cc1c9038621340e38835038a21041cb839107360e24093887102062c4c54f8b1f15da085410e8217110627cc58b40b58b020d8c0d040a5839216dc2358a0881430cfc372409f83be00244d180010b7a16bc0e481c30b8216dc0e380a1113a027c052815b13c2238a052c1c70386028444e81c5111a077c0a3809f001e000c00083970722029459b8afb02da0cec16a8b13038607140b681c7113a0e5c1c484c5117e041c45989e305c5029605081df0012003c05280b5075a1ed436080fb057e2a9a05ac1c7038a17d444640a5838e070c050889d038a22340ef8147013e003c1cb8391014a0eb43d887b50cb61b0401d80fb052e0cdc0e688ab011a22ec2ae84a902fe02d406c45f5872e0e44052433b838e0714446839703860e4409384c505ab22f4052c0f7058a22ba050c0010006071c0e180a11346077c0048aab02662c7c092802d001e17d42de85af072e07241c885c10b6e056c5c782c5057e250c4c5809f03fa031447140a18002000c0ef800f0012070c0e380a5005a230407980f1075a1ec477482d5153e049416380a1067607ec55242d583be0004001800f0012230407880a5005a0b54552833b8392070c473839703860e4447c42d59182000400181df001e00242fa80f101e60eb43da8f3303ae0cec3d88ee9014a0a5c01682fb072e070c1c880a105aa23e604f82c512850b5654681b901ae013c1c082d503f502860e481c304f202840628a9891eb173457c48c18002000c0ef800f0012029401685f5072e07141c888c1154d239e4f08a98814b17d41cb81c3038a0e6c0e38aed11a6239c12082470bc602940fe812511fe040404f833915dd02960e281c311a617d41cb81c90722031447a80a515fa230616282bf11f117d61cb81c9038607141cd81c7154604cc0168b13024a17d446988e7048207f406288c111e917d60e381c3154604cc5898125005a0e5c0e4839b01e217d44c58943048207f406289d11183029457d45f5872e0e4416241df93460e5c0e481c3038a0e441cd838915ae2ba42fa884d11a62bc449980f115da250c0ef8acc8beb000c0e181c50bea0c540b58153159117d657489a315ae07240e288c11082298c0798ad3160217d43cc48c195d2268c56b839707220e6c1c48ae315e22b9c56888c115c22b641638a9303ea002c3bb8acd1df23c1c1d680f503a92c0607882b295e307240e38215005a017c5494ae98392070c0e281c7106a223444e8ae71181298e4608003000216f42d781c90386071c1638125158a298c10a805f04222a4c2f385e915d2142456d84ed106e00b445f4a638002000c0e381c3058e049456288a51182268c56b8af10452077c5498133007622bc32d80f714c52bc60e381c31182268c56b839703920e441cd8389159a2bb441a889d15cf027c5738ac295db03cc07885ba95cf00044f148a58386071c499810111492b8e00081c903862bb2460c1c9038e2b8c02f8a9315a2268c1cb8389002a2b9c4308af1114a086c56f85d111820bac2ef8af98d5a185a460caf111822b8c0e481c700be2a4c5688ae710c2000c000839703860e2409384c5137e0b92460c1c70386227400181c502da23040a58ac895e32b8c0e481c700be2a4c5688ae710c2000c00081c302662b1409383970712263628182e490c307240e3898d116600b44304ae7800600040e181c715cd2b8e56880030002070c0e38ae315cf0b1c0928ac5059e2b4a571c215000207240e181c715c620d444e8ae715db09e405280c515852b9e4d18ad7072e0e441cd838915ce2a4c0058acd03ea1df43bb87751e0e0eb407b81d495cf00ec7c781f495c708544d18ad7000600041cb81c307220e6c1c481c701e603c42dd8acd00162a4c0998ac5024e139c28080bf15b52b6601589a315ae0e5c0e481c50736071c420888d005a239c56c827915c20b1c0fe824115a2077c0fa88f90efa03d42fa4ae1838e071444681c311a6000c000812511fe04045624ad9838a070c46981c9108200040628ad89347000c00083970392070c0e2839b038e004c00680111526268c42088d3111a04cc0168ac511ce049412081fd030a2b6657088f4934700340088a9315b208544d14ad9801a00445498013000600041cb81c903860e441cd81c715b204cc0788ac5024a0b1442f8943131609040fe818513a22b860528ac295b30034008801300020e5c0e481c30736071c41a88a5113a090404f89e11585268e008801313462b641c4839b072e0e4456681c7058a2b4c15f88ae95b30e5c0e4839101e200b4162885e93470e5c1c881c71345056e1cb81c50722) (ReplayFast.packedGroup 6 0x167c2f686a9102a034c315c293053623bc40b89208b3f19fc38681c50392210c0dc85c107361984490829b01a62054353441d866a1c3436f81c3038a236c1ac81c91086130c14a85bd072e06e42e0839b11161b6408b841d0cc20a3c490867f05361bdc41788330e42034c37282f70aae23ec334891e883b0a545eb81c50392210c0e188db11222484315862d073a23bc20e8ac1005e00b448b860f11d110760e485c10b6e071c450859f0c1e107436380568b3f07241c8839b038e017c02c823d0b3d228600b8019161e063459a4891838a072442181c713861824474805f005a2b02445c6df0b5e0e2444586db04c1222e36f81c3038a236c2618295038e1a4434789050252040436d8b34852b16bc1c486b704f60a52401c1c90386212c14d895a9003070c0e2895d02962442303c1c3038a181a37fc1c3038a071c445814b113505a60bb81688ca7248c0a489788a1705242af897a8987070c0e281c71142052444842958b6e0e4435b82210392070c0e285c1022e268c35d886b052a0a4c14d84c3102e28da14ac1c5121a16dc1c886b7044228ec2af833f038625642c08363038e22e40e4886b0e1606e42e0839b052a034c41988150dfe19fc2858a370cc217b43298a390c1228942568517021d194e0e388b90a321aaa285c1b901a6200c0e388b9039221ac2de8397095e04e408785ed0a320a3c51c4295838625642c08363038e22e40e4886b0e1616f41cb81b905f60bcc17f82f7133227dc51c89ef138628dc2578295051e19a433f869514621bfc519850b0ca50a562f6860f052a289440085170fad270e2e0839b0c1619824d1c1c3038a1b2435e87128d77070c0e286bb0c0f181c4af498b88ca004436b84411562232c1e249438a8a110c51586dc926700142a28939099a15a455b85c281ef03dc1d748ff86ea0a242f382ae91f30a7413b48e78ace270a471c3f50f01230618588bf8a4e050a45ec283041d048e091858f03650a9e15380e891770fac25983ec91670d2416248af888212c422148ab88ba044a453c6eb0db522562b1847a884b025c0488563084922360018f9490ef0a1413f83a08e9700443a548758ce60c3433d43218b5216ac1904871857e21be0eb885f83e60ada42cc5d714d12106258891909aa2734269442f875610bc1e746838d061dc241ac0091de51f9e2ef877887b31bac36d86d506ea0f623e7c32914f61b723e1c7c300c601ac56e47c39606019c561475f83ae3d140fd47378e6e018c0348ac88e6f2b0c0328af48e3f07ec15c867184f21c522fac05f00b2002c12140d18392071c00480d100b116b61ee855a887317042db87790b92172c23f415b87ee108a052c1c903863d1a04fc09f02b6029219dcf3b079d0b562de81c90b82071c02b805f001a107a0adc06515c903660e481c30046123c06340d1803a16f40e485c1038e107c06c805e813f027c0528069160d0296068854716a1027e06880a503920714241807b0386056c19d82790506095416a8545013e111421d808d018e3bcc011867108722df42d68aae8873095455d8b8507ee10e45b58b730c3a3e9a04fc1c9038a01ec03785bd0b82024c55880090842027c2fa867195562d843e78b788beb2aec1fb8b7d0b5b1f3c5b14439842e1f9a16ac1c903860714001800505aa024a19dc1c903860714048809700020b5621d80c681a303445e241df857e05fe39b82b681a303440e181c500da01ac57a80ef0ce205ac18a8afd00d6019c56181c9038a120c57d82bf1e01034606885af0392070c0e285c102fe125406580c7016609e40008005003e024c0ef8b7f15ba2c8c03285ad168d077e0e181c500ce01b4564833b02d505fe06881c90386071401180c513c609e40ef806700da05fc5688ac908aa03bc562816b062a0b520bfc3970392070c0e285b70736071c24180970126282412a824900060024008816b154209045a08b3b166e2d3c10b844b10b2229c01787e681a307240e1817f018e03142d785c113c612540ef85f508aa03420e6c2bf056d03460e481c500da070c4f180c709021114297867108721f0c77480d116760e640e64671838607143108bdb07322d42068c1c90386031413c81c503f607dc338800301de024406882cf162119c60e481c50906001c004871f059e19c238fca9f042e2c4a338caa7042e2d722fac06715c9077e13c81c3038a2dfc22a8b2303be2b740328b4701de16b60b583150b59077e22a8397039207141cd81c70906077c004805700b2104c12144558386071c07684548abb0e5c0e4839b038e002402b80590c0a090a0efcb23039207142418b6516fe0e5c1cd8389038e2acc120821705c62e4c1678133114505fe22281c9038a14bc0008021002e008c00f81df02fe0944129825504f215745a38b7f1566019456e84830f9e2d922aec06d16a105fe1cb81c9038607141cd817f00ce01b45888ac916762a845a28091090609c41248241166e2d3c06582170c3e120444a87c3087105fe0e481c3038a2d1c0328add0122120c12a8249019612040bf433b862a07240e28279049202442ae41df800a07140e1816b062a007c010852f06760cac0ef824f04f215740338b7f164616b67c38b928abb2b1456882d59f0e2b4a0efc5c10b6e11ec00f8023002e008422281c9038609541358249019612040bf806705aa))) (q (q (ReplayFast.packedGroup 6 0x9321aec1c3038a194a19bc1c3038e00040018126862f19042e442fb84d6094214bc4ff09a90a562358440834716bc1c4827a82f71734356861082531734356861281e303c436186bd12f903c64b089588143070c0e2816f16a100fe0e181c502de2d440e181c5007e02840ab8151038e22142d7838902f603c415786970d3204a446c88cf020a2cb20bdc17b038a00fc05081570392070c0a888390c5a2374257829b0e22071c44282950372068c4708553066a1b9441387d70a26143c28c88d711b2237c334868f119a045c17b85a28347068c33685c8834700fc050815702a207140e188cd038e221420080f511ad05ee01f80a102ae07140e18151038e22142d783890aea15dc46c8117055e09ec34b85c90db619ac33680db91ae03d446640a18392070c2e0839b01b6212c05084af07ba256a050c0a101e30a541c885b70d5205ea050c03f0dfe0284400851905fe0a5c0e181c501b623442aa85af03720e2407887d710260abc33f86a6832b19f431540f1807e070c06d86ff0aea255c0e181c511a216bc1c482af04f61a5c36d85c90cda03c2050c2970386036c01f81c5032a068c05085750aee255c3478116852f070c06d81c50b820e6c388870b12b6045c2cf86608347070c06d81c511a200fc37f8513032f255433480f0832b070c0e4884b0b820e6c25784ad12b6253c3048660814300fc0e181c501b623442aa81b90fae209c01f81c3038a036c46885550dfe0a5405040f181e22502050c1c3038a2344050895f0cc6064e079895481b7036c2db83910d52036c14a817b8db22f6a06dc1c5007e052c2e0839b01b60f7448740db807e052c0e280db11e6072441f85790dfe16bc1c482af032619fc4008519032a05ec55e86970d32202448588fd1442041c56340db81b600fc2bc814b0dfe16bc0e2839b07120abc33f8193100214640ca817b157a1a5c47f86991012242c04e88fd1442041c0d14195807e1bfc28c82ff039207140a5883f095e1c442bc81b90fae204c3534193838a052c37f81c3038e1a4434788fd02520404596417b838a154c2a789130802242206dc1c9038a00fc0a5883f0dfe070c1be83630326063c1af835d022e23cc47e862d0d22243c40084af01b600b444888e4807f0c5c2e0839b06f6071c18b88b9007e28e428c82ff0abe071448681c910d6070c4ac81b9053612bc0bd817902d105ee0e388b9039221ac0e18959038a0d8c0c9818f06be0d7408b80db13ae27dc2cf802b005a2afc4cc416982d212bc14d817b021d05a614d8197032a0e040278168807f157c18b81c7117207140e4886b0386256414a8337052e0bec17982f7133227dc4f789c30d2228dc08b84af0b02071c45c81c5121a070c4ac81b90cd21994518803f0ab2144c4c0455f862e17041cd871106f70f7451b4297862e0cfc19b8297052a0dea19fc1c312b207141b1835d022e1a444fb4337838a0c5c48681c312b20cdc19f89ef0cca00fa1bdc1c71172071448681c312b206e47b4872106f6145e0798a30883b013c363437b8cc600fc2af86e4852f07244358297053626644e18a36862f0a540e481c30372130c18b8149066621441bd85a10b3a144c28b851912e625944bc841d0e7e20bc0698297053624d437b8976905f070c17b8669128d1cfe0e188290cc620ba347c5af07121a3c157441d838607141aa835b12961a4408b437b83860c5c0a481c910a20ccc26181b9038a0dec49a802d052e0bec20e81170c5a25dc38884af10620d544a5869112f217c40bb80dd0e7e3d84355483185f60a5c0168381009e18aa20ec4c305f607240e1814910a20a5c0168333037217041cd870b06b60e040bb804f01ba12bc421437b83860c5c0a481c910a2130c14a81b9038a1074419837b05e60bfc17b894b12f2251c4e18977095e1a4408b81390cfe1a544ba857b0df620c43eb86650a1504e60e181490392214419985bd072e1994147850b12f617b437288250e4604e2348c5af07121a441574833862e05240e181c510660d5c1aa835b127a252c08b889183fa16bc1cb839b0712167c12182af0d322672445c6db04f520ce18b81490392070c42885c1073620cc14d884387ba25da419c3170292070c4218947098606e420e833301a620a4419866f01e625ca421c31701e2130a419c3170666052414a81c30a1620be372897a8def17041cd860d0cc11b1e01784ad0c5705dc06e441d83861c443878977138625e218bc4c3038a107449283170cca198c47d80f5123d0c5e0e2841d124a070c46d8359098617041cd89230c56198449086f70d8e0cc4197831711de23ec33685c9105e23a42f88b94905f0e5c1cd81d90486080412946c7838a0724421829b0a320bfc38785af03720e2406988150d8d1bde0e2841d124a16dc1c886a98dba0882315c5b70722088436e859f8b5e0e240a082ae883b070c0e288db06b2072442184c30b820cd420e89230b3e17b4315851905fe1c340dc86a88b3f0bfc28c859f0e1a07140e48843037217041cd866112420a6c06986df0db2205428c85af07121b1e55e867f055d167e38681c50392210c0e188db052a16bc0dc85c107360e242cf8261022e160436385ed0cc2248414d86f88d8f071438681c9108606e4316892105361aa606988150d5518b62e0839b07b9167e38681c50392210c0dc85c10cfe) (ReplayFast.packedGroup 6 0xabc34c831681a7070c0e280a101b6045c03b8033012e05440e38157110a0bfc28c81c910721c3c01f86230b7a16bc0dc85c10712034c06e83930662035c2a985510a9e238446a88d70c7623740ce85ed0bde234c15783b1062e179420f40d79052188c0e181b9038a169437380d711c103760e281c9038620e40dc80dd0b4a12a425788d50c7e237206ec1c3038a03ca069c077014200cc04b81510386071c0e28157110a0bfc0e488390e1e00fc0dc80d307260374079c5530aa2238432388d481bb02840e281c30066025c0ab81b900ee1c3c0a881c91072071c44282ff01a60e4c06d81170a3200fc31185af072e0e6c1c480f311c2035c31887230c7a190c46e829b04c2037408785ed11920cbc15788cd03b217242f3824281a70cc414980d281e701dc0508033012e05440e181c7038a055c44282ff0a32072441c870f007e188c0dc83350dce034c413829b05261f5c46e8393095218fc46a40db80ee0284019809702a2070c0e381c502ae221417f8519039220e4387803f0c4606e4364857706b6036c4708553066a1b9c41388290fae034c25484af0526235446e863f0725036e04b835b006615dc3648077014205440e181c7038a055c44282ff039220e4387803f0372036c2a888d50c76191c46e839305360cc437c40db807e0284019809702a2055c06b835b0aee1b2403b81c3038e071444285190e1e06e43b440d7838a07240e18839095212bc46a863b11b9025e03b870f0066028401f86230392070c0dc81c50dfe146445380f30296155442581a3022e15dc04b802f095a036c06b87d706fe0a4c41386e9072618f430340978066070c0e280a1007e174c45380f30296068c08b85770392212c2aa80770dfe146438786230372253c04b84a901ea1f5c298842d0866204c4a98abd079a17241eb8bbc812f00cc05080f30296070c0e2803f114e068c08b85770aaa01dc37f82ff0a321c3c31185c10736254404b80d70c76181c28b870281af070c0e4884b0372256c40184af01ad025e0e18951129e072442585190e1e16f42e0802b005a24c404b84290762064a079c0a10066070c0e2815511a103c6323825081bb17c428840978386072442581b90bda183404b40db805e12b406bc1950b49025e130895a80ef00cc05080770296070c0a8895d038e226c079819680ef00cc05080db03860714400815711bd00ce0e28033121a02840e1815311b5013e01384548067028401f86230392070c0b4814910a203c403b8033063a013c1af850b04462094394809702ee01a406b4097814205a40a481c30392214426180f100ee00cc01f8623063a013c285835f0446209c20e8965104a1c8c1ab893d06aa252c015802d126a2afc2f6860d0a22167a027c0a102d2130c0a480f100ee00cc0e181c506b6045c1ab893d06aa252c0e48851066600fc31180970b3e013c1c986430b5e0e2403ac2af0d321722027c4af00ea097c3c68f5f009e1fe406e8659005600b42f68abf1269025e2d785c107360e2431c83df01820aba03bc1c9038602840b4814910a200fc0e287110e1a167c4bd863b0c7a25a404b8077151d03c60e481c3014205a40a48851007e16bc0e2838905260a6c1c9859f0c7a222c0e481c3014205a40a488510536167c01f81c505260e4c31f896900ee18f41af86d901e2029c5754033838602840b481490666130c0dc81c50066167428785130a3225d44b9835d0d1e20bc08b80d30e7e198c4d14033838602840b48149098600fc31181c502f20bcc17f82f712960d744a38691022e19941af850b1346088c413881f10560cfc2bd89750d2a00cc09c859e867f07240e180a102d2052442881b90fae12bc37d859f0cfe00ca0bcc1c9038602840b4814910a20ccc26181b90afa3da41c08723083a05e441880a102d205240e1893512ca00fc31185c1073619542cf860d07bd05e60e481c3014205a40a48851066600fc31181c5095212bc1ce859f0c7e0e4c03a89bc82d3028401f81c9038606e40e285c10736071c4ac88b910d605e422b833f06ba1c3c28c88a70346045c1b1816906f628da2afc5df1ea90dee1bd85178bda0f7a1bdc70f0c461c0c3558a3b102a18f4069829313890cfe050833f08ae05e40e4886b038e22e40e18959007e188c0dc81c5114e068c08b870b06f628dc14d816901a61674289882914621ba43318a3a88af071c45c82ff05ee0d744f786690a2d05e60bc80a0833b0a6c257819c84c312bc382851081eb12a403b86190d0e115a06dc0a101b61bfc01f88a70c46070c0e28261022e157c3318665121203d447b455f8386071446883630af2072441f86ff0b7a0e5c0e386070d76154c370881f104a20ac39186fb0cfe0a3c2f68511121e182c304855f11c9036e01f88a70142188c2de83970392070c0e281c702a2055c41c888504c2045c364857706b6036c47083350dc6207c412882b0e461bec33f828f0bda144446e860b0c12157c46440db8386071c0e288850cc6199406d459f83860714490814912ed00ce05085bd072e0a3c26181c9038e182c304805f0b3e2aec016803310e5167e0e181c511d2052449a437b86f616f41cb828f039221ac0e388b90c1618244cc855f80be00b455d437b8b820e6c35683de84c316bc1c482610d1a26421aec0a106ba28e21afc0a103860714389424d84d6)) (q (ReplayFast.packedGroup 6 0x19842ed83cb088a1f943d887750cb61c1428786d90c821c4c2ae8c1f0cb2360236cc0691bd1143e33084450a1d198607680ef0b9a176c1e58769013a1c4c329855d0cc230e473b8d970db21a3e15f82cf042e25bc0ea46618bb60f2c04e8653088a1c4c07685cd0d1e30b46c786611ca11a3e07685cd0ccb1c4c332455d81da1a3c2ae46659b5e1ca4736455d8886124423485db000a157419a84df099a1484332476981de176c1e583550b9a01a470544f7800613da35ec4450d791d3e22287c7079d1cfe1fa87bf0f6a1ce61e787d90fc91ca616785a1857e1682391c4df09991c8630e8a1e8d8724e42a284450d851c5e35285f88133000c23484410ace0262389c0050dc91b665d386d91cad1c362e685d31d591c2e30e8eb28e0b08643b9877d0e07074c1cf89ac8dff0afc2e380050a211bee2e68ba68def086437b46f981be015a37bc2cf03f11bd616d82128dcf37a40758d928dcb278c36cc5c705060ce40dc8a03016d1b1e79986cb10dd1aa64968a2c8ca7190421f84810b9a17642e9815b1c621b1c07780ed12720d3c06780bb0d521b6432946a9984e30ec60786a9187d056e2e985cd087e12040ad86c701de03b449c834f019e02ec37283f70ca51b9621f84810dca0fd437383ce8dd3083c1098303048d1b9e3db8f071862035c00285c7042a08641078c248dcb30b46298c130d5231520adc5cd0ba610fc24086c712721b8c0ad83a71831194e00285c7079e1edc3988f07007200dc3298215043a083c0998d848dc7391c30e8e4a8dc30a0c4c446d987f23aba364c283049d1b1e06f834e8d7738c42ea8e468ca7000c10b878f0ca600e2320c3551a850efe2e287e110ce1dd432f8f07077e0eaa287c7e50f6a0586799850e810b000c220843f069e12dc0738823071e058404243558bb234e432084451a320d5435d85450d87110c35ec48112911aee2e68d5286ab11142e986bb0fca1ed43ba8f330d96171443883548d77174c2e68005000634a47c08d511aae0afc3488d048d571f8c4338f070f2e21c2354c2bf0d230c7c30e8f008c8310fc22085850a260d3e0018691012a024c1a786408d330afc38c46838d0603ea348c00308820584049468f887619b227bc4f709391a0600280030d010eee39e83bb075519f606f8005000619f2346c3f7079d1a1e1fc896b0cb119f613080f381e6016a338c5a70b66125231fc63f00ad19b6002866a8cc30fdc10b81330cc228b2335c0df0c86162406346698c3a3b02332c18704c11986517803a8c87001432143bf877e18d232cc3f90cab0874511465384aa033c04a464381be3bf4317c0c706e606ca1ddc62f0bed0dee1fa821906f60e7c1dd46419eea023c32040859eea0214320c567088118fe09e813f0a56016a31cc091012a15c47ba46318b0a2472316c50107d518ae10c821717f5186619a85c3090e10fa306c48d0669182e048874f013118260e281c90121145e1fa85168c0f1a7c3b9422f845e0e822f8c349147d17be16785a08b770fd44c345a38d360f3a2d0c2b50e721e5412a8ee90fb6093a217c7bf0f6a10bc2cd459f870e0e54117899e8b3b0d941d0433588be0cd22cac48d09f20c8227bc45f087e12dc27b457b8b8e15ea2bec3451ee915ee2778ab709a115e622188af139515de1d082db046208422bac9eb127e040c456456b8b1206c204dc01b0135154e2a98945020222c22aac4ed1abd154e0838105112d154615080e68a9f10ec266440f89de103c0bc453183aa1c5c3b8451787ee2fea289c4b7093914463b9879903aa085443e82b48a1f1b2c438450b8b363ccc10b878f073e266a27bc9c70129130e1fb83ac895f14e422044ad804e103c27b83ea895311ac4b182950b0a12742d984b71411115e2b08569088111562978440886713cc268442d925a0eb220ec0ed07e7002479743cd842e1e3c0fb839f84aa0e7a1cec54512720e2e420844286ff15842e1437d803a104c1f5437b87ea26b426383ac86f301b467f437786ee188430e8d4886ef353c30f8d5c86c708641fa85ba86bf166c167835d9e860d6e77f83578ce207ea1aacd310c3a34aa19fc26d14150cd623485c28663002c520431d8046295a18bc5e10fd50a36114828c85ff0d9c53342f788062812179c28113e10a6e15389c085272804483427b84fa27a2130c0090715088e2ec87cc82f7177c0bd41298bbe04a20dcc0211179068e1358858822b0c1408a419d8ba2292a0cbc5d113e9048e1b78122832b17a4523419386ee16520bcc5e9137505a6189899282ab15bc4d841518bba246a0a5c56d07e504e6222843e822f0ffc1d640f58422084c113822514fd03ce187813e81e30d442b5822081bb17a42e440db8bb6294a06bc2bf03a9034e27284d100060f1a050c387072a0b8a04bc4ed07a101e61ca838f058901de2e3845b078a01d6259843e807f161c13d40338b5e070c0e283890142036c08b888b0386071405080db022e00cc04b815702a200fc03b80750aea236403c85c90c86094203cc5af07121a5c15740778d6e068a03ac1c3038a028406d81170b5e0e24445803f00ee1c3c0508033012e05440ab81c3038e0714442851901a60de406d811706aa233c06e80d70dea0df40e488390c4616bc1c480f111aa01e41c9864300e901e603c825e81bb070c0e285530aa2238446a85af0712) (q (ReplayFast.packedGroup 6 0x171c00285390b9a209437f877507f60ff403286b511a60afc0a280ff16122c1c41c8897091a06c407e809917fe02141ff89948133234c5838897090e123414985c7000a11444a082490132170c27788ce81fb0afc0de8153028e063c0c880f901fa04d408084db05661f5c12b8259070114e62f88acb058911461408b07062a0c7c6b0853912850fee1fd8451075520964698d529007183440180691191200e03488b08f1b174c2e68eba8aef124c24585c28a7309f42e3857709ea0c9437785c30a721b6a306c60d01de37a4418882489b300142e383ed11761e321fec3fd09b20eb23c6c48d12651836306880301de37442e9878d1bb1200e30680ef00d6200c2e9882890071834077806b1006216615f88588c1b1834428c0ef1bb5183607785d31bd222b447280631c0a384415f85c716a2325444b8487091a214430e8e19126613bc30648e59c0a234c68448e18a961102381c2190e05237e1cf81d291bb019466948db80ca31b246cc25504f2269a2bbc2810aed235e4698d2c91ab056c74048d38b8e001446641af87de06bc33e460d8c1a150c29c861891a3093c3d1c3150f451836221860d088113d627a88cf88220faa466c48f01b229d244bc443112e10fa445cd21170a222a464c83102b639840ad87131a850d6e167835a9173171c45e85cd119122c60ad88b10e2622e2464cd53179a222a45ec5cd1d7922e62e68d409163173472f48ad82b637ea450c6a311370dc45094897887627745088194912313d41f5488b9562123c539487187f204cc10d803a835f16c42dc84750105056e0ad88710ba606bc077806d1bcd21c62ec887090fb03bc6f2487381da3632438c87102b606bc077806d1bbd21c60ad806d0cca06bc07785cd1bc9056e0ad81af1d1521be2e68ec890d703bc6f147eb81de03b46b141af8bb206ba2f7c32904a506be2ed81af0bde03bc6e0815b00da38ba0d7c0ed0bde1fac0d785d90ba6366242cc61f10a3171c00286278b361c647998626909703b46b447eb8bb217bc0d787eb0e1a20c42e98e588fd707c4425806d01de1faa386c5d90e19212e0d7815b0ba63b3a421c7131a9521060778e04835f1e340d747eb8bde01ac3f541af8bb217bc0ad8ea8832715ac0d781930db920262e98808902b174c40a483f81de03b46b641bd837a06fc07c47db8ba61f6a32cca350c7117be2f78659107e01b42e985db108120fe41f83f50cb20584217484181de3722404c5db101120fe32c85ef01de01b441348158b9a36b23edc5cd1cd519662e987db0bde056c07780ed1c06369c32c85db1c791fbe0a682b68cb320c40ad80690cb11f6e2f7815b0c511d763898d188cb339943898d488c5317342e98ec68bdf196403685db0b9a17ba313c75d01ad17be2f7815b1c7e0fd40ad85c7000a05843da87ef0b361f9431486270e7617dc16382150432084473345ef8cb2056c3ed80ed1b4a0afc0348d470e2617bc73146598bb6056c32c80ef1b8a187c22585cd1252371a3edc5cd1c75196607786590cca056c702465982b61e3432c475f84f21d7a3c6c61f0d55199630f844b125119662e68e0082b71964332815b0f1a01942ed8c9a8f1b196407786650bb636fa32cc65902b61e34032881502b619943c68065193d1e3632c80ef107e03bc3328dca8cb3176c32c4769875e1dd438f465981da19940ad87db00ca01a463c878d0cb21da23edc0ed01de19940ad8d63191217343ed8dc70cb30b3c32c871e907f17746f948158bba330a404c5cd1c8118be25e855d8c5e03220c6c18d0ab91ce62e985cd1d21199607680ef0e72199440480650bb235a2404c0ed01de1ce433288150cb201940318ce70e0a202240ac0ed01de1ce433280650b9a35b2400c0ed18f91ce60ad8665100203bc0768c77102a01a439c88138cb21c12400c0ed0b9a320a332c0ef1002199440985d900ca377a409c6651002056c40948338b2606ca332c5d90cca200407787f88ccb19940ad880101de20ca41cc71318e120ce2ec8c8f00d231a43898ca510631bdc10c882f8eee20ae78380d68ccb03bc40086650bb201942e68dee9053341c3898dd8904f17342e98e089003200441386590e7e0194031816101de1c144014827900203bc03288258b9a382a400c8010ccb1734332480182b61964411880101de3232411c1610e7d199607f815b196a03bc64980690cca31ba40fc5d90bb635e240ac5d918fd204e2ec8cb09003056c3828069100120263898d64900737443898cfe9003328c3898c668307060c1a2894c8ff301946f947eb9ba61c4c68047db80ca018c3e347cd859e1c7e3be87990e3d1f1e6de871319f51e36631871319311da62ed85cd19391ce662f871318f5056e2ec815a8cdb151422146618cda110a32cc3f51e921dd439c464192de035a2aec4ed02190ace15f81d71e120aca1aec35d0b350d5679980d6869f152c221415b82b6176c71885db069e111407680ef02b60f2c1aa86590c821c4c2ae87e50f623ba47158d7b1c4a306c16787d48cb3176c329c0ef0a2701a46e543558bb61734721415b8bb6056c1a7c3cb088210fc329834f0a7a0274289415b82b603b4077866106aa1c4c2ae8d9b1cb630f4287c7050d3e19621aac15b0bb60f2c1aa80ef09ef01a46f9415b81de176c1e5850f088210fc0ad853d0a6613da287c0ed01de) (ReplayFast.packedGroup 6 0x134400085d912790ad615a87951dda025a4a3c4e509a10e2e1c58440928b146c2bc493d927a0f1a4a0c301060e19d249fca1108c2061c221493d87922844269491f8b0a170a487c3c7078a146c52745b58b6a0eaa46fc465078902fe1fb8217017d0cc611b83309097006c4874213801e084a26cc4d91435167e2f1859e862f009c18b47ff8ba6247a108c01b04211f06077884a851b0e54146475d8b9a1ffa384c5d70eb913d62f284f481a717640694261802e0982256c00d0e110e7e2f084ac86fb17841be405b8012037c00b805a83eb085c1cf82b9062a094c128827904aa1f040fa475583de237c0f546e9867206e405b86f506ca1d52022c0450dd124de2e980dc92471bac36946f58bce008414189e30dea248a499c26918e524c610c89708c13003c3044233897e205a117c0691a9506ee2f181b90042278c0dd8233045d1b9601086e492271f641d547a18ba21e82149c02905251e4e01085e312250e7e10b87950f263ba478381f5073e1e3a496c5d10b91249600581ec924706e414181bb13f5233601188cc86c70afc1b149218dd619423a7cf490e9d247e37582710ca1246e37589da8dc334643708c9e922f0c5405b490b9e0e0b1c48581d29227278c14180b70372093c194823313f1243e52689e5045226ac131890e8d4b135c33d42878d4a185a109c1ed03de089c13941bb85be0a1c1094109837606fc084491189760f72487c2f307410f7615683dc8f43178c3d0490d89ae1c4a3ffc6ad0ce51c4e3cb87ff0e260ada485c21504151c4e38986cc92130ce40dc89ed0ea9241e3758648920b3ba4783870291ff188470c48fd80d6018c65948fb8c423a7a47bc26f06460942479c6ad100523a616885a091cb0954468c8d104a1237e15d82151e21235e10c882091ab36ac0758e0686af0d5c785482191aa3c2c18a825104a6095413c81d31e8a208246ac7950f263ba478388df1041233e10c8f4303f10f661ec825290531bac41488a6919310441f348bd8dd619ea45cc133021522c676786211dbd20e60318c948e2f0aec38b86789007179441c475d800609ac530453b88ce14ec22046838eea045a29ccdb90c4236a2265c0691bc90abe15786d288a31a0c0ea435b917a22e4458875d0bc21794265845106b614e474e8e930c3a0b5c10c8e9f03f2131c40148bd899621e245cc75d0bd2132c72948b189961bfc22846919e863ccc38144cb88a20d6c15f80ed0eba17a42f086c70d221ed42cd88b1099622e44018db910623b6a401c5451272110c2228802917301a469048b18c3e04046d488311d911146228835b11621d742f080ef01da35c470588311bb522c62f4875c8f470b4c3d146f9800a000c37c48a191421a723a1c6a50e8522b60338c8a84232794108489b80ca01a4638488b8d5a19e2440c3ff0436045c5178a2290df1874769485984d207ba421c6ad0d3903c633c80f10ce9210620583dc853b0c9c125426d864609b41254211949a259c11489ab042207b414e836d15960e823d0c7a1045607b451e81ea90731a8c34e889b07d91d86794876090531b4c1b5c36b055d203e2b7847e8c1324dc13486088527278c14182928ec30b3c38c880f03f11c7e33d8673061a22021adc0ef0eba17a42f2876106b637a46e58ddb1c2e0b44414861d1c3224e42a2871f088a110c3ba880390060eba414c0030b361c647a182bb03f20854503435b810a0d6c7158b9b126e20960328cb890070f84429453990ce3be403484cb1a590d6e2f480ed0c4602141d1835b0c3a14e46bd8b2d100636e229cc5e90c4602141d185391ce638945c288039272151449b8443115e0f8423f87d788ae133229cc0850f9a1dd40328069099631c458389371a310d6e07688671df2132c29c859b1e8601a41ad8d208ec303bc3b086ff1bd11d863ae85e50bd203b40778761108219541c08dda8ec302143b0861f1c7e2f1449b88dc8ec30214001859b1e861f5c6db8d7b0ec2361a3ebc59b1e8601b41ad8e668f8f187470c44cb800a123c5588443088a132c1d583ef07cd1e8e6b982cf1bb91c4e36f87128ec33c7416883150e32094c15d82790ec207b23aec0850b911c4e15d867a84b303b40778d6a810b03b40ad808504b2367a37fc06d1d15096604282590cab03b40778d708c1b086406b425980da096229cc06919e90efe229825b077d0966042806901da09644698cf484b303b46d440858bb6056c12c80851c6d096612c85db010a174c72342598a72096404285db01de01ac03687c68a7314e430f85db01de0214036835f1b7d14e62ed80ef010a372c04285db00d234644698e3e88a303bc6f443fd84d2234454e43fb93121e8c05343818c3e0d7a159c0ef19fd09662ed825901de02140ad8e1f1c4236f446980691a1d09662ed80850eba0214329425781de372a07dc13301f506461ff8a22810b183403680850322095c46b8e8a84af01a4306419191aa021604288310c1a02140c8806900da095c469886e84af056c00288b90b9a351a0c8c15b106222f2042c0850322174c7374191810a183403487130ba635620c7c5d30b9a354204cc5c30fa2138c26640858c1a021404c806d1ccd054e1ff8654826b087406b41018c3e399a04cc0850c1a01a404c40fd858a22cc51f409990b2210a042c60d100601a42e380051116200c30680690396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfa175c02d0fa10a660168298830f00b40c342e3805a232a16ac02d1ef90aa601686fc848700b42e14203805a0e820fec02d0b8e0fb42c288bb09a215ec1bf41c988b610fa0e3c651055229420e2c087054d070e01685e50ac213fc45d891f07d9032e09380a5860a050a04fc36d019500b604f80a50059066e2ee87ae82a313fc423414f876e240a0a3c0030779040e27f819481b3000c26483c88067002c0cd402d96a201a4583809f00660e441c4802d065902c62e98920814b070c0e280ef02d9013e12a817e805f09ac4b2402d872e07240e1839b038e279c0168017014a00bc02780b107ae17d2058c1c9038600b400b80c5073600bc13c80a50902279c1cb81c705aa0854121800b00b20fbc5c281f70efa3d241e78bb8809f00bc01680170392070c4f38397038a17042db839b0b92013c16a830f048624e424189850bba11fa027c3970392070c4f381c7005a12b42e4802f014a0e6c02783a50486017c1ea809f09a9013e0428bac805f00b400b8031061e013c2de85af005e02c42ef80030a12286a058c1c9038e01643028056805f00b400b8031061e07240e389390b9210e43408834805b00b4018802e80c317843bc40318bc21ea2017c1c90386279c5c281c90386279c55d802d0046036406280c7006207f41cb839b048a09e4058802f172a2e4c5ae89a704aa01b4030402f809e0e5c0e481c30712071c16782e3114624bc42a8103005e263c1ea88608163013c1cb839107360e244418b13135a1ddc4158b1a80f70b3c468406183c22cfa018c5c107360f7c1cb8245039207142db8483006201ec23d8b8500c20fbc0a880b1177e019c56f40b187fe2eb203dc1c9038a120c2e085b704d6175c32681eb002611da030c279179a086c0fb877d0d3e288a018c04f1646019c562402d809e2cb4016807b1576018401885df0fce0fdc1fc86fb0b9100c655d807b00c20fe401681c90386279c1cb81c507360914018820307322d2c04f8147029e24d2018c0b1006225ec0fe4061805a2aec0e481c313ce0bac018804f072e070c0e2838907320b8c1cb839b048a07240e28061114a07f4241831d059e086c5ca431d9676019456842eb828200b2018c5bd0b82109c3f38420805b2aec03d81c90386279c02785bd0b5e1424018877d0f320c74016897716ea0b4c5c4402d863a07240e189e7005a0c54129827903f62e12016c3970712013c175802d05722e7a016c1c9038e13b44228865116a2dd401681f8863b07240e189e7009e2cc458b831d03f609e412987df16350c760e481c313ce1912018c1c90386279c55d8f49063a1cdc1e983d10902031c0028645072e07240e181c50736071c41b83b7005e00c444f88a90482120c04f8071028e263456447378c8a13b44b68b888c8b013c5988b1705a22c6a18ecf490392070c4f383970712013c175831d0392071c43288b5005e0f4218ecf490392070c4f383970712013c17585af038a0e6439b8645079e1204063809f06391cde0278b1109da2d52322c1c3038a071c3228889028e2262322c1c903860714017883d028e212203dcabb0392070c4f3804f0b5e0e5c1c48b7d16420b8c5c882cf013e00cc18a832b168a01ec79e8279063a031203dc04f16422df416781c9038a01b40328bb115b601ec0a080b100c10c3e2d781c90386170418743378c3e22c2101c1c9038a071c41d802f110d013e0278b9a83fb07f442e8b8083fb085c10d8b6680c316f41cb85c10736109c1228860809f01840278bb882bb087442b40d18bc624b2030c09f130203b40e481c507360e244ca84d50a0619140308a1d066e1ea442684430512093c49d80930e6d018607683911302013c2de81c9038617041cd81c7083e01844b3897900be2794068820303fa17240ae824e80c303b426a85030c8a013c2d785c100c21274221406181da135428180610c8b03b41cb81c903860e240e3801f13ce1fca030c04f130202c42e080ed0066134c26b84d509ce0c542d781c50736125c1e887b70f763be43cb8645066e0184124860b0f85018605885c10b7a107c03083ad15fd191607681c3038e19144ab499581da263238ec71d0f29264e15f8530931b070c0e2816c93031394076809f09a525f627284d2866f03b41cb81c30712071c0008337131a04921dec3bd09a525ee272811092f30e5c0e4839b038e00642fa47158e2a0ada4bac407159d02c64ba80b1174525de16782d7173d25d60588ba707f22aaa4b6c2cf173d121624283ce83bf0c540ef493b8b8216dc4b6847490bb087410d8b5a909b16bc2e085e1093901860e481c300c102c656a8ab507ee2eca030c93b00c22174058884c80c307240e18060861f1254063417d861e05f24b9ca79051d1fb61fc85f90fda0f424b8c56d0af925be4e783d092d72a2c4ad82208a43148429384d092d3147477241dd855603a20ecc1d903ba19ea0cdc5d1033506c61b7812b0361259e00c812492cb175c0f546498b8e19224b0c269049508de131823703d5257e2f4821092bb0d2c0c4495b89c6134a2cec3010b3915d63ea821b1f1e06422a9c5530ae918562e784150c29256610b89a503a9255e0128124928b115c4a24915896a245221dc563087615324aac5630a99254e004815e92a335ec72484ed1c6d253e2d885089067031441980c8929b0084105494b800a) (ReplayFast.packedGroup 6 0xb6e16d80f48c2f185c48886109057110c05989c9016d1d4642b825086e314cc121417b88961c9c1d584d707de05ea01fc6ad10861a8c1b8803e8a4b19d433d8525124d159e2b181990a99058e2b381628e13042c3a881fa864320ac1d8849900460c822b0c561156e1c223a2c22b0e890ea61fa83a910d20f423d1c21d03a90c862d5832085ab1e8c16a40bd8a9202f2430c52910c11e8e07f87a28c8b03b4322470980521c223f3c0270fcd052e001814a90ab139442a495f8016257a37dc0eb0df51fce2b187f2866f10ac19b4969896625a246fc01111bd10ee2c2843a846f002c11b421180160842187c0ed061d252e1a3894a8dfb158c37e497581de16f2432c0ed10c920ae291882a846b178c11a44f5803a13d2445c6ad0b9a19cc1a6888a92db09f44474231834608c248fcf9103ed22f600e8598872317841c84349800a000c06680c7117a0d2444948c38a3e090a45ec005123e230a442c2bf1a311e3e12d878e8dab0a8453744758b0a03bc21d4081897a11ec23a8081078d19361d084bf0c99163628e84c104850f1616882d31b0d09961328bfe8767321c1678cba86eb0b3c4c94349897a0f1216acd6505a235ca132c2171a41053e2c6836a816312c437e82d5124500f645e80b10ba61bac339830d0692099410183290daa094c1ba803c820f158c2c18242820b053c1d98107020a22122fdc111058902c62e985c90162174c37586730c9617ec319c4bb06c105ee3ae863302f5259e2f284ff07c90b7e01388ba85b70b7c16d820292cb00243e247d78bca13fc2e4848311421dfc29987d68eff13fc24684870bca090c3bf852507d60014451474f87ea24a43a785c485ff175c05382ff1311108e1fc842292af005c06f88328ec300a42f4820e8b87004c2ee87608b2f1bac376847a8723101c1c8428b8dd60a2a1b9c5d90b8502f60a5832b04ba001c0b980bd06e627fa296c597012d0c4e2968313051d252e3678a8a928b004c2bd493f8fca3f243b5430580220c12245c48b0046100c1f3493d88b6090a45ec5d3117924ee00085850b1203320e4c487039124d61fa809691cf13e404ac4e10485024e04988e7012924be25c847a80f301e42ce49218b8e19e2282c5e50a09247e25984c1018d244e1fa888d0ed51866244843e8723173c1f583e90c32173c1c841478bb213941e08147078d1d6e41b875b068a0622487c15b000d1d1e15d80f8837f007c78d41bd837e07040de80370cb61d1a481c569048502ee25b80ba91b3179c4c248cb8b06153215ac2d30569082610480e7097a193245ac003000222a62f284ff114b1354268884187da22ec2c28561156e090a2cec3410b391bf62c284b1048517062f086171082184a1c8c58b0b810d9620385e10b9e13fc1f583e5000200144ba86fd09a90c0e1b281ef03da0c0c1c848438bbe210a072c0a901ca2112451c4d309a214cc27882428b27164c3ee489f82e605b41a28a648aa3114c51640bb8176154244cc2d10fa9168e1fc85a30e79225e3038038900f078446c825c8eb31d641fa88068eb31d646fb41b782da06dc0b8488d89ce216c1d64121824205ca0a5c8c70a920784195814b02e1221e128824f064e0c8c44345b587fe08742da48899e921dd448983ce8b7b151c2de84d490cb1404432488784fa080a0fec1fd09a9220e43b8dab0a023ae243bc4ff0a0636722dec5470b7a134a432c4d5004e07f224bc54509a50be62c2800500020be41e184b3092e1344299818690c316e428f8179093921762c2849a90af0cb41b3824e90ab17643e4484d842e2082424c4e1099a20ec1ea84410ce120f66b58dc31bee37844188dd490770f0c00184d289570f2425583c0892714741214421868e080a1a1c34306b30ca41014321864210820d0c35903410c862498320836b16240da41b786d206da41bc88d023d20ae2b488118972090a0e2c4bd03891fce2588f668fcf13e407682e10b12049a3efce171ae20b5c6ed47d186820d9c10147c389ba090a3d7c54b06561b6a171c43f05c611023d0c46506391e1e16b84ed021516de27285b683bb12dc0ee41ab83560694061825314320cb23bfc5290966090a282c50507d904960d281248ef3086461644318ef63bb421883ce8eef283c0eb41b1836206d239bce79089a3a22399c58506411c262f481951176161412146fd8b0a158426e84ad04860b8c3c340a5824e04bc29380a48df7007c0d281268c5b009c316468182b61722322c5e1004e127c1708501061e0e7c2c285f5117614dc1214631859e15ce0fd8751021908c62bb8006845b08b4118820286a715cc1a98f748c3312c4302c415078917d6268863109a9170e272802c860b173c1e2846f06090ea61fa83a8805b1344016893c8b8300b448745bd805a25122bcc02d0af116de016894a871700b41c5459d805a16722d7c02d127d084e01682128af700b43d04577805a1c2226cc02d112d02660168098895b00b42bb4483805a13621cec02d07390cd60168334887300b430c40f5805a03d21efc02d131509ce0168272866300b419843bd805a2a020d1c02d03450ede0168876874300b4508439b805a29f21ccc02d14d90e5e0168a6a872300b44fc42ff805a0bfa1c4c02d14ed0bde01682f686ff00b453a431d805a1cca18bc02d102100f6016803c861f00b418b4305805a)) (q (ReplayFast.packedGroup 6 0x210e310861f1c29207e34c8de88fcb0b4434c475987ee17ca1f5c44d0fc906c601181b107d51ce670289590e7237f46fa87a91c1a26443328e128e7325646ed8e050f521ce46f78dc1043226446f8861f103e377a39cce050f52372c4c885c910861d64382c3f50e721c123acc085031e187c2e2806b00ce1ce46828c93106a1d62421cdf71bf2210c6f049598f5225646e68ddd1c1a37ac40488311ae525663d489591bde37046e982191042377a4acc7a91c0a26446e589591bae37641ad861f10ce0efc77c8c8b0e0e268460649599c0a1724432895905a2131c042818f0c3e1cb40358067042e34146498835182525666f28de71ace086430f82d70e59210e168861f04321cb240fc2d10e591d0e10b872c8e2f00a400341d58b36219c4c38f330cae135c38b81d48e2b25643b882790f2e1c521dcc3b90f1d161e22988b68447205c06982231086161c14c470d8e1a1d0c3b945118e72144234dc69b03ad1bf6099878687db16dc40b8223103e1bf41f649c789fe13e427785d909ca2044201824291cb17a44ce44c791ca24c21f4c117098e014a0d8c1b107d1271613588d0938715942a649c18bb618224c1c35b1305203e29a895a8feb1104457880e8a4f07e43be869f0d721fd2228c2bf08a10166293852300b1240e25889029187140407684ce909f3c5c0fc40f381e60162321c2d1059e36aa2a7c583118502ae16b80aa8927160c2494173909e05ca0d8c4ef095905f60d88126810703bc076867d00b609842d885a902fa149c041854f0c850cee1fc833b00a526f649185911051217620682428ca3217426a421182be0842065c50101da009c065464f86a22a2c22042a38ca20a8c32741c7838e19224ddc38f0511228e451853d09a5245629787128547172c151451b8bb213941118187078112d625a89150a3526c618f82b6812f122404b41fd810a07f2286c5ab0a1921260768f3e887b14cc424843c825f0f5411140cb819604ba4d3c4c9131d2696076801f01491f0e2b487c2861b0bac266428f90760a3c1c6830d150920ee490883b0ce5239e07689468173007c05c433d801a0cf2450c01d07cd1c9626e8370869b0554110834d0e4920ee1a68220902f1394266477f8bca1dfc450441f8972107a28dc817049d025628d80948f733d5c38f43d589de13e445887b909f213bc458848707aa239c1b8883a8f7307241b8843c87bf0f7c78d44578486115c45147ad8f5a1ee421f49a3810a03724cfc01f1e6920462ec871f0ade159442a43c3848626641e185cf084d138600885d909ca1f4c4cc8811078d0f0e00884e107852666270874a8f3b1b6c0a786d28807100c1e383c1000212c43ce49959d8e38ec12d8cce931f000c04283c6931b24bc2e4498b81da142249ec407028d24be042839c9127215449781468b5f21542d78146905b15740748893070e20b2458c46112790a8616180c7887e1104243837080eb01d41e04047823e189406382a1008d2236558856305e921be272803c904f090c17584fd09a915862f484d10ac21352286c5a90b0610a41f24467898e296a1b8c53d06e10b0e233845d048505261c981490a19089611282270405084e11282270bb6084c16182028feb288c09983ef0fea042a31bc44b0c6d20561a3867a901321942e447ed8c3e334a3edc33710de22c23ecc06918c91f36036806b18c1038610183b7002e03844194561805215823c6c6210b351dce3d1869b0ec91ce60428f490eea22341e8470d843a1fb2288c5c70a21057e042800b02bd0e0604283808c53008c7c0442f81de0e721c0c4ff03f9063e1c08629085e01ac0c746bb8c423b6a217c42f0dca1f6a217c3810c520214217898b106a019c3e6442f885e1e340118809042e02140fe886509ce205439c80d7059e1db47ae88b8885f1aec38683f7070210bc314468d8ee61df41e6438187021ed43df870d010a171c4ba882700d201940c787cd119a20d43c6898b07ee0eac3ec868c931717342e98c5287032024799838104aa075c15f873887032024128831507021ce23e6c5d30b9a336235dcf431e66202437283cd0fb510861b3842087e3021c1f8457386a2191c47c41438616050a057c6d709121f32056c3870d7502ae0558573015e274a055c0ab0f7e02b41e940ab9e8602ac0fd43df810a0f7a469c8af0882119c12147cd810a3cc446f86d708ae148c04bc491048501de04b8e3104ae0214001807709ca0f241e38f3108c216bc266853d048610640328c9c82370214798846502350d5e1688356812f095c4698e430bbe178c7248e2b01da35ec0768e3712a238940348d190f9a3d2435c8065012e1d043c38c9f07de306c0988260930b137c4c0c4f1099925ee41580b70902244618a80e491a7390c448c5e10afb02142e44505800a15f4042800307d2141417b82431eda10f240fc40509de0faa35dc2ab106516fe30e8eda8afb1014448447180da08ba1e1c4710785056e10a805a810b176407780851be6056c034897a87030afc2df415b82b602143728e5a82b715f4488815b010a20c40768d9a82b702140ad857d01da207c1c085db0d75056e042815b11a63aa20adc08502b63a8a4bdc0851a7115f60428e7a81cf15f42d980e692f3187c2cd49778502080a32cc0030cb124462e6891084fb09f4305492786d20312488c0851d5d) (ReplayFast.packedGroup 6 0xe56058854505ea046c1ce80ed0f5e07c41a7883d0d861ca441f434f810a07c406082d50b4105be2a588e1069e05bc2b940b18f5e02c41ce8085023603bc49c8465072a1f044748def018237d21cac917111e0e7408d854501de24e42218481088a252470587af01620e7404285c9127211a422280ef01da151408d81f1072a03042bc82d5099a135c3b44917873a237e04288de911f1ebc1ce8085023603bc07681f1107a23a40608dfc8f5f0e7407787ae816315cc058811b0a8a245c4478d00922f046c05880630a8a323c447c39d0e47110c220872308c2263c0c384cc816315cc1d1811b111e245c1ce80b1127a018c4748d0a927b23a464b4917823632340318cfe911f046c1ce8085111e237e04c85c88f5f046c6f4416f865609740f080c3011e05ba045c11f011620da2b9c8e104ba07842b987ae911f32440318d0290a70b441ae47cf941a080c1db888e8ddf104414c43f39af60fcc60d4663804e35ea2d6c06500d2318a2a1c3f7111112d62f088cc86d701dc340411b83e20dac1e588df02360e5c2a2839d0d020e54257c9850bd50e562a28443052a16e42d8839480b3037c02c442d8d721e1a1cbc397087e110c2a18334872f124404b8335095d046e46f836b10a60e7400280030a8a22bc22180ed1272046c1cb8069122e0f2c0f888130dde2fec24e85a9083e03ce0798087810e17ba1cbc5ad0a8a24e43e78443090211141ce8085115e03b408d833f079603044a1849d062a16a42c58591061a1b4c26b8663096a01a41cb8ced01ca34ea1cbc6ef075e10b43da83ef1e661b2c2ad8f0b072e300248bcd37106233b2429c8df06d60e742a2811b1272110c457844510a6254c48b873f1279214e24080ed010a0f2c060849d1392162c42949c99cf60ebc03487b119d634bc77680a8872f085411f81d304aa0e5a4decf490d19254e348893d80d234a248bc0691a451986330883491bf0dac032882511be23fe2a285ae91bf237c1ce80ed0e52320c4098c7e91bf23a446f892f0181237e1ce80ed0766168242fc097088521062ef881f8d020e72391c45b0ad2118c08e46ef87ee222434646ed80ca01a463740b18a8a1a0449c88af0162110a2f7c6d5049d0b8e008846505c6237a2d6c29508d6258c053898904e21b3c15140e181c20edc2f7436b931a0dac04cc5450b5a110c45783e1091a02622d6c4ef0e450dae1ce80ed06d63a046cf88311d790dae2a285af06d6110423488af08860a541ca809700d2350a1cac5c709be1ac426686731242061c37782c5072a0c242d645af8b5e205a1b5c54503e224e422188af06d61a8e2f580b1930a02c42d386ed01321a5c36940b1816211fa1b5c8af0886177c4de87f508fe1b6c36985a706d51436076839c862f240c284830c85bb385c2f28dfa83ab019c64b40cb8d46032c2f38ddb05ba381447f893d0cce372a065ce171c0a0b746e588ff062e381435188f305ba24f46e589550196232c6f940cb908223fc3bd8eed019603b4286881f05a61952065c5c70196375442f83ff043a075242fc06712a632421b1c7e310be116216ec6a306c6272470286a311e6372c49e836305ba21042f58de91be60afc48b886f0da1245e3f1879700d60adc48b8d0885bb0b744e4c5e71bb50b764208de9139237ec1fa8e1705ba19524e4c8411bf6032c4acc437086a25224a9c953182121062f48dda86c724f470286a31b9625542f2836310811f0641887c0908337a46f988310caa35c4035806710810d8e6f48dfb0cca384401e84d706c5255649e8dcb043237a44c982d11c2d11460988450927b23cc705482781da06fa242c0ed104d032e1fa85c500ce16ec7a484d7090a1344273876501951e7e272879e920b05543a848f38d46178c4798dda90bf1e5c42f48f38d46177c70b8dcb11d237a2421c067191d210668481bf19291ce609181ad14291ba616987188d470464351436586ca271a313c0211e350b7615f82b485570afc31341b985ba1ba2022c9e7050606e41558045000d0c5e0768de9103e0b4c6b842dd804a0a0c16e8a19062d1c1626884e70ec91c0637285c88d471ea43808e051322172437288410d4601ac68046a38e72187c39c80850d461c12420c5c90dca1b446f985c90e72210422580850b8a019c3ba87cd14b601ac4d08bee908301ac682473980d6341a286cde1126a359a065cc950a1a3052020c04101951c160358d028817090c20581b0807f13fc01f800511e51c060508dda8da3187c70840a18232028234ec5b10b5215344c2450d906a3422218c5b30a9906be00b8f1a814337cc34e8e050142264442187391b9610c428686d101da20f4702844b0b8a19943ba806b00ce28b41d58d05192606bc60946d19bf61a8e22585c500ce19943ba8c93145a01ac4ac8c12886338144218e091bce10c43bd8df91dd2202437b8d6e8a1b0d6c286469d82821ce2286c4ff052e17d42688841123a0074286403f89fe00fc14b46678ef6241443340a19be61ea46e580a10b92382c3828dfa81431ce42e48381004613fc04284d1052e202433386a30d3a1c0436880a11e550a1e10a8286887713940a380d30782160c4aa4407880e173c2db84e5127a1e6c21d83c0919713944a3897d1022232a39cc1190e71271e4e383ec903b0afc40e443187ea10c44944527842e149a4acc8351a09))) (q (q (ReplayFast.packedGroup 6 0x11f605e840f80d2032a107c06b1a4101063fb802908fa15ec45a820f0bc2103c020849e841f00a423e85e10456083c1b685d10b3e0b9c1808307025a09ac2e0439180260e420c7c18f0b91011e00f80468877176421d457982aa193a291c5c7107505260ba8148853f139440840ad853e02b2282c5e50a090d26042834880eb116c03a434d8ade0d32190c523064115262d488608a6f160c399450f82be212a261c5d90f3d10f6230843c8937019c3e6447d8bc61d1206cc08501b103860e580e0881706bc45284ef081511462f489c68257173c2f085b7025506d628081b488071884739433f85a61c8201fc5e1007d09d62808f8305be194211fc5010bc206d616f849f01da194208bc029022d06be077853712b504ae3c1879b09ca13e4201849a822f1e943cd84f904ea11f428d4059800a000c02c40e1817a06d4095823f00ee06bc08b80cb01c20cfc22882cf1b4a007c0328ccf0c023c6c2618ea688a3190410b80650c010cfe75a8023115223a476540e1800603b46d282cf057e190410b8c4900ca333c19f80df01c218e41c282550ebe255a0d7c0bd00ee15b205ec0ef017904ae28781af022e06d403b868f0a92007c10c80d70eda3bb446b82bf0c820b1c09584e71106140c3b9876b189e1454755412b89a204ac26b84508a93045c10c80d70eda08fc03b8ee9095d143e08b823f00ee1a3c10c80d70eda3ba407684ae8917037c32c41af9062045e08b807701de1bfc0654035826600d20c8ccb1106a309a08bc191022e177c28785df09161bdc0da80770d1e06ba245c6f7032208fc0da80770af21a3c26186428323122c08b81b500ee152437b868f04321684659868d0f8a004434f81911ce91bde03b80bd00ca032a2a4c48b00ee1a3c73f448b847e01dc2458e86822f01dc08b86e700da21ca08bc23f022e363c03b868f1b19045e08b85df0a9206d403b86f70d1e39d40df8cb28def06d403b868f0af332cc2618835185515260da807700de01940658549086e231a08bc1170af201b43734579822e01dc245c0bd0ad9052e17085350a02122c2bc41178dee01dc0da8117019636340a58e7e822f21cc6c68e7f0a02045c26846f9881a0f9a08bc4d70d221ed403285a109ca045c73a46f7847e01dc74346a3842e0afc38a80d68d1f01dc403856c8c8732d441a8c2c8c03333c41a8c488bbf08fc74945a18b4230aa216c06d085915b603680ca86f703b46cf405980b219f211fc37b00ee10b4036823e885b03bc065430b9d120d6c73a423f86f6021400181b500ee08fc3d480c1085a03b407789550c860afc3208215042e313c2b68eab00ca335419f80df00b61be4070863907de180418582550eee135c490442d91d208fe1bd808500ee03040188e7f047e30ac4398e8d0d1a04cc216423f80ee0dec0188e7f047e06d22b6c4e50f1508fe04280c110d605144398e8d01da13b416b806519660cfc0708385047e255c37c827902621c221d9c61f18ad0e5e16883b282530e5c119812886f702f41bd440b8bc213e42054437906e15b43ad4435886e10d44954047834a011a2d0ccb312ca39fa1bdc077019606d42d0851500c20dec03685cf018201dc0da868f00ca1a8c10b8641059e0b442ef46a3836a145403b86a28d1f14547468c2b0d1a1ae40328cb3037e1bf46c6437b80da173c1bd8e7f109a31022d0c077019606d42d0806d1cea1a3c61b82170c820b440a08eaa8d1f20d42f6c065198116862f68077019606d403684c30d1e30ac4748141189d130e34685a10eea130a351cc2b11d2313a347c83500ca32cc474814119a917b603b80cb00da17b2322c61f1d8117b603b80311d6d177e6d581bf19a906be73a8cb3035e30aa2d0c9bd0e8106d603b81b5019603bc195453180d6018c660432b80ee06d405e80ca829714044234121914e053c49140bd8a92211c0a5832b017a048400341b5836a14c403b80ed00d216822b9c0691a4d0dee0608eb8836b01dc03481b50ae614c40368d4706f634d405885d580220dca1bdc69106f61efc26b87048987139c42d84c28ae701a42b985310b5b33d469688311aa514c6036806900ee349c03b88e90a6115e626e84848ae701b4034807717f200640e780b08a6305046a641b580d201dc2988573005605142bc81b50b4301b46778d471062349a0dac02705c2140429f84d102fa029445f8385036915e62b9864500da33bc3478d268ae701b469f453180d201dc298806d17f114c6036806900ee34fc03480770386353469382bf05a214c410c80311a8d152e7a4876489eb029426843579e861b2c1ab44af9b521bdc76441c3803a0a5c27f84f5038613420bdc61f02f50e5e2ef88f4872b187c6ac42578baa0f020b7c5cf078102c6036806911b501de058854504ae245c1ce844101de119403b816f072901de12b839d016202142e480770bda151448b81f1095e0e5a0b7c54504ae1104232839d0162152c0b78e308a97245c05880691a250e566e1816f1b81095e2a2825708860e7404285c9088222bc1f082f503e202c403b85ed0d45095e1ca80b104ae0e721f0c5450e450e5605885ac869f162c1f0849c82df1b0c1b5411b87f2086c48f40b1816205bc058839d010a17242a2844309220bd445789390f5e046c0f88395069e17ac2a587c3130222c22a5c7c11bdd0d3e1ce80ed069d) (ReplayFast.packedGroup 6 0x70e472803e825702f4702408f814200fc4728e66807f00fc047897507aa04bc14c846508c6118408b8407045d023e04780a11a95023e0e1808f007e03840958975080e04bc230846305320f54070822e82a303846dc401d825e0f540e4801d001a102445081fd078e12343e1412b807e04ac047803f02a20caa1b2c50111cd0cae070806901960bde07781378bb2271c2728947053e13bc27c83db048604dc147429987aa04bc232811708c207243bf850512ce0ec4451408f807e023c4ba83d5025e06dc223429787aa072407682e10e4a1342117c5d9138e13940698405051d06de0bc8195091a0bda08bc3e11435023e01f808f0142399c228803e811f028408b8e66807f00fc696803f01423a2c4ba86d8807f00fc00180a1036e352c047822f19e9023e0db803f000602846a5839d1ac23464047840104eb25d4684408f807e06dc00180010bd202846a5808f06fd06de0db81c2845f25d413a838a8387028471f806912ea372a0dbc03f116a000c0db81c312ea0e2c11782758a7a14cc00180010a0205f429083710872005424386f8845f01a46b841c3814236a476882750bc217a476488d71ccd06de01f88b5036e070c474806912ea385a0e1c03f036e01a41f2800309b2023e2468487011d06de01f88b50006028476881b71cce0cac1df800906ed06de01f85e908fa06dc49b87da836f000415540c78006000428082df0c5a127c24682e10a8e04341b8408f8ac213bc0638919048500fe0e1803f011e39ec0db8879045e364a0dbcd2d036e03bc36c41b781fe3a7c69680691bd2151c00382990c3a1f7474c848d11ee14ec14a8189036d07d62f2857d052d023e1b2803f03ea38940478d7b0cc63cd2047cd190ca6346416780ff00d223440318dcb193e151c08987dd011e12340db41f586ca00fc0fa80ed0906348444885ac890703bc223872900d21952223c0691bb509960348e1883eb07d4132822f19e9099669082cf000e0074132864088033484167831f0572226c3ca829713423ba46af826510f507d6200897503ea01a41178d7083eb0b3c0348007003a07d460a440180d20f964ba8dda87c71e5c3f142998a8e044c22288b709ae133c1f187dc852f179427f82970fae134429e843f07ca23ac14c422f804e001a01fc0a1007e03bc11780ca87db0c7c0e6403f814200fc6a580a1077f018c669403f814238fc0508e8b007e028400380271b5100fe0508d4b0142070c1b280ff077e179401f89910fb6166c7338f43095d0efe03480cb1f020074768837785a6399c62683fb0fb61d0a1b2c9a30e2d070e0e188df073a070a06ec5450bd200a406e8381010a120c24b84010f39070e1b289a303850d9605087171c7e02841958e668387028407780cb00d234740708d14836b0c5477f41518bca0d9205ac3fb19c502860368067038601ac05080b5036a0efc673815106ed0efe050850110ca211c304849a836b0efc2f284ff07da0efc27f806d00d6070c2f2880919ce03bc26884d70142019c62f82ff19e633e431081b519d90efe03381c300d6028405a837701da009c003800f18ea02d40358067014203b40138007001e31cc63383570f190dde67b8c5f19d609a416888d08567002c11841c380d6070c328844703870efc2f2806b016a10ac1bb806d0566160469181c3007e34a21bbc0b5014201ac1bb835e877f0efc035864f0ca301b405e8cfe8c9f0efc223c0b5059e028405e88d104d2126a1dfc3bf016a01ac32780a0877f02d403580a106ee0efc2e18d2c877f02d403580a106ee0efc6978d231a560b5c1ad88670e5a3be40338215088e319c2e889b88c03003c1348754877f01ac05a80a106ee019c1df859a86ef10ac31083770c0234c2327c0670c020bfc6334601859e2712223cd231a5634a463387070c010efe167835712662342050c0b5014203840358d18831f188477140a1816a063c2f284ff10120fb4050803f00d633ac6918d29038601b415941c389fe13440e184d711022fca050c06b041e02d40c7803f0bca2024050818f00d600fc05a84470bca0efa050c0a119d1063e0c7806b1a5918064d08bf2831f01ac0c785e11a3202d422386bb0fca35520c7c06b031e34622c0c12b138d063e05a818f088f08641aa8446831f20240c78cf5016a0b3c34c418f8c3e063a295c6211c95112634185c481430b3c0504447841e166a1dfc809016a33c46ab82cf0c420282107c6211ac1028605a81f10856166c396806d1e86028407788a9003a18ac5f887d51a2d06d622588b6826f11b41e0410d8a5605f205ac20f11ca02d4215810b817a15b205ac20f005217a405a81098702172205ac20f006201ac3008d2d0bd2267421581b5016a17a421589c70212346c6018d3d005217a44c883771aba0d6c1df81cf18e904260848c010bd2271c69d80291322356c1ad8067039e31ca084c6210c9e33d205ac42b036a02d42f489c719da344469d82d3043a264a05ac42b036a0ffc2f48109016a26442f98cf282130ffc2f989911ab902d61ff80290bd202d44c885f31ab502d631083ff08560b4c3c685c50ef61b140368775100a042406583ab01de111c22488a509ce042c08689b70d1604dc2c080b50e1e26ba327c2d3110a1c62300c06b0062354a0dac5e90369177e0078f808b831e3474d45a18bca26722cfc26b049d)) (q (ReplayFast.packedGroup 6 0x262413c8159002a015405688fb10ce166c7838f43079a1e146024055818e262413c8159013200c400a817d00aa36320bec0e111f606d46c78c050436266a0acc0151c56031c0ac8099006200540be85e10b960df420984e71d16038447d81b100ce31f20d8c59b1e860b5c43682870d1105f6745806701c232f465a86910f190566053827102f9031e00a8159018e06c474580270046123c55882f50a7a1f74317882c83633a2c01384c30046123c55882f5111a14f43ee847f01c61572063c0151b26005401881b7002a364c0d880270062005471582d7085603843ed80c68363056401880151b2606c40338c9a83630b5c0d88e9301c20b5c79089311e86096c3c68cbc8363038474888cf0b8105660188015004e008c0d88159015a07241ef8e8a836b0b5c0da40ad804e008c2f080ad1c4e363461582d70a4d072600a81b102b2364c02ac031004e005416b8055038730ac73a85751d0d056601384c312ca03bc0ac830a836300540d88d93002a00c40dbce2b05ae10ac00a80e10fb61d0c61841b58e5a1d0c3bc41b18856009c216896482fb009c4b280ef0915056624786608063009c00a81b11ca5005600a8159006236dc00e817c8143177c00784a704d202140f580a103dd007604c801c82fb0b3c4e28ed1036e0b3c05e83fd008301b40ea403182b2005402080311b6e026476882cf07f60b3c0338cdd098e3282020c159002a06d42f080ad02fa36ac03680411ae506de3ed835e836b009c02a8159002a06d46be8db51b6236ac10c835512f106d600a815902fb3b44167810b0fb60d7200ec0270046123c4668ab105ea223400e4159802a009c0d88e70825f17844964117801e216200ac0310029007629e85c712ea1574304801d097a11fa00ac01505a204bc08b83570132234412a826b0b361cec09cc52b1c7d045e013812f022e01543ed411790a6005601381b1002a361a044c2b703e6116200ac027025e0b4c00a82930132023404481b505f502660138023091e1f7404c408d8806399a044c02705260b4c77f8719062a029c0448055057e3882044c2d30e320afc0338c98802b0b4c013812f004605f40448015052600fc046835b000e129c77f8719062a0aec128826703ca25ac2e28775004e19ec26b84df09c6161c1d784ad027232a2046c0271cca015624788cd0fba015200ac08902fa009c09781b1002a00fe737861d1ce500561d182d30e320aec2cd8f331dfe0c54013802304a2094c12a8285022e0d6c003803f002a02345588e66807f009c4b288f9071a0d4454186750cee171c271803e822f045c0e4408982fa0b4c013812f066e0224149833705a63bfc18a87190b8a009c54e8253036e0a14612800b1306045a044c0271dfe1c6418a832f03620ba41d188670fe217143ba859b1e66009c011809d04a2094c12a8285038607241ad844b0e4e18dc003863500da019c2ab80150112023403f890102b2218a0e4ce6b1c461cf461141c3804e045c1ad896500ce32ba0dbc77500ce32ac3838cac836317a4484417d825e009c0be808f85ee023a0bec2931cb504be097810c82b701b46e5413780da1b42097c2d1025e245c05e8e0511a2038471f826911b904be168885311a2038409783fb04d6019c64f412f8c3e02f40368e10822f0aec15f8e23133a0cc40058a06821b009c14989171cce040e013829301bb02f40368dda818f104c033872d02b632e2056c4b5004d00760138023091e072400e82f507be14f4416408f804e130c2ec89c7011e04dc21d800307ae0f6c3e988171eda1534117858908e60d22050c0ad0ff9026621f82f512c6117429e8371105a13bc464408f804e0154466403f804e008c01f4055804e008c24782f5111a10fc04c853d0aba12f41b884ef09be0f9c2088529105a258c291404181de009c011840a807f229427c84ef004e21740d84027811e0284020810d052e219401380ed0a0200fc2f087f7073e031c16f862d0b2a0dc40be88c3118201540f640a1811e028407680271152010401f85011436043414b837f117a001c13585790b2a078c0be8313142d0286020810d052e219401380ed0a0200fc2f48102811f01040fa80a1022e023c68440a1822e34b408b80a1007e357c6908cf5078a08fc6b0833f138a3562050c117011e342408b8d2d022e010406e812f014217a46af8cf51ac20b4c39089911ab104be1ea81b7025d045e020803f038625d41ea812f052e119423181b7022e01a46ed8e191bd235c4708861d0b85070e020803f047e070c28080ed004e219408688bd0b2a001c0be80c7132e17a4268852106fe230415085790ce9070e034804103ea08fc01f81c3011e0dfc1358de91c22376c70c87df0c3a0d721bfc24f04a20d9c4dd885686ef0f9c29e86ee847f245c020410d8a8e0b82081c0c705be127c316895f0af610a4246810c814322d427f85e5007e00a42bd810302f20e0440188bb12be1524214408f92ea01060508d4b0082023c050823f1b5101060508e8b014200fc04785d100820b3c30083be8083023c01f80410142399a047c0a1011e3b442d0803e811f028474580a1011e0ddc01f83b105a200fc0508ec91b5203b4013837f0e5a086c2cc8c4c87630b5c745837f0b363c747a183150f0a09e44b083be86ff27143ed437781420cae05e829980d238120fec7ed19a1) (ReplayFast.packedGroup 6 0x3ada08ac3b31899017e010822d00be04541054079804208b410580790a4909de2f182aa818b0a0c01080b7049e0c5412a80c484db0a0c15f80b7062a013c12740c590ce242c77f40b3850602cc4f384b70189091e1888307129908fe0d980b283f70a0c01085e3016e28640fd422f9d163b443f48da8840b0a0c01089a904a61c0450c85e303f70cb41c2838705e60da430d41f581220d2c31c41f3855639d202bc0df0012015a0f2c96f117107761fa83f71891031601080c503ba03a43d5894c83ab0c2412382a9055a0a2a0e7c445116d070e00684e50fa6263c20b841b05d60c3427d869709c2165c369410d81da04320ddc283049e02dc1948021017a0e7449c80ed038a20ca057c39d015e0f82061c0c3113d06ae006837282b700540e441278bb21d2c3ae888b0441047e07180bd1b9606340368e3e81c7063471f80e301de056a071c18d1c7e056c08f80e31c4a06ac7188e2b031a38fc0338c9f024e20d46bd8c1b059e0fdc0dd4127831a38fc715801f039e049c60d8e4907ee0b440ddc5f307f6391a071c0e3023f34640c6806b1c7d038e0d5818d1c7e0f2c03e8d7b00ce0a0c04e8e31031a04e471f8c9f0dc2026c1368e47183619941fb8e430a5a06ec724407d80fa0694071811e8357063471f80670baa327a0c6c3cb031a0e7403b88ff12721a041b580ed1c4a38c422285e712a224fa0c6ce2b1c9606ac07780ed1b96070c712818d00d234620e1c0ed1af603bc6e581c31c5506ae0d58d190a2607940d5c1d51c4a38ac72589751b9606ac6bd81c3859e019464f83fb0e42391a0d5c1d51c4a25d46e581c301fe267c00f81f31c92140c4df8065193e00241f980a50356258c371817483e738ac6e58e4b063e0b4478988d100ca09e464f8253143201fc493832c83ab075468c851303cb0f2c0e441d59c5606340ac81b0838706d4718416d91ee1f742a38113115629940b685930939038e25181a5027616144f380e3092906fe22f8618836b06d4050c4e50bb2031c2d785c9087a01d405081d5134d048e14185b701da1cac0df811f128e232c0918f64836b031c0da81c2824f03bc41a8503137e06944d24095802203bc01684dd012a13542a083c308de181204ac4fb012a0c1208fc0b313ce12dc14d407d834a047c05989e7096e01f424a8541106d011e0778909024e189c023415981da0e2c299853d02b2027a0e1c3cb0bb213942d781c3087a263c03a868103ab14f412185290a45070e2ec81c2839303bc2a387dd115e12742c584d4838713944be8947087a172429e8509036f147c29141b581da1764272897d128e10f403a853d09e6090a0d8c021016e0a0c380824f143225d42f1832d070a0e1c1798369048e09dc06f89e6832b0a54138846b13121b54504418d9af625ec37a8e48830b0b4c0c6418391f209dc1298387065905f614d80b882f30e0c1c782891431011e3728283008e128c0d2818512761e420bbc3f5025d05d61fb812f8ef63bb41e88869130d022e045812e82b3137c219414b8bc63d52090c12109a904ee21b84d2825f151c0d2889f0225022e2a3808b0225025620a8094824f00847c0410d8a061352023c0eb086e069444f875b078216cc3388046821303bc2a3897c818f118c21e80c68207258c4c4846b04e20a8a063c51b136902b62e28f490eea0ea2050c4e50bb201d4451409f812e0b0c21f405587ee22242e2404b8c42316a021c06718e100c6035806718cd009e1db82528047246c2e44015802a03b42808027004600c4021848f15620f9c19084d08087010c1b2801480870154018c09f004e0054280802301da22a402580430061027e00a8501004e008c24782f506ee2ac2030c8d7183901463108eb2806300c417084d10bea24741f381ad0fce212409d8051013e0b92021c1a5023e1bec3b1813b00860b941b68184809700542808179032a03b40138023000e081402587610186049a02ac031002a03b4280802700460b842688537123a06940524031821a009c011801501da22a418789170a021584268814b0062211c702805509ae135429a84df090a12b41f383ef081a13040648279075a1ec47748c4d07d207ec76582d11d0d015672a80e11c5e129c2f64031820600c400a80ed004e008c28084d109ae135429a830f10ca137c24284ad07ce0fbc20684bf098212e4064890704f2261c30f83b307d23b5a018c01501da009c011850109a2052c2b088471cb6038471884a7006100560138023002a1794084403180da210a00ec17501f1005600a8e9d0062007401382930046005402a83910986028401380130c520184659809980ca3812030c027002618a4033806d19190156018812f002a00c4013829305d2026405680c7003a01546c682d7038501560138031002a0a4c1748099015a031c0ac805504d6093c13c80611b1e301463e8053089a119a030c06100ce32d2030c2d70aea30c202ac1591b263a4c16b8177089e015403041778aea30ba0acc0671961031e00e8027001618a411884791cf6260c6c88de7196e0b5c0bb873703062402056c01d1c9e019c6514099804e008c047c4a7010a1822018c0151d3a00540188e2a80ab119c3ea4031806201540ac80c70132005474580e111f6219c2cd8f071e860f34030c06717c9015600a8e2b0062038402a8061011d015601880e1018e)))) (q (q (q (ReplayFast.packedGroup 6 0xf403e809b1a72207c2f186c31aa5059e1078d4a82a70e546a5409b807a00740bf81530352059c04d80ef079605b20d4c15302fe00f400e8167079612a403f419f80d2018c647417f82a63a640a9801d02fe059e034816711f905fe03e8153007a0f2c0e4817f033e06a43a78069143a37920d4c61d1d3d05fe40f85e302fe067e0348dde82ff1b0c2654153803a054c034806b0196026c1df41678136032a0a9c03d00fa0f2c0e484f700d228744118e0a80ff01a403f412391f63a2a03ec01d024601f4215856c80fb01f401e804f1a9501f600e8123003a006c006840f000e01f401c412f910a05fa01cc0691071007601c801d1a59042e74f861d1d3100760358039003a056c7454039821600e400e803d02a602f40b38d3907ee083c077812e82cf02f45fa8c0300ce2f7c310859b1e661f8c3cb8a97153607c415f81cd01ae1c640eb831506360c6414882f1014e067c3328bfc82bb019c6344153821600e400e85d901de251c27285b709ce0074463803d17fe1c3410782771aa5042e00e803912ea352a06acd610c3a356201cc06b003a00f401c80d480771ab4339888b12d500e601d80bd01de00e44ba806301460f2c7548c4d19a60fdc0ba87db143a174c4b68991131209c417e8ec9041208040ae4039807625d40778ea9189a05d430e8a1d00723b2206ac0bd12ea3b4a01dc0ef021217541df403980c608741fc810b079e09543db87bb110e09443988f070cae1e5c1778315007200ec3d185f70bf20ae40e080d50a320af4388825f0f123d7c7b08f69059a1a9a085c5a30e7a08741fc80a3112d02562e7809481670fdc3ee811309021114354407f80c6323200ec01d1bd201a400e8d2c809f23fc0da4025800a0e7200ec01d08e2032a00ec07f1a1201fc0278025000a00041ce8bff19ea3584099831f003a226a03fc07f00d2013c01282bf143a30546b88df30216382a03fc5b7009f013c01e807f1a12013c01e83cb07da1b2c238859b0c3a3564254889a80ff0afc1e5806b00c601a470283630c3a32542548e10809f013c1328d60809f01fc01e82bf0166179c2f1804f019601b45fc8d4d1a8e0fe409a821d0ee61db44c986850cb9013e15f83cb009e0e72059c2bf103e032c03680b117f217243408f1b1a6a0fdc288407f807a01a405982bf01960f2c03f804f8a8a24e40018443115e12741a785a70b22133436e86d312e20c54375811d009e06b2059c069007a1a0403f403d816600547408015007a350a091c0ef0d41042e3d1860702a500f601e801500d63ada01ec123002a00f4254810b0136059c33486aa82cf01a46ff410b8352287415f81671d46287425481c9036218740db8069021506de0348c10836301a46fc41679d4a311c75f85b5088a01a40b3410b821637da00ec2bf02fe0adc12a8799035a1ad400e41ad84fa093a0d4c01108ca1b5c03e8f1b0882044c17c8725096e024a0c6c25113b60d1c42b4167822637fa091c01500c63322039c3ff0d3e1dd401c807314b5042e10e83ff0b8a166c43387751e66195c1dd40e38c3a338a062c61d18b5020e1a2860a807b011c01e80b280fb0214171403d80fa005406280e3010a17242f18aad02c2166c1438083007a132427188290b560d8423b890681c7005404285450b9224e422188af088a0d3c26684d702c21ed41d78ea281930f6437580230652092411682031282082a062c8ff002a1aac43782868167005471b407d802a0e7403f807d00d234fa041c14b0ffe09c44b689d5051501fe05e839d019501f600a806b00f301b405e8d0280bf1bd40224047802a3a02022c0450856042c02380151d020114215842d008e011447d828300f220d428a82350b8a1dd402f4079840a26a414180450856005403e80b7049e01e44f3807f016501e600a81a902ce295202fce9319720fac73d404784da038a022c04500f201140238e8b00be03bc01080c5008a011c091405f808a011c00a8083050606e44d4824f03f6095403e822e808f011c2a28939088612441418253049e0ca432382ae808f017c00a8021008e03bc07680c701920a0c0dc8253049e20ac50c85e304aa120419682f3042a074c3b68f331dda06347418e950e7e39f20c6ce810152364a064c04701de017c01080c58506094c1278a19062a095419682f3042a074c3d3877080bf00540c68e36808f25d4102404580be011402380ed002a020c141824f04aa08ba02fc1b1008a011c7458045008e005401080c5050e02f43c98283016e093c50c89a9065209543d989e7019220cc0d68481092a16e4259805f022a168c76441b1808a011c091c0150107047c7194047802a1514057839d1272287422188af01da124418b85b109be11fc2668969010606ea022c0e3008e01140d887db02461f6c2f180150ef63bb40628e7f1d1a21cc49a8e868247178c00a812309ae031473f85bb1d0d048e2e384d309a2048c2b2871e8247171c09184d0808b1ea40d8804501da2422022c01500420ce4484804500fa1ce2023c1b1008e178c75485c709ca06dc26884cd0f9603bc2b1854d0b520a3a0dbc4e50b8e0a7c091c1b7051d011e07181b10fb600840f980151212011c09140e3802a038c71b407983aa0a0c05b832914321bd437287930dd601e20eac283016e0ca43e782470dca1e4c37589410cea07544a642878c8a) (ReplayFast.packedGroup 6 0x13444be84f3019a11b408340cd84ae10542fe84930de21922054c0a90396011472940a98d56072c0228e53002a072c02280cd017600fc730850d0a8a361c22182bf09021b1c3df80a91ce102ee4c4810308d60a544b185651412065406f80ba819b00540e58045019a00fc730881f11fe171c08e40cd8396011400a8caf1cc2033473880651bb623dc077853b0a8e1f74045818902e212044888d8681b701946ed40cd80c6348205cc0b919fa018c64540b980ca1f62051c8a309be115a04fc0191c95025e379863b0bf60c242ad4055813e14cc469401993820062020c5451309006600c804103e2014e2ed826b04be09442bb8991073a25d442b838f071a17c437980db142e180c1224041802a00642ed8041023a028c02a8053012e02e416880cd00ca37fc0898df8819b331c6668721192102e66fe80651995028e4ba801880ab015400c809700a625d405180cd003225d408d80b910a5046e00c8975024a046c03280631a15049630e8ee2823700644ba81f103920d7403282d5182e002c4cf40a3803225d402a80410ff1015604b804100a601f4661801900aa0d744298bed072e03b43b34053803225d40518053133a19fc03282dc8147014c00c81410082025c4ba80a3023604940328e08824b25d42df858706be135c03289bf1ad9046e4ba80651bdd028e00c897500a6028c066c0651c21028e00c897500a60104051874f017318740328e18814700644ba87f880a700640a08041012e01f40518cc5197e33344ba8c91063e01a44bf8c6b1902014c4df81b117cd028e02080a3003201f40a08041088a10fc2408cdb074e330a051c07d0282336c4948cc2812f006402ec0971971014e2ed800b04be066411b8017133e099c2bc83b70406014c129836900e604fc066841f00ba124448181d8812f25d41244073887e1104299809680a71abc26f867280830064009820900e9006600a8018803f0dcc3e984e5133203bc2378205078d00664e080191d6e00640338cc88033007c00c80eb19a500660928041003e006402989c505a20504768405384d607c402980b10462093c3a8827f00160e3412280da80a709ac1188251049e002c18a827900f63b240948c4d0a72014c08d833b0efa033c051848100e602e463641298bb6166c4cd86cb0469006600f812b003e01040928019028a1f6c2ed859b1e861b2c09d800b046e066401981290f7a0d7c13388d51b56080c0d3832702e504ee00f81250fb603bc0ba8c4c80330064095c8dd1c0900663ed85c50256002c1af80ef000e00640bb8da482571dd40ee83ab19a6114c76380731895049600f814f1d51010600f8cb3008203ae032812a8083007c0a78e751966176c020826b02760194118824f04a238140058279050a09fc1918c2b04060b040f48215047607dc74380730ef901060a7801f1cea32cc09d80651c0a3a240918cb301de0e940e48c2a803f05ec13689c500ce08c400582d1059e0b1c0d185770bb607c44c880eb0abe01040dc8397024a007c4cb8521028619e2075c06d00d617ac6388c8501d6007c4df417b8472019c13682730c3e176c13b89790cca1d642e287e100da3d0c3658c9317c21dd432f800b02f61ef464b427781de01ac3ac8c71074a2faa139c14f198509b60338cb8829f004c118814e84cb0d3433d423980ce3382013c267004d066611c87fa829f004c2ed83730fa613940768199078e12e444a847b102e16c42b785090ce61a4c2e4411d927215142e488af0fea1b6c08e84cd0da61a5c0a7425f846e002c127825114be1f440f7421b88b61f0c10d424980ca37a2089c61d10a5030e0ad85470226030c3ee423d8a8a24e4457811d0479091e4128de8847b151440f84cd0fea1b4c34b85ea846b08543a481e8845f01ac1bc402d802a0f1c1e4802d033212e444a80ed08f6253c26641cf839e24e20d6c4fb0999069600781ac81d738140338c94803f007c07581a5098a13d2116c55519e908766998d4108922fda10dc3c9078e106c4584129847a04a4019420b85763c02104c3e106e508064378200840b07cc213420189ca0dcc3e983c701da0f840cc84b9112a11ec2cb88170b6219cc28486ad084d07ee1a684990ce507ce2d4851d0a9a205a0eac4630639074e0098372839b000c1ce4073843601ca0e4cfa50aa105f60be84bd017107063348ec28377031462b409b813636ca0dcc06b00ce31ca021c06b008506de3858eb0836b0b3c42740b18162126c70241b189ae11220cfc6431a5102b622580ac82bb10ac298815c8193067c0648c68835b09cc0f540278686009a09dc8fd1a4d03ae075813a812b005404a4057802e015a045c0eb011506a6146801c80bf017c00e4045808a00720c6c1cb003904762b4811c82ff03fc4bd4075818e176427285af0b9201d421e83710a4614a42a780d2824f1394093416d802a038a097c5c509da152a071c11f1c6d03260328d00813718746dc408989da1c74422403d8f6a1efc489401d807a007408f407d81c6338200ec09b1a5a007403e809b02ce1f8c3cb88850111007601e809b00fa007400d83cb02b603242f1816d095225b40c6825502b63424097806518e904be18f812e82db035435540c98556264406a407d813634b4355807d003a026c00d8153029605b42e385e712da2834064416d813601f44c8815280fb)) (q (ReplayFast.packedGroup 6 0x8ac13d826b04a206742ce81e880f7008c1fa87e3121a261a03cc7d304360dc427d881680a7008c10e405180a2005402980791a7d0146028801d00f623640298d4b1ab2026401180850bba174469c80ad1aa501ee028801d00f6022c2ee80998c12010a045c051003a03440118d531a72238c6a98d39045a03b4017407b9a96014e2a2892f0b92014c26b84cd115e0d3c221405380460054029805100f6073c699405380a6022c1ce408d8046238a045c0510116151403d80ed1272110c67686bd19e1014e028808d002a10bc2a2807b039a007407f819300a613b42ed85c9127222bc2218445090212741a7859107a6133436986dd0f6e0d4c18a8ef90ea619bc07288190606154c69180f70209023600e85e71339014e33684810046014403d8d3b01160e9c6aa405182523482017c02302ed009e1148924804701440298621002a3b0c00a8051004e3984017805f04f6052c2eb826b0045014602980b300a20264017805f04d60784364808d044e066c6f980691a71023613d81890119014604c8053005e014402f857703a5026602980270806009c72d886f005d018e1fb83f91bdd014e013802f0132014c05a8e210bae18241358ca900ca018c70240b58132014c017805f04d61b242eb8609016207841df8166811b09ec1268a4512ed014e04680271c4a014c0174099804e02a2048c8ff00e9009e00c816d01221a8c0134091802a03840178e810122031c0914091802a0384013812301220262059c435004d02ae304805e814f03840714099804e006434680e28123150c73d408d805e024402f406383c2023201fc62515121d5a017c06300be00fc012802e80fb003c1348a9d0c16039c31c4063807e02640178025029d00fe04c803f00be029c081802f004e00ac05581b70bba004c18e83890c12071403e8063016a0352055c0b3015502d64f380b702ca26a2059c0a7020600bc0598026814f029c02f806900ca035403e86e50c1102ae00a81c0814f026401f409b9d2e213476e4099804e00bc04c868d0136150c00c807700ea06da04dc015003200bc03b81c08133006401780770dc501ee03d80af0039022e2f1898c80f707343d082088097003c2ed875304260692017c07b009600bc3ed81010116054c37282830c12097404c81fc811701ec19587da80f71f6c03d81e1026d01ee025861f04d208e2025c02f00be0402017c7db0032038409f8e3e804f00bc03d802700960232017c07b00be022c13585d7135600ba045c0270fb601ee03d809b00be0244304815f0115026e013804b007e02ec03d400b8452057c287800b03da06a418082831299024613d826b0bae093c1288399012210841138a868123175c13589d914e101ee0258027028601ec01f808b0452006c0af8a4d0016143c7c081a9016e0bcc196408b804e06ea03dc04b0286009c2bb826b0bae093c12880c306ce0cb42f8834703d229c47d0845d06c217fc3d4404b8032012a02ec4ed0155012e03d804b004e017403480d480bb01ec025805f00ba02ec44d407b80ba012c045805d0096017c01380bb00f5022e13a815b107101ee0ad810280bb009c091805f004e023405a804b02ce1f6c017806319a6029c13885ef00120fec048807b05a2058c29c810d1da1012e02f80270096023409c805d004e048c05a8ec9004e048c04587290a71022e0138123016a1f6c04588d105a2157c768408b84aa09bc1388cd300ca38140ef8a9080bb017c0258027011a048c09c821900ba09e441789ac80bb009c02581390246093c12a81df04a5012e00a80e300ba012c02f802701521ca4062809b083a022c03e806502071f1c70840c58e5202ec06281590caa16f46b840c58e5205640328c8480bb017c013810b01760172025c04b12ea3052025c02700be031462b80bb00ca2faa017c02700963132013c10300be040c0138121044e05ec0e6802e82f70094013412184f60452081c02702e20484012810281b701946574025804a023c06d41038206009a0b8c01900ed048609080dc8287005405480e28243009c0e68230804f050c0b8814304f6009c08ac1890779009e0a18227004e05ec13d8115034609ac2bb85d70b3e09440f48399159623644ed86cf02410626192835882f7057c28786090351009e0a1817b04f61b9414180b7049e09ac01381151452167452e417b828605c600c8101056630920a1c14302d9053e712814381c202a2080c1011cdd04fe30f80b51c5104ee1f8863e825703bc2ea40b5816a04a600c80e102d902d600a86211d8604a40c782d1066e188403380b482530cdc310855f0d7604a44ac8eb2825300643108e4b106201ac0338db9041e209c671412591ae3a3a08ec219042e315208dced5109a3a3a089c219022504663048ca28227085c6214107803238d40708ebe820701dc06ec0a91c49036e1ce88ff010a0472054c0a901b61bd40c640db9ca6010600a80dd1cce010405d8caf12ea036a020c0dd1cce02a408188ff1cc221040208e60820700fc35540f3820e0462020c50d017a07340128545127208f4221844508d2120408189491b060104343885f083e03cc61041038a8a375c020885f00d2347a06ec0dd0205041e0e181aa8207100c35540a9839601140548e5281bf03344c840a98152072c0228e670152072c02286ab01ba0232066c4e501da) (ReplayFast.packedGroup 6 0x3ac00b8074803b005400686b7014210ec34e801f09f6018425c8427076a13942ec804909c2014433d8875137e16dc00e85f1058a0064075806b00a501d60368dd480c3003435b85d909ca005442a84310955014600686b7087601444e1885480a30e842b78892803f012400686b7014210ec2ec84e5137e16dc00a8947102e1f2c00184751eda026c25c801f0cd600740288221129627f2028c8750cf6081c043860911661092024c5d9001a1adc05084e5132201244a387cb0aee18cc02888750cf622cc32540518de62412024c00d0d6e1a742ec84e509f61a4c33986f10a9a090c23687c8802730243868dae8023148c308400d802200340e9805e801b004400684e50b6e0054001898f0fa6004c02f802d897217644a28753084e08444d585e702aa25cc339401389ca263c0778013001a16c40f94013801a01d2008c0111ce6003600885d90b6e23fc009800d03561f4c076802d003a0124733401d803a26ac114875302750126008801300a200b627285d9001a0f1c20b841b061a06ac07685b7002a01e4284802d0b1e162c024401380c2004c028c06b00a10186009805111fe13944638298802716dc009808f028500ae0a4839311da055c4774013815e139446385d90b6e00541008003002625f4268880f0a7e00ac0c3858d0aba26fc022814b1ccd00ae2ec80150402000c00980af09ca0f04407886f010216dc4be87f3118e14fc2ae89bf008a0372008c0150032029c00a80111d0a005400c80111c72139401581070f16311c0a0884d1d8900ae00a80191c72235c4188ec5137e368a008c4e50022027c03a802b00c23b54628878b024a3b32030c02b00ea027c0088019018e018408e8c5d104230d2063c01109ca1e2c62d402b818e050401540c780ea027c00884e5018e31443c58ecd10623a3a063c4e5137e054404f402b89ca26fc0088019085600ac6058061885a06aa015ce9f1db620c404f4011813e00642db802b028201d403080111f0223cc036811a812f176420c86b102de19cc04b8678813703bc2b380d880c3031c07f402b805600642ec84e500c2026c273815281371764272801501a6251c40b87cb01de158c25c804f0409018610b84e500c226fc32082cf1b71018627285d9005601843df8217109a190404d82cf0eca36ec27388e6818f3ccc36580f301ca037c09a809f1e863ccc10b887b19ca1e3c7708067018e3b5209ac01918ba207460e40df9e6603cc04f8c5b026a03947a18f33042e07e47508cbd05ae1e3c6ca80df1d3504d60728f3301e63d0c00c85d909ca018474b87031c59018600c80611dba39144268c5480c33d0c00c813501da1344273815900c231720acc01911321c347264153986a3a5c3868e2c81cb050427289bf01ca3ccc07986bf02b204d40a9415999be383c03381091d9904d600c8135183a20c460541359e863ccc00c87d5059e04d46bf415389ca26fc61a8d9510e23a5a079c019035603bc272878b01ca373c6f6860d1c1d0396032806d009e335a016c1ab001a176427283e110de00b203cc00d06e6263c20d85d9082e01e40794017802e399c19e806d019603940884017802e003448783c9043614f40d640e587de03920a7c2bb0203040415b414b80da22b2011c0230ccd051601186e8827f008c0ba413d8046261a09cc0230e8504de0118422825f008c3894129804624a2091c0230e31043601187e28217008c366410580463bfa081c0231e3900961ce8577004903ae07581d30aee3992080c02307c503fe011859a81d7008c72780eb0d563882075c0230c4603ac72780ff002639a41b980ef1c0a0f8c4d840ff8bba004c15d84e504ca1f4a075c02301d6040430480fe8203008c2ee80ff9c421aac72740eb81d632a207bc0a901cf047c70f40e580461e02070c0230e59035e011899a81ab008c7c640d1804604ba064c0230ef5022e2eb808a818b008c433409580461712025c0230a15009e04a804b004d0256062809500ce05743ac8bde818b00540338c6a80970064690804b05020c9c4b04095812a02d605a8d08812b025407781d2812b008c00e8d2102da02d421580cb012a2fcc1dc812b18cd0256011816d12f23ccc00e8d21016a10ac06586a3057e035c38c80670c560b445ef80951801030e011874e816b34b40a28027016705b403dc0230d55009e00c8d2100a200542ed8027000600142bd805300f613943e981110972109c2d88a7903e607540fd407b802a350c0118015004e000c00c8d21000a15ec02982fd00a203b43a9813d0bb601ec0598af315ee34346808ce717de3414406892911c611241d3813309ce13a427584d709b612843f184cd0b4a14bc2b582b10e26068444e40b3804600646908027000600142bd89c10dda03243a780b080f7008c675880b0a5a2ab46974053804e000c00c8d210ea6143a017c4ed05a60792013c0191a42009c50e80151a4a074c691802f1a51009e0e98015004e34046818053005e3412029c019143a3482013c0191a4228740118051003234840e980150bb6009c6a2831f0fc61e5c4d882bb0a0e014c26b891509a5009e01181d3004e01ec0ba8d3680f7074c01789c10191009e0e98051004e34f40178d56804f008c00c8d2103a6176c18f807b0416009a03dc02317ea2fec28b807b10fe261a056c2d30e350266011835e8117))) (q (q (ReplayFast.packedGroup 6 0xb401a80050006017c2bd804f1db100d603880050006017c2bd8011010a13b401a82bb015a04cc032860917d100d600280110006017c2bd8085022e01b403286ed02fe333a016c05f005a011401c805f002200d416980ff00a2041436282bb062a0c7c0c28049016e300a01ac05900ca2fb2016c05f005a0aec01a402d8022021400181ed042a00b201ac011026603fc36086cb0fde03e2017c0a900a6009402f8013002203bc042800300b601840f682bb00c601c401a813307f200bc0de8b5701fe025409186bf0d821b2c7a482c90596288c01b80fb01f20adc3b283cf043e12942ac833309d613a40874071808a017a031c0050006017c2bd80111c1a13b415a80ad07de04c409989b318250186002800300be15ec00880ef045201846098e0d005e0034031406180be08a410a801101de00d4016c02d144d00d660b84ed011a00d202dc0250073013c02f4035801a303a012c0a9002a00940718851010a00d4304806517c500d6428808504be09a406d4025801a02a402980ef0006009401a816d01b6322c01c82311bb100e61fb80110266021400185510f621ed432d86c1144600dc10a80710e8e07b201ac05302da0fdc00880851372085401c40258026004405480ef010a000c70e8dd300ca329413481ef0576016c0f580cf042a00d439a8797136201b472e80251ccd016e077800303e9004e054805301de004c6e88e1b010a019408c4059810a02aa009c05f008a016402f804f1d3a004c0084059800a000c02f857b010a21f403280ab1969014e00a8e8100a60aec00a808501c6045c00a80ef199201946fd4053802a398400a80e3008a013c0778015002203fc09186c10d960b4c15b8c451bfa04cc0a680f880a30514008404f800a000c042827b007607bc51f827b0bce0b6a01dc5e70075013600c816c809701ec0068e7a802303b40084049810a000c0f781ed054a089c08a4045810a01240054011802236a4077806d1ae1004600680108077099c16d40119b360044042801504b200ec0778d7502e224e42e48045088a178c094883e8077004400a8259000a000c01d87eb003201142bd883f02520fd40868445027a006402280030ea6135c373808500961154097404b862a0ef2022c0ef1ac900ee03d86e68023004400a837a8023004401d8d83010a01940558c7e807700441e5808500ca011401d8c7a809308a44dc4045800a000c02f857b00ca02140618609190500ee054860901cd004604281f1003201dc01d8d771b12204c6c7809500ca01a40258889100233ac60283ef037e098433e805900b602ec1ee81690b62004201dc01900ee03fc365803b02c235fa01dc01907da047a01cca23005b196c06440238046038a015c3411029007e2ed8609007100760a781e8802f2924309401381a230c2006c00d0d6e176427285b7002a0074048801301a6251c40b87cb076a03bc2b180a903e6038c0168577069a007c2b386730c1e26e2009c02b003a004c00686b70bb2139400a80170076169c2d5858309a6051c05480e30aee0d3423d87b91371005e009800d0d6e139428e84f3022210ec02280168077004c015803b003a003435b80150a12138412180ed0e5611b4258897d03a6159c0be80451a4201ac733403b802a16c44c589188057007400984e5002a1cbc02280f6803b00640f885d909ca00ac07684d10baa13f401d8091003a014443a804c803b07c401580490076139407684d109e613f400c800d0d6e17640d7801d0486148c20a86b30782290c026c0fd0cf500760f8802b009200ec27280ed09a213cc27e897d0e5600642ec81af048610541e084bb0c2e18543598241054a0e3c00e85fb0cf5012601d84e501da13444be8013001a1adc2ec871f12d6252c1a882508077004c00a8991019a17aa015c1f1002600342728015002e007c3c5802b002a13940f8801f0f16005c00c80e30026003435b804f0876032c1f7803b1b263a74026821700da30aa01dc31f0076085c0da884d1b6d00ee18f8c59011201b4603402b8032038c015803b042e3044622831f020500ee00c80e306ea20846d0402b9b1630a474182d70271007e00985d9002a17ac2e4401d9296094200bc0130bb2139400a80ef035e04241b9897d09a2160c28485b90a3a0f042bf80970bd62642009c00d0d6e17642728015002e03bc46281af0a8206ac26881d30a5e139c27880e304860074009899108da1a4c0548257038e19e41f7864d0dbe0aec12a869b07a2044c0e8876d0ede3ba440d81f704f2094c18a810a802713942ec800d0d6e005c077801d002a074c07184d109ce06ac0d7812b137e007c43a867b058a22cc4ae83410025007e27285d9001a1adc00b80ef003a00540e980e309a2139c0d588c5025626fc3a6896b12960d44009c16b0496062c13c80a9003e00ac3188012805700540d581d301c6007c0d58c31002a074c07184e509a2139c2ec870d1d25007e08980d6803b157c01d4017801a1adc05084e50d3a005c111855f0eba13ec0938050802f13944df800d0d6e028434e843b0bb20054024801f09ce13ec270805110ea19cc33d86930d2a01841d084b91126109c2b8801d0672005c07180cb058a22cc0548383068206cc125802b04f2014c03680151cfe21dc4188eb480a7176427282ed0f7e3d0c03689ad1329005e27280150032) (ReplayFast.packedGroup 5 0x13c022800f8b9a00140b8801f00e6111452186a5075d002e04e80050032047c0628f0701923ba41e680ff0d223be403d809512ea00340b882550016093c1288751009e011413c827f0b9a222406b87ad07de08542ad86b10056135c1d7844500e5002e032825b1bcd001e00281f10bde0fc4554843e800b050c019801304f6004400580070dca057c00b8005016209a400780830ea1001e00880330026006c00789b9022e0aec025800703fe258418a8101045e15cc702401b8066006c008827b002602c4011804a8037002c008803300260e141c68a59065a02dc058400b802200cc0098121070a089c00b89b9001602c401086c90506253416c8833054e16ac25b823e802f00cc1c6801104f6004c372815f00fa02c2008c0bd006609ec00885e3011608ac2e889b90036099c1cd801704060a04106836f00a1005e2e88017149208cc0cb401b80660044115827b025a06742ce8250802300cc13d801300221b2400e80010052006c0d180310c16060401a822503ce0aec1288315007e03fc03586cb056e009c695403f81fe1b2c15b8a951cfe30ac09b8e86806b0a0414e4031806600443648034803b00cc00886c9002600fc2e38609110e09440188227062a007201fc03300221b24009803f071a03d41638251011e0c540828030807f00cc4438011806609ec13582690016010401086e5050600fc025801103c6076c4a682f305ce0c1c078404184d200d60098043077e352a018c8fd0062349a019c0151cc2394c00a804101ce003472d80131cce019c0098e67195e09a417f8e6f08961d640948c25006639b2009c013002a03dc024803502b6004c02485db0c1200d405c40498092270405480131c4901260298013002a003401d85471ba637540248c0c80a70054009800d00ca329c652804917c500b6220853d005a23c2001c003014501460018172809f000c0cf403d800600f2025c00313510126001813e808b000c0c8403b80060e2a01cc003014900de001896a806b000c1d2402f800620d2016c0031571009600184d0800f000c003401f8006137c33c851f09a1004e01280ab003e00b44ba8012805b056c05a401f80be02740ad801e8027000c02f800b04f6004a012c5db00bd008e01086c903b6099c1798202802f089c2f18016802700844d486c90506076c13382f3129a080c16c882b10661224074401184c600ea002c3bd00bd000e0028085002203047498003003200540114011800a005474080051d3a000c00c801501c6012c00882d709da02fc02e800501de025407086b9042a1e1c0988d2d1862015c12340058006026400840038152014c0098025005e)) (q (ReplayFast.packedGroup 3 0x7c33980250be203f4184851d0ea218f42ad40038002001c01d853d00aa16e4001400780f6001400081f10176056c03f8d2c8003001c0008046800f001400c80b2800325d40028019023e0f2c0b881f1018a032407f807b1e0e3bb47748691079a002c0bc837f04aa060c0eb806f000e0aec00485cd000100266f28069009d000601d853d000a05c400c8183003e03c400083350d5a024c0048c2c800300140b8803b006e14f433d8335098a10fc01680930902000400483d3007230cc2768c048017001400c811f018a3c1c0648ee9079a03fc3488ef900f625d4006800b03ae0aec00880651bbe003c6f24011813a) (q (ReplayFast.packedGroup 2 0x2c0028001019203fc03d8ee91e663a2c74e83cd05ae30c46c9841d04d9002e00180050272000406a8279049e095439d8e8b186201ac0338d2d005e32e2004c0050d2200f2003c07b1cf5000e02680048003001400c816d000a00040038015000605c400c81f10ba6264401d89750bd614f402a86b109be) (ReplayFast.packedGroup 0 0x68003002a0004002807b1d0200240a08e92800b001c00140018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30596 : (runProg 6 (evenMask 217) (s30596,get4 s30596 0) p30596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h10 h50 h51 h55 h57 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u122 (R u113 (R u105 Z2927 105) 113) 122)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30596 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5669,Z969,Z969⟩,⟨Z1844,Z6746,Z1844,Z1844⟩,⟨Z2662,Z7462,Z2662,Z2662⟩⟩,⟨⟨Z286,Z4900,Z286,Z286⟩,⟨(R u85 Z1185 85),Z5865,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1977,Z6923,Z1977,Z1977⟩,⟨Z3005,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z518,Z5129,Z518,Z518⟩,⟨(R u96 Z1440 96),Z6132,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2230 105),Z7072,(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3250⟩,⟨⟨Z705,Z5312,Z705,Z705⟩,⟨(R u32 Z1642 32),Z6426,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z7321 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1014,Z5706,Z1014,Z1014⟩,⟨Z1866,Z6808,Z1866,Z1866⟩,⟨(R u49 Z2698 49),Z7493,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u5 Z303 5),Z4932,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1235 96),Z5970,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6957,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3048 u121 121),(R Z7732 u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z556,Z5183,Z556,Z556⟩,⟨(R Z1491 u21 21),Z6258,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u112 Z2275 112),(R (R Z7103 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3326⟩,⟨⟨Z748,Z5374,Z748,Z748⟩,⟨(R u96 Z1658 96),(R Z6528 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z7368,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3614⟩⟩,⟨⟨⟨Z177,Z4758,Z177,Z177⟩,⟨Z1036,Z5749,Z1036,Z1036⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6848,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2777,Z7552,Z2777,Z2777⟩⟩,⟨⟨Z345,Z5016,Z345,Z345⟩,⟨(R u122 Z1348 122),Z6026,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2074 112),Z6993,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3114,(R (R Z7787 u55 55) u119 119),Z3114,Z3114⟩⟩,⟨⟨Z616,Z5236,Z616,Z616⟩,⟨(R u96 Z1546 96),Z6310,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2334 105),Z7139,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5417,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u97 97),Z6610,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2485 112),Z7401,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩⟩,⟨⟨⟨Z193,Z4839,Z193,Z193⟩,⟨Z1121,Z5813,Z1121,Z1121⟩,⟨Z1955,Z6886,Z1955,Z1955⟩,⟨Z2892,(R (R Z7601 u55 55) u119 119),Z2892,Z2892⟩⟩,⟨⟨Z385,Z5071,Z385,Z385⟩,⟨Z1406,Z6080,Z1406,Z1406⟩,⟨(R u105 Z2167 105),(R (R Z7027 u55 55) u119 119),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3179 u58 58),Z7848,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z651,Z5267,Z651,Z651⟩,⟨(R u32 Z1581 32),Z6362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z925,Z5563,Z925,Z925⟩,⟨Z1808,Z6716,Z1808,Z1808⟩,⟨(R u113 Z2604 113),(R Z7435 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,Z5681,Z981,Z981⟩,⟨Z1848,(R (R Z6775 u55 55) u119 119),Z1848,Z1848⟩,⟨Z2671,Z7474,Z2671,Z2671⟩⟩,⟨⟨Z290,Z4909,Z290,Z290⟩,⟨(R Z1199 u119 119),Z5871,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2007,Z6932,Z2007,Z2007⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7707 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5141,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),(R (R Z6155 u55 55) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R (R Z7078 u55 55) u119 119),Z2240,Z2240⟩,Z3264⟩,⟨⟨(R Z723 u74 74),Z5337,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z6442,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R Z7343 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5714,Z1018,Z1018⟩,⟨Z1870,(R Z6830 u89 89),Z1870,Z1870⟩,⟨Z2744,(R Z7517 u89 89),Z2744,Z2744⟩⟩,⟨⟨Z310,Z4946,Z310,Z310⟩,⟨(R u96 Z1242 96),(R Z5988 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z6963,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,(R (R Z7744 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z561,Z5189,Z561,Z561⟩,⟨(R u85 Z1507 85),Z6272,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),(R Z7122 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3335⟩,⟨⟨Z765,Z5381,Z765,Z765⟩,⟨(R (R Z1734 u2 2) u33 33),Z6548,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2473 112),(R (R Z7373 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩⟩,⟨⟨⟨Z181,Z4772,Z181,Z181⟩,⟨(R u85 Z1070 85),Z5764,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1929,Z6857,Z1929,Z1929⟩,⟨(R Z2781 u117 117),(R (R Z7562 u55 55) u119 119),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z349 u69 69),Z5057,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1363,Z6042,Z1363,Z1363⟩,⟨(R u105 Z2116 105),(R (R Z7005 u55 55) u119 119),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3121,(R (R Z7804 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z621,Z5252,Z621,Z621⟩,⟨(R u96 Z1556 96),Z6320,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2340 105),Z7147,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5480,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u97 97),Z6626,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z7406,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4853,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u85 Z1127 85),Z5825,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1959,Z6891,Z1959,Z1959⟩,⟨(R u122 Z2988 122),Z7611,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z405,Z5083,Z405,Z405⟩,⟨(R Z1410 u89 89),Z6094,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2198,Z7054,Z2198,Z2198⟩,(R Z3184 u58 58)⟩,⟨⟨Z663,Z5280,Z663,Z663⟩,⟨(R u96 Z1601 96),Z6380,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z7297,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3467⟩,⟨⟨(R Z931 u81 81),Z5586,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1814 u97 97),Z6725,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2617 113),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z986 u81 81),Z5694,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1853,Z6784,Z1853,Z1853⟩,⟨Z2675,(R (R Z7479 u55 55) u119 119),Z2675,Z2675⟩⟩,⟨⟨(R Z294 u69 69),Z4916,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1212 32),Z5934,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z6937,Z2018,Z2018⟩,⟨Z3032,(R Z7718 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z541,Z5145,Z541,Z541⟩,⟨(R u96 Z1457 96),Z6234,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z7085,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z737,Z5359,Z737,Z737⟩,⟨(R u96 Z1650 96),(R Z6498 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R Z7348 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3536⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z1023,Z5733,Z1023,Z1023⟩,⟨(R u5 Z1875 5),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2754,(R (R Z7527 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨Z320,Z4985,Z320,Z320⟩,⟨Z1255,Z5996,Z1255,Z1255⟩,⟨(R u112 Z2058 112),(R Z6982 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z3092 122),(R (R Z7759 u55 55) u119 119),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z565,Z5197,Z565,Z565⟩,⟨(R u32 Z1521 32),Z6286,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,(R Z7127 u89 89),Z2315,Z2315⟩,Z3351⟩,⟨⟨Z772,Z5394,Z772,Z772⟩,⟨Z1749,Z6570,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7386,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩⟩,⟨⟨⟨Z185,Z4779,Z185,Z185⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5784,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1936,Z6862,Z1936,Z1936⟩,⟨(R Z2785 u117 117),(R Z7582 u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z356,Z5062,Z356,Z356⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z7011,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3147,(R (R Z7813 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z628,Z5259,Z628,Z628⟩,⟨(R u96 Z1560 96),(R (R Z6334 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z7158,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5511,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6672,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z7412 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4862,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u85 Z1131 85),Z5836,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1968,(R (R Z6897 u55 55) u119 119),Z1968,Z1968⟩,⟨(R u122 Z2992 122),(R (R Z7628 u55 55) u119 119),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u10 Z471 10),Z5101,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1418 32),Z6108,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2218 105),Z7062,(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R u122 Z3201 122)⟩,⟨⟨(R Z669 u69 69),Z5291,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1605 96),Z6396,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R (R Z7303 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3493⟩,⟨⟨Z936,Z5624,Z936,Z936⟩,⟨Z1819,Z6734,Z1819,Z1819⟩,⟨Z2646,Z7448,Z2646,Z2646⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,Z5700,Z993,Z993⟩,⟨Z1858,Z6800,Z1858,Z1858⟩,⟨Z2679,(R (R Z7485 u55 55) u119 119),Z2679,Z2679⟩⟩,⟨⟨(R Z298 u69 69),Z4925,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1219 32),Z5958,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2026 u119 119),Z6946,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3043,(R (R (R Z7723 u55 55) u89 89) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z547,Z5160,Z547,Z547⟩,⟨Z1473,Z6244,Z1473,Z1473⟩,⟨(R u48 Z2261 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z742,Z5368,Z742,Z742⟩,⟨(R u96 Z1654 96),(R Z6516 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z7357,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4751,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1029,Z5744,Z1029,Z1029⟩,⟨(R Z1892 u33 33),Z6842,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2771,Z7538,Z2771,Z2771⟩⟩,⟨⟨Z334,Z5007,Z334,Z334⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6012,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3107,Z7774,Z3107,Z3107⟩⟩,⟨⟨Z590,Z5217,Z590,Z590⟩,⟨(R u32 Z1532 32),Z6296,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R (R Z7133 u55 55) u119 119),Z2329,Z2329⟩,Z3359⟩,⟨⟨Z777,Z5413,Z777,Z777⟩,⟨Z1753,(R (R Z6586 u55 55) u119 119),Z1753,Z1753⟩,⟨(R u112 Z2481 112),(R (R Z7394 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩⟩,⟨⟨⟨Z189,Z4790,Z189,Z189⟩,⟨Z1113,Z5807,Z1113,Z1113⟩,⟨Z1950,(R (R Z6879 u55 55) u119 119),Z1950,Z1950⟩,⟨Z2866,Z7592,Z2866,Z2866⟩⟩,⟨⟨Z377,Z5067,Z377,Z377⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨(R u10 Z2151 10),Z7022,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R Z3155 u117 117),(R (R Z7838 u55 55) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z645,Z5263,Z645,Z645⟩,⟨(R u32 Z1575 32),Z6348,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R (R Z7163 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3434⟩,⟨⟨Z920,Z5543,Z920,Z920⟩,⟨Z1798,(R (R Z6696 u55 55) u119 119),Z1798,Z1798⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7418,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3763⟩⟩,⟨⟨⟨Z263,Z4875,Z263,Z263⟩,⟨Z1148,Z5857,Z1148,Z1148⟩,⟨Z1973,Z6918,Z1973,Z1973⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7692 u89 89),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5117,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1426 32),Z6112,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2226 105),Z7067,(R u105 Z2226 105),(R u105 Z2226 105)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u10 Z677 10),Z5304,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1627 32),Z6410,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z7310,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5661,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6740,Z1828,Z1828⟩,⟨(R (R Z2652 u50 50) u51 51),Z7456,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z5671,Z971,Z971⟩,⟨Z1845,Z6747,Z1845,Z1845⟩,⟨Z2663,Z7463,Z2663,Z2663⟩⟩,⟨⟨Z287,Z4903,Z287,Z287⟩,⟨(R u85 Z1186 85),Z5868,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1978,Z6926,Z1978,Z1978⟩,⟨Z3006,(R Z7703 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z519,Z5132,Z519,Z519⟩,⟨(R u96 Z1444 96),Z6138,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2231 105),Z7073,(R u105 Z2231 105),(R u105 Z2231 105)⟩,Z3260⟩,⟨⟨(R Z718 u74 74),Z5330,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1643 96),Z6432,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z7322,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1015,Z5707,Z1015,Z1015⟩,⟨Z1867,Z6813,Z1867,Z1867⟩,⟨Z2734,Z7496,Z2734,Z2734⟩⟩,⟨⟨(R u5 Z304 5),Z4940,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1236 96),Z5974,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6960 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3049 u121 121),(R (R Z7737 u55 55) u119 119),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z557,Z5184,Z557,Z557⟩,⟨(R u85 Z1500 85),Z6262,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2279 112),(R Z7118 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3328⟩,⟨⟨Z749,Z5375,Z749,Z749⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u48 Z2467 48),Z7369,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3615⟩⟩,⟨⟨⟨Z178,Z4763,Z178,Z178⟩,⟨Z1037,Z5751,Z1037,Z1037⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6850,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2778,(R (R Z7553 u55 55) u119 119),Z2778,Z2778⟩⟩,⟨⟨Z346,Z5028,Z346,Z346⟩,⟨(R u122 Z1351 122),Z6030,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2076 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R (R Z7793 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R Z617 u74 74),Z5237,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z6312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R (R Z7141 u55 55) u119 119),Z2335,Z2335⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5453,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1760 u97 97),Z6612,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2487 112),Z7402,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4840,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u85 Z1122 85),Z5815,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1956,Z6887,Z1956,Z1956⟩,⟨(R u122 Z2984 122),Z7606,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z386,Z5072,Z386,Z386⟩,⟨(R Z1407 u89 89),Z6084,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u122 (R u105 Z2168 105) 122),(R (R Z7033 u55 55) u119 119),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R Z3180 u58 58),(R (R Z7851 u55 55) u119 119),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨(R u32 Z1582 32),Z6366,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z7293,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z926,Z5565,Z926,Z926⟩,⟨Z1809,Z6718,Z1809,Z1809⟩,⟨(R u113 Z2605 113),(R Z7436 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z983 u81 81),Z5684,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1850,Z6778,Z1850,Z1850⟩,⟨Z2672,(R (R Z7475 u55 55) u119 119),Z2672,Z2672⟩⟩,⟨⟨Z291,Z4910,Z291,Z291⟩,⟨(R u32 Z1203 32),Z5872,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,Z6933,Z2010,Z2010⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7708 u55 55) u89 89) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5142,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z7080,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z724,Z5342,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6444,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R Z7344 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1019,Z5720,Z1019,Z1019⟩,⟨Z1871,(R Z6831 u89 89),Z1871,Z1871⟩,⟨Z2748,(R (R (R Z7518 u55 55) u89 89) u119 119),Z2748,Z2748⟩⟩,⟨⟨(R u5 Z314 5),Z4956,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1244 96),Z5990,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z6965,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3078 u58 58),Z7746,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z562,Z5191,Z562,Z562⟩,⟨(R u85 Z1512 85),Z6276,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2286 112),(R Z7123 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3337⟩,⟨⟨Z767,Z5389,Z767,Z767⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6552,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7375,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩⟩,⟨⟨⟨Z182,Z4773,Z182,Z182⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5765,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1930,Z6858,Z1930,Z1930⟩,⟨(R Z2782 u117 117),(R (R Z7563 u55 55) u119 119),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z350 u69 69),Z5058,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1372,Z6044,Z1372,Z1372⟩,⟨(R u105 Z2122 105),Z7007,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3125,Z7806,Z3125,Z3125⟩⟩,⟨⟨Z622,Z5253,Z622,Z622⟩,⟨(R u96 Z1557 96),Z6326,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,(R (R Z7148 u55 55) u119 119),Z2341,Z2341⟩,Z3418⟩,⟨⟨Z883,Z5501,Z883,Z883⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z7407 u55 55) u119 119),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4854,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u85 Z1128 85),Z5827,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1960,Z6892,Z1960,Z1960⟩,⟨(R u122 Z2989 122),Z7618,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R u65 Z443 65),Z5087,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1411,Z6098,Z1411,Z1411⟩,⟨Z2207,(R Z7057 u89 89),Z2207,Z2207⟩,(R u122 Z3189 122)⟩,⟨⟨(R Z665 u69 69),Z5284,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1602 96),Z6382,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z7298,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩,⟨⟨(R Z932 u81 81),Z5592,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z6727 u55 55) u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2626 u119 119),(R Z7442 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),Z5695,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1854,Z6787,Z1854,Z1854⟩,⟨Z2676,Z7481,Z2676,Z2676⟩⟩,⟨⟨(R Z295 u69 69),Z4920,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1215 32),Z5954,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,Z6940,Z2021,Z2021⟩,⟨Z3033,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3033,Z3033⟩⟩,⟨⟨Z542,Z5146,Z542,Z542⟩,⟨(R u96 Z1458 96),Z6238,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z7086,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z738,Z5360,Z738,Z738⟩,⟨(R u96 Z1651 96),(R Z6502 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7349 u55 55) u89 89) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3553⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,⟨Z1024,Z5738,Z1024,Z1024⟩,⟨Z1879,(R Z6837 u89 89),Z1879,Z1879⟩,⟨(R Z2755 u50 50),Z7531,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z331,Z4992,Z331,Z331⟩,⟨(R (R Z1275 u9 9) u17 17),Z5998,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),(R Z6984 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3093 122),(R (R Z7765 u55 55) u119 119),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u10 Z567 10),Z5198,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1522 32),Z6288,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2326 105),Z7128,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3352⟩,⟨⟨Z773,Z5404,Z773,Z773⟩,⟨Z1750,Z6578,Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R (R Z7388 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩⟩,⟨⟨⟨Z186,Z4780,Z186,Z186⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5785,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1943,Z6869,Z1943,Z1943⟩,⟨Z2840,(R (R (R Z7584 u55 55) u89 89) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z357,Z5063,Z357,Z357⟩,⟨Z1376,(R Z6058 u89 89),Z1376,Z1376⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R Z7012 u55 55) u119 119),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7814 u55 55) u119 119),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u5 Z632 5),Z5260,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1561 96),(R (R Z6336 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R Z7159 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3428⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5524,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6676 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7413,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3760⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4863,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1133,Z5837,Z1133,Z1133⟩,⟨Z1969,Z6899,Z1969,Z1969⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z7629 u55 55) u119 119),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R u10 Z472 10),Z5104,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1419 32),Z6109,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2219 105),Z7063,(R u105 Z2219 105),(R u105 Z2219 105)⟩,(R u122 Z3202 122)⟩,⟨⟨(R Z670 u69 69),Z5293,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),Z6398,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z7305,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩,⟨⟨Z941,Z5649,Z941,Z941⟩,⟨Z1820,(R Z6737 u89 89),Z1820,Z1820⟩,⟨Z2647,(R (R Z7449 u55 55) u119 119),Z2647,Z2647⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3869,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z5701,Z999,Z999⟩,⟨Z1859,(R (R Z6802 u55 55) u119 119),Z1859,Z1859⟩,⟨Z2680,(R Z7490 u89 89),Z2680,Z2680⟩⟩,⟨⟨Z299,Z4926,Z299,Z299⟩,⟨(R u32 Z1221 32),Z5959,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2027 u119 119),(R Z6948 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3045,(R Z7726 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z548,Z5164,Z548,Z548⟩,⟨Z1479,(R Z6250 u89 89),Z1479,Z1479⟩,⟨(R u112 Z2269 112),Z7094,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3318⟩,⟨⟨Z743,Z5369,Z743,Z743⟩,⟨(R u96 Z1655 96),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R Z7358 u55 55) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4752,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1030,Z5745,Z1030,Z1030⟩,⟨Z1899,Z6843,Z1899,Z1899⟩,⟨Z2774,Z7540,Z2774,Z2774⟩⟩,⟨⟨Z336,Z5012,Z336,Z336⟩,⟨Z1307,(R (R Z6014 u55 55) u119 119),Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6990 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3108,Z7782,Z3108,Z3108⟩⟩,⟨⟨Z599,Z5225,Z599,Z599⟩,⟨(R u32 Z1533 32),Z6298,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z7135,Z2330,Z2330⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5414,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,(R (R Z6588 u55 55) u119 119),Z1755,Z1755⟩,⟨(R u112 Z2482 112),Z7397,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3647⟩⟩,⟨⟨⟨Z190,Z4812,Z190,Z190⟩,⟨Z1114,Z5809,Z1114,Z1114⟩,⟨Z1951,(R (R Z6880 u55 55) u119 119),Z1951,Z1951⟩,⟨(R Z2887 u119 119),(R (R Z7593 u55 55) u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z378,Z5068,Z378,Z378⟩,⟨Z1395,Z6066,Z1395,Z1395⟩,⟨(R u10 Z2154 10),(R (R Z7023 u55 55) u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7839 u55 55) u119 119),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z647,Z5264,Z647,Z647⟩,⟨(R u32 Z1576 32),Z6350,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z7165,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3437⟩,⟨⟨Z921,Z5547,Z921,Z921⟩,⟨Z1799,(R (R Z6698 u55 55) u119 119),Z1799,Z1799⟩,⟨(R u122 (R u113 Z2557 113) 122),(R (R Z7419 u55 55) u119 119),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3764⟩⟩,⟨⟨⟨Z267,Z4879,Z267,Z267⟩,⟨(R (R Z1172 u21 21) u55 55),Z5859,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1974,Z6919,Z1974,Z1974⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5122,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1430 32),Z6114,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2227 105),Z7068,(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3234⟩,⟨⟨(R u10 Z678 10),Z5305,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1628 32),Z6412,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),(R (R Z7316 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3503⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5662,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1830,Z6742,Z1830,Z1830⟩,⟨Z2659,(R (R Z7457 u55 55) u119 119),Z2659,Z2659⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z5674,Z972,Z972⟩,⟨Z1846,(R Z6768 u89 89),Z1846,Z1846⟩,⟨Z2664,(R (R Z7464 u55 55) u119 119),Z2664,Z2664⟩⟩,⟨⟨Z288,Z4904,Z288,Z288⟩,⟨(R u85 Z1188 85),Z5869,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1990,(R (R Z6928 u55 55) u119 119),Z1990,Z1990⟩,⟨Z3009,(R Z7704 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z522,Z5133,Z522,Z522⟩,⟨(R u96 Z1445 96),Z6148,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z7076,Z2232,Z2232⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z720 u74 74),Z5332,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),(R (R Z6434 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z7326,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,Z5712,Z1016,Z1016⟩,⟨Z1868,(R (R Z6814 u55 55) u119 119),Z1868,Z1868⟩,⟨Z2736,(R (R Z7497 u55 55) u119 119),Z2736,Z2736⟩⟩,⟨⟨Z308,Z4942,Z308,Z308⟩,⟨(R u96 Z1238 96),Z5978,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6961,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,Z7740,Z3052,Z3052⟩⟩,⟨⟨Z559,Z5185,Z559,Z559⟩,⟨(R u85 Z1501 85),Z6264,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2280 112),(R Z7119 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3331⟩,⟨⟨Z761,Z5376,Z761,Z761⟩,⟨Z1723,Z6536,Z1723,Z1723⟩,⟨(R u48 Z2471 48),Z7371,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩⟩,⟨⟨⟨Z179,Z4767,Z179,Z179⟩,⟨Z1040,Z5752,Z1040,Z1040⟩,⟨Z1924,Z6854,Z1924,Z1924⟩,⟨Z2779,Z7556,Z2779,Z2779⟩⟩,⟨⟨(R Z347 u69 69),Z5053,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6038,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2110 105),Z7003,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3119,Z7796,Z3119,Z3119⟩⟩,⟨⟨Z618,Z5241,Z618,Z618⟩,⟨(R u96 Z1548 96),Z6314,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2338 105),Z7144,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5459,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u97 97),(R (R Z6614 u55 55) u119 119),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7403,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4843,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u85 Z1125 85),Z5816,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1957,Z6888,Z1957,Z1957⟩,⟨(R u122 Z2985 122),Z7607,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z403,Z5077,Z403,Z403⟩,⟨(R Z1408 u89 89),(R (R Z6086 u55 55) u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z7036,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,(R Z3181 u58 58)⟩,⟨⟨Z656,Z5272,Z656,Z656⟩,⟨(R u96 Z1599 96),Z6370,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z7294,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z928,Z5581,Z928,Z928⟩,⟨(R Z1812 u97 97),(R Z6720 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2615 113),(R Z7438 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z984 u81 81),Z5686,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1851,Z6780,Z1851,Z1851⟩,⟨Z2673,Z7477,Z2673,Z2673⟩⟩,⟨⟨Z292,Z4911,Z292,Z292⟩,⟨(R u32 Z1209 32),Z5875,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R Z6935 u89 89),Z2014,Z2014⟩,⟨Z3030,(R Z7710 u89 89),Z3030,Z3030⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5143,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z6164,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z7081,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z735,Z5353,Z735,Z735⟩,⟨(R u96 Z1648 96),Z6446,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z7345 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3533⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨Z1021,Z5724,Z1021,Z1021⟩,⟨Z1873,(R Z6833 u89 89),Z1873,Z1873⟩,⟨Z2749,(R Z7521 u89 89),Z2749,Z2749⟩⟩,⟨⟨(R u5 Z315 5),Z4979,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1245 96),Z5992,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6966,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z3080 122),Z7754,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z563,Z5192,Z563,Z563⟩,⟨(R Z1515 u89 89),(R (R Z6278 u55 55) u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3339⟩,⟨⟨Z768,Z5391,Z768,Z768⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6554 u55 55) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7383,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩⟩,⟨⟨⟨Z183,Z4774,Z183,Z183⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5775,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1931,(R (R Z6859 u55 55) u119 119),Z1931,Z1931⟩,⟨(R Z2783 u117 117),Z7566,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z352 u69 69),Z5060,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1373,Z6046,Z1373,Z1373⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z7008,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3130 u57 57),Z7807,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u5 Z626 5),Z5257,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1558 96),Z6328,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z7150,Z2345,Z2345⟩,Z3420⟩,⟨⟨Z894,Z5505,Z894,Z894⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6658 u55 55) u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7409,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4860,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u85 Z1129 85),Z5832,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1962,Z6893,Z1962,Z1962⟩,⟨(R u122 Z2990 122),(R (R Z7619 u55 55) u119 119),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5091,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1412 u89 89),Z6100,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2209,Z7058,Z2209,Z2209⟩,(R u122 Z3190 122)⟩,⟨⟨(R Z666 u69 69),Z5288,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1603 96),Z6384,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z7301,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩,⟨⟨(R Z933 u81 81),Z5597,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1817 u97 97),Z6729,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2628,(R Z7443 u89 89),Z2628,Z2628⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3864,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z989,Z5696,Z989,Z989⟩,⟨Z1856,(R (R Z6789 u55 55) u119 119),Z1856,Z1856⟩,⟨Z2677,Z7482,Z2677,Z2677⟩⟩,⟨⟨(R Z296 u69 69),Z4921,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1216 32),Z5956,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2024 u119 119),(R (R Z6942 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3035,(R Z7721 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z544,Z5147,Z544,Z544⟩,⟨Z1466,Z6240,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z7087,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z739,Z5362,Z739,Z739⟩,⟨(R u96 Z1652 96),(R Z6510 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R Z7352 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4741,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1025,Z5742,Z1025,Z1025⟩,⟨(R u5 Z1881 5),(R Z6838 u89 89),(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨(R Z2757 u50 50),Z7533,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z332,Z4996,Z332,Z332⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6006,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6986 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3103,Z7770,Z3103,Z3103⟩⟩,⟨⟨(R u10 Z568 10),Z5203,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1523 32),Z6290,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2327 105),Z7129,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3355⟩,⟨⟨Z774,Z5405,Z774,Z774⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,⟨(R u112 Z2479 112),Z7390,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩⟩,⟨⟨⟨Z187,Z4787,Z187,Z187⟩,⟨Z1095,Z5787,Z1095,Z1095⟩,⟨Z1946,Z6873,Z1946,Z1946⟩,⟨(R Z2864 u55 55),Z7589,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z359,Z5064,Z359,Z359⟩,⟨Z1377,(R Z6060 u89 89),Z1377,Z1377⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z7014,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7817,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u5 Z633 5),Z5261,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1573 32),Z6342,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z7161,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3430⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5526,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6684,Z1796,Z1796⟩,⟨(R u113 Z2554 113),Z7414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩⟩,⟨⟨⟨Z261,Z4865,Z261,Z261⟩,⟨Z1138,Z5849,Z1138,Z1138⟩,⟨Z1971,Z6900,Z1971,Z1971⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7689 u89 89),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R u10 Z475 10),Z5105,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1420 32),Z6110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,(R (R Z7064 u55 55) u119 119),Z2223,Z2223⟩,Z3208⟩,⟨⟨Z671,Z5298,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6406 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z7306,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5652,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1821,Z6738,Z1821,Z1821⟩,⟨Z2648,Z7451,Z2648,Z2648⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3870,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,Z5702,Z1005,Z1005⟩,⟨Z1860,Z6805,Z1860,Z1860⟩,⟨(R u49 Z2686 49),Z7491,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z300,Z4927,Z300,Z300⟩,⟨(R u96 Z1229 96),Z5960,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2028 u119 119),Z6953,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3046 u121 121),(R (R (R Z7728 u55 55) u89 89) u119 119),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z550,Z5171,Z550,Z550⟩,⟨Z1482,(R Z6252 u89 89),Z1482,Z1482⟩,⟨(R u112 Z2273 112),Z7099,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3320⟩,⟨⟨Z745,Z5370,Z745,Z745⟩,⟨(R u96 Z1656 96),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),Z7362,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3589⟩⟩,⟨⟨⟨Z173,Z4756,Z173,Z173⟩,⟨Z1031,Z5746,Z1031,Z1031⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6844 u55 55) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2775,Z7541,Z2775,Z2775⟩⟩,⟨⟨Z343,Z5014,Z343,Z343⟩,⟨Z1312,(R (R Z6016 u55 55) u119 119),Z1312,Z1312⟩,⟨(R u112 Z2071 112),(R Z6991 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3109,(R (R Z7783 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R Z612 u74 74),Z5230,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z6300,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2332 105),Z7136,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5415,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,Z6598,Z1756,Z1756⟩,⟨(R u112 Z2483 112),Z7398,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3649⟩⟩,⟨⟨⟨Z191,Z4816,Z191,Z191⟩,⟨(R Z1116 u21 21),Z5810,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1953,Z6883,Z1953,Z1953⟩,⟨(R Z2890 u119 119),Z7596,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z379,Z5069,Z379,Z379⟩,⟨Z1403,Z6070,Z1403,Z1403⟩,⟨(R u105 Z2164 105),Z7025,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7842,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z648,Z5265,Z648,Z648⟩,⟨(R u32 Z1578 32),(R Z6358 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z7166,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z922,Z5548,Z922,Z922⟩,⟨Z1800,(R (R Z6700 u55 55) u119 119),Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z7421,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩⟩,⟨⟨⟨Z284,Z4880,Z284,Z284⟩,⟨(R u85 Z1175 85),Z5861,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1975,(R Z6921 u89 89),Z1975,Z1975⟩,⟨(R u122 Z2998 122),(R Z7695 u89 89),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5127,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1431 32),(R Z6126 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2228 105),Z7069,(R u105 Z2228 105),(R u105 Z2228 105)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u10 Z689 10),Z5306,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u32 Z1629 32),Z6414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z7318,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3505⟩,⟨⟨Z967,Z5666,Z967,Z967⟩,⟨Z1832,Z6743,Z1832,Z1832⟩,⟨Z2660,Z7459,Z2660,Z2660⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3854,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z980,Z5679,Z980,Z980⟩,⟨Z1847,Z6771,Z1847,Z1847⟩,⟨Z2670,Z7466,Z2670,Z2670⟩⟩,⟨⟨Z289,Z4905,Z289,Z289⟩,⟨Z1191,Z5870,Z1191,Z1191⟩,⟨Z2004,Z6930,Z2004,Z2004⟩,⟨Z3018,(R Z7706 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z531,Z5137,Z531,Z531⟩,⟨(R u96 Z1446 96),(R (R Z6154 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,Z7077,Z2235,Z2235⟩,(R Z3262 u119 119)⟩,⟨⟨Z721,Z5336,Z721,Z721⟩,⟨(R u96 Z1645 96),(R (R Z6436 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z7328 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,Z5713,Z1017,Z1017⟩,⟨Z1869,(R Z6829 u89 89),Z1869,Z1869⟩,⟨Z2737,(R Z7514 u89 89),Z2737,Z2737⟩⟩,⟨⟨Z309,Z4943,Z309,Z309⟩,⟨(R u96 Z1241 96),(R Z5986 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z6962,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3075 u58 58),Z7742,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z560,Z5186,Z560,Z560⟩,⟨(R u85 Z1506 85),Z6270,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2281 112),(R Z7120 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3333⟩,⟨⟨Z762,Z5380,Z762,Z762⟩,⟨(R (R Z1733 u33 33) u50 50),Z6546,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7372,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩⟩,⟨⟨⟨Z180,Z4768,Z180,Z180⟩,⟨Z1041,Z5760,Z1041,Z1041⟩,⟨Z1925,Z6855,Z1925,Z1925⟩,⟨Z2780,(R (R Z7557 u55 55) u119 119),Z2780,Z2780⟩⟩,⟨⟨(R Z348 u69 69),Z5056,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1360,Z6040,Z1360,Z1360⟩,⟨(R u105 Z2113 105),Z7004,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3120,Z7803,Z3120,Z3120⟩⟩,⟨⟨(R u5 Z620 5),Z5242,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1549 96),Z6318,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2339 105),Z7146,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3413⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5476,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u97 97),(R (R Z6616 u55 55) u119 119),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2506 113),Z7405,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4848,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u85 Z1126 85),Z5824,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1958,(R Z6890 u89 89),Z1958,Z1958⟩,⟨(R u122 Z2986 122),(R (R Z7608 u55 55) u119 119),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z404,Z5078,Z404,Z404⟩,⟨(R Z1409 u89 89),(R (R Z6088 u55 55) u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2189,Z7053,Z2189,Z2189⟩,Z3182⟩,⟨⟨Z660,Z5274,Z660,Z660⟩,⟨(R u96 Z1600 96),Z6378,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7296 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3462⟩,⟨⟨(R Z930 u81 81),Z5583,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1813 u97 97),Z6722,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2616 113),(R Z7439 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z985 u81 81),Z5692,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1852,Z6783,Z1852,Z1852⟩,⟨Z2674,Z7478,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4915,Z293,Z293⟩,⟨(R u32 Z1210 32),Z5879,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,Z6936,Z2016,Z2016⟩,⟨Z3031,(R Z7711 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z539,Z5144,Z539,Z539⟩,⟨(R u96 Z1456 96),Z6166,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z7082,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z736,Z5357,Z736,Z736⟩,⟨(R u96 Z1649 96),(R Z6494 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R Z7347 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3534⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨Z1022,Z5726,Z1022,Z1022⟩,⟨Z1874,(R Z6834 u89 89),Z1874,Z1874⟩,⟨Z2750,Z7523,Z2750,Z2750⟩⟩,⟨⟨(R u5 Z316 5),Z4981,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1247 96),Z5994,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z3081 122),(R (R Z7755 u55 55) u119 119),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z564,Z5196,Z564,Z564⟩,⟨(R u32 Z1520 32),(R (R Z6280 u55 55) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z7126 u89 89),Z2295,Z2295⟩,Z3341⟩,⟨⟨Z771,Z5393,Z771,Z771⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6556 u55 55) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z7384 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩⟩,⟨⟨⟨Z184,Z4778,Z184,Z184⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5776,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,Z6861,Z1934,Z1934⟩,⟨(R Z2784 u117 117),(R Z7580 u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z353,Z5061,Z353,Z353⟩,⟨Z1374,Z6048,Z1374,Z1374⟩,⟨(R u105 (R Z2131 u97 97) 105),Z7010,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3141,(R (R Z7808 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u5 Z627 5),Z5258,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1559 96),Z6330,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z7151,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5508,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6660 u55 55) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),Z7410,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩,⟨⟨⟨Z247,Z4861,Z247,Z247⟩,⟨(R u85 Z1130 85),Z5834,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1963,Z6895,Z1963,Z1963⟩,⟨(R u122 Z2991 122),(R (R Z7623 u55 55) u119 119),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5097,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1413,Z6106,Z1413,Z1413⟩,⟨(R u105 Z2217 105),Z7060,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R u122 Z3191 122)⟩,⟨⟨(R Z668 u69 69),Z5289,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z7302,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩,⟨⟨(R Z934 u81 81),Z5603,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z6733,Z1818,Z1818⟩,⟨Z2645,Z7447,Z2645,Z2645⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5697,Z992,Z992⟩,⟨Z1857,Z6791,Z1857,Z1857⟩,⟨Z2678,(R (R Z7484 u55 55) u119 119),Z2678,Z2678⟩⟩,⟨⟨(R Z297 u69 69),Z4924,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1218 32),Z5957,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z6944,Z2025,Z2025⟩,⟨Z3042,(R Z7722 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z545,Z5152,Z545,Z545⟩,⟨Z1472,Z6242,Z1472,Z1472⟩,⟨(R u48 Z2260 48),Z7089,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z740,Z5363,Z740,Z740⟩,⟨(R u96 Z1653 96),(R Z6512 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z7356,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4745,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1027,Z5743,Z1027,Z1027⟩,⟨(R u5 Z1887 5),Z6840,(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨(R Z2759 u50 50),(R (R Z7535 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z333,Z5001,Z333,Z333⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6008,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6987 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R (R Z7772 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z574,Z5211,Z574,Z574⟩,⟨(R u32 Z1531 32),Z6294,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2328 105),Z7131,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3357⟩,⟨⟨Z775,Z5407,Z775,Z775⟩,⟨Z1752,Z6584,Z1752,Z1752⟩,⟨(R u112 Z2480 112),(R (R Z7393 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩⟩,⟨⟨⟨Z188,Z4789,Z188,Z188⟩,⟨Z1108,Z5788,Z1108,Z1108⟩,⟨Z1948,(R (R Z6874 u55 55) u119 119),Z1948,Z1948⟩,⟨(R Z2865 u55 55),Z7591,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z374,Z5066,Z374,Z374⟩,⟨Z1380,Z6062,Z1380,Z1380⟩,⟨Z2136,Z7015,Z2136,Z2136⟩,⟨(R Z3154 u121 121),(R (R Z7833 u55 55) u119 119),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z634,Z5262,Z634,Z634⟩,⟨(R u32 Z1574 32),Z6343,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z7162,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3433⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5537,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z6686,Z1797,Z1797⟩,⟨(R u113 Z2555 113),Z7417,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩⟩,⟨⟨⟨Z262,Z4866,Z262,Z262⟩,⟨Z1147,Z5852,Z1147,Z1147⟩,⟨Z1972,Z6917,Z1972,Z1972⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7691 u89 89),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R u10 Z478 10),Z5116,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1425 32),Z6111,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,Z7066,Z2224,Z2224⟩,Z3224⟩,⟨⟨(R u10 Z676 10),Z5303,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1608 96),(R Z6408 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z7309 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3498⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5658,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6739,Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),Z7455,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,Z5704,Z1008,Z1008⟩,⟨Z1865,(R Z6807 u89 89),Z1865,Z1865⟩,⟨(R u49 Z2687 49),Z7492,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u5 Z302 5),Z4931,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1232 96),Z5966,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2029 u119 119),(R (R Z6955 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3047 u121 121),(R (R (R Z7729 u55 55) u89 89) u119 119),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z554,Z5173,Z554,Z554⟩,⟨Z1485,Z6254,Z1485,Z1485⟩,⟨(R u112 Z2274 112),Z7101,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨Z746,Z5372,Z746,Z746⟩,⟨(R u96 Z1657 96),(R Z6526 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R (R Z7366 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3613⟩⟩,⟨⟨⟨Z174,Z4757,Z174,Z174⟩,⟨Z1035,Z5747,Z1035,Z1035⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6847,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2776,(R (R Z7542 u55 55) u119 119),Z2776,Z2776⟩⟩,⟨⟨Z344,Z5015,Z344,Z344⟩,⟨(R u10 Z1315 10),Z6024,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2073 112),Z6992,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3113,Z7786,Z3113,Z3113⟩⟩,⟨⟨(R Z614 u74 74),Z5235,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1535 32),(R Z6306 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2333 105),Z7137,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5416,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1758,Z6606,Z1758,Z1758⟩,⟨(R u112 Z2484 112),(R Z7400 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3651⟩⟩,⟨⟨⟨Z192,Z4828,Z192,Z192⟩,⟨(R Z1119 u21 21),Z5811,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1954,Z6885,Z1954,Z1954⟩,⟨(R Z2891 u119 119),Z7599,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z380,Z5070,Z380,Z380⟩,⟨Z1404,Z6078,Z1404,Z1404⟩,⟨(R u122 (R u105 Z2165 105) 122),Z7026,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3158,(R (R Z7845 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z650,Z5266,Z650,Z650⟩,⟨(R u32 Z1580 32),(R Z6360 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z923,Z5562,Z923,Z923⟩,⟨Z1801,Z6713,Z1801,Z1801⟩,⟨(R u113 Z2603 113),(R Z7434 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩⟩,⟨⟨⟨Z285,Z4882,Z285,Z285⟩,⟨(R u85 Z1177 85),Z5862,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1976,Z6922,Z1976,Z1976⟩,⟨Z2999,(R Z7697 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z512,Z5128,Z512,Z512⟩,⟨(R u32 Z1432 32),Z6130,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2229 105),(R Z7071 u89 89),(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R Z3236 u55 55)⟩,⟨⟨Z695,Z5309,Z695,Z695⟩,⟨(R u32 Z1633 32),Z6418,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z7319,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩,⟨⟨Z968,Z5668,Z968,Z968⟩,⟨Z1834,(R (R Z6744 u55 55) u119 119),Z1834,Z1834⟩,⟨Z2661,Z7460,Z2661,Z2661⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30596 ok30596)
