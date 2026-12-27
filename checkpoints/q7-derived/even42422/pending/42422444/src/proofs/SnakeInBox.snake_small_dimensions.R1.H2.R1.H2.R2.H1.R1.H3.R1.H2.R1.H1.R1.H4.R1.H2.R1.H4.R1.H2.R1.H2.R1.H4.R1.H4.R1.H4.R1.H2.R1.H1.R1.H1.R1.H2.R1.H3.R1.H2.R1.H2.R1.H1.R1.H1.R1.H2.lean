import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25449 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 9297942723055982067736) (lf 1204359) (lf 1204359)) (node (lf 11363716799950966136882) (lf 8855401025763917086774) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164807) (lf 1107963581577674760) (lf 135804116164807) (lf 135804116164807)) (lf 14020102025499227619388)) (node (node (lf 1269907) (lf 7600815248872875294748) (lf 1269907) (lf 1269907)) (node (lf 12685107373) (lf 9298140915524447191126) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 6051225687487578062860) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 1302559) (lf 7527109338470707314718) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 891801246435426318) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 747687700647411734) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 128105521160359) (lf 9371846801737359360040) (lf 128105521160359) (lf 128105521160359)) (node (lf 122609439662223) (lf 1107976778603741222) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298276040563618513076) (lf 107763145932836) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8043681215233716191248))) (node (node (node (lf 4899151881) (lf 7600896311467144855576) (lf 4899151881) (lf 4899151881)) (node (lf 135802505322663) (lf 9298059835337991585850) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 90163309215752) (lf 16711885015) (lf 16711885015)) (lf 1056893)) (node (node (lf 116560313417874) (lf 9371765730346996776988) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341879) (lf 134151224172660) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 9224110704167666089996) (lf 14967070927) (lf 14967070927)) (lf 3195187)) (node (node (lf 999903581619609742) (lf 8043699237328807100446) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 118211393151111) (lf 115459526115350) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803273) (lf 13288128534) (lf 136905372803273) (lf 136905372803273)) (lf 3375473)) (node (node (lf 11068316686594672459788) (lf 9150485875051465343020) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448465) (lf 13154656324) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 137449960325156) (lf 140204444672183) (lf 140204444672183)) (lf 7895909108658213191704))) (node (node (node (lf 112160656195725) (lf 9150512885654113337368) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639129) (lf 9372080998813587701818) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694811) (lf 127550328553480) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 32437673631771) (lf 9371900838335818137628) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 127554154201096) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 107761535320076) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 125906229502117) (lf 6715398561528040243240) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485861384) (lf 10805788698) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369609389) (lf 7231871359099246788634) (lf 15369609389) (lf 15369609389)) (lf 3187075)) (node (node (lf 12819226791) (lf 9371873826633658515502) (lf 12819226791) (lf 12819226791)) (node (lf 981902380739747986) (lf 1157559258746617938) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528306077785) (lf 13153894450) (lf 66528306077785) (lf 66528306077785)) (lf 9150296712871999160344))) (node (node (node (lf 113810124955783) (lf 7379409283991684235292) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845873339) (lf 9372026965513663807564) (lf 16845873339) (lf 16845873339)) (node (lf 6241869909) (lf 1108000964973576200) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 981871590655615122) (lf 7822176178857304195102) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548449) (lf 747686058225090572) (lf 1548449) (lf 1548449)) (node (lf 1892581) (lf 9224110705267177717774) (lf 1892581) (lf 1892581)) (lf 3375437)) (node (node (lf 100617059360903) (lf 7896026211044618059816) (lf 100617059360903) (lf 100617059360903)) (node (lf 181426532859982) (lf 1157559255659610148) (lf 181426532859982) (lf 181426532859982)) (node (lf 16846315731) (lf 7305658340891777351716) (lf 16846315731) (lf 16846315731)) (lf 7895891089861657165840)) (node (node (lf 11879702673) (lf 9372062981116543303732) (lf 11879702673) (lf 11879702673)) (node (lf 16443416787) (lf 747674506507681800) (lf 16443416787) (lf 16443416787)) (node (lf 68727731871803) (lf 127556503011396) (lf 68727731871803) (lf 68727731871803)) (lf 9297915701458217795608)))) (node (node (node (node (lf 565257) (lf 7600869289869380583448) (lf 565257) (lf 565257)) (node (lf 12685058213) (lf 9150566945342316298294) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101254) (lf 107756703105032) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16980599029)) (node (node (lf 12147957907) (lf 9297915703657241051164) (lf 12147957907) (lf 12147957907)) (node (lf 12685058205) (lf 9372062999808240975958) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 7748326142271943819276) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 34636696870927) (lf 8855274911780210950174) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358554316997) (lf 1157559254183215118) (lf 125358554316997) (lf 125358554316997)) (node (lf 1108013067185733798) (lf 1044925280483049494) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3490145)) (node (node (lf 8560118009301034123428) (lf 7896161319033439420456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122059751022734) (lf 141301337702450) (lf 122059751022734) (lf 122059751022734)) (node (lf 2023543) (lf 7748524313849688014884) (lf 2023543) (lf 2023543)) (lf 9371873810140984098832))) (node (node (node (lf 1155085) (lf 7600959361861928157208) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311014) (lf 8043735281518988918842) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 1107975676205760520) (lf 14564368537) (lf 14564368537)) (lf 2105597)) (node (node (lf 47832447000599) (lf 8043618171436002656284) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 141296773742600) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 7748380185467472363532) (lf 14967038111) (lf 14967038111)) (lf 3391797)) (node (node (lf 270361) (lf 8043735266125826129950) (lf 270361) (lf 270361)) (node (lf 1035945575462789254) (lf 2105366) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579048063176) (lf 16778215446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3482023)) (node (node (lf 11611185293) (lf 7600878309163263246382) (lf 11611185293) (lf 11611185293)) (node (lf 16174948553) (lf 1157560357318737988) (lf 16174948553) (lf 16174948553)) (node (lf 140204310323415) (lf 11140481062) (lf 140204310323415) (lf 140204310323415)) (lf 6346391613663047041048))) (node (node (node (lf 918828892453732493) (lf 9371900836136794882072) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 9371873840927309676616) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 891820483057057800) (lf 121510733439131) (lf 121510733439131)) (lf 3260687)) (node (node (lf 1270046982769180699) (lf 9298140883638609985564) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1056829) (lf 134151224066056) (lf 1056829) (lf 1056829)) (node (lf 1826977) (lf 108861046964236) (lf 1826977) (lf 1826977)) (lf 3260743)) (node (node (lf 125356406571173) (lf 9150368779262130241576) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906181) (lf 1157560354500165658) (lf 128107668906181) (lf 128107668906181)) (node (lf 131956697825452) (lf 7748515301152875118618) (lf 131956697825452) (lf 131956697825452)) (lf 3391869)) (node (node (lf 855780697969049742) (lf 9371765743541136310324) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 17248878696) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 14093533234) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 6420223625954293252120))) (node (node (node (lf 927837191354310790) (lf 7895918118056491204636) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1548349) (lf 9150548944137946316878) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 16509747208) (lf 6241820749) (lf 6241820749)) (lf 3473689)) (node (node (lf 33537051025421) (lf 6862963501421172195358) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 891801246301208588) (lf 2105529) (lf 2105529)) (node (lf 1908965) (lf 1125977980355887118) (lf 1908965) (lf 1908965)) (lf 3162451)) (node (node (lf 1035923583082487942) (lf 9371765736944066543656) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027432133) (lf 1157562554194542628) (lf 14027432133) (lf 14027432133)) (node (lf 68727597867061) (lf 9002758795676143108132) (lf 68727597867061) (lf 68727597867061)) (lf 6862900443329807499280)) (node (node (lf 16174686377) (lf 9297996782744185028662) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406084) (lf 945832893064773640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13946306040904549089338) (lf 115462009143366) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7600833261072361553944)))) (node (node (node (node (lf 11208351879) (lf 7600878297068635340824) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796951) (lf 9372026953419035902006) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401625) (lf 135247849242632) (lf 5973401625) (lf 5973401625)) (lf 115457138711704186634616894)) (node (node (lf 14295670931) (lf 9297933718055750565916) (lf 14295670931) (lf 14295670931)) (node (lf 16980091037) (lf 9298276025712291807322) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 6125057699778824273932) (lf 6376087583) (lf 6376087583)) (lf 3375405)) (node (node (lf 52228882882575) (lf 7527172388865490616350) (lf 52228882882575) (lf 52228882882575)) (node (lf 179226167279687) (lf 91270269943830) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129453998121) (lf 11140382742) (lf 62129453998121) (lf 62129453998121)) (lf 3195235)) (node (node (lf 12483674284) (lf 9371927866530652176424) (lf 12483674284) (lf 12483674284)) (node (lf 5436465169) (lf 141303619682354) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 9224263839749136498724) (lf 69826975031351) (lf 69826975031351)) (lf 9372080975723843518480))) (node (node (node (lf 42333143965709) (lf 8855337958876459368472) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 8855419042361449857082) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 1044926379994693640) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 1252047979033067543) (lf 9371783744745506291740) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292335) (lf 141298384551944) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 882782497342373900) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 1319065) (lf 9298140884738121613342) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 137449758998550) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052578913616040) (lf 7305649328194964455450) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3252619)) (node (node (lf 97318390243469) (lf 7600959373956556062766) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823237144659) (lf 17248600134) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372063017957968363734) (lf 9076680881059448520742) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 6862900447727854010392))) (node (node (node (lf 43433863553039) (lf 9372026936926361485336) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 9371909869724328706120) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 1098986069003108360) (lf 138003407855771) (lf 138003407855771)) (lf 3440913)) (node (node (lf 102815008792731) (lf 6346436652957855711262) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 137449758998536) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 882783596853772302) (lf 1810593) (lf 1810593)) (lf 3457353)) (node (node (lf 161631296618535) (lf 7822230227550390878248) (lf 161631296618535) (lf 161631296618535)) (node (lf 1044953874766045382) (lf 882795697723179044) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13577380161131920359472) (lf 115459056353306) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506557)) (node (node (lf 7583703087) (lf 8043681235024925491252) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262509879364) (lf 17248977012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445854497302812229816) (lf 1126034055449444402) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7379454317788934766616))) (node (node (node (lf 44531361898505) (lf 9297870667660967264284) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107771) (lf 9372026966613175435342) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 7231763265011608305676) (lf 6241755165) (lf 6241755165)) (lf 3244315)) (node (node (lf 10478164998020239958042) (lf 7379481342685233922078) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 10805673996) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2007269) (lf 9002893891570336563214) (lf 2007269) (lf 2007269)) (lf 3293523)) (node (node (lf 22542605918217) (lf 7896044225443127574568) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931085) (lf 1157532867514368038) (lf 13758931085) (lf 13758931085)) (node (lf 139104664576213) (lf 891802890870865956) (lf 139104664576213) (lf 139104664576213)) (lf 8043492064049366286352)) (node (node (lf 168229171789875) (lf 8855337975369133785142) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 78066802081800) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 127557442535506) (lf 140204578660539) (lf 140204578660539)) (lf 6862972505321892069400)))) (node (node (node (node (lf 1677860873) (lf 9150404799263056248856) (lf 1677860873) (lf 1677860873)) (node (lf 65424633258007) (lf 7822320309438543102010) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973286937) (lf 882790193923571720) (lf 5973286937) (lf 5973286937)) (lf 1153061709118423230)) (node (node (lf 14295670941) (lf 6863008536317934354460) (lf 14295670941) (lf 14295670941)) (node (lf 4228341791) (lf 9372081032898448162936) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 7748371178268217606156) (lf 8523604047) (lf 8523604047)) (lf 3506477)) (node (node (lf 855771900802187406) (lf 8043681222930297585694) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 113812943986823) (lf 107762944606230) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 891820483057057814) (lf 136905372803303) (lf 136905372803303)) (lf 3342691)) (node (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1157533969039278148) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538391) (lf 127554355527716) (lf 136905775538391) (lf 136905775538391)) (lf 6715317487938654404632))) (node (node (node (lf 112710479126669) (lf 7600977376260437671960) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639529) (lf 9298239979323086733370) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 1125991174495322120) (lf 6376087579) (lf 6376087579)) (lf 3416479)) (node (node (lf 84628054252200188107210760) (lf 9371846795140289593372) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 108862456250376) (lf 17114325167) (lf 17114325167)) (node (lf 1056861) (lf 1107962482066341900) (lf 1056861) (lf 1056861)) (lf 3473729)) (node (node (lf 1315079681447624741) (lf 9372080983420424912926) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259986953) (lf 882794047985975322) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 9002749782979330211866) (lf 16980517037) (lf 16980517037)) (lf 3424633)) (node (node (lf 11142112670088899641358) (lf 9150485876150976970798) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 133605092925651) (lf 1157560357452955718) (lf 133605092925651) (lf 133605092925651)) (node (lf 9372063017957162926262) (lf 134151559610406) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7822131139562495524888))) (node (node (node (lf 87420906365063) (lf 6346391615862070296604) (lf 87420906365063) (lf 87420906365063)) (node (lf 67624193450011) (lf 9298276015816687157320) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967399051418) (lf 13288128520) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3211543)) (node (node (lf 120409073885339) (lf 6862945487022662680606) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 1157509776025010188) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 7305649321597894688782) (lf 2105553) (lf 2105553)) (lf 3244363)) (node (node (lf 96218610196615) (lf 9371756729744811786280) (lf 96218610196615) (lf 96218610196615)) (node (lf 7181393997) (lf 1157540563961659428) (lf 7181393997) (lf 7181393997)) (node (lf 16846332147) (lf 135250265948186) (lf 16846332147) (lf 16846332147)) (lf 3473791)) (node (node (lf 7583703081) (lf 9150512901047276126260) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785989) (lf 639588113840177160) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 9224263857341322543172) (lf 69827377979483) (lf 69827377979483)) (lf 7895963151853741735960))) (node (node (node (lf 82209907429036952849072136) (lf 6641584557038233780252) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 9371927890719907987540) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 747674506507763724) (lf 16980353243) (lf 16980353243)) (lf 3375389)) (node (node (lf 14832345243) (lf 6863008537417445982238) (lf 14832345243) (lf 14832345243)) (node (lf 5704884293) (lf 1157560353560641548) (lf 5704884293) (lf 5704884293)) (node (lf 16443547813) (lf 747682203089190934) (lf 16443547813) (lf 16443547813)) (lf 3539285)) (node (node (lf 57727112224777) (lf 7600959370658021179432) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 1157552658723962918) (lf 5436465223) (lf 5436465223)) (node (lf 136905641205941) (lf 1098968476816916516) (lf 136905641205941) (lf 136905641205941)) (lf 7896026197850478526480)) (node (node (lf 64325255864371) (lf 9150512902146787754038) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 882783596853706760) (lf 65426780905495) (lf 65426780905495)) (lf 1144052860663316666) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 1196166) (lf 9371729699350954491928) (lf 1196166) (lf 1196166)) (node (lf 11363716799950966136868) (lf 9150548930943806783542) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798002144061571270) (lf 1125977980355592200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658288700)) (node (node (lf 1728659) (lf 7895963154052764991516) (lf 1728659) (lf 1728659)) (node (lf 12685107357) (lf 9371927891819419615318) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 6125012663782550487052) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 17044242358287) (lf 7600896314765679738910) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391109) (lf 1157540562485264398) (lf 116561924391109) (lf 116561924391109)) (node (lf 16577781959) (lf 90163309215766) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 128104984289445) (lf 7822347321140702724136) (lf 128104984289445) (lf 128104984289445)) (node (lf 122059751022790) (lf 1157560355305472038) (lf 122059751022790) (lf 122059751022790)) (node (lf 9298276040563618382004) (lf 9002893903664964468772) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9371846788543219826704))) (node (node (node (lf 22541666230281) (lf 7896044216647034552344) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465954168998) (lf 9371846811632964010042) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384921) (lf 882795691481792520) (lf 14564384921) (lf 14564384921)) (lf 1056889)) (node (node (lf 116560313417880) (lf 7379535384781250838556) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228243487) (lf 137449759055994) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 747674507313201164) (lf 17114587355) (lf 17114587355)) (lf 3277107)) (node (node (lf 1318945) (lf 8855364983772758523934) (lf 1318945) (lf 1318945)) (node (lf 127008023044231) (lf 141301337702422) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803241) (lf 14093533206) (lf 136905372803241) (lf 136905372803241)) (lf 3408241)) (node (node (lf 11879686309) (lf 9372026947921477763116) (lf 11879686309) (lf 11879686309)) (node (lf 14027432137) (lf 17248583748) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440055) (lf 9224480012531250675748) (lf 136905775440055) (lf 136905775440055)) (lf 8043483061248158040088))) (node (node (node (lf 112161729937549) (lf 9298086838244058185752) (lf 112161729937549) (lf 112161729937549)) (node (lf 16711622839) (lf 9371864833728054919240) (lf 16711622839) (lf 16711622839)) (node (lf 8255135771) (lf 409608) (lf 8255135771) (lf 8255135771)) (lf 3383707)) (node (node (lf 50029859676187) (lf 8043744272225569259548) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 141302814277640) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 9002893890470824935436) (lf 1827033) (lf 1827033)) (lf 3293509)) (node (node (lf 98967590600869) (lf 7379481348182792060968) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455614661) (lf 17248239642) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980222125) (lf 91269800181786) (lf 16980222125) (lf 16980222125)) (lf 3219847)) (node (node (lf 11745419407) (lf 9372026949020989390894) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771796639890) (lf 1108000967859552338) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 113643749955258445950943320) (lf 1126007667169984562) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9297870665461944008728))) (node (node (node (lf 783713206245908614) (lf 7526983236581629083676) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16845889723) (lf 9372062994310682837068) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 15570108424) (lf 6241869901) (lf 6241869901)) (lf 3375385)) (node (node (lf 981886983952629915) (lf 7895963155152276619294) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 88520081686540) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 7231871352502177021966) (lf 1990885) (lf 1990885)) (lf 3391821)) (node (node (lf 127005875364007) (lf 8043600163634562908200) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1107975679092113444) (lf 1679437) (lf 1679437)) (node (lf 1126035163149394130) (lf 7748380198661611896868) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 5829873768000938803216)) (node (node (lf 16174686383) (lf 9372080995515052818484) (lf 16174686383) (lf 16174686383)) (node (lf 14564368581) (lf 76969169485832) (lf 14564368581) (lf 14564368581)) (node (lf 69827243630683) (lf 134153572876356) (lf 69827243630683) (lf 69827243630683)) (lf 9371702677753190219800)))) (node (node (node (node (lf 303117) (lf 7896017195049270280216) (lf 303117) (lf 303117)) (node (lf 16443154597) (lf 9298140897932261146678) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 108856348950536) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124)) (node (node (lf 14295441555) (lf 6862963500321660567580) (lf 14295441555) (lf 14295441555)) (node (lf 16980091061) (lf 9372081014206750490710) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 9002704739286475030540) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 141297579147286) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 11006148630) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 1044936280432255142) (lf 8043744278822639026216) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 999913480378695822) (lf 127554154201138) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511255) (lf 108862657576996) (lf 69827109511255) (lf 69827109511255)) (lf 9371900831738748370960))) (node (node (node (lf 1946296333) (lf 7822320290746845429784) (lf 1946296333) (lf 1946296333)) (node (lf 1515577) (lf 8043744288718243676218) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 91262820859912) (lf 16711885001) (lf 16711885001)) (lf 2105593)) (node (node (lf 47832447049751) (lf 8855274910680699322396) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 10804707336) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 91268860657676) (lf 17114587343) (lf 17114587343)) (lf 3424565)) (node (node (lf 270353) (lf 8043744273325080887326) (lf 270353) (lf 270353)) (node (lf 1035945575865442438) (lf 141303619682326) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052579048063144) (lf 1126035154961088534) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506545)) (node (node (lf 1417381) (lf 7896026214343152943150) (lf 1417381) (lf 1417381)) (node (lf 14027399313) (lf 1157540566243360838) (lf 14027399313) (lf 14027399313)) (node (lf 140204310323383) (lf 1125991174495420454) (lf 140204310323383) (lf 140204310323383)) (lf 6420178589958019465240))) (node (node (node (lf 1171471) (lf 8043744270026546003992) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 9150539933640156676168) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 945863679390810120) (lf 138003676356819) (lf 138003676356819)) (lf 3293455)) (node (node (lf 1270064574955225115) (lf 9371927859933582409756) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 466993) (lf 141303619682312) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 9002902897670079692812) (lf 1810649) (lf 1810649)) (lf 3293511)) (node (node (lf 1368103) (lf 6715425583125804515368) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 747687708901818404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 138554572898476) (lf 107762474844186) (lf 138554572898476) (lf 138554572898476)) (lf 3416479)) (node (node (lf 3288719405) (lf 8043618184630142189620) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158341) (lf 1157559260223012968) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 1126027458379579442) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6641584554839210524696))) (node (node (node (lf 1187857) (lf 8043492070646436053020) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 9298122896727891165262) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 16778215432) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 51129237069837) (lf 7379472335485979164702) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 945844441829752844) (lf 1450145) (lf 1450145)) (node (lf 16443580645) (lf 7748515294555805351950) (lf 16443580645) (lf 16443580645)) (lf 3195219)) (node (node (lf 1035927981128999046) (lf 7379535391378320605224) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724033677) (lf 91270270042150) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528305913909) (lf 9076545771971115532324) (lf 66528305913909) (lf 66528305913909)) (lf 7379409277394614468624)) (node (node (lf 32439284441139) (lf 7822320307239519846454) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1044912086343319560) (lf 1761367) (lf 1761367)) (node (lf 140204713140467) (lf 134153707094086) (lf 140204713140467) (lf 140204713140467)) (lf 7895981166252251250712)))) (node (node (node (node (lf 13355835527) (lf 7822239225953552613400) (lf 13355835527) (lf 13355835527)) (node (lf 34638307680279) (lf 9298276005921082507318) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901717) (lf 738675003700232200) (lf 8120901717) (lf 8120901717)) (lf 14093889002893577273406)) (node (node (lf 12147990681) (lf 8043564128240474112028) (lf 12147990681) (lf 12147990681)) (node (lf 1564735) (lf 9372063002007264231514) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 738667308058443788) (lf 6376054863) (lf 6376054863)) (lf 3391789)) (node (node (lf 86441664369572614550798350) (lf 7600959365160463040542) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167328839) (lf 141298384551958) (lf 179226167328839) (lf 179226167328839)) (node (lf 66527500509225) (lf 107756703334422) (lf 66527500509225) (lf 66527500509225)) (lf 3228003)) (node (node (lf 1425580) (lf 9372026945722454507560) (lf 1425580) (lf 1425580)) (node (lf 5436448785) (lf 135250735710258) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 115459727441956) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 5829873772398985314328))) (node (node (node (lf 42334217707533) (lf 9150485864056349065240) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 9150566947541339553850) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 11140382728) (lf 51133398278171) (lf 51133398278171)) (lf 3285391)) (node (node (lf 1252047979033116695) (lf 7896107269240841109532) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292319) (lf 10804936712) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 891789696731332620) (lf 778329) (lf 778329)) (lf 3375425)) (node (node (lf 1319057) (lf 9371927861033094037534) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 738678859909857306) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007723) (lf 7748371185964799000602) (lf 1007723) (lf 1007723)) (lf 3309943)) (node (node (lf 103915460010125) (lf 7822320302841473335342) (lf 103915460010125) (lf 103915460010125)) (node (lf 185823505580115) (lf 1098987171535028294) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372063017957968363702) (lf 9224254833649393369126) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7379409281792660979736))) (node (node (node (lf 1215997190170869775) (lf 9372062965723380514840) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 33539064487963) (lf 9298140907827865796680) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967399051474) (lf 1107993268392067080) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3457297)) (node (node (lf 120407194837147) (lf 6420223629252828135454) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564861) (lf 725157614727577612) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 84671925010446) (lf 1777873) (lf 1777873)) (lf 3490121)) (node (node (lf 161631833489447) (lf 7896017203845363302440) (lf 161631833489447) (lf 161631833489447)) (node (lf 1044953874766045380) (lf 882795695575695396) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13577380161131920359472) (lf 127553684439066) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539325)) (node (node (lf 3288702993) (lf 9150485879449511854132) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262711230532) (lf 17248993398) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302006923448) (lf 1126035154961088562) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7527028270378879615000))) (node (node (node (lf 44531361882121) (lf 9371657643955939688476) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074925) (lf 9372062995410194464846) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 7305550241306580729868) (lf 8389369885) (lf 8389369885)) (lf 3277083)) (node (node (lf 10478164998020239958028) (lf 8043564129339985739806) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 17248124940) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 9076680867865308987406) (lf 1876165) (lf 1876165)) (lf 3342675)) (node (node (lf 57727112241189) (lf 8043618178033072422952) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738445) (lf 891803996489564198) (lf 14832738445) (lf 14832738445)) (node (lf 134706483601589) (lf 945846087204618276) (lf 134706483601589) (lf 134706483601589)) (lf 6715371526736136437776)) (node (node (lf 168229171806259) (lf 9150485880549023481910) (lf 168229171806259) (lf 168229171806259)) (node (lf 47834326425623) (lf 738668406630367240) (lf 47834326425623) (lf 47834326425623)) (node (lf 138005018534075) (lf 134154512400466) (lf 138005018534075) (lf 138005018534075)) (lf 7379481339386699038744)))) (node (node (node (node (lf 2751602697) (lf 9297978751853001097240) (lf 2751602697) (lf 2751602697)) (node (lf 65425170161687) (lf 7896107285733515526202) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901657) (lf 945840589646282760) (lf 8120901657) (lf 8120901657)) (lf 1153061708849987774)) (node (node (lf 98966516727954) (lf 7379517370382741323804) (lf 98966516727954) (lf 98966516727954)) (node (lf 8523341883) (lf 88520082333708) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 90169349013516) (lf 6375989279) (lf 6375989279)) (lf 3522861)) (node (node (lf 999887088878043278) (lf 9150485867354883948574) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 127008023060679) (lf 141300398063638) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 945863679390810134) (lf 132506789404841) (lf 132506789404841)) (lf 3309929)) (node (node (lf 11068316686594672459788) (lf 8043618180232095678508) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 945863684692525124) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538359) (lf 9003056033251550101540) (lf 136905775538359) (lf 136905775538359)) (lf 6862891440528599253016))) (node (node (node (lf 112711552868493) (lf 7822347312344609701912) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 9372026955618059157562) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195803) (lf 107756703334408) (lf 67626341195803) (lf 67626341195803)) (lf 3449251)) (node (node (lf 10330573028833030774792) (lf 8043699236229295472668) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 141300532297736) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 1125976880844259340) (lf 1056857) (lf 1056857)) (lf 3506497)) (node (node (lf 99517413531813) (lf 7379472340983537303592) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 1157532866709061658) (lf 57729259970569) (lf 57729259970569)) (node (lf 16174915757) (lf 9076536759274302636058) (lf 16174915757) (lf 16174915757)) (lf 3449251)) (node (node (lf 1360121175547961358) (lf 9371846805035894243374) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 133605361361107) (lf 1126008769299300422) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372058511608756486326) (lf 135251071254566) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7895918115857467949080))) (node (node (node (lf 96216999387271) (lf 6641539521041959993372) (lf 96216999387271) (lf 96216999387271)) (node (lf 67623924949019) (lf 9372062992111659581512) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126020867820241050) (lf 1098987168514752520) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227927)) (node (node (lf 102815008776339) (lf 7379454321087469649950) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105535) (lf 738678858970333196) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 7748371179367729233934) (lf 1712289) (lf 1712289)) (lf 3260747)) (node (node (lf 127005338443943) (lf 7379517376979811090472) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181393999) (lf 1044925284308811812) (lf 7181393999) (lf 7181393999)) (node (lf 16443662547) (lf 137449289236506) (lf 16443662547) (lf 16443662547)) (lf 3539327)) (node (node (lf 7583703057) (lf 9371873829932193398836) (lf 7583703057) (lf 7583703057)) (node (lf 14832804051) (lf 76967290437640) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979451) (lf 8560235113882099269700) (lf 69827377979451) (lf 69827377979451)) (lf 8043537104443686584344))) (node (node (node (lf 82209907429036952849055752) (lf 6715371533333206204444) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 9372026969911710318676) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 76969169567756) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 12684861581) (lf 7896026205547059920926) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857270853) (lf 1157562552583929868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15369543845) (lf 84665750994966) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 97318121824421) (lf 7822320299542938452008) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 11141390374) (lf 6375989319) (lf 6375989319)) (node (lf 136905641074869) (lf 1107975676205875236) (lf 136905641074869) (lf 136905641074869)) (lf 9371765723749927010320)) (node (node (lf 64325524299827) (lf 9150539923744552026166) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215052822) (lf 1044913185854963720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1135045111048782010) (lf 7895990173451506008088))))) (node (node (node (node (node (lf 106505) (lf 6715425574329711493144) (lf 106505) (lf 106505)) (node (lf 12416622757) (lf 9298122883533751631926) (lf 12416622757) (lf 12416622757)) (node (lf 999917878962176198) (lf 91262015422472) (lf 999917878962176198) (lf 999917878962176198)) (lf 14020102025499227422780)) (node (node (lf 14161240211) (lf 8043537106642709839900) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 9150666042126304673878) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 693631311784656908) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 34636696870935) (lf 7896044219945569435678) (lf 34636696870935) (lf 34636696870935)) (node (lf 125358017413317) (lf 1157552657113350158) (lf 125358017413317) (lf 125358017413317)) (node (lf 16577781927) (lf 882795691481792534) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 128105521160357) (lf 8855364989270316662824) (lf 128105521160357) (lf 128105521160357)) (node (lf 999913480378695822) (lf 107762944606258) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9298262528114529304756) (lf 9076680879959936892964) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8855364976076177129488))) (node (node (node (lf 40133852274697) (lf 8043618169236979400728) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974287311014) (lf 8043699252721969889338) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 11006148616) (lf 14564368585) (lf 14564368585)) (lf 1056881)) (node (node (lf 30238650343447) (lf 7527109337371195686940) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 88520081375240) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 7231871351402665394188) (lf 14967070879) (lf 14967070879)) (lf 3309875)) (node (node (lf 270367) (lf 9150512888952648220702) (lf 270367) (lf 270367)) (node (lf 1035945575865450695) (lf 141302814277654) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132506789159081) (lf 16375513110) (lf 132506789159081) (lf 132506789159081)) (lf 3441009)) (node (node (lf 1450157) (lf 9372062976718496792620) (lf 1450157) (lf 1450157)) (node (lf 16174948557) (lf 1098986072023400516) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 882796790993535014) (lf 136905775308983) (lf 136905775308983)) (lf 9371648634557661675544))) (node (node (node (lf 918828892453732493) (lf 9371873814539030609944) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622761) (lf 8855365006862502707272) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 135247849472008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211535)) (node (node (lf 50031738724379) (lf 8855419025868775440412) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 1318920) (lf 499769) (lf 499769)) (node (lf 1827025) (lf 9076680866765797359628) (lf 1827025) (lf 1827025)) (lf 3211591)) (node (node (lf 125355869667493) (lf 7600842277067709333544) (lf 125355869667493) (lf 125355869667493)) (node (lf 119310502125765) (lf 1098966830100152346) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554573095116) (lf 9076545766473557393434) (lf 138554573095116) (lf 138554573095116)) (lf 3277179)) (node (node (lf 12819226767) (lf 9372080992216517935150) (lf 12819226767) (lf 12819226767)) (node (lf 1089990970819895442) (lf 1157560358258262098) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 113643749955258445950943288) (lf 13288128562) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 9371657641756916432920))) (node (node (node (lf 927828394321764486) (lf 7600770212876601507868) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16845856923) (lf 9372081008709192351820) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1108013059601661960) (lf 8389369947) (lf 8389369947)) (lf 3408153)) (node (node (lf 981886983818403986) (lf 8043537107742221467678) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515697) (lf 882794047046451212) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 882783596854001678) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 819750800968704134) (lf 8855256902879259574312) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5167947789) (lf 1157560355171254308) (lf 5167947789) (lf 5167947789)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157)) (lf 6862891436130552741904)) (node (node (lf 11879686313) (lf 7379535399074901999670) (lf 11879686313) (lf 11879686313)) (node (lf 14832804037) (lf 882782497342062600) (lf 14832804037) (lf 14832804037)) (node (lf 69827243630651) (lf 135253084520516) (lf 69827243630651) (lf 69827243630651)) (lf 6420241640352802766872)))) (node (node (node (node (lf 565261) (lf 6863008534118911098904) (lf 565261) (lf 565261)) (node (lf 1098981675520925860) (lf 9371927874227233570870) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 127550328324104) (lf 5973401685) (lf 5973401685)) (lf 2089087)) (node (node (lf 12147990675) (lf 7379472334386467536924) (lf 12147990675) (lf 12147990675)) (node (lf 12684992669) (lf 9298239996915272777818) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 9076491715581447454732) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 52231030431771) (lf 9297996769550045495326) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 90170758299670) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642313) (lf 1098968476816801814) (lf 66528037642313) (lf 66528037642313)) (lf 3539297)) (node (node (lf 1044936280432255140) (lf 9150548923247225389096) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436465229) (lf 141302814277682) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 9002902910864219226148) (lf 69827109511223) (lf 69827109511223)) (lf 9372026932528314974224))) (node (node (node (lf 5167521805) (lf 7896107267041817853976) (lf 5167521805) (lf 5167521805)) (node (lf 3825655861) (lf 9298122885732774887482) (lf 3825655861) (lf 3825655861)) (node (lf 14564270233) (lf 882796790993436680) (lf 14564270233) (lf 14564270233)) (lf 2105585)) (node (node (lf 1252030385236410391) (lf 9150422815860589019164) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325087) (lf 17247158280) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 9076545758776975998988) (lf 14966972575) (lf 14966972575)) (lf 3359035)) (node (node (lf 1319071) (lf 8855419026968287068190) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 135250735710230) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 6125057707475405668378) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539313)) (node (node (lf 1548461) (lf 8043618181331607306286) (lf 1548461) (lf 1548461)) (node (lf 1728595) (lf 1044943976006484038) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 7748515307749944885286) (lf 140204310192311) (lf 140204310192311)) (lf 6641539518842936737816))) (node (node (node (lf 25840603766799) (lf 9150548914451132366872) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 9371900862525073948744) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 1044942872669356040) (lf 122610245066907) (lf 122610245066907)) (lf 3375377)) (node (node (lf 1270064576834289691) (lf 9372026939125384740892) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056825) (lf 135250735710216) (lf 1056825) (lf 1056825)) (node (lf 1810641) (lf 135249326424076) (lf 1810641) (lf 1810641)) (lf 3342663)) (node (node (lf 30239724216359) (lf 7379508369780556333096) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211819716) (lf 90170758414372) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 138553767592108) (lf 9076680874462378754074) (lf 138553767592108) (lf 138553767592108)) (lf 3441021)) (node (node (lf 3288719401) (lf 7822320306140008218676) (lf 3288719401) (lf 3288719401)) (node (lf 12544200349672429731908) (lf 1157560359734657128) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775554793) (lf 16509747250) (lf 136905775554793) (lf 136905775554793)) (lf 6715371531134182948888))) (node (node (node (lf 9346855575561) (lf 8855148809891132719132) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 9371909873022863589454) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 639588114377064460) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 10478020867438799962124) (lf 8043555122140730982430) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105521) (lf 1157540562351046668) (lf 2105521) (lf 2105521)) (node (lf 15638241477) (lf 8560172033800502018062) (lf 15638241477) (lf 15638241477)) (lf 3227987)) (node (node (lf 1035927981531652230) (lf 7600896320263237877800) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 141298384650278) (lf 14027432077) (lf 14027432077)) (node (lf 68727329169461) (lf 9224119724561060380708) (lf 68727329169461) (lf 68727329169461)) (lf 7526983229984559317008)) (node (node (lf 1378133375436881971) (lf 7896107283534492270646) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 48934106587159) (lf 9395339272) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067229371) (lf 135253218738246) (lf 139105067229371) (lf 139105067229371)) (lf 6641611576436974796824)))) (node (node (node (node (lf 13356032135) (lf 7896026202248525037592) (lf 13356032135) (lf 13356032135)) (node (lf 30239992635415) (lf 9372062982216054931510) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 747682203089190920) (lf 5973385241) (lf 5973385241)) (lf 14093889002893308837950)) (node (node (lf 14295474329) (lf 6862999529118679597084) (lf 14295474329) (lf 14295474329)) (node (lf 4228341815) (lf 9372063014101892137072) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 7231862344203410636812) (lf 8523604055) (lf 8523604055)) (lf 3440941)) (node (node (lf 86441664369572614550765582) (lf 7822320294045380313118) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 10804936726) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621357445551554600) (lf 409622) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260771)) (node (node (lf 1523884) (lf 9372062974519473537064) (lf 1523884) (lf 1523884)) (node (lf 7583965257) (lf 141303753916466) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 9076743930354720194596) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6198808653873847435288))) (node (node (node (lf 5167620109) (lf 9298059816646293913624) (lf 5167620109) (lf 5167620109)) (node (lf 8120639541) (lf 9298140900131284402234) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978075) (lf 1098969576328445960) (lf 67626206978075) (lf 67626206978075)) (lf 3318163)) (node (node (lf 1253401) (lf 8043681221830785957916) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 107762944606216) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 1044912086343630860) (lf 761945) (lf 761945)) (lf 3408193)) (node (node (lf 1351717) (lf 9372026940224896368670) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 738675009941438490) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980517093) (lf 8560027925209495666714) (lf 16980517093) (lf 16980517093)) (lf 3375481)) (node (node (lf 11611185293) (lf 7896107279136445759534) (lf 11611185293) (lf 11611185293)) (node (lf 185823505596499) (lf 1157559257941311558) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372063017957968232630) (lf 108862791794726) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7526983234382605828120))) (node (node (node (lf 1216014783430656015) (lf 9372080980121890029592) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624059232283) (lf 9371927884122838220872) (lf 67624059232283) (lf 67624059232283)) (node (lf 999920078253867162) (lf 1126007667169984520) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490065)) (node (node (lf 102814874558611) (lf 6641584558137745408030) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 725164211797442572) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 6125057700878335901710) (lf 2105561) (lf 2105561)) (lf 3162443)) (node (node (lf 161631833538599) (lf 8043591156435308150824) (lf 161631833538599) (lf 161631833538599)) (node (lf 6107553869) (lf 1157532867380150308) (lf 6107553869) (lf 6107553869)) (node (lf 1153054011328954544) (lf 9003056027753991962650) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3359103)) (node (node (lf 7583703085) (lf 9371846808334429126708) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 17249026170) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854496202495295672) (lf 108864805060676) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7600815246673852039192))) (node (node (node (lf 82209907356971112272592904) (lf 6346436651858344083484) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094074909) (lf 9372081009808703979598) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 78074720927756) (lf 14832853205) (lf 14832853205)) (lf 3293467)) (node (node (lf 10537361549) (lf 7379508364282998194206) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 1157559254048997388) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876133) (lf 134149948997646) (lf 1876133) (lf 1876133)) (lf 3391829)) (node (node (lf 57728185999399) (lf 9297996775047603634216) (lf 57728185999399) (lf 57728185999399)) (node (lf 990906280989720716) (lf 945847192018108454) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104933028053) (lf 1044925280483164196) (lf 139104933028053) (lf 139104933028053)) (lf 7895963147455695224848)) (node (node (lf 1482805) (lf 9371846809433940754486) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 747675606019325960) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663513306) (lf 135254024044626) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 7527055291976643887128)))) (node (node (node (node (lf 4899086345) (lf 9371765728147973521432) (lf 4899086345) (lf 4899086345)) (node (lf 65424633159703) (lf 8043681238323460374586) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 10334978056) (lf 14564384981) (lf 14564384981)) (lf 2105473)) (node (node (lf 116558702772370) (lf 7896026204447548293148) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228309039) (lf 141302814277665) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9002749775282748817420) (lf 8523603999) (lf 8523603999)) (lf 3359023)) (node (node (lf 999903581619609754) (lf 9298059819944828796958) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118210990497927) (lf 108862456250390) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 13153894422) (lf 128108608430249) (lf 128108608430249)) (lf 3342697)) (node (node (lf 1351112876781576204) (lf 7822320301741961707564) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448521) (lf 1044942876494856260) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672231) (lf 134151425392676) (lf 140204444672231) (lf 140204444672231)) (lf 7379400274593406222360))) (node (node (node (lf 112711552966797) (lf 7896134288639582126104) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 9298276008120105762874) (lf 12416639157) (lf 12416639157)) (node (lf 8255135827) (lf 108856349179912) (lf 8255135827) (lf 8255135827)) (lf 3482023)) (node (node (lf 118759605141657) (lf 8043708243428550230044) (lf 118759605141657) (lf 118759605141657)) (node (lf 9371806279240076607646) (lf 115459526115336) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056849) (lf 7748515293456293724172) (lf 1056849) (lf 1056849)) (lf 3522881)) (node (node (lf 125905692598437) (lf 7600833269868454576168) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877828) (lf 945840592800858138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980418765) (lf 9224110711864247484442) (lf 16980418765) (lf 16980418765)) (lf 3506553)) (node (node (lf 11879702695) (lf 8855364992568851546158) (lf 11879702695) (lf 11879702695)) (node (lf 133605361377491) (lf 1157552661676752978) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 137450094542886) (lf 66528440393833) (lf 66528440393833)) (lf 8043492068447412797464))) (node (node (node (lf 113809185431687) (lf 6715326497336932417564) (lf 113809185431687) (lf 113809185431687)) (node (lf 94905178124558541550665754) (lf 9372081006510169096264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 1107994367903711240) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277079)) (node (node (lf 120409073901723) (lf 7527028273677414498334) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 738667313360044044) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 90169483231246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293515)) (node (node (lf 100616656707719) (lf 7600878305864728363048) (lf 100616656707719) (lf 100616656707719)) (node (lf 181426532761676) (lf 1157552658589745188) (lf 181426532761676) (lf 181426532761676)) (node (lf 16846348531) (lf 747687701452734500) (lf 16846348531) (lf 16846348531)) (lf 5829855753602429288464)) (node (node (lf 11879702701) (lf 9371900851529957670964) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 693631310173929480) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732002907) (lf 115461874925636) (lf 68727732002907) (lf 68727732002907)) (lf 8855193843688383250456))) (node (node (node (lf 936845490254913678) (lf 6862945485923151052828) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107741) (lf 9372062998708729348180) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 882782497342144524) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 14832345229) (lf 8043600158137004769310) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 141296773808142) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 10334978070) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 101716168335525) (lf 9150485872852442087464) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302181903) (lf 17248337958) (lf 5302181903) (lf 5302181903)) (node (lf 139104664330421) (lf 7305793448880598712356) (lf 139104664330421) (lf 139104664330421)) (lf 8043618164838932889616)) (node (node (lf 64324987412517) (lf 9371900852629469298742) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 9529573384) (lf 119311441748167) (lf 119311441748167)) (lf 1144052310303523002) (lf 8043564126041450856472))))) (node (node (node (node (node (lf 303113) (lf 7379508360984463310872) (lf 303113) (lf 303113)) (node (lf 16443187381) (lf 9371909859828724056118) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101266) (lf 3355623432) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 14020102025498824769596)) (node (node (lf 10537345171) (lf 9150341751067296202780) (lf 10537345171) (lf 10537345171)) (node (lf 12685058221) (lf 9372026971011221946454) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 7231817308207136849932) (lf 16980353181) (lf 16980353181)) (lf 3309861)) (node (node (lf 52228882915351) (lf 8043618172535514284062) (lf 52228882915351) (lf 52228882915351)) (node (lf 125358554284229) (lf 17248141326) (lf 125358554284229) (lf 125358554284229)) (node (lf 15503777959) (lf 891802890870751254) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 828759099802173604) (lf 9150512894450206359592) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114363102445710) (lf 108862456250418) (lf 114363102445710) (lf 114363102445710)) (node (lf 9298276040562678857908) (lf 9224254832549881741348) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 9150512881256066826256))) (node (node (node (lf 40134926082057) (lf 7527172385566955733016) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682408119) (lf 8043708259921224646714) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885013) (lf 1098968476816801800) (lf 16711885013) (lf 16711885013)) (lf 2105599)) (node (node (lf 47830836387863) (lf 7600896313666168111132) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 141296639508488) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 7305658327697637818380) (lf 14967038159) (lf 14967038159)) (lf 3326259)) (node (node (lf 270365) (lf 9371873817837565493278) (lf 270365) (lf 270365)) (node (lf 1035941177416278150) (lf 1318934) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835670185) (lf 16509747222) (lf 136904835670185) (lf 136904835670185)) (lf 3457393)) (node (node (lf 12684992677) (lf 7379508373079091216430) (lf 12684992677) (lf 12684992677)) (node (lf 14027432081) (lf 1157559257807093828) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 945847186716246054) (lf 135805995245751) (lf 135805995245751)) (lf 6198817661073102192664))) (node (node (node (lf 112161730035853) (lf 7896161310237346398232) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 9150512912042392404040) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139091) (lf 137447141163016) (lf 138003542139091) (lf 138003542139091)) (lf 3244303)) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 2105352) (lf 499761) (lf 499761)) (node (lf 2105567) (lf 9224254819355742208012) (lf 2105567) (lf 2105567)) (lf 3227975)) (node (node (lf 125356406538405) (lf 7895990182247599030312) (lf 125356406538405) (lf 125356406538405)) (node (lf 128106595147973) (lf 1157559254988521498) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554573095084) (lf 10335174682) (lf 138554573095084) (lf 138554573095084)) (lf 3375485)) (node (node (lf 105015105872015) (lf 7379517383576880857140) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089990970954113170) (lf 1126015366369067090) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643749955258445950812216) (lf 1126008766681628722) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6346436649659320827928))) (node (node (node (lf 927837191354318991) (lf 7822131141761518780444) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126004373065261210) (lf 8043744299713359953998) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 16375513096) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 1286173) (lf 9150341752166807830558) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 1157532865769537548) (lf 1515681) (lf 1515681)) (node (lf 16242229476) (lf 9529868302) (lf 16242229476) (lf 16242229476)) (lf 3490125)) (node (node (lf 1035927981531660455) (lf 9150404808059149271080) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12249052440094493409292) (lf 1125990077601628196) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867093) (lf 91270471270436) (lf 68727597867093) (lf 68727597867093)) (lf 8043483056850111528976)) (node (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 16443416773) (lf 891789696731021320) (lf 16443416773) (lf 16443416773)) (node (lf 69827243499579) (lf 137452107808836) (lf 69827243499579) (lf 69827243499579)) (lf 7379472332187444281368)))) (node (node (node (node (lf 565285) (lf 7379517368183718068248) (lf 565285) (lf 565285)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 180232) (lf 8120901719) (lf 8120901719)) (lf 69827243728959)) (node (node (lf 14295474323) (lf 8043555121041219354652) (lf 14295474323) (lf 14295474323)) (node (lf 16980091053) (lf 9372026973210245202010) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 9224065668171392303116) (lf 8523604059) (lf 8523604059)) (lf 3326247)) (node (node (lf 34636696838159) (lf 9371783745845017919518) (lf 34636696838159) (lf 34636696838159)) (node (lf 179225630408775) (lf 141298250317846) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642281) (lf 882796790993436694) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 12550791341) (lf 9298140890235679752232) (lf 12550791341) (lf 12550791341)) (node (lf 7583965263) (lf 2105394) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 9076689887159191650340) (lf 66528440148023) (lf 66528440148023)) (lf 9372062961325334003728))) (node (node (node (lf 24740957921293) (lf 8043681219631762702360) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 9371909862027747311674) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 945847186716147720) (lf 16711884953) (lf 16711884953)) (lf 3219847)) (node (node (lf 1252047977422454807) (lf 9297996768450533867548) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 17114325179) (lf 90170758299656) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 9224119711366920847372) (lf 17114587295) (lf 17114587295)) (lf 3506491)) (node (node (lf 1319069) (lf 9150566932148176764958) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 141303753916438) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579047833768) (lf 7231862351899992031258) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211639)) (node (node (lf 1417357) (lf 7527172397661583638574) (lf 1417357) (lf 1417357)) (node (lf 50033618231379) (lf 1157552660871446598) (lf 50033618231379) (lf 50033618231379)) (node (lf 135805189939383) (lf 107763280150566) (lf 135805189939383) (lf 135805189939383)) (lf 6715326495137909162008))) (node (node (node (lf 43432789811215) (lf 9371909843336049639448) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 9150548940839411433544) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356763) (lf 13153894408) (lf 138003676356763) (lf 138003676356763)) (lf 3408145)) (node (node (lf 87421711769747) (lf 9372062967922403770396) (lf 87421711769747) (lf 87421711769747)) (node (lf 1056817) (lf 141303753916424) (lf 1056817) (lf 1056817)) (node (lf 2105565) (lf 137448349712396) (lf 2105565) (lf 2105565)) (lf 3408201)) (node (node (lf 1324087980348211239) (lf 7600869298665473605672) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874296258756) (lf 882795691481792545) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1657395039200477232) (lf 108861986488346) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3473789)) (node (node (lf 3288719377) (lf 7896107282434980642868) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230546) (lf 1157562558757945448) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775554745) (lf 16778215474) (lf 136905775554745) (lf 136905775554745)) (lf 6862945483724127797272))) (node (node (node (lf 26939175854089) (lf 9150296715071022415900) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124061) (lf 9150666037728258162766) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 6051171644292049518604) (lf 8389369933) (lf 8389369933)) (lf 3195163)) (node (node (lf 10478164982626875817996) (lf 6862972508620426952734) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105505) (lf 1157552656979132428) (lf 2105505) (lf 2105505)) (node (lf 15638241445) (lf 107761669537806) (lf 15638241445) (lf 15638241445)) (lf 3277139)) (node (node (lf 1384489) (lf 7822257249148155150376) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 882796797234806822) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641320629) (lf 882795691481907236) (lf 136905641320629) (lf 136905641320629)) (lf 7895918111459421437968)) (node (node (lf 168228903354419) (lf 8043681236124437119030) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641470487) (lf 1098955282677071880) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067032763) (lf 137452242026566) (lf 139105067032763) (lf 139105067032763)) (lf 6715398552731947221016)))) (node (node (node (node (lf 108862792384647) (lf 8043600154838469885976) (lf 108862792384647) (lf 108862792384647)) (node (lf 65424633258023) (lf 9372080996614564446262) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 84665750994952) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230)) (node (node (lf 14295670937) (lf 8043591149838238384156) (lf 14295670937) (lf 14295670937)) (node (lf 4228341807) (lf 9372081028500401651824) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 7305649320498383061004) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 122608365592731) (lf 7896107270340352737310) (lf 122608365592731) (lf 122608365592731)) (node (lf 127007486189767) (lf 17247387670) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843598065704) (lf 137447141163030) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309923)) (node (node (lf 1523886) (lf 9372080988917983051816) (lf 1523886) (lf 1523886)) (node (lf 5436416017) (lf 891820489163980868) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672243) (lf 9224317882944665042980) (lf 140204444672243) (lf 140204444672243)) (lf 6420169582758764707864))) (node (node (node (lf 95118293082253) (lf 9371846792941266337816) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825541145) (lf 9371927876426256826426) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 1107976775717404680) (lf 6376087635) (lf 6376087635)) (lf 3350935)) (node (node (lf 10330573028833030774806) (lf 9150485866255372320796) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 141300398063624) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 9395650572) (lf 761937) (lf 761937)) (lf 3440961)) (node (node (lf 3557105701) (lf 9372062969021915398174) (lf 3557105701) (lf 3557105701)) (node (lf 57730333745223) (lf 1157515274522755098) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980517069) (lf 90170288537626) (lf 16980517069) (lf 16980517069)) (lf 3408249)) (node (node (lf 1433647) (lf 8043681231726390607918) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 1107994370789785670) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 115459861659686) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7600770210677578252312))) (node (node (node (lf 1216014783430770703) (lf 6198817663272125448220) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 34638576115739) (lf 9372026963314640552008) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675162) (lf 1044943972181000200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522833)) (node (node (lf 120407060603027) (lf 6715371534432717832222) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564849) (lf 693631317086257164) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 7231862345302922264590) (lf 1777825) (lf 1777825)) (lf 3195211)) (node (node (lf 100617059377319) (lf 9150395800859894513704) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181295693) (lf 945846092506480676) (lf 7181295693) (lf 7181295693)) (node (lf 16577896691) (lf 134150754304026) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 3288670225) (lf 9371864822732938641460) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 1157562559697469558) (lf 14564368595) (lf 14564368595)) (node (lf 2056315) (lf 9076689904751377694788) (lf 2056315) (lf 2056315)) (lf 7822176175558769311768))) (node (node (node (lf 82209907429036952849072140) (lf 6420223628153316507676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 9371909876321398472788) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 738667307118805004) (lf 14832853197) (lf 14832853197)) (lf 3326235)) (node (node (lf 12684861595) (lf 8043591150937750011934) (lf 12684861595) (lf 12684861595)) (node (lf 5704851525) (lf 1107974028415385612) (lf 5704851525) (lf 5704851525)) (node (lf 16443547845) (lf 738675003700232214) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 57727112241161) (lf 9371783751342576058408) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1044926383820439590) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 11006263332) (lf 139104933028021) (lf 139104933028021)) (lf 7379517363785671557136)) (node (node (lf 31339638579237) (lf 7896134305132256542774) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907479) (lf 78068681129992) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052860663513274) (lf 137453047332946) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 7600842268271616311320)))) (node (node (node (node (lf 2751668233) (lf 7379535382582227583000) (lf 2751668233) (lf 2751668233)) (node (lf 135802102669479) (lf 9150485882748046737466) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 747687700647411720) (lf 14564384969) (lf 14564384969)) (lf 1056895)) (node (node (lf 116560313385106) (lf 8043600157037493141532) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228309023) (lf 141303619682337) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 9076536751577721241612) (lf 14967070935) (lf 14967070935)) (lf 3457327)) (node (node (lf 8191210140627843104910) (lf 9371846796239801221150) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007083520135) (lf 141300532297750) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 1107993268392067094) (lf 128108474212521) (lf 128108474212521)) (lf 3285391)) (node (node (lf 1351112876580175884) (lf 7896107278036934131756) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 16174948559) (lf 1157552660737228868) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 135250937036836) (lf 140204444672215) (lf 140204444672215)) (lf 7600761203478323494936))) (node (node (node (lf 94568470151309) (lf 8043708241229526974488) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639145) (lf 9372062984415078187066) (lf 12416639145) (lf 12416639145)) (node (lf 6107586587) (lf 115454224252936) (lf 6107586587) (lf 6107586587)) (lf 3514795)) (node (node (lf 1269787) (lf 8043735265026314502172) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 141301337702408) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 8560172032700990390284) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 125906229469349) (lf 6641611585233067819048) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 1157552657918656538) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980418733) (lf 747682203894595610) (lf 16980418733) (lf 16980418733)) (lf 3539321)) (node (node (lf 11879702671) (lf 9150512897748741242926) (lf 11879702671) (lf 11879702671)) (node (lf 1089990970954121427) (lf 17248698450) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440393785) (lf 945863679390810162) (lf 66528440393785) (lf 66528440393785)) (lf 8855148807692109463576))) (node (node (node (lf 96217938911367) (lf 6862900449926877265948) (lf 96217938911367) (lf 96217938911367)) (node (lf 11585104751533025091610) (lf 9371900864724097204300) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 14093533192) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 837756402579759250) (lf 7600815249972386922526) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548465) (lf 1157515273583230988) (lf 1548465) (lf 1548465)) (node (lf 2900074) (lf 9076536752677232869390) (lf 2900074) (lf 2900074)) (lf 3342667)) (node (node (lf 127004935774343) (lf 7822239234749645635624) (lf 127004935774343) (lf 127004935774343)) (node (lf 181426532859980) (lf 17248321572) (lf 181426532859980) (lf 181426532859980)) (node (lf 16577880275) (lf 7231871364596804927524) (lf 16577880275) (lf 16577880275)) (lf 6715299469142098378768)) (node (node (lf 11879702697) (lf 9372026952319524274228) (lf 11879702697) (lf 11879702697)) (node (lf 14295916741) (lf 738667307118723080) (lf 14295916741) (lf 14295916741)) (node (lf 68727732002875) (lf 9002956971651933814852) (lf 68727732002875) (lf 68727732002875)) (lf 9150341748868272947224))) (node (node (node (lf 936845490254913676) (lf 7379454319987958022172) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 9395421196) (lf 16980353237) (lf 16980353237)) (lf 3473693)) (node (node (lf 8117414157133615939724) (lf 7379535385880762466334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840344261) (lf 1157532865903755278) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1107970178647539734) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 128104447402149) (lf 9298059825442386935848) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858267791) (lf 1157559255793827878) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513108) (lf 7748515306650433257508) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7600959357463881646096)) (node (node (lf 11363464596172608782372) (lf 8043744286519220420662) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609976631495) (lf 1098956382188716040) (lf 122609976631495) (lf 122609976631495)) (lf 14020102025499227619420) (lf 9150368770466037219352))))))
set_option maxRecDepth 524288 in
private def p25449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32940c78166851f39a432e80e70206007400c801b00de01c40958009000a001c74a828f05ae32fc04587a70f663b043d48ec31d8f09e404887b908da3b1a760cec1027632847668c909d83040c0458ec10f653b3613181c1032d3b063d6827501ce020c05184251d6e331c6528c9502fe04f41a783530a0e1334273855907d13ade17e87b508e203cc33f863d0dca0d9a65fc007000a0024095807100de006c00c801d0cba39a474a828f05b60b5c16981031d661e9c3d98eb701ce026c04e8cbf192a330e1f3820c997f10943d4813f04163b040bf85d50f823b2c661834f06a632fc00a8507099a0e742de83e9065610046624ecb84f20bf43da8ec988e23b1a760cca51d82062a75bc0191d2a040c00d8007000a00240958071003a39a475987a701ce3adc09d8c95013a0f9c7524eb780323a540818007000a00240958071003600747348eb301ce026a759c0e71cf6102c214842d085e108c05088db122e245448d846d0c463adc47582791d653ade09d8c95060e1504181428f81ce040c75b808b0f4e1ecc14787a904f239fc16f8ec305161f0c2398ec781e63b1633f863d0d2e066a761cebb192a063405183011d830bf429285489d77052427d84ef09f2020c051842506a613341f44e7f84f21ecc0cd86970c7a19fc079846d08e211cc3dc87b50f860bf43148c9515ca39fc652428f81161ecc0738eb50f5a09d475d8ebd051e1f0c310847301e61a0431f87510c0615942b685690f721f042128ebf8a4e175275eceb51d76079417881ab15b53aee3d686290c562b9c3e187c1014615a41f38af49d6f039c74d87a71d6e1ea413c87b301ce0274212819b0d2e18f433f80f308e21ed41d182fd192a0d4c0bf8ca49d7313ec0a44eb781363ad60f2828702762b7e56f8adb05e13a6e0738e7b1d36102c214842d085e108c4758917122a246c13c846d0c463ace079867b0cfa18e431d87030dee0fb41e644b984ea12e2758c2a9032d3abe1d180a3084a0bf41a6835309fe3ab628f84e6811739ec0458089085a09d447a4eab826239ec26a82f0811739ec044808b085a10bc47a8915123608d4236856b01e6080c33e873b0d553aa62ae84e69d4f15642734e95817e012c0968119017e3a440628e949d4b04ec143820c9d471e9c750c24501353a7e137822b048e092c12088d511ae12e60f58295097207fa74ec4e909cd3a6e0988e7b09aa10a421680a111b63a6614381e505e13a5e27a81489d2b0b64025811b056e130c25284ad1cf61ff4028883e9d2704b408c4e9185b2012c08d82ad056e130c2568e7b1d1f208402887f09d1b236412587b09d171a04168863f0d7525fe3f08e7d12fd3a2600a80029d0f08140be81469d0b23c473e87aa9d07141c0b64e81885239ea73fc17b05e139f6098842d017939ee09880bc9cf314142818e77802e000a4fdc9fb0d1132de36c86ec8cbb39a400d8019020619740028cb69ceb09f473643ef8e62191a1f6c3ef07da12fa739c083000539c6281832a8c2b187c24c86149cdf187c30a4e6d8c4211cc16880f30d6a1d2c33d4e6b8c4a1b6e2a882d10e4e1ca435c465d842a1972339c3df078918ce06686730c661b6c1b0465d815a1974319868b02a539a6073806b035e00fa733c1a9007d1c4638884de9ccb140c2db44b98d521aac31c863b0d6a19f416884b901e5398e0a780ad1cc31a2c72fc71f0cb938d62af8e349cbb1bfc36546378c6e1a3a72dc68f0626396631b86cc9caf18bc36283129cab040c06680570cde19163a186449c6738cc0aa4e2d842e38b47114b1f87ea2c7a718ce310d89283e316862b0a22144c5074e538626393e1da8e1b8d8a27ee3a186ea8db31cc436c46358c52189c70d85f90bea094427184e50ab215742b086348de306a40a4463582960b6c1748225171e2efc5e88bd3042e07cc35086a50c5e18d439786f113f6393c728c3f51651393e5df8bd30c5a18ac31484d5098e164c1d885bd0ace2f245028529068e100a4fdcbbf17a218ac31384d5099e0fa45d183cb076227ec2c589fc9c8718b43148e429c37133c2638e1b08a939362868bc89c9707c471c83b29c931bfc37847158e2a137a723c4df07661c5638a86ef8e3e1bba722c18f0a8d390e0d585469c83137c34487430e2138fe1da81f31c731bc437f86a49c37052c31486270ac217dc1288e1b09ce38d45c78e391c7b085c7124e399c6638e271dc7430d4138e627a84e916be2f240b981529c6f085c70ac4df1c2a07ca71ac62b0c4e0ba416d82230b65386e2b08e1a9c671a24718c62f0d4207ca0f6c21503d938be270862d0c56136426a84ff069a14c2716c1551c5737ec35041ed9c4e07b2714c1ef1c4f1a84317868902a5389610a8b2e9c47085c0f94e218e2a137a70ec0831c39387e0fe81f09c37386c270862d0c52136426782ef05d20b8c0418e170a8e06ac0d7820d01fe0dd470ec3df014137f66fe86d89c37138470cc62d0c52151270bc62b0c520f842bf4e158e2a1a8e38f86a29c2713f45e94e118b1e29ca707c74106c11b7637f86dc9c1b1d041af4e018026000a3a0ce010db11b5e70286d68dab1b54360c7410d81382e3158627080216c2704c4df0626381e3888e058e861b12701cb43087e2efa700c6310e271c4c26f4dff880a16c26fec7310e2537ee3a186889bf30bb417481570311) (q (ReplayFast.packedGroup 6 0x2bc20684950b223b5e25f87010c861d54737469585be0b6c0818019000e0014004812b00e201bc00d801d017e022c47581190f2604bc3d987a700961204212808f00061a541288ed51d0a01443db839d1da213740ae84ab05793b5614982b105721ebc3e28ed38c3e07aa34ac007000a0024095807100de006c00c801d017e040c04588eb02321ecc21282df0f4e012c3d880c905520abc155866f0f5e1f14742862f00a219643db80af073a0c6476883eb0b220d441a6815f0a4e05fc1ef85b91b1e0fcc6ca42df820600640038005001204ac038806f0036007405f808b11d604643c982df0f661e9c04c87b91d761ea40d086948dcf11a43734ed18632005a34ac019003a006c3d38793051204bc17881df000e001400487b301323aec0c941a18c5218ac3e187c108d609ec2b3841307a6068437b873b0d293aee14481e51d6a04ec01e8b55031a327628f830885bf040c00c8007000a0024095807100de006c00e80bf011623ac08c87ad0f661e9c3c98ebb04d20b7c146829101f61ea43e18ecd0f6a0e8c7678ed105fa0bfc3dc81490ada063464e85270b0d3b4664a83530a3e0522767c40b083e10ac21287bb0f821ee411a856b08d61332766c46f0dcf06841b386990e161b9a75dc12b00de0064081808b000e001400480710036007405f88eb02321eb475d8793025e1ecc3d382f103ca07a40ef87a90f7e3a14139862500a21edc3488ebd01fe117c24084870f721f0c2b681a10c0e1a5c394874e9d7b04bc07e8ebc8d2318941398005000e122425084ab094e1ef43e287bb054a3b2405686590c5e19bc06485e70336184c76086909d9308b42c88ec785a239bc761c6b31d831d5c3aa4ebd873a1eb426e840b083e10ac21287bb0f82027c3dc8235010615ac266846108aa1ef275dc0070c3a189c314862b0f8a1f0c3e082770ad208d410186a90c721ad4168829b05420324056866f1d6f1d0c32c4eb38c3a189c314862b0f8a1f0c3e082a51d4709dc11a8e918ad2197208cc007000a0024095807100de006c00c801d017e040c04588eb009604b408c811b055a0acc15b82bb1d220a4c16984c109861314256879701fe39a473f861f03d61e7c7578ea30f9201443ea4eaf8fe601444144ea381320b5c2e18187031a147428f816d002a0d34184803d03213a7e2c6859110993a5621f8d968b8704ec0c841eb84d608b40f582d10b8607fa741c74b0d5139fe4018051108939a63f7805110212b760018911123b062c00a8350922305fc1a38e768f3f1fb402888088f2f1e5c028879e91d7012c0988e7b0816130c26584d5085210b421784230236236c48b891512362184311809311ea15ac11a8167099a11a42358911123a0a4417880ff052600f447582730cbb080c16885c38d521d2c35a44cd8c460f4c37a86390e061cdc25f83f70b8d059e0f288eb04e6080c355863b0d2a066a045c103017e006400d806f0256012c002800702ce175c045822b05aa0b7474984cd0f4e091411f87ad0f5e12e41338e8c8ae3063c3d444cd85ba0b541258e9f04ce23621a7c18f11a1022e0b3865d0206007400c801b00de01c4095806b001200140038e9501161e9c2b887b30bae002400280070b860b4c16b84cd069e2b7464a818d1cd2142c29387b90f823a8c736c56504190d3e26685d701ce04ec3d48ec7013a10947348cb1194a096c0bf87b1069e0aa41558d83802a3a0a266c5d701ce02fc04d80a31d82020c2128e69192a32f40bf844106a61ef426284cd08ad170e0048005000e360c2e1827f04121ec412d8c928b873ad42e14d838f66039c0048005000e026c05180830792360c7368c931932096c2208731876619c606686ed0e6219c2736c1a71d75360e0738ebd0b8739fc3d4457180323a54081801d000e0014004806b025601c400d816701161ecc3d3806f0b860b5c14980e70ae2360c0c3818d0a16149429387bf0f82189473680910f723a8c01f85651d493a8e209846d07a61bd437b86390c761cdc33e85cb058a03ca736c5d701ce02742128e690082000c1d18015069939a616d82d307ca0f9c75b860b04fa1f0a2b8c0e70f5a026c05182750106109475b80411d5e0e8c23e835307d2149c2b887c10f8608d473645c380323a5400e87b300361e9c073806b0012001c2e18d8301ce39a4143803e9cd3175c0738e6903ca00fa734c0e7017e063428f8b551d460274184808306de099c7344b5596aa2d441784ea381ce3a6e17e80409cd3116c3d880c50f79360e0738e668b87006400e87b300361e9c0358009000e399c051803f0082079417e8b5516a235bc178825b05021ec2045c5d701ce39ec045840b09961354214842d085e108c74d80a111b6245c48a891b05a60b5c759846d0c460a3c0c6850b197e360c2b283d30dea18e43818737097e0fdc2e14d838c16360c2b3891c997f13b4183428f827600fa0b3c65d01ce040c05f801d0032006c03780710256012c0048005000e39a414782d51d2632fc0b387a70f6609143d682751d8205f47518c949d831eb413a80e7194a3a8e75b80a282cf0004123824b04823a7c46c88d702ce050c6488c931d8205aa65fc0e71d46039c123824b04823a7c46c88db11ae235413a80a102ce050c4688c9505fa3b2446e4167997e32440c78c9302ce3b0610c8505193d32fe0a384e109f6) (ReplayFast.packedGroup 6 0x6400d807102560024002888d11ba1e543f187db0fb2187c233869101de1f5c33c867b0c8618e437e8703097e0fb420784450fbe175c2f385d90af61f3c3f0827f0c152376003800500de006404580c9111a23740258e93025a0484252895892df04fc1844959810203924aac5271d7e0d442e9856f12a3140c2dd48dd809604b409084ad098e04ac13f82f103ca077c3cb88b711a309e476280ec916f1f9402887e8911b012c7498081111922ce30f862310a5226e320870c911b032404d48898aea182a443c61f0435220e0ab822290eb149c1a88e710ba5086e40788070592207a064c12d0202022c00e801b00de01c4095804b0012001400380c904560b5416e82e9048e092c120824f1d26048424484c1094a12a425684af010221d410d80d1012a21e443d82c912c62584348895e90f725c44b9869112dd21e64aa89510d22254a10dc01b10ea086c07248758c3e188c4ca421b84a2022c00c801b00de01c40958005000e086c43a888d01da220c43c887b110e103c08c85690aca2224132860a911b001c33d867d0c7218ec35a86ab05a222340ff8213015a07cc71d8658911b2564150894a90eb223443c8273031e21d2446c27512aa255c4a98467081e1b9e0778695897e19ec3a58702843704ac10d869504ea03b433d867d0c7218ec35a86ab05a207fc1098969054a250234ac88100a221da10dc93f00a2253a064c12d1cf6102c2618429085a10bc211811b0242020414982ad05660adc15d821b01a6024c34a86970192187c3118a5a81931b9c23080c9139e07ac4f646e793a207ac4f74697949627344f5862303d51a5650f86231432286c50e869188c2032210dc293043625ac4be895b10fe09bc3118231057b3a2c076421b81420b5c149821b113622e445988b71146163c30f8231057a04ec446826d03370b440cd86b505bf1d2c34942bd830e06342808cbf0b72361210dc2d70526086c076867b0cfa19fc31c863b0c7a1ad438186f70d2e0af409d82df08da0f340cd85ef933e268431183ec85bf066c4ce42bd830e0634280816d0b72005465f8d7d1b0a2d4c1fc82d1149e08c44f6421b85a60b1413782791432286c50f899908da133409d8e6c8197117c23d84810f7a1ee4064c48b1dc5022e095807100de006c00c801d0206022c065804b017e0b54749821b0f4e09343e08007048a1eb411f87af0c460b24064866f0c5e1964057840f07d63a343d9879305d20b9c16e822b00d60af408c85650ad615a43dc87c309021094047860b01fe17b42f783c707d206bc17e804285930a540f542bd825601c4037801b00320074081808b0196012c05f82d51d26086c3d3824d0f8209143d687b30f260b74115800904e609ac3d48e8d01920f4433787b50c5e1964057840f03021ee42b58469099906060258425011e000c0c787ab00a21edc1ce83191da206041a8421b85ba08ac05f8009000e091c1258241049e215c46b88d511ce0254470856b08260464139826b11a203241e8866f11ba18bc2348659099a02ba08cc62304061aa431c86b50e6e0b4410d85c68197032c16f82d705a6040c00c8007000a0024095807100de006c00e80bf011623ac08c8793025e1e9c04c87b90d221ea415e87b50dce09ec16487c3090e03fa164c06b057a001c002800900320074095807100de006c05f8103011623ac08c87930f4e0b7c16982d701961a4402142bd820600640038005001204ac038806f0036007405f808b11d604643c987a705be032c04c87b9011a1ecc02583a300060b2473587b706323b440ae81590d2a094415e84ab07151a5600487b101920abc33787c50c5e187c32c8695015d39ae16b82930f6604ac0288e85056205643d7818b0a16149429387bf0f8208c473542c9800e0014004812b00e201bc00d8019003a02fc081808b11d604643c980cb011a0b7c16980030f4e0b5c34887a901321ee43d9804b059209b43d880c9055e0aac33787c51d0a18bc02886590f6e02bc18c8695892a1a5425087bd08c23b8a34ac3a307091a4604c808d02061ecc05f813b030e063428e851f07a20c24001801502b235f474280510f6e0e741a6841f0f760fcc1fc84e71afe157c6c243d1825e121401e80fe8197001c0028009025601c4037801b0032007405f8103011623ac08c87b305be1eb476a8e8500a21edc16d82d705a61e4c09787a701961ea413983d10f7e1a4475e80ff090212143dc86e70f690f462928e970319032e16f82d3020600640038005001204ac038806f0036007405f808b11d604643c9812f0d2a1ee406580ff08be11ec24284870f7a1ed43e18ed90c4215b476d85e10c061d3431d86f7087e0f42065c103003204640038005001204ac038806f0036007405f808b11d61a543dc87b305be3b5474280510f6e0e7416d8793025e03f401e87b508d23b6476d82511dba1f1415e861f041e02b432c862f0cde032c2478ee30f76107c25384dc9dc710341d784bf079a3b863818edf8e961bd276ec39d05b60a4c15a84ab0f5e13740f5842b0c461f0276dc2930f62032415482af0cde1ebc3e2862f045a187c32c82d1015e1aec20684950e1318fc38484be9dab0aac76a87b09db311a416f82930232001c0028009025601c4037801b0032007405f8103011623ac164826b0f62032415482af0cde1ebc3e2862f0cb2))) (q (ReplayFast.packedGroup 6 0x240028007013a10941f6839d095e3204643820b07ca0f7c75f8c8509ba322425584a7015a053e2da899f191902b610781ef0d4218bc32c8689016202b41fa804d191a053c1108c82895f0274256ce9b09590fb609e809d0952012416b80c901160064037804b0012001400384af1902321c09d83ed0be32444001815903150fb60958797116e3b2c02683ec895f02740358e9b051e34ba256ce671a5d12a609e809a894b02ac408444585b60b5c149812b0f2e1e7c13a80ed0cf618e435a82d1045a08d473489590a4e174c110818a809304f4045801d003201bc0958005000e01243ce809b11a21f9c09d8b3704b9012609e80c9011600640048005000e012404d42af873a237426e404980d602740248ad515b232040bdc20905e232140ef817b1906088c10a81838f5e01343f7404980920abc59b404984ba060c02443ed809e1fda157cb3b02760bf40244183884a0e8c17e8d2f06a62ce4104818305e1097609d8b331d3104fe0d982f0827b0324045801d00d6012c0048005000e39ec26184d3085210b4217842304ba04fc16b813d0102028415780df0552000c1f68445197e0c1c27d818c888b16d46588cc5043227cc4f6858b13e90fb601f813b030e00541c242af8102109c15580de83230f041e1856108b104f616b811b00d604f209fce7b085a10a426a81310192022c00d806b0012001400381910102028474c803f055e037c1288009000a001c09f8c9503db13cc183413f83ea0024002817b027e0c1c65881ed19490abe73d8429010202842228eaa832339ec216842909aa04c4035819084bb01ac12e82d7055e0fb404080de87db39ec2168429023639ec2168429027b033c08b813d060e06d464340cf851e033a12ece7b09aa130c12e808101c2037c2f8861883230fb40c8444584fe037a213c42700a2013c4784427922601344d8425d84ba0fb673d842d0852022408b81e51d56046c0d9813d060e321a12ece7b085a10a426a81310323028474c803f019d046e0c68cbf1a5d045e01f8c811d72321a067cc81190e04fc18340c98116006400d806f00e204ac0258009000a001c09680c9022e08ac16a8e930242122425284a9095a12bc08d80d1019e06443f187db0fb21f3c30f829b0bce0974121823d0fbe1f2c2c5826b05771844159cec305a109763f1861f0fb21a443eb87cd059202643e5419185ca0b540258245047e09344598191000608460ac81c8832304ac3cf8e6905923a3a08dc04b025a0b5409084af09521294260848905d20b74095811b0f2a1f8c3ed87d90c3e119c34880ef0fae19e433d86430c721bf438184bf07da103c22287df0bae176444487e08237012c16a8e9301023a8208bc0c9025a007400c801b0096064415b8211022e1f443e480510faa12b41ce811b019e097208bc21103220aec15982ad05b60a4c064812d003a006403780710256012c0048005000e045c256811b019e034c2e18837103e203c443882f0c3e179c24780f90dc2137420584271066163411886110eaa190c359873505a2171c13685651d4a1f9a213c427084220ac348882c8dc3123c30f839b104e118c30987550c861b841b346ad827606322e1c39d04bb22341c241178422064415d82b705660ab416d82d70192022c00e801900de04ac0258009000e39a47578e7f1d1e187c164879f04ba130c26284a9022e255474f85b5011a11e66a68add1a75097600c80c903220adc003812b00de0ab474782b31cd20aec73f861f05921e7c00e8eaf05ae084416d812d00960024002811b019e034c12e841f08563a7c2da80f50b86327a12ece7f1cd2012c12e847912b21ab41d1858d09711ab62da8e790b66157c001831d080912e604c80f5198a25bc64f447981f2137212ec5271d7e062c2e9857b0ade14140b685bb063a0f14202421183220aec15b82b3055a0b6c14980c9025a022c00e8019003601bc095800509721f443ca87e30f9e1f343e4861f04de014407687d50cf219ec256839d0c8618e435686b505a208c410887df04ba10ac2f385db09ba1f6c23c87e08973064415d82b3055a0b6c1698293019204b4045801d003201bc095804b000a12e44ce8971095a266408d497185760adc15982ad05b60b5c1498970933b1e7441b881f101e187c13780ed0cf219ec32186390d5a1ad41688231042220cc12e85d70bce176c41788350aee11e43054999933202044ce499f87ea086440a499d884a02724ccc39d09ba02040728475013925c60958e691d5e39fc74787970c3e09bc076867b0c721ad4168823112b2149c0c6842b04163afa4acc84100a21ffa25cc191056e0acc15680c9003201bc0258005000e12e42568958910f221c41b4959825a21d408d48dd868a0e12446c319000521d6040809a897304ac7348e8f0f2e1e7c11684b883230324096801d0032006c03780710256012c00480071d26048426184c5098e129425484ad095e223406780d110ea06443f187db0fb2187c34880990fad064614482f11d32077c0c845b58b6a13942dc4875825621d43e587e30faa1f3c001861f00a20b243e487cd02c2088a43ac8dd0c3e22cc43a883691bb04ac46e81df0f3e3a3c1648e690446057400148dd81ee0bc243ac5271d7e0d442e985570a0616ec43a801504452236025812d024212bc25484a5098e130424480c90116) (q (ReplayFast.packedGroup 6 0x13720c8c2350c46122425084ab0f7a1f142c582a5032207ac3d8821384d6179c15d41eb825e0a0c15482f083230a9411a862303ca1ea41398ec6830b0e7409784a7062a13741a8834d0902121464e41678f5a04bc75980ed0f82188c11a839d0f76103c0b387b90ad61334348845f051e1ef20b3c7c10f5e1eec2c7829d0c460e743d6812f0902137424484ab0f8a16d40b381e50f5209cc7644167811e11e407a8c9f15ba3312076c39d0856149c75f835306a2174c27b83e7062a155c067809f0f721eec1df87bd01020ebc59e8690810f04ac73d8e7d01260254043840b0986132c269842f084603b4026810f02ce077c10981eb030a0644116823513e507ae1588882832306140c881eb0c46293c05589f284270a0c1558eaa83d707ac34b826b13e615ac32e419193ca02ac50d4185938e02ac4e74167825626cc4da89a7137215ac11a8623099a1a4423489b7135e059c07a81ed06e9059e0c8845481db39ec211842f012a024c73e80e7122e245447588f5123615ac07b82350c46059c3488eab12320a4c06c88ff04d61972024c0c90116007400c801b00de04ac0028049045603b40c287d111b621fc123824f021e25341a4897c830b08ac122824b049a201c3d9879d070e20ca076c049045603240458019003601bc038812b00120014003818501da1e9c3ca804d021e013c3e487d503fe0af413782790f9e063c3e341ff873a0ba417286230c4a1f7c3ee81178a421552076c2e905ce08ac095806b009610b41238241049e12b4076810f009e07fc1ce8117010222340708351069a13b40674117822e320464384fb028d045e17482e7022e01041ce82131a5e0d4c277814684270e7417f82fd06de051c06780a109ba2cd404184ab094e34cc2da887b10f234ec0f583f512c1045e0c7811683ff253c4c38349110103b642b88d511ce235c13a862301da19ec33e86390c761ad435582d1042607fa256c12b095a0134087893f10ee0d244a444ad90ae235447388d711a609d4311829d05790e1e087834984ea188c15e41f980a2013c3d541858092092c122808b00d60024002800710ea028c08b80ef008206ac64040ef884a0e8c17e8d2f030a0d4a024c0c90116007400c801b00e204ac002804901de1f4446d887f1cf604442058429085e25ec4be846d0c461b9a077c0490192022c00c801b025601ac0258009000a001c73e87a7009a043c088804f0f9203bc3ea413d85560bc2077ce7d0f2a1e9c09e80ef01020274212839d0f4e000c44680e11da205841a684a10f9a0f7c05584050fb103be56a8ad91902321c56b84fb028e0514067820903ba1f6c1788c8508ce0ae415582b101de1f8c3e787cd0cf2179c10c86430eaa184209ece7d069204f404081f886930e7415887cd01561f64169c4a7062a0e1209ec39d1cfa04f401f81dd050e12a41c441f9813a10941ce888d008204fe17e834c827b028c08b804103ba0bf409f40498192022c00e801900de04ac0358005000e04f402481f90f66013408787f30f3a020443a8349070e0b4c16d82b905560ac44ce438791a23ad43f34349807e063c06f428f894213720fcc13d009203240fc8019003a020402580df01c20aac1a4811b82360972067c4a1019e0aba0fcc1f9009204f4064801d003201ac0258009000e020404e828f070e12b406f45f1893e1372256c1df000a0204004827f095a12be0ef85f1000605640c34387823609740258386895b2b9457382f08953131c26482f0888b157411343ed85fa11f41ba4387810203841a4c4a10b850a3e01f804103ca04ec14382fd16a907e6024813d10e9053e250839d0711046e028804f1d09033e23a8477061102b61d1888d09420e12024c13d0192022c00e801900de04ac0358009000a001c02480ad0f66013408787f303be053c04880cf0235053e08b817b100e053c3ce417b85720aac1588886829f09d4076867b0c721ad4441880f045a39d416888350c4a14e441840ad83f207d40bd82d70092000409e80c90116006400d806b00960024002800701060a3c1c38c87190a322405683ed0572053c0e0818a829f32242938349068e053c253840487db11140c14387873a0b5c01f813b031a34bc1a38386851f012404181f903ea05ec000813d0192022c00c801b0012001400383ed190a322405684a9036e0a3a254ce69088b085410c8c83191a14140b643ed85ae01ac01f813b030e063469783471a620df40e0825d8f6e01343fb41fb8d6a0b420fcc17b05b60b641498049027a022c00c801b00de04ac00480050106028c212825d190e2b5c6428c8907ca0f9c6458ebf07da0e7426e8489094212ac253814f055202b40fc81fb05a21acc35a86430c721d5433d80ed0f421e943d1879b07ea179c30843ed8116001412e813d0146321456b842502f6006400d806f088a06dc158828f89520704641425d827a028c003800900d6022c256417b827a0324045801900d6001400383ed051e097401f8c8115aa05ea147cb37051e2b621f6c007000a0024045806b022e079409f813d01460bf40208ad515b232040d382f0827f2cec6978c87167204fa024c13d0192022c00e801900de04ac002800700920a4c16982db07da1ecc02687f305720aac158899d110d12a610a8e63009e20421f6c4a903ea012416d82d9027a022c00c801b00d6) (ReplayFast.packedGroup 6 0xd34242811b89da0c2208bc39d0c4a1f740f1811681ef1f2c3e8839d025e120426e84ab094e1f8c3ec861f01561f3415880f705e207740a187c704e6046c3ef82350335046e08d80f5192a0f9c1ef85d519320d1c1f98c96823734bc1ef83e71a6617541f983471a6103de3e88269051a0a440a187c712fe3b343e982fd01ee34ba065c04b1cf639f426184d311b6013c1c48978810f012409780c9003a006400d806f00e204ac0258009000a001c04380cb0f6601340878111009e1fcc41481df02360a2409e82f10562203c055882d011a000c0aec321029f056400b413d8c3a18a4315883510660264116882a8237077c097880702f6046c178861d0c5218ac41a8ea31065046e141828d0329032e0038005001201c4037801b003200740648049010e04bc045812b0096032c144813d021e044402781670816135420f842b084a046c0ef829d05e20ae415582b10526057440a884f10463a7c169814f1095057615c82b11166053c147411b809a012c08d87fb0156060c046815c82cf013c088810f0256012c0d081670c3a18a4315809905760af44208843107608b6209822c8577077c15d862b0c4e16d41728815109e3a7c22f42e58c56189c26c80ab103a2064046858b085e11e2149c8130156211a0b3c1df051204bc17882b905560ac40b388b305260af44228821102221042c680991076104c169883f08f6127c26e83a3107211a425f87030c721b8c1b34293851204bc0ef82f105720aac158816711660a741ce819101320a3c40a884d109e208c423884b08263a7c169428f8156204c348881682cf149c75f857b051e174c2b28577057a16244218845104220ec310816683430444026812b0096046c15987fb01321fe420681a10c3a18a431588010ffe08b62b3846b03d712fc77083d283430e740c887fd0d22188431188010ffe15dc75f413d851204bc095804b0342077c15d87af027a135420f842b05e21eec3e082b90b1e16d404681eb095e03d466241eb895e353209ec2bb0f5e0a4c3db82bd0f7604f43e0858f045a07ac3dd429385761ebc0ef82930c3a189c314862b0c5a1f143e187c10f7e126415082310b1a39bc3aa86430d661c84168855104f6142c35687a885270aec3d781df051204bc178829305720aac3e287b109320d241c387c10b1a02643dc841305ca0b4c3de847b0be10b4e30f84610bce12fc1698610870f187c2938ebf0af6174c2b285770f7216243e1816784e2176c235816686930a2409781df05e20ae43e2861f05260aec3d787bb0b220a3c3e085b5081e02643dc86910f7a11ec04682e508f212e425780f506e90b9624c861f07461ed42348ed685a73b04380428f83be149c75f856f0ba6062c0ad85ba834304ac025811b0342130c04685c283430e7415987bb051e1f0431180990f721a443de819105b6068475d87a882bb2234001815d002d0a3e1ce862b1d7e15ec0c885770f721ef43e186210d2108b631385b508bd07ae3e08623073a06443de869101321ee20c8c12f051d04f61ce812f0c56149c75f89550af615e41a984ab0612121426e40cb800e0014004807100de006c00c801d01920124043808b0256012c065810f0222013c0c881eb0816135420f842b084a0b9414e82bb03be04bc1698815109a211c11686230ad60b2408c882304d204f2169c0ab1032204c3118691029e205a14ec83d057612920f5c1df06920a741ce81eb057a0aec09782d3102a213431182c910460a0c15582f10c4e16d4427858d08bd0b4e055881905a60e1c313881d0b6a162c22fcb49085f03d457c4387825e0bc415c82ab103a20342c58213102e0a3e23d828e85a708d4311826905220b4440d86b50ad218e43548202853b077c09782bb102208b41c3829d1082188c164882105060bc431482d310850e1e15c82ab108a3b4c410434990120af4172c80b0156201415dc2b105750af61ce84a7062a101420483510abe13f475641eb873a077c31585271d7e0a740c285d306a2155c15c82b112a10646026812f0256012c08d87ed073a064420584c30996135420f842b084a1fec3ff87f90c4608d42b58691099a1ff4235846910021fd41578375007a14f4056814901af035c6974191873a0134088810f0256012c0c887ff0c4608d415987fb0156060c15e81eb0c522004169c2771d2107ae09781eb09b90af623d84810ffa1a443fc41eb846a188c25084ab0ffa200c2c582130fe207ac0f287e504e6066a109c2350c46084a159c39d05a506461ce804d0222043c097812b009618ac2938ebf030a174c1a985650ff6162427b80ab019e060c3fe85a11006187c34887f90aea064440040cb800e0014004807100de006c00c801d01920124043808b0256012c3d680cb036e077c76a82bb0f5e0acc3e0842b05390ace024812f01920064037812b000e188c11a82c905661ec402b82830c8e0bc431886290cb61f0c05782770ad2103c08c42bb83be055c0e442b3846a188c09782c90f620a0c17886270c521f143e182a10b1a09dc1598614853b04bc31585271d7e0bc40c684f9051a0522065c12b0096046c0658e84832309dc23285d902cf184430187550eae1d1a065c7ad1d6604bc06584c309961094767809f0f8602041488ebd01fd03b61e887b4819704bc3d68eb301da1f04311839d030a1eec0b381910196)))) (q (q (ReplayFast.packedGroup 6 0x18ac50a8a170c3a135426784c703f215942b3856913fa27241f4809701320bcc17e881d114227d4094847304fa086c31c867b0e9203c430280bf08aa110c506421b8c4e18b450883950c56285411d81290c3a135426386650d9e1cdc05b833d0b920fe42c48407140d07e609f86270c5628543168a110c52285c30e84d905de0bb40fc88a1024e11cc13e81eb0c0e0b2c3a487510c7218fc39186810aa603cc1cc802900fe1dea0fcc62d0c5215142a3813f0c4e18ac50a8a110c3a07e42e587390c761c940c8877b0427076c1cc855283ff09dc30341f9847608d440e8093139107ae13e84730b96181c0d0c737030b1d2c3a4417b8c4e18ac50a817b12d208e41d6862d0c5215142a3813f142e18740c289fd034207ac2e58569139207e40c8877b0046025c40e419189b20bbc176819083f318b43158ac307be38bc29541eb8c3a18a43138a170c56285409f83ad02f625a411c818513fa18b42a284d909aa103c20b8a0713ea0ee417e84e706360d320d0c6270c5a28440ec86290a8a151c09f861d09b20bbc17687390c761c942a983990ef6064601d807e830b159c209846b0b960f3c76f873682f705ec0c1c55b1c2d060637f86c282f7189c31686290a8e0ba40bd86270c5628543148a170ad22f420bdcea51391059e721818c82bb1cec3a6413f8c4e18b4508862b142a14344fa850b09b2135409f84f306a5053e320866c827f04fc313862d142218ac50a850d13ea143c4b48629142e187417485470a8a3a944e4856904ee053c17982fd13fa104c23586070e9a18ec37b83d2828713640a1413f827e053e313862b142a18b4508850d13ea1364285814389aa0d4a09fc62d0c5213c42a285470c4e28443158a150a1a27d428789690a160bb417482fd0d5a161a09ec20b0b0104661a9818d13ea009c4b44117899e0bbc171808101fd0446340863f0ea2181a07bc2e305b618d413340ef8ac218a431385f508a218d2076c68f1cb20c4206bc2151c65032e04280028193148c2ea40ad83ca04ec0c3408b811609c413688908117222c13d88ae810f188c207848b097d01c61d1813e80df1a54079406b898e0e2a024c2db098e047a00bc01d0032006c03780710256012c0048005000e022c0648049025e021c11582e90196005c3d387d1009a013c3e487d503fe0e7403587d702ce102c26184cb083e10ac3ec87df01561a443e687db047a1f2c2b584cd08d21f4c1578375007a050c06b80ac80d70e74174812f0902109426e84a70fb202ac3e6817b011e000a00bc0cb05ba08ac095806b0096091411f824d01da045c0878111009e005c4078829100e20cc0558623105a086c0ae80d501ee20ac209856b023209cc13b87e7106a0f4424380ee81ef129c174812f09021074077839b09b9035606a800281df0b7409780f701fd005e126823f048a08ac00b80ef027a053c149881510162134209856b023209cc3f5826b031e208a0a7c41f057904f6126823f048a08ac4048811108220ec31184130ad60b2408c882104e6063c3f440ef8156204440c839d0c460a3c2508388802f093411f824505d204bc240842501de04f41ce82bd09ba2054405884d0956188c2da884f0592163400b8822827b20f4047813d000503be2128481049a08fc12282e9025e0fac0558811100a20641ce819109ba205c25585b5103a162c109880d002f023c07780f5193e2234001817d002d045e126823f048a08ac09587b30f5a1ebc3e0862305923a3408b87b9082615ac08c82730ae1045e12687c10096023c08b840f00061eec09ec31d029d045e240824d0f8208fc3d782450f5a0ba416e822b025601ac07781810f5209cc13281190aca15a430587c281df120416e812f01fe03bc07bc18f008503b611f80cb009607e40c1825d01da013405587f305661fea076c0cb03f2097411f8183049a091417482dd045604ac3d987ad0f82188c1648e8d01ee1ee4209856b023209cc3d48117083e1eec34884cd0f7a11a406c80ec822f0e740c281910f761a443de40f783f209741ce823f03060934174812f0096120421284dd030a12ac3dd87c50b6a164404780f701ea331464f888d12220d4207bc2451a9a34ec18081810291032e174822b0256091c1258241049e032c07b8111009e045c4a6895b12fa188c164896b012a25ec209856b023209cc0c7893a822f093c120824b048e0ba4115842d012a045c1ce8191034204f44a9898d1312262c31184130ad611840f541a18156258c4a5895f12ce1184209856b0999045e1158987129e25744c18623082615ac164811912da09cc0c7893c81ef093c120824b048e08ac46a88d711ce188c16480951d1a2384209856b023209cc1a740cb8196236c02689428197032c095842d012a03dc0268941015604f44a340f7873a064447388e111ca04f4311869111c5032e065804d009e2512065c8d300a2237a043c0490192022c00e8019003601bc038812b009600240028007010e032c3d387d1009a043c088804f0f921f5407b81170c3a18a4315897f0fbe026411687d6822f045c04c8167083e1f6405587cd011a000c0bdc1611da103de3e580f70c3a18a4315897f1d461f7a07bc7d1073a045c07b816709860e220b3c7d7073a064409e87db0d221f6207bc7d1084a03da08bc623022e1f7a09ec39d025e129c18a84dd06a2) (q (ReplayFast.packedGroup 6 0x1ac090842685eb18b431484f10a8d086e26c82ed05de01d403e806109aa024c17a83c905d2150473d821a879b18b431383cd0a1a13e21e6c62d0c4e134c52b421b89aa13641a680010c5a18ac04f83cd049e086c1dc43cd89aa13641a68627099a0b9421784870f0607544c042e585da0ba435641d58a1e0b9203ac0010126159c03082f5079218b4315862709b2135417782ed05d20b8c16d804b00220d34755809d013e01d403f81d5015a10bc12784870f0626042878ac3004613320eac4d509b20d3431686290c4e0bb417480d30a8e062c27884f5085e2b2c5bf8b61090e05c44c0407585da0b6c17182e91d56135426c834d0c4e00a401e803901a613340c5842f090e1e0c1cc807481a718b4314848c80eb04ac20985670c5a189c11d80d300ea01dc01281db14ad034e095846b0c56187426a84c70c9e194432986390c7618f437a87490cce1c1c1e78607017602dc1d6827b004a10142f7409380c20bd423583c90c5a18ac3138a9501261224429841501a6000404e809f0b860f34014803d007203d44d2878f03aa117c31586270c3a136426382ef00920e1449b8a730936013c25f8077075e1c1a22fc62d0c520ba4008845f045a02b4246c4e90a8d0f3626c84cf06e907e625f80d58cce1cec38240d38c4e18ac429862d152a0f2431484d909aa0bbc176834d08be296c1ca80d500fe1e3c012824b09d207e42a383b91596086c06940d58c56189c01483cd0006023420589e10ada03521e6c6270c56214c20a809308d60f2430e84cf098e233c04e827d0102020c068806f08aa2a242458a92875f18f4329415d898e0bbc16d811c81ab2ed43158627010603445e08b2b07e62a22049c62b0c4e049c09488cf10a602540498a9f01a715b44f0406185ea18ac31384d905de0bb41b8858300c204ac03f878e80c318ac313858309aa0ba403084151cf6214a068c4d5098e020c20240618c56189c2c1862d152a0bd4179846b0c3a136426380d101aa018430a84be80c30bd4179858301a20f240ae862b0c4e1364263808100c22a4c069893709360eba069c08109aa0ba40698e7b01390186315862709b2131c246849114e624dc1c2806100050576235862b0c4e187426784c70c5e2a4c22a8459075a175c1e6860502ba1bda317c62b0c4e131c17782db0922047449b4615871e0ebe1c18a7281ab11ac31586270c3a135426784c70e0618e437a8749079a18141d685d708a62a4c1d7840515110346315862708d6187426a84c705c609f4138827b119e28fc4d283d101b2034406a8a93126e12442e184bf0d221c0c54486390dea0f341d684048b87189c315862d152a1364263838f073229cc3c7805d0709160e1e484f3060e0bcc235861d09b213542b3841307a61bd437b86390c761cdc3a68607058a172c285835085eb0f242c382f50c5218b42a582830282386427485830ace170c5d345f1976a189c26a84c701062f042028b2b07e629422e1c6290c5a152c0d7836515e9160e26c84d5069618ac31382e90b06296c5d38b9f0a2215b44ca8ea513c10bd61418141079218b4315862709b2135454a85670b0e2e9c17a8a57069613a470c458789e60c222c1c62b0c4e136426a82f305ea0d2c52d4579817609cc07945718d4215be3a1872e8a630ba416d822288f3092c19d8478827b135426c834d0c5a18ac31484eb049e14a41dc84e5027914be2c082bd0afd13e6289899289a7143c4c040958c5618a404a80930481133626c84d506a618b4315862710a2214c2438836897318a4313862b153218b454b84d909aa0d3415d848714b912be2c78a86895b18ac31486271532163c54544a58c5618a42c080990afd122617682e905c60b6c75544878a1a092c5cf847986662eba22fc62d0c56135426c834d049e189c52d8853132a009c125442f8c5a18ac1278627152a21444c98a570a26009c561442b972a38945c1440b8c5618a4047808d04810aee275862d0c5618a40fc852901320aea1dcc62d0c56136426a82ed05d2061c1a685010a510e1e1338196869f0ba41718cc28693085408c433d838605a2186c6410cad0b960118ac285a70c34164ce0709bd0af60488002857713942c0420384063a0c33242b389b2135417682e912390abe26c82ef05da01fa149c4ef0c5a18ac280817f0a550a3e38784de84bb137c6fe835c82830a0c12e86290c5a189c3158a6314ca298426c84d5099e05042b38a5f051e386427084e309d213cc1f482930b7a1434521834b1c162ea414ec00f16c90a4e577800b16b90a3e314862d0356152a0a0c29304ba18a4316854b051e05042a2429384ba18a4316854b0c4e18ac5318a6513ae0a0c2b481ab051d0a460408002851f2bd40058b60850718b431484f10a8909ce33d874b0cc909a631e872684bb18a431681af0a95093e29884e10a5d092e55d8ab706622b0a120c58709c6160a116c2ed04570ba40c5421b8c5a18ac0a0813b0a6107e6316862b0c5213ac2bf84e50a5105ee03d813f8ca218ec33380ba823304fc0bd84e91586189c3148a170c5628540bd84e9027e13c45e5856713fa15a44e484f309aa025c40e84f509b20bb4174811882f7189c3158a150c5a18a426a84cf098e15140bd81f9081e104c20b841b140e27f44fa881d05fa0fa404b85810aae101a0fcc17b0c5a18a42a2813f0c4e) (ReplayFast.packedGroup 6 0x572118c8cd08e604f413980b683b31adc168410f84ce28ea04cc0370c4e18b424488510132000c3168627098e0bbc17482db01020dea056c0a502310266313862d091221443158a95013202b4349874b021d067e2768528821f08ec20d81290cca02da056c6270c5a00a43148a97026a06a44d1827b033d02665568b130c5a189c17682e9030e2c3c0b8899280e311bc25f403d800218b4313862b098e0bbc17682e905b6004c00a81210316061c49a84ff09de07642948a87111a029c538804f15f900e6000862d0c4e131c17782db111a004c5388aa90242013c49a40378c4e18ac3168a950912214411d841b005218a454b82e905c600e4163827d04ee09ec46689df134603d404c83d1006e05043c6839302f600940118a5713260acc056813b0236147c00a83b88073189c315862d152a1224428823b083600a43148a970c3a0bbc11884b708e611ac23788cd14f6050407a8099007a00e44ef89a30f1a15a40e98071009224d408785cb0a1605ec012802314ae0acc4c9417b825205ea125c6670e761942087c1290e721cf431d863f0ca21adc335807705a2043c05b40718c52189c3168a970c562a5404c89df0ad2214426a8013002201c41908a570576009456542318c4e18ac3168a950912214411d841b0c3a08c400980110642142c1e685c90b9616242b2824b03210f36313862b0c5a2a5424488510476106c09480290c522a5c26382ef05d20b6c39b873d0c7218fc33d866b027a02dc46680f506f7047449a80a5044604621a4ca7b0132277a190c4d909aa0bb4174818b06a210ba125c62d0c4e135426382e905b610241148a8701520462118c6270c5a122442884c705de0b6c09089350462029c54381d900b3189c316862900b22a5a120c4f11c2d08c6313862b0c5a2a5424488510476106c09480290c522a5c30e84cf098e02dc0c886650aca18e433d8749027a180c46685d701ea1164585821b88862a3a0ecc62d0c4e136417782ed06420c74538807d14ae1e34012804f15510646313862b0c5a2a5424488510476106c09480290c522a5c59580b70ace15a43328a7b13be18e404c867b027a2332069c6290c4e18b454b862b152a159c2b48a7b012e277a043c61d0e92181a035c73d00c31c2c33540598c5a18ac26c84d5010e0d3402c84e9049e034c0d583b880b3135426c8087069a01ac030862d0c56189c26782ef05da024c52b8a5b149a0fa40418191153a2f2c2b489d50132025c45c84cd0476086c4c081d903aa1e0c03f807d005239d4001805900b6247c15189ba8437021c04984d509b20d34313862b14b601ac0c88bcb0ad22754316862905da0ba40c682e509ea151a0c8c4cf010e01ac26a862700c213641a68093149a0fa4041862b14b618b431482ed05d20f340c6818b09ea086c2a2854703220b940da878313aa15a457a806d046a2c2210dc4f50c56189c52d83cd0c5a18a410d8aca810f18ac31384d909aa0bbc17684f3010e0d44182837100fe08c452d878f158e18ac31380250912214a118c4d9098e0e0c035808709b213541a884f3060e0bb4177830506e201fc118862d0c4e2f241208a570f0604ac0ed824a843715a410d89d48497189c3168a57071e18745e88bb10a9e15a42e0837b0e4e275431e80990e0e22e423984be848318b4313850d0f1a090419c8ac6848318b43138bb5157615a401289df012e2142118c62d0c4e292453887890a1a2b0c5e580250ad2211404b89da810f13cc316862b05da0ba40438529049e14047218186810f13cc030862b0c4e1354043823114f908d60088002810f142c030862d0c4e187426c84d505de0bb41748087046a05041b8807100fe29ec53b878b0732076c2a987250c761ce41258349047609021a4c61d09aa131c2e485890811092e31384d505d2106c120ce7b109108d627983631c3104f613e80f2810f0184035813d0a1613cc26a8087046301c470c408787d618b431486270c3a136426784c705de0bb453d858706e201fc3c5812b0732076c2a987230e4e18e431e867b0e0e021c53c81ff08a611542fb80bf01b22304239827d01e107fe04183c2827b142c279862d0c5618a4313861d09aa139429585450a8e01c40c88a7b0f160e640ed85530e461c9431c863b0e921ce40ff813d14ed07fe313861d09aa131c17481ff080616242d38ea50232277411885690b8907fe313861d05d20ef453c8ea508ca27740b3c56903fd04f6313861d05d2103c75289dd0ad208d42e5408788ca021a035c0610c5a18ac31486270c3a136426a84cf098e0bbc176828309e201ac1f38371060e29ec53e857f00fe0d442ab85590ab61e2c285840308a604ac1cc81db0aa629dc53c872708ca18f4383808680d718ac31384d909aa0d3409e809300d6296a049c47904962e6419c8b9e80d704f427882ed05d2059c26a84d9069a04f41e68b9f00122b0a030c62b0c52189c26c84d5098e0f2403080930ace01ac1a6834909e209042bf813d05ea155c2ad82e508060f345d78b9f15862f345de833307e229421a4c4d509b20d345658ba7176a0ccc2f88002843704ec2a3407597222dfc17482db00ea2caa0acc63f025219ac05d407584460d22035c0750126159c030862709b2135426382ef05da0ba416d834d00fa086c06982f515962f2c5848ba706760f343c1818b02b2))) (q (ReplayFast.packedGroup 6 0x1340e489c480a300a431486270c562a641598a5d0a1a13642638051160a2ebc1c2837d14e90146313862909b20bb4177807d0f220acc316862b098e0b6c127838b04220142159c4d9098e0acc18c838480a318a43138a75138a014458342b38c52189c53a82770f220bbc26382db024224e4141c04f160d09ee385865484ef0bbc26c82ed00f909060ed839900ed08e6315862709fa16c20e5c6290c4e0ba416d81ca84631e440ea89968397089c11841a1977a2c941f98a8a8287099c0ca40d38c5618a431382ef098e0b6c27881a1039615fc2ad8557028618a431384d5098e0ba416d8403044e285c24480d28397068427886290c4e18ac1f081cb0b02139c04b8855047218ac314862709aa131c202810f142e16d405642398c52189c00a85030a620c8c118c0ad142d072e1f081a10c52189c17784c705b6155c0e58143802604f40a141cb8ae60f9c0d08001091212e404d41a189e218a4313862b05de131c16d81cb07c214bc2ab81a0839718ac2788629039615fa10dc08104cd022604480028397131c2ad85570c52189c17782db034304f449c8003010204720c1c55709d613f4273415d8a3a139a0a1c12112710506287818d132d04f631486270c562a6426a84c705d20b6c2038227151604642c780ab165d04460e1806881e311cc088813c815b18a431384ad015a2a2a039c29100e501ae094823b083602dc03585ca81cf1c2c34040d3895a2a2c42a80ad81522cba039c2e305b601cc13385590c5618a4278852e812b13dc273407589e2139a039c4cf05c60bbc07f862700ea01cc0ca815d006e06ac04a4037806e232c45880c710e5025656c800b166d00de01b890f018628da03ac6290c4e15642fb407389e2133c263818308ad01b631486270bf101663208684807b143c11c86da807300a43158627147e143c4bb4037818a0304499402980e600a401b806d15e900de313862d006e23340148095022e016400186270c5a214426c82ed05de00a403f878d007a264c2178023007101b6313862d09b20bb4177802900fe1e340398acb00da2c24313862d005201cc01b88cd022e000c008807480e7189c3168037119a18a454b862b152a159c2b48348806f00a431486270c5a2a5c3158a9509b20bbc17682e905c60b6c03f8eab0f1a214401b814100622a9c012802314ae264c1418af50ad2277c2a582e50a3e386201bc6270c5618b454a82ed05b60b8c1748eab10a208ec20d84d905de00a403f878d0c522a5c13e8473006e159c53d80ad07da295c01280d2806f00dc26c80290c4e18ac3168a9505da0b6c17182e91d56214411d841b05de01fc3c680e70c522a5c30e8acb03d62bd401280230a1600bc52b899313460fb417280a2806f136401484cf06ea13cc313862b0c5a2a5417682db05c60ba401b8eab10a208ec20d82ef00fe1e343148a9704fa11cc093861d09aa131c2b281cb0c0e1d2431c87030e6e171c2c48407150e0fd41fb8aed157e01cc25f40d3824e03c2056c0290c5a189c26c84cf098e0bbc16d80bf023a24d406080c314762a3c22c84550be602b442880d304820f7c57a8ba706ea0d940a040f1817609cc078410f85d20b6c1118505044d02b6313862d05b6131c01b82ef023a24d43148a970c562a5430e84d5099e106c11d80a7014a2a1c08c83b7080e115c2c485af0b4e175c27380ad0aca15a41f489df09f60d3a056c27d08e6180c0d085c6806f18a4313862d152e09f423981270c3a00dc31c867b0e92181407880bf0bae18b431384cf098e116410d409989ea390a047c4fb060d01c609380f2806f189c31681270c562a54332848910a2106c11d80b6805318a4313862d152e18ac54a802909122144094841b0476023c118808f0c52189c3168a970c562a5403889df0ad200dc001840b1655023e31486270c5a2a5c3158a9500e2277c2b482b3126a1224428823b083600a430e82e905b6029408c82270b12171c39b86390cf6026446680f5011d026609484730279023e313862b0c5a2a5424488510476106c30e8629152e01c44ef8569056624d4052811905d20b6c11385890b8e1cdc31c87490d5209dc01b82e30402000c205808f168e29ec23586030bae096c0874087967e16f45a44071813218b431582e905c6021c03882930a020aec1064071810e0ba4171814300e2083427d819a80e300dc04c862d0c4e021c26c80ad09aa0d44283816b02860acc49a862b152a1224428823b083604a43148a970c3a0ba416d856509ee089c2c485570b62171c2bf83150e720bf4538863b0282126c1c6870500e1066e0d481448287021c0a180ac832304a42bc40ad891210ba043c6270c5a0ba40438ea513460b8c1068135056624d424488510c522a5c13d8a7b08d606440cd80ac84f700dc15e40878c4e18b415989350c562a5424488510476106c3148a970c3a0bb417482db0aca082c13d837b014a046411385890aae171c39b8639031a13ac25288cd08e609f4043437b961e003c58d427b8c4e18b4159893509122144315862905d20b6c27b834f039615fc2ab822702320294313862b0c5a2a5426a84c7165e101c25741cb8c5618a41ee855b0afd066e31486270c5a2a5c13d82b3126a02643158a950912214411d8129005218740ab89c30546072c0cd43218e76199a15dc4eb0a550ace01b80030102) (q (ReplayFast.packedGroup 6 0xf41f6c62709ca18a41e7c5f704ca18d45be43cd8c52189c5358a6d0bb2299a108c6290c4e08440d08a2f0bb228b21dccbbf07e62ca2116c21d07ea27fa108c6290c4e0844515403d845a00f21c7c09903110e16315862709aa131c1c2422d89fa08b40e5810f071e0ede5be8b8f042a2ca21c7c2b3179100f658384d5098e2ec401e8403055f0b6c17482250c522f545be8bd3171e2efc10b83f1023228142ed80dd8bb238fa01ecbb109aa131c01e81b70812036616d82e9044a0aec08c862917aa2df45c7834f140a176c719403d85b60ba411284e509b2135426382ed05c6064c0cb8267010a102415d83c70706037406c8067055e06a40c3803d17620d3e5e983f9165100f608c862d0c5618a430e8a0513ee26ac5018a0111f622744b0838f054a0744092827d00790cfe19f834f17710cfe1a4833e872b176c5094387836e38ca1c2c10f080a16d21bdc9f70b1a29a21b2c62d0c562a142c68a00869f2c7c5d5434987e20fe459142bb85762c4c215821916d90cfe5e283f3165d0c8e08e806886330fac70442e58bbe179401d42bd8e2a0ed2159c62d0c560acc50789f10a1e27ca15dc42b042e087458b42b38c5a18ac4b289670a1a256a149ce4102a50a0e50089610a1e280a11cc985130e14344bc42318c5a18ac4df89bd0a1a26c2108ca810bb62a0a0eac71909bd072e26c84d506a106e6314811913ce17644f441a18bce178401d419f89b2131c283838282832d0c2218bd4827f00940e9802f02f504f6251861a823f0e8c23b84dc822318942a840f38afa11fc30540ed8c5209242bb85d081ab09f430240bd825600c423880f28127049c13c802f01e501fe2ad808307c20f12028c23b083612fc06a80b68077014401d86290c4e18ac54c861d05de136426a84c705d20b6c04982910006020c05e811d0576215449c81290476106c09e858901da29741a683530a16172439e870b0cd602dc05280a7142e2a2c03f822281db18a4313862b1532106c11d812900a2012c014861d05d20b6c28680270b92265c39a873d0eae1c2c34e866b016e029450b8883044627140a581d1054606e2049c03b00a218a4313862d0c560bbc26c84d5098e0bb4174801300220d3405e8a5d10aa024c127818709de14a427e8409039502462ae85f68077024401d800281a303b40a9403b8c4e18a417782e900a2135405e8855002200ec069850b0c562a6426382db0446285c06880a91516101420484fd1c69034620d823b0252187405b8b17162619ac10b870b0e7a1722048c03b01a613b431486270c5a18ac17784c705d20b8c16d80830102034408e8939027a13f411c85b50a5615744418386807718a4313862b153200a426c84d50076024401d86290c4e2ebc08f81110005047e02886290c4e0bbc26c84d505da0ba40088ac306a2062c05e8a5d132e009c42a4111810603440d040918a1a0d4452e4089825608ec20d813f00f100ee01486290c4e18ac54c803b14ba14340288013063213ec14880290c52189c3158a9914ba1434028801305d20b8c16d808901ee099c5bc85070386139c222816c81132cfc5c680510c52189c520825b179e18d45bc806b8386065a01dc6290c4e18ac54c802900d600ec287899700a2004c14882e905da062c0288013061618a431382ef09aa131c16d811d017a24e442a8125052601fe18a811080770144009806b0c52189c01d899700a2004c1748a9d0c52189c17784d5098e0b6c148811d164a0b94314862712720144009830b05d20b6c0528293142e0c544418068807701ac27d86290c4e18ac54c802905de1364176816f028e0514044885503aa1e4403f803b00060244184406b8c52189c3158a9900520bb4174818d132e143c18c40518c52189c3158a9900520bb4174811f0132014403580d302822c12069c62d0c5613fc1a3819e815b140c141406b80d6020c108406b80a22bfc0698b090c52189c26a84cf05662c0a028c2ef09aa0ba405e811f00a208c41a3809901a6135426782e905c602b41f4820d00d502b6314862710aa189c31484d905da0bbc08f8051046201f43c884c705d20b6c0908939009a013c4e28a75062a2a2c15e80a7015a2ab450b80230452055c4cb406b8c4e18a44f1885504620bbc28580d30c562a6430e84c705b629fc2b5806b024224e404f810301022d1a118c6290c4e0bbc26a82e904620b9218cc0d317962d74314862705d20b8c1068b8d03fa278a118c0990c52189c3158a9900520bbc26c82ed05d201f40c6823080a30c6401486290c4e18ac54c8a5d0a1a2b0c315862d023e13fc29484ed00a218a43138329005229741ca8a99082e0c2c286833f0da21ca433480d305de135426382e905b6048449c81250576100456580bd159e21542df80ba863318a43138a5d05de136426a82ed05d201f43c8802505cb02f442a42938c52189c3158a99083608ec06982e905b62a2c0538497165602dc33187570df60fec2c485bd095a2c9450b829304510af62af823885772adc0698acb0c52189c26a84cf157e0ace1f483cb14fd0a0e2af8e0a823f0144314862705de131c16d8283023e24e2141c6290c4e136417682ef00fa1e442638385050629d208fc291023d084600180518c52189c1598a5d05de136426a84c705da0ba416d807d0f22014400a80bd0242215449c80251552) (ReplayFast.packedGroup 6 0xc6426c84c707060b6c17480d9044a036e5838349029a2f4a06cc4d9098e0e0c01d850b09aa10245e98bd505b60ba41128b7d04220464307804b0c3a053406c834f06f20d940e8855103761c843ab869c809318a431384cf098e012406d855d02c6024206dcbb101b6043c02440db976201242eb803b007a18b431586290c4e2df40ad82650bee138c294852b065a05bc19f82bb01a101265d884cf098e114c02480db17aa1354263840509b20e2c58383b90435036e26c84c705c60b6c03582670706004411880db0005012609c8048833f0e6425f87070e521c9c10940498092133c263845309aa100c5e98323160d04762748528809309dc26784c708a62f545df843d045900ee5d8803b009218ac313803d0abe16c41f5862905de136426382db033e02442fa8e3504a20994218811d070608c45948b43160e0d240818313019a1b143a1866e8463070c0088068833f012401e803b1c6a157c31586270b66083c5ea8b8f033e01ac5838533069238543a081a106c1067e5ea8b8f04a214cc70a403b809200f4315862709aa131c01d855d1bfd00ee263804909aa10145df8bd50c56189c2da820f00760ee40d082e5057900ee5ea8b8f177e0ee471f8e150bc6177401d4049809208c45be84d9098e0e0c01e862b05d20b8c5e48bd517a62e3c087856109ce09dc5838349013213c45af8bd1041a16f4141410f97a618a4313819f177e09dc58383491ca610c40878e02829b0534315862706f508c60248b7d0a661364263838304ee2c1c1a48319069e08c2141c1fd13b108c61e68313086208c213bc03d05d20b6c11381ca84631b5c1b041cb838600440b640498396012413b8bd4839701240e580ef17a9057e132819682b718d45ea40f78392064a024cbb1029600f414180f702b608c40a580850091056e2eb84d5099e131c201845302b6057a024c2db05d2089426384e30c5a18ac26a82bb08122f241e18049069e27b4500850d140508c60a5803d04620a0e71a813884ef18d4127c265012318a431380908463072c0778bd50296072c01e84e705b60ba4112855b0c5618a45e48bd317a2084411885bd072a0462118cb8f17a614cc71b40f78c6a2f542678635098e11640a580f705b60ba4115c225057606e2108ce3d171d072e0ad8197036e2ec40a582bb02aa1a3437f86cb05b60ba411284d5098e100c315833f140618b45008e4d0621057e19f821082b7052c07b8265055d04e601e862b0c4e135426382e905b6088c20285b8821f09942fc40dd83fa04e2026c6ff0c95012626c84d506020d2a01ec03d05d2141c08782ed09fe0e3a01ec22b021e057c06e80cb098e136401e804b04560e2c087815b0c5a18ac1778049049e0d240e5827704620134141422b807a0d2401e804b05b6131c26c838b05de08ac5d88e13024200f416d82e909fa089402582ed0392043c0b7862b0c4e0bbc26c82b3029a0c4c36586ff0d1a01f418f82830b1a054c5be422b85da08ac087404d876e01343bf850d0f090ede491850d12250c7e493804d0f110a0e492804d0f0d05363158627029a384408c414d8b1616444fc410f821e0534127c501179105360878507098e136401e804b071605340e5810e829b0d240a641cb8a0e14040e5410f807a012c17682db0392043a11cc5bd0b2505363168239029a144c2878a44829b18b43158a6f0a22291a087c24f021e140c5e9410f821e093c01e804b09b2131c1c583490506384c5e4410f96fa093c0cb8e13021e2e3c5d8850904a218ac313814d0b6a0cb41f58311076e38c2159c9a90c56189c4e0858d137d093e0cb82b316fa162416d82e9044a18ac316824f065a13fc1288bb1171e085c18f83eb07f60c4218fc119098e136401e804b071618ac1a489f70b1627e2159c197081e2df42c482db05d2089406e80f717922e3c042821705660c7c001440f8b1214221fdc6c50e861a8471143ed8e3e1d12141c62d0c5625144df850f1379037606e82830a062f4c7288bbe870b0bbc26382db02410a0e06e850705da13fc174818b01ba140c26a84c7080e037428382db0a0613fc1748bd316fa2f241128b8f042e0a0a06ec4c709ca18a431384cf01ba17dc0b1c5f504ca115206ec3850a0a0cfc1c280dd032e058c26a84c70a0a100c2678453098e136401e804b071618ac313821106922f5c1bdc37b14d903761c28505067e094426a84c7070a141420184d9007a012c1c583490c5618a43138a6d14d229ac5e98b8f177e2f542c680dc870b0e141f6414d898e136401e804b071613f45e482b3029a0d2411cc62d0c5608e21f6c3ed055f131c26a8403055e2ec2141c62d0c560a0a1e7c1af03290d261be8bb08647131c26c804b07162f545d8819f04370df41e6419f86922ec201ecb07007a00440e1821b0c4e139431485f704ca0bbc26382db033e0c8a10dc03d160e08d401e82e305b6070c10d8196807b13943148627079e00f41fd8e01160d00a6315862700522a4c2878990845b2efc5e98b7d09aa131c17482db0452101c1168b2887f700f41fd840b899e131c22c808508a506e60dc81a108150fee28183fa881718a408c81b90bb6282a1fdc2db05d208941718bd516fa2f4c5c7821707f62efc04282671686096c0dc43fb823218ac314843d141628242ed858b1c7d0fde316862900522a342ed8a30807b))))) (q (q (q (ReplayFast.packedGroup 6 0xcb42e585e50652131c31686290c4e1354299854717aa063c03680910bee0ef4203403989b200ec05684c70712172c0e180390a662f545be80ef022d00e604c8b5f0076136405684c70712172c0e18039036e04740ea8b710c6e034a08ec03900520cec0ea86370b9600ec26c80ad098e0e240e18039036e2ac4069c17302a100e601c8bc8815b00a419685cb007a1794193403980520cb401e862d0c560472014c0390052034c01d40398c5a18a426c84cf005213a42a385c90a8900a65e48141079e00e4056806d0132142c0b0802916d2002c57d416181320bb4174818c828300e4056806d05c60b6c1338039007a189c315862d0c52172c0c7854709c616cc17482db0446058414840ad807602b426784c708a6093c22a40398072050403685cb0076179426783ad098e0a4422a41818c6e1c7201cc03917a9050601c8bd50a1618ac17682e905c605045e28181178216f404c8b59041a2e240fe8abf031a05e44ab41818b9618a4313855905ea063c2fb41418ac200f42ee84e709e62d7c0078ba2822f136426784c70bc601b41ba8455010f09941e7407382de169a014c28f005100e62e5803b00e6179400140298072068401440738302142c2e5862d0c52136426a8073031e152c2a382ff06a501ce2eb840b0002026428585cb079e045c11580e300e60a3c6fc81b917a616340a08086851f18b43158629051e06842ec8a39147a143c4ba428f8c520fdc043850f131e176c4b940878c5618a454885db146501ce0398087051d08ae17482db070a070c11540878c4e038c01b8087168d0a3e31586271526068451f418187762e8c299828f0aca172c316862b0c52189c17482e301320a742de8a5914b60aec2ed8181143e063c2a5820d06c6274c2b682fa853b026414e43bb89e6172c31686290776151c0c785ee877713cc2eb85cb007a18b431484cf098e139c2a3818f0be6114c1dd8306851f17fc29985f10e260a3c36c86c10bd2003c5d384f31c320d8c1af45e98b9618b431484310bde10f4221818f17822d1c2a58547010a0d8c27184f3078a17a45d345ef834218a431385ee8bff13c42eb85cb007a18a431384cf098e0bd4273818f0ab6114c2f981a10bdd17ce3148627143a29542ed8a528be302645b045ef9446176451045e987920bea2f2c2ed05b6004c00a81c88bc7172c31686290c4e152c2a2818f09c617da036c5cb0c5a18a431385f500da138c72243ed87da17a22e5c5cb007a139c27985df15e600345d145df835e064a2eec4f509cd17560c282828ba710f41da45d1842a38522e5c4e30c5218b42a381af15e602640058b5e8b9306bc1ba45c7864202ea0acc1590481171612181d0851303fc144809e8b1f11d422c44518ac2114404283c4847b05fc2c7816b028e08f415882268b8706140fd45c1842e054a2dfc21d02a516e610c81f283bb0a1c0ee82f08b6b2bb457582f08b5f085c0f745a783ea051a2c7c5010b1d14a61fa85288b230fc4188458f82fe05a22c1c489085515f60408d428af300540098cd48ae7002460f45418ac20f141e183fd0a8115ae12181628ad315840ff456784a2388a2aac17702a5154e04183db078915462b0808307be07fc1e2830307fa0d0c2a0454f87be32fa2a0c4470896137223cc3dd06110d761d886ed0dd21b64360835d08f20bea298c60d0b2914be2ac84eb09cd121e21f84868a57086425f4529843a02ca28ec4ff068e0c9a289c39b060913e627f84f88a2308740aa45098dd63adc0594445888a1cca19fc33f0d5d13e61a3832889bf0d8c1e4830889a713b427344cd801e001c61644bf83fa07ba256c32d095a0c1a25cc30506120cb41e48311095f386c1d844ad87920ec2252c23f044d126e1d3807c841308240a444978bd6139a1b7c36f06111236199831089130fac1bb832a890f0d8465b842a88ff0ec471c81ee88f30cb41bb8326812b156404a4127843215640f98251024d11ae27d830888bf03d402344459c920ec206cc08101b110be1ae86d505f510ae21f83b4884f0df4189441786ca09a415741278b2a0ed430684310bf901be093806e827f0e5c09f405182520142078c12701e107ae31081ea881f049c73a40d58c4203520b3c62302cd032631580c8880708fc44143fb8c563afa1e8c6230b950f3630f86108773187c30943b78c46171a1cac6210c0101ee095807a80ef04ac03b40bb825202ea05bc129016d02e609480b8871f1884301438b8c42181a1bdc6210bfd0de6310860486cb18942a7434f8d7e1a6a1a4c70b0da50cfe385868286471ac4353431f8d6219da18cc6b10cc10c0637f867485df1bfc32f42e58e521b92168c7290d3d0aee38b84de85671c3425f42af8e0e12fa146c705097d0a0e38184be84ef1c0425f42418d760b42118c6b905a1044e092811280f304ac03c4115824a045209ec627027903ce31480f2845b04ac12042138c4a084a03ec13300f903fe09780fe824304b409042258c5a155210dc62b0ba90846313861a83a318ac2e941638c5617420adc6270c3105363138616827318a43054119851a0f42087c2d1097e226c35e40d981ea0392024c2d10d7e1af201dc04901b200f42af8e9d00750366024803b007a036406dc5611d39036617482db044e131c06c84d50812131c26c838b01b5036613b8bb101b22c1c1a48bd50a66) (q (ReplayFast.packedGroup 6 0x9f44cd89cb146a14e4518864702661df41cc8131104a135c03d817b04f6105420d872b1452171c088850b0c0d191e099877d0262006441245d587160e4c2ea464383b60e6436d461b825e04cc3b388a901c6074c0ed888f0a7218ea2f0c4c905b2056a1bdc537049d053607186410c021594096812f0262053401b861b025a04bc42f82a7092204cc3b2861109ae0b9c094824f08ca0dec3a3874f1d8209a41e6858903a2142c10988ab0a46178443e46418c02159407184d705ce04cc096812f0262031406387630f26053401b85e7091e0a6c31e887104e20e543a3874f1d8209a41e6858903a2142c109886d0a4618fe2f088568c7b04c4097861a840304b409780e30c02053401b886b0532182c2b2812304aa152c12d8577112e08cc0fd8e83040118ee096812f118a0304496463981c6135c17381d10c1604cc29185210c722b1401180270f0118e6096812f110a0304472460f8b9a183a31ac023046e01ec07480488c1f135c17381d102661df409888250a4625cc2f0c0231589173626d82eb0b9a08920a6c4c905b205342ce80748b8f038c2e38a32823b038c096812f0239171e096812f0c1d14f6071812d025e279c47c80c31131125e29e8496895717ec2fc855d0955019e0db8066882f0ddc70740e3825a04bc0718b40851b157c20083c6845b076c1cc8416812302442f085db126502460488906821b171c14640eb829e02ea030c10d0732076c087824101d609ec030822d020602da086c1db021907660ed841b047609f431a810d821a041c0ec463584fa11cc1cc81db083608ec087810500a118c60968907025e0a9c14f80370b42279a30ec06108321872317c4d7025a08dc11988e511ee15ec126462789ae0b9c096875b0ea60f342c481630aca15d4313459f89920b642cf82108c5b04b40978295053623f42b5c5a1006d056611b8158871f04b406081330ee209bc26b82e701da07442b5860d1262142c2b2838f0e9e09a410945a189920b642d082108c57132416c8629842218640ad4627871e24c230ec0250175186e2bb85750145056601181d702b118662ae85fa8c2f15ec45f4615826604b43b481db1211184e096812f1216030c4564129825a04bc0944611825a04bc098879b01861ec2307c8c7018224ba306c0c108e624c2305c12d025e04c43de80c10f45152e096812f0bce176c08e424f825a04bc2ec8129849e2432092c39d0a9502be094812507e602ba07fc47b01fd181e124857b04350e76194839d065501d62ab80748c0b15742fe46038496110433846018ab218242fd439f873e0892079c1b509ea1bc41b8854901e615320e2c4fb07be0c220dfc1c5037e0b4a13fc4f504fd0cfe1a2830684bf13f4269413d8ab218242fd85f7057204f2089c29904be0cfc08945ff9cae1baa2f9c6eb0de637ec2f8c3230bdf05540f985e9836e09720f8c25103e117961fa8e3e8bc70fc41f98b2c841b083405140d784a2035a0ecc0b706420762139c2bf058209cc0384425825a04c446d80a50fa10cee099813112b6203c011877684130cec1988ab8834f069c104424b88820ed211fc76f014a1d820efc23b083602e4125807882af08fc0ef815703150ede11d83b6883b109420e83288367141c00a845b08b212841ff832a836306c40d982d2811b023402345cb8a0a3aa22e2c3f3076116ce1e4809c8b4f0eac03e458b81ea037a2b6c1a90329154674382d28a970d4c19441a3832a065c0d381a303820b4a2a2cca309ab06a426a454183560512296c55d0bb9137627784d989fa3aa226ac193032a0bd426a42b185623ac208fc49f023d13560d4819b09aa13640a4427f832a064c0a28149048a09fc26e44d984fe136228fc1950326137615584d983be0b4a122c149048a051226ac1a9033609140a443a987520892267c015065512ae2558210898f108c73d4421887a1082140c1970502064a235c4ab02b5047e20f811e88430d8465b83b488170dd42a442a98486171410d859b00e906b60d68261032905a6283801502d107960c982a9047e07920b4c169047e065c15483f787ee065a1fdc1b700ad0ab6156812087ef064c0f2c1e505020b4a0bfc17f0a0214b20b2ceb102c90f6e0d1819280c7004403143bd826604b4031c1c300c50a2e1f98e52815304b40988e051bf60c4c0a980a901561e9a079c28b0a6e03cc23541e3873e078c112431981660c4c18c86cc8777090c2b5821b0b36168c74e438588420742126c24d07f50c9e16f819c830305dc28b818102a5057628f815c84e709cc05b42ff86e20c1217ac193055606520f3c0470082079c03e40fd899603f4178c3db01420274176c2471cf507763228eb700ae1224059402980520772174c0290aa10b8e0148540823f00a408f40cf8052033a16dc02909b90b4e01482f0853b08940f1828f834a064a12ec251032d047608e8930849f030c457422b90d202943d041b990ba029c3cc41a1917624840608a24831f216447680c511d105861fc821d01a1050610a81ee823b28d406088c8822f020c3394101887e0eca077ce210d4607ba069c0f501020282034c101036e01a2056c3f50579026648288f901521ec2048c5d9121d01b62c582d2807b1584273403b8b120f3201cc0831d1100a601d80ad007213cc70c836300520ddc12e4029807213cc01d803d0052) (ReplayFast.packedGroup 6 0x4b4435829902621e8c071858900ee171c0ef80a5014e041c44f88c3079a16b401b4077807604bc02288a9025a21ac14c8123016e0304120826d04d6223c44b853f00ee165c05e40c1825e011445480e3025a189430f8aa30c7600dc2f58535017b167427340b7826204bc02287a3045e08cc44f88970b4201da01dc093025e011445480e3025a21ac14c81330ece02dc258806f0c5600dc05e80e900f219340608ec1007503a6098812f0f4604cc00c8766818301bc0978045115204741388621025a21ac14c81310f46135c17381230c9e09ec0c28241072a08ec2b281630b8d02f631585f9025a04bc071806f008a21ac0818b30816f047405b806f8bae132416c812d025e038c08e804500de22a205bc12f008a22a41388621012604b4435829902621e8c07184d705ce048c1bc87470ea21d4c7608049045e08ec119889f0b8e225c2d08037093a0f343848589082a185c0b14093825e0114454812d10d60a6409887a302661d9c071812305d612f425b839307320e440d0863b117a14ec29b811d0116024c1bc8753009208dc11d88850b8e148c1cf409381c61324096812f05b2175c037c5db00c3056c01b404581c604b4030860b0182024c022806f0582096431685c7083602dc08e860d01aa1d3419080bb01c60184060812d02661dc43058093008a01bc1608259016e183408e80d50ea2187448c874f04d20a5c479829511fa008c47281570a161494109863a816f038c030860b0182024c022806f025a04bc14d8037052e23cc14a88fd02661dc413780b70c7602f40c7853f09920b64073c15b042216ac75440bd873200bc0ce869905be09ec391807b0222008c285815711c902de26484db05d60b6429a822502b613641084045826604b4071806101821dc409786250c4218ec49885370a72248402280311535024e099812d01c601840608771099204bc16c81d303b6063c31d85390c5204cc09680e300c203043b881db0c7604bc0e9818f0a76248429c860d023a09bc04880d50ea2039c05e406f825a038c03080c104de182c091812f05c2134403784b3096a104420a841b083224ac49485c71232167c31780370092189c2eb854b0aea04e2037c12d01c60184060860b025e01bc117823b046623f42e388f70b4200dc03b811d0c1a152c06a87510e8e3b0404984951256169431c838f0c75024e099812d01c60184060877102461c241cc83cd0c76162431c407789ae0b8426880ed0aee181409c406f826604b4071806101821dc4137860b024608c40fd824104d21874037815901c60184060812d11ca246426d82eb06ca18ec038c525044901be099812d01c60184060877104de04bc1c98399034218ec29d818f005e0c9a030c0e3026604b4091812f09b60bac0988907104a1df4074806f00e201dc2e38623083602dc30085e1006e0a9c0308093146102de098882500ee171c20d862300e203a4099877d025a241c0718123025e0b8426880b7146207640ed839900c228d41538109020a0a8c14f8139006e077c4d6853d0bd6008c0128973143a05740ab40b7825a241c07184c9025e136c17582d9016e0a9c01b822502b6084409fc4fd01e3157474e40b78262209403b85c7083601c403780e902661df409184db05d6024e049850b0449024e31181eb07a228d439f85390092074c4cd407780e201bc07481330efa04c441280e309ae0b9c091863100ee2a8410d850b0c8628c4064897300462b2203bc0e30c6201c403780e902661df40988825025a241c091812f0c02178401b861f0c1e28c40ed8061009212d420a875314520e2c2ba8a3480e301bc07481330efa04c4412812d120e038c091812f059a08bc11d82330a7a171c4e585a1006e127403885770af604745148473082a0e2c0788751005e00c4384899b03420e6429d8a3080e304c4412823b0b8e08bc29e84d7077501be098882509ae1594037822f047614f41dd85c680df04cc3be806f1336074c0748131104a038c0918071097612d420d80930b8e039c318824080e30b84268856500e228d409c81330efa01bc4cd802f03a604c441280e309ae04b409784db027e287403b84b708e211b40bd81a11452008c17e897306a60fa42b0815c80ef04cc3be8131104a01bc4cd813f143a00bc0e9856501d204b448380e309ae048c04981910cfa039c011832112e602dc12681050b8e188c120407182661df4037899b005e074c0988825025a241c071847300e2171c20d823b081e041413940718aca04cc3be806f1336074c3038a310c4203a4098882501c6135c1738123043618c4064852112e6287411b861d048101be2b280e902661df40988825025a241c07184d705ce0b1408e862108e601dc16581d703b625cc51880c90a76171c512841b072600c4038806f0cfa041c19080b680ef0b1408e81330efa04b448384c909b6181c518853b144a0e4c0188635075e01dc025804f04e918d6099877d058a04743038a310a762894074867f0179181e239862101d204cc3be8131104a04b448380e309ae0b9c091812f03b20e642e3821b0c62142c109872b0e5a09a413d80490c6a08bc4b9853d049a168450e80370832127415742c581d204cc3be85390a8628c4512803108e20b1433f8070858b04cc3be839903b609a41b242758712289a074c0e3058a0b1c13c80e904ea))) (q (ReplayFast.packedGroup 6 0xdec452406183b60e6403c405181c6013c300803b086a10cc03f8bc6809f00ec07180510186184404580e300760144061812f02661d9403088ab00621844044804b009e01dc453408b825e04cc00c8764811304cc09787650732076c0444061825e00ec07180510186124401886110836188c264812d02460b6404c809310fa029415982af0e120c340a782e50ea202e444580b7114a14dc0458061025102e604c8133025e1d94308823b08360b9c17585390252059c44a813b017600940c68525114502de099812f0eca135c26d81d3006601ec1b3802505e6228c292835281170264097853b0a6e022c1bc8128814b00ec0718051018604bc049887d02661d941cb88a30a4a0112049c0e30076030c04c8133025e1d9424880310c2208ec20d8623099204b409182d901260e4c452853702520294030c5d70bb20182052c0c3025e04cc3b281230c22124404c80930726229429b81290a76022c01181d700de0de4082874d064202e204cc12f08ca118c09485371149024e01181d700f3024c159830d00f101be099812f0eca048c25b8393114a14ec29b808b025201243a9837880a300c4071803b0c2208ec20d8133025a04bc3b4885f08ce01bc46c8023013201441c9839912022424017c53b031e09e40178190813304b403788d902661da4018803b01c6132416c809907260e6448089090422056c29b86188133184409681330ed2008c097885f08ce08ec20d86230992048c17084d105b203ac3a9872d056610ec06a8129027217ac0488909008a3a7427e82108123143c109406f825a04cc3b480e3025e136c175806f0c2a074c0c7853b12020e4c0288091044901be01d812d025e217c23381330ed200c407186110476106c311812300de00dc247807111fe029405b805107260e641c889011212240c29d853703c6063c09488ef04f20de415285c280a3038c01d812d025e00dc05b848f10be119c01886110836188c26b84c905ce048c17084d105b204c4384875101aa04a409c86050bfa15840288227080e026205bc2e109a2175c09c824e814b04b409987690246142c29280a480e300941cb810c80df00ec096812f10be119c09987690062038c308841b0c46048c03780710a160244052c19f1211024626482d90a360844078815a80e3132417382eb05b208440ad855d0316063428285dc80df038c21c803a808b136c1758224806300ec07184d705ce04cc0968123025e04c402280c308ce03143b487b1121600c4038824d0436032447f850b00de242420c862504261cac30e8709045e123c2b5853c80e300c401d80e3008a030c09680c51216136c17580710c2a148c11240718aca0114071803b018a030c096890b0c7a04a413e846707161d3c13487471d8204bc30085e1006e093c247803102661da426b82e700e20b041e6858903a2142c291806f02222422038c565008a038c01d80c5018604b4485863d025209f4233838b0ea61d4409786010bc200dc30f80310246012403882a10a7901c609681310f6204cc3b484d705ce187447f852703a2168c15440318076038c02280c3025a031448581310f6204cc3b4812f11b2008c01886010bc218f401b824f15a100c6071803b008a0314098812d01861ec409987690046075c48584d705ce04bc0b1821b09fa01bc038807b005e00c40c789010a863a7409485970b3616642ae809101322cc2038c12d02661da417384d7043601bc28581310f62008c0eb82370ca209ec190872b0222242429080a511fd01be1cc83971212148447f40458076038c26b82e7026604bc037814d0436011403886110eca02f405b8399072e22ac29088a2816f04cc097876510fa008c0eb80b700f102f6099812f0eca21f4011812d10be040c55540b7826604bc3b2887d0046075c11b82e709ae086c285865104f60c8439581111156148445180a5883202ea038c03b01c604cc096812f0262031c3b1863f0f250116071803b00de0b9c26b814d0436142c022824d014a04cc09786110eca22ac03888a2814b0b9c26b803b029a086c28580e3026604b40978131018e1d8c3c9886d10c201c60ed839904261064012872b04f60d2403d800d068101be096812f0c26031c43740458076135c173812f008a22b40a680c8808b00ec07184d705ce04b409780c710de1904064403b81c6135c1738133025e011445487670076075c0ed88850c7601bc2e380c90a4617340e8406f808a00ec071812f115204cc3b381db0c7601c40eb8885039e224c165812d10d604c43d182d9083601bc05c80a50806227a037c0450076186c08e812f02661d9c0e9888f01c622a40ed863b0a7622ec23782c70cca061403783788127040c08581f9017101c609781330ece075c44281310f46136c175802500e222d201dc12d025e011401d804b10d604cc3b3804f117a01de26484db071100ee01d8093025e011445480e3025a21ac14c81310f4604cc3b3812305c2134403b85d704aa04e42f080370c3e08042e3823b04620ebc00c807880ef04bc02281310f4604cc3b380190076024c0978045115204b4435829902661d9c26b82e7024601e413d8077017a171c0b180b701da180444b8aa304d6090205ec12f026601143b38093025a21ac09887a305ce0b640ef80a5044e227a03bc12f026601143b3809300f21934760827b1152) (q (ReplayFast.packedGroup 6 0xc8c0058e1f04a2065427980ae824713cc0408d40815f06bc652409380aa0fcc06e8e5d1c92056421381670102334a02ac03b00aa01ec6d784f71b7101ee1f982150182067c36686f3024601be1ad83b480ab00ec1f9805502b21bac702842700f5015601d819d00aa083c037807b82ce01ea037c3f306fa109c0908e530d92001c2308e5f0d4602c40f7841503ee01ba02ac16707e600ec270800102da05ac0b780551cba109c03d4055836e015403dccf509ee33ba02ac71b07e60df421381211ca61b1c364800b000e118421b83ef1cbe0154057807b0a2a145c3128413012501ee19b833507a61be476f830d05060b3c03d415987e610aa0a6c0810106352206ec1fd09c2000434386a501ba387a01dc00f09ea00ec0418d92807713a427884f5029a003c0ac83cb039e3424198843f0342391c37586e91c0a1b0401d41cf8b8a1bac70281cf03a30cc408e41cf89d213d46cc41599a1a366c21f833102750536007814d09ea13a40e7833102b2064404080831a65073e0408d34829b13d4278814c833b02040ce41a1879604020cfc6370be104ae278812a833b13a42788d548337047470d85c483330cc40c8c3f3079612bc08e418f842a062634686a50bdd03760f78251041e06540b5819902de03720c2c0c51c56055a0bfc0831b7d05ee06683010d4905a61fc8219063102f605e81d482cf000409c4165973a13ac5d2415782e6055a0aec4311c95035e0db80d682b300041488cf682af08540a9414d80020a4469c4141843e05b209dc3f31c9e047209cc3bd09c2070c0e5807903ca01aa095c4f31bbd04a62798d8082470fcc189412187e617fc2e2411d87e60c42088c2d30952135c202410f86e60b6a086c4a10b1d042e0b9817117f5042607a809c808f00fc24d804681e3091c26340ed825e04cc01f40eb9c720ec2046c363011903a615b812080fb078403e40e7801e3372071c251079d035621f835e819310041e140c583fa0502061c21501dd03060ea8215017b18dc70a85e902a902e617a8266816f096c2208e3e814b115c017409b9cf639f421183248133026c74080a0812704ac116409183820592045c1691b0502260de83da80ff13dc23c407980220cf203bc4f707ce0c1a038c1ab04fd01b6277817e80c313d40cd40518a0e133a027c4f50de1012627982fe80770c3c1ab82fa806f1174260845a80670fe41884031850a17b409c402f899204b409782d901c6014401b8629025a04bc0718051006e00ec01780c7018a00cc018848b10d201242f085eb09ce14fc0ca404989920b642d482108067175c2f04031825a04bc0718051006e00c401d802f018a04c40638793083604cc3b186230992048c16c8049057e0a5442e8061006621c41bc87510e120e4443284ab02b500ce018862301c600ec01780c5018e04b4098812f0f26106c02482bf00a200dc14a885d00c2013c1a782c302661d8c26482d900da218c019818f0a7e039a019c033033901b62a1819480c304b4097846508c621c443184c905b2056c10885ab092d0126096812f01c6014401b8031007600bc0628131018e1e4c11d841b02661d8c31184d70992048c26d82d9009201840c7826d009e1194231846110e2218c433853710da190c285850d10c2056c10882fd092e140c1a5404f8ea604b4091812f05660de4027887080c304bc099812d0ec6048c03082b307260e64431853b10d90186096812f00d9012601880e3007600bc062812d026204bc0638793047604cc3b18623024601240c7806100db119423188710a86218a030c0e3025e04b401d802f018e048c0188623018a04cc3b181310f2608ec024818f00a200dc20d84c905ce0bac16c806110e2013c15782690a7214fc43681db033e0244087850b10ae09ac0ad821110b617ac09d84e70a0a0622024c26d03a60122030c03101c600ec01780c5025a04c409780c70f2608ec20d81330ec6188c091827106f201243a881db03a61c24436818f072614ec43140518062038c01d802f018a04b4098812f018e1e4c11d841b02661d8c31181230bce123c14d805110e2119413883790ea21d4c384804907260e640e9886310da14ec0c74051805e0a6c01d848f0bce00c407180c5025a04c409780c70f2608ec09987630c46048c028846310c614dc2a1886d031e076c13680490eb60ee2028c0e3007600bc06280c7009e0a6c24785e7006204b4098812f0f26106c31182e702460b6413b8ec1079a16242c6822710b9013e0978133025a1d8c1c9839910c614dc436402f8062188c01d80e3026604b4091812f0c22106c11d804f0c02014406184670ed2178401b848f00e200ec096812f01c6013c278860100a2030c2f08037091e04cc3b484670aca00c4308841b0c46048c47f802f07261c24221843f06aa0d6439e8bc712060edc2ad806d09ce0c5c5dd402f8076038c02880c3025a04bc02786010bc200dc24781330ed2119c01886110476106c311890100c200bc09681330ed2048c4848399021901be05d83d31dbe1992030c12d026600643b4405181c600ec3088133025e1d9400c812d025e038c02786010bc200dc01d885f092204cc3b285650062184411d841b0c46048c0288061115601bc16381d3111614ec29c88a50baa04a2037c12f024618440998765025a217c248806111560a9c03c839300de) (ReplayFast.packedGroup 6 0x7440a180e709b2074c6ba404f801e002409e85c5001a1bac70281d11c92050c2eb80e7009e066c197816f031e06820b7c1210b8a1bac2b78eb707e6083410c82570b2a164c0588499029f053c1dc404f8286039c26c818f009e359209ec02f027a37120a3c5710b2504f60b78143005e039c006800f0362172c0d38147079604f40c4414784320fd410683b104a21bac379819700d63adc19181c1016607bc08181f5160233640a38c72836335845b984d5194d04f62ac813c834f2edc6c78e870112068c13181a6833f06f4147416f801e003401780e702de0854007800d005e039c0578ae9049a325a0c4cd8d17661354665416f970e067a05dc2030175050e007816f01ce050a0bec19d031206ec11d4147828e05240be81b082db08840e3816c83a72acc126414382ce02040a141cd805e02046a741bb87e2085c117416f801e02fc0b780e70286368208ece5d1c92047417b85c4834307346b5416f8a6605ba0cfccb309aa35c20cec50103f106660e58079056212920cac2190bc9050e12681ab02850626588824d1a0105be21f8e4705f23832017c3ad005e13fc01b804501ef003c6bb402f806e003c0178d7681d714cc6e740dd887e1bcc36f858306c1023606e8194806f003c046803709fe01146c94037801e00da05bc3cf0bbe09440db8e2c806f02dc01b8215011a003401781d2806f003c073808d006e2dd41268d62806f02dc0738037011a03ac0b78219000207ac07b8cdb16ae040c04581b703ba1a842dc800d04a20f3c64c416f9b2a2f0c12640eb811a0662063c1f502de38a205bc1d7011b003c05b808d006e342c0c782ef1c92367c1fa8529076a059c0638e230d4237ec2b781ba81c70624724842a816f038c0468037034206742728d671b7608641fa857d016e36f4075813d1b7103ae1fa83cb01d614aa09ec3f50432182409e82510b7238fc35084310ade14c42fa413d827a065a0cec0e3034200dc046800f01ce067c6b5821907ea02dc2738d6d0ab235a41e583b10de60c8c2dc800d0339068668880e384aa003c046803702ce038c12d81a104320fd405b41a18882141c0008b6303d6022c66f81b702063954244860281c700dc04681670a0e00040d08da316ce08640f5808b19c206dc08181dd001a1a8465080e30b71068601b808d02ce141c07382f309ce15640f581d9011606dc12c82190a0e00046ce8cdd020606840ee86ea84b300246144255801e0234685424f84320fd423f423d84320fd421581030a110496304858481ef00dc07382f30002093407b84c909ae07e409240f7849a06ac16c82eb01ed069e0d38550824b101c092423b965a09320a7c23b029d0236046802f81ce139c179824d03560204017408d89fe0112039c3f507620854039402f89a2136c26480ed032a0dd401785ed0a990116073824d008a02320fbc2bb1c9207da046c0e705e609340d5808c83f3000411e414385b20b840a141f7885610fc127408d89a2136c076840a809f2ddc126402f849a00bc2688456806f013c28180e7011a003c75480bf006e00bc6c9412b82060332046c04f001207e2027c0e70a060234273855d009e02fc01b800f017e039c299802f1b410236046804e805f093416c824d034e00ba046c0e70a06139c2ab800f0012023421f8242811b309c564824c809f013c007800d01ce140c273855d0102023429981f71a7902362998c8e809f0024007800d0102140c07384e70aae013c07383cb168a093469c404f8002304c5ee812b036a0234027424f87d6105c195424d834e06ac0a282450a3d090e1e58e46814b0b6426882e104ce0292120c5031d51076e10c81da8333020c0cc42378102355a119c0811ab501ee03d85b0846302046a941cd9702135465641bb87ea14a4288821d049616540828103020e054c1dc81cd0eb20b440dd414f8176053c3ad40738dd61bcc6fd832302a601cc2d7422f8be60ec20efcb9303bd08b60408d58844b02046a3421f81023052109c0811a7d08361fa80eb0b7100be133802e8403020467e41fb88860d7a0fcc081183507de26a81a901d907ae00081e5877a070c04541e38b0a15fc124838483bf135465c41db99fe08546a240e7801e039c27184e10bba342a0ecc13109a20b8409782e709ae0fa410641d78106348a073c08301cd074e64c80af8bbe02bc1e741cf87d602ca073c4f5001e039c6c9410f86da043a0ccc0811aa105ee1c0837f05b5039e0bd800f01ce13d40cc81a11c92359c0c78d76833f0204696419d84a20f3c6484167810234da06bc3cf01ae177a073c19d09ea059c073419d82f60f2c007800d033210fc081873104a213d41e78c9a8333020400784f51a6d05ee27884f5001e36720b5c17b03e50536128856c82570d741f5832906560cb41bb842e8247020469840dd832602be128838681270fd410c8445047101ee2db82b508d500ee27a807b012600ec681407b815e024c01d807a815f024c01d84f109e613a46bc8d6f033235d2049c00f007613cc6e0407b810635ca026c243043500ee026803b09ea04a2026c4f30076013468e40558106346a026c05500760134279807b012606140418dac809b13cc0b380550076024c06e800b009a05340418ceb197a0df408183fb0bbd024e041812a80f713cc27480831bb5015601d8055012601ec09181590de6)))) (q (q (ReplayFast.packedGroup 6 0xb60e380df0862094401640a3826604bc44e802b0ef1024e5938133025a04bc09880ab045600ac11f402d957a392c559401f8792066a00cc13f005a0064054808f079213ec593812d025e04c45528ac1007a0f9c55e8ab31592024c566801d1572140c0dd808110ea07d40ae401d964e135c264830b07e610140714019825a04c400f8019003a1eca01ac2d905ce0b8417585b5164e135c264840515d20fcc0a8402d815204fc27d8b2705ce0b8417582d9022200b401e85b507e60fd45748af70a0606ec040819c805b02a426b84db000a00b417e803506a20fac0548b2709ae0b9c0978131007a02740518abd0102082c1fa80a504362b342ae8e64806b02a427d84d705ce136c16c8223044e14141a8803d002a0592016c133025a04bc01a8763005a218a01ac133025a00d4015876c822304fc0bc811101c505e609f8151022302a427d84d709920b9c17082eb05b200f40888407063a0c6c0b2c29103750546099812d02621dbc3dd8019154904fe09f800b028b001c552413f85ce0b8417582d915be03b60028aae81c704cc096812f0ede00ac4344037810600da054c4d109b602a41ba80a9032203b2054cba1001a00245528099826604bc020406789e2038a032c5330841018e2568590807b020c0e0402581be038412884310379008e21881c6804310fc723401f826604b4098876b00421d7200dcac50036004c00f802300122e82011c4ff09ae132427684f909b200f4203401f826604b40318b7b026604b40318ac50036004c032801f02f20b9c175818b004600940038b4c804b0b9c099812d05b204c410a82230f9a235c3b980a7004a258418a833a8047001c586401f85d60b9c0c581ab0289006e593801f0aba006c5628133025a018c17382eb01320ccc054825f16de13740c38b5102e20ccc099812d00c6157412f8b6f05ce0b8417582d900ce1a84011811117360fcc0c4402389fa157412f8333067200f426e8165004603145a840a9958a006c04c8339026604b403182e705d6062c09f800716b5019e099812d1bf602a40a8837700cd06260998131034104fe09f818883431dd401287d8827f13ec2a04099803e2b14099812d00c604fc2ae809905ce0b6411182e705d6062c099812f039a10940bc8e67034208540bb8b8a83430014570413f827e007a04cc4d709b60d4412f834c80470ce41998b8b04be2e1200fcac5003604cc096806309ae132420480990d1a1a940d08023003e2dac10c8b8080470684099812d00c6008c1288197036e05545bd402385ce0b64114802303e62e4a011c13302620fe42dc8779102a2dac0118152834304cc0968063165a2c440d08155036e065c2b38b14834304cc0968063034d0266099812d00c62b1472e809903420c440d38133025a04c400e823e8343069c1fc81a11701069e5968b11042e2c5204cce5d026604b403182e705b208a404c813302621de440a80250621026672e8133025a018c17382d90452069c04c830f06ee0194000800903a20fe40e08b18834f178c0d38b20813304cc0988021003a1d7a00dcac500361a2c3518b1d026604b40318b73170e0854173812f03de07d40e980010131006e58e8133025a018c5b98b87042a0b9c16c82230036054a0e9c4c9026604b426d838300c90746099812f000a001c57b8e6716c505e60e8817916ed07460b8817716b5073626b82e709b60bac1a8818b0675071e096812f01c10706097813107be02720dec12f026207d42d98e4a83773aa405241b1868e32fa0aec0df01c209440ae40a5899202920d3c3f307f22f0a0c4c1a703122e5a00fc215043a2e4a00dc1330262007c00d875e830316f40c041a783122e7419c8ab4834308545c9419d899204b409784d101c2037c13284528323136c26885c882f305e40bb8b4a831308245608333175905f61f183e505b505be21184290785051627a814482db182430085f7094611d422a414f829e34f421e8d32829f110c74a41499b42110c69b407987ea01e405941438ab600041e184f7023d05062ad83c480bb01041d0805d03cd04f62ad83dd0785047e1838309023e0f1209dc0f5008d03f604180fc80eb140c03a409f8162027c0f74139842a06ac27a80c78292031c0a24127835203b4038411d842a0232027c5050022070c1de8141009d041e3758158816b004409c409f83ea02d404f4105802a079203cceb70dd60ed2027c079038605b41fb402f805e013c10040e38c121532017c02f009e3452022c25100d500be071802f020a041c2c48045026a013c0a180e7023a34941e5817c823b3a9c2808d1081c7041410b802f07e2038a082c107020a0112083c04f001e342a082c0e7028613640278d26805f00bc690804f820e0414073804f001e04ec08e87330d4a0fcc0048143031e04f419881d103221b243778126827b087c118819d02cd04ee0a180e7020a013c2e5811d031e15f2093c22d024e08da083c04f044904160e6804f809e04f417b843f0275013e0048c43027a17143758e0503a200240738143009e172c00781050b8a1bac7028033065e00240a185d702dd0416614819d18c9013e007813d009e0624004800d027a1714375856f1d6e050c073819b065e175c0d081051aba2dac2a2410587e6087429485950b2602c40838105029d06860ef8d7a831300242e286eb1c0a) (q (ReplayFast.packedGroup 6 0x31640d881a118d2310c1e48c0f014e093a021c17d0085043e087804282db15640b6419381de04dc14940bd842e02f20bec17d0325074e1f0801e83a30fcc0c441c98a661c520d2c20f1c29037e21e853301be0d8c0d2858683830704200855f051a0f0c1ea858f094601320d3c0130125062e10a81c8814710042af828d01460f0c0c5858e834b0f247234141865a01da09fc1d11a6d04f61ee813d0282069c09f403186e206940d783cf006215320e8c007183907060e0807e839b05cc14941c982e20a4a0e3c3e7003d06ee1b884b881a30fcc06841338592123203fc08b037601fc05a81330655070620083ff07fa13dc1ee81a70346008a0dfc3470a9d01462af8050837b30f410a8c0a82a7085472d815282c70fd40008e051d6e37ec1898377003901362d8804d0b75026e0df81bd07be020c1ff830306120d0c18a831b09c6058c04d8022837f0f7c041830909c60f0a0c5c4c5031506f61ea83450605060610e818082df07b404281bd07460bf41a2816f078106f623b847d078101f61d3807c836b0f7c0da41bb87ba156c1df41b9802e139a0dac0830781026e23d809a834f13dc2ad81e3090601fa0d2c3d906dd068e1a18306834313fc29740db89fe036a0cec561088e154a0cdc4f302a103ee2af801880a31414146840100a20f0a05cc00d00122f6a050c0fb0171026e050809b01390646006800917b1062e261849f06a60c92073c0e70016001461140e781ce325204dc24701350396072811e828f0fc42134051802a0142037ce4900dd039e0038be480bb017414840b5868a0ff41944057800e002c5f1401789e6005a029c3f5085500ee2de83f50432051c29540178106062c0cd80e70076005c6d7403b89ea039c6c080e70346347201ac2170321005e0cd80b5033a06e401d801701ce00d40db81a1034a07f40408d4b0206002c02b81a71981005e1bb8017036e00d401d4017836a06e4270800100760cac1f580e7002e02046a54017816a06740738103087e0ed4375864500a6005c62741b981ce347201dc0e7007637520dac0e71bb9069e32483cf0d4607c205ac1a7016a066a0d3c0e7034b13d46c040b58316039c68e80e7034602d46d741a3830a06862788de2833b039c677419b81ce37020c8ce27097d062e27480e71bc1062621e82bc812f13ec04b82051cfa0c1a088c1110141014623a841d00a105b60b6801e824b076c09240df8a66037a028c01500a1045615381148167003c059413388ee04ca0c3c0010125009e70283111bf63adc058802702a505f60f082f50391045624e811482f718242c0412599f2085c67f406785720aac2fb40298bf6128c2fb401f824a019c2ac84f10c1215fc1248287034a007c13185f7032e0ae4014406789e218242a385590afe019c28c8e9c80cf019c27886090a8e0e9414e41798a061004192416f889a008a088c1110785038e0078d01001a049c63c406189f601841b88049036a038c2a4403f81ea00fa092c55909e204920a0c3dd02810596276801882c70f1c1e283ff07b2008a0aec55b09ee0062049c4ed012505462b08018813314cc1be8098828b003c03481438012309209fc49f08b101e610c8078826712841cd8022804b0d1c27f84ed0802157c1948325000206c401283c6813f397c351809e812713e428e8347094e024a098c53308863832049c305060e0e6c04940e5890a0272070c0e1055a0392097cdf303fa364a064c3df019104b61ef8450823f0a2404e411181e2027202ec0f500b9043e0f085a6821b098c00f40ed8ab60f840ff40e383d214941d440df887a3832067c00107aa10b40b784e3060d022e1ee808a816700240068bde81570fb471040a9985630d40fe8c1e814f309462181fd18cd01c61ff80228033020c1ef801880a3141c028839d0942008a012c4a108ea0f540388023004a144a052c21502aa3984059406387e200ec35086a51c0a392403140a3878604341e34099887a383a032c37d00c900661e18019023d024e00c817c811700640a140738032043a038c01902f501b600c81a280d30064038403d803206fa01ac019011500a600c8028805b0064174402b80320b8a012c019019d008e00c82da803f0064169401d8a5201a4288401b89fe134a00cc0a900320dc404c40198032006c00e800b01d9007600d814515b5006e05484ed05ce04b409782e105d60b64098803d003a2b8c2da801b00ee007c27e81bb0102009443a401f8152023c1e484ed164e135c1738af702c601cc0368ae0803702a401e801d164e0d1c01a801f15aa0294081801b15a5007e16c82e7015200f417082eb003a16d4593834715d20cb409781310102007c04e401d815200f42768b2709ae13240028abd005a13f401581bb068e008c55c8405003a0fcc04980a2805b001455e8ab3164e135c26482e705b2089c2038acd07ea0864051402b8152023c1e4803d09da04b4097813109fa06ec040887503ea00b200cc13f00322bc40548b2709ae13241738133025a04bc16c8131007a029c11384070055029e054803d09f62c9c26b84c905ce04cc096812f05b204c405581bb0a0a140c11184050057024c05180a7037200ac3af4023826204bc040809d079221d40fa80a9007a083c55e8ab303de1a947248023076502ae098812f10ea020404e83c903ea02a401e8005025a) (ReplayFast.packedGroup 6 0x22e0c88c71000a2fe2015cbf50012338a011c055011e020c01180c707be026c06981b106c604fc09e808b000e042c0158bf6811704c46704023811e0234063808b0196141c05a809b01fa0dac0d9802307fe06d2045c08b19a9031e0a28cd7000e2fe2047c14b17e60014637408d802a15e4045c00717e90156045808f00aa345c6038005001231ec68981c501a60d8c0988cfa80ab023c04580c700aa01840468d1f0012304202ac0c7011e022c07983ad01c600540a2805481c7038c68740c7811e022c05c84fb007203b40e28071013a0d8c0638217024a04c4695409d89f6027205cc0b918fa001460440ed980a001463c408f820e022c0768dd3188e00140048cbb1b86020c1ef80d3007206c4047813d1b56372c19681811ba103b60768127011503b609c8107011605ac0b180ed188a001465c40ed82ca046427d821d01da071403883630262305a076c4fb000a155434681c500e21b741b180ed190905ae0838165037e04620b2c009001a2f8a09cc107011604e407983ad02ca00540a2817f0005059661580091b4904e601c813882c731040028cb4827330ac0028ca2823330ec0028cb0820f022c09c8106813b020c1ef81c500e2046470e8097013905362998109829a38da083c1090116041c0798039026f30e40028cae820f022c08480f30072041c61b80051959041e10c8107026e30540028c82826f13ec03841098212051401c8db28223051462a8005198d04260458109022205146294111801200e46d841098432041c084814501063a246164109800a0024660808302123a246a04109819603d400a81a902fa399a045c08b015d03c610b8192815f035c685405580aa000a045c08b015e35dc03380af821202bc0648da1042a041c0888d3681a70f7c04d80d301ce03c40b74111810a0f7c04d816f07d6027c71040af8222002c10a80af199d022e0458d770116019a077c0071875022e0458da11b3e0864083813f019600546b3408b826e022c00380391871022e003808b000e00e461b408b8a660864083813f0196005404580a901dd04de09b816302ca05146c34165819604fc08382191b3d058e00a81538ae6357a09bc00f000e04dc62a800f019604fc08382191bc904de00a84cc8223085429981928213085405780b2820f040c12d844302d502360d48217011903e6299813919d103262998da08163020c06440a38382028a038c3df013602c419f81a300e205ba058c4cb016100c6271803081cf020408440c98abe0322059c0b301cd03b629981fa803304d400c40e18106044205dc5331b7902c604280f905e10256011808508920f0424080e0805b00b405d8107010204fc00c80351a1610fc00c8215026e03b41fa819502ea05dc21582530dd61bcc75b856f064602c411c8593012a16ba09bc0191b3d041e05d802d0032342c040813f003204dc6c540bb8032364a04ac41b017500b66bb8019805a001c007806700320254083819b1811041e003800f030a313c001808b18cd02560418019800e317c06b8067012a041c00c4137842a17cc0ac40ed87ea16fc4fd842a81af001c607406f802e014a02fc43f00a7391c26f8e0c8033019c00c802d02e6001c607821507e6055c0298292805b019c016800b000e2fac06b8c0c80330064033800b000e000c0098be7037a02ba029c15300de1a32016c05f000e00b40418c5e805b03b402f8053005a041e0c78e4902b2029a016c05301da017c05381df0059014e076805f020e029c003801709b2074c0c3805318b9041e02f8007020e061c6054107805e3472076c0ed00be020c6e440ed80be006468a8107014e005c26c80ec820f017c08381871b89041e0178dc081db3734074c163020d00761fa842b090e1bac1bb8eb71bf60072053c081027d017e00c80a704ca057c001805f0b1603b206cc00718b1029e05380d90ac20594003800f01ce04dc61d40d9800e002c0078c4b09da13645f481d9187d029e09f801900ce001c0e984ed014e077c06c40a7834e001c60580e900a7029c02941d3800e003c6274067800e310a00cc019027e020403341cf82e60854149414b801631d2033c019027e019c076c00b000e2fb2074c4ed09b2317206cc4d918d1019e132815f01b2162c22780e8805318242ac826502be00a42fb82110ab2182403340198032020c0eb40db800e2ff201ac017048100b600b84d91a4d006600c81d70ac2003c01681d303b633b46688cf1030a3392016c00f0032075c2b0816519dd00ae5ff80351801006600c830b029639da00cc00703ae158406d80ed003213dc0158c5718b630f40c28c0a8057158400c84f707be00b4015836b0342015a076c007001e313461d8c09020608540ab81850d1a314417781cf01d9036e00780070ac2059406d8c4883bb0f7c016836b0055076e279801883af075c0ee81da83bf0fc4053842a83bb001c0058bd901ae2fc20edcce703af001c0eb8c5e83b302dc6304169820605a20ebc14b012a076421f81d7001631fc0d7837100850766007837d087e0a2c68e41d786fa0a2a0d0c00700162fac5ed818517dd04de06b8c08814f1bcc19186eb1bf6170409b85ae812b001c00780a7189e06840eb8503012a318c6218c67030a303a0ebc00b1992371406b8d208343002c0038c6917da02dc62140a7800e003c62784ed09b2))) (q (ReplayFast.packedGroup 6 0x7b41b18351083e06d421880c91c19009601c804302ba076c01880248073010c00484ed01f600e401180c9008e35c201cc039008600242a7832d009a1c441f58e050622017201cc533007101361ef811b06c606d42188e0c808701a4026805300ae010c03b832d18be3724691817100a208546f481cd02c201546f8405780ee0cb4046805680bb371462c818b1a41015e6e78c6b1a5208540b8805701a237ba02bc0750035014e02980431b92348c09780c280a7013401c843d0a66014c06b80571c421a8c37785d307e637ac0628dc480a7035c06d805301320362029c43d0a661c447238dfb079206c4029815700cd014e0038c62804b0684012404d809a017406f8052809b00ac0098291029e013401580c900af01bc700405380a6008c6c8405389e6365c0158013052203240a78052804f1564013402580ae0092018c55b0061006e09a801a80e700446b14001805a0002035c13500010046008800080cb13cc0dd40498046362a023c0bd1b1d01160c38072805700ac024807a804b0094610403b804600246c540158392092a000c001002a008a012c005192500560078007189e001c005804917d9000601d8001004a00ec00a8001184200140238c92802b000402380450076000400a829100e2032400a85071a6e0374612808f063e34dc12d8071087a04ac0028c76808b00ec0008da0807700ec0008045008f067c0d783cf02760284023403b80ce0004003807f0075018e61f802f187500060008d7700ce0006031801700ca000466c85cb1b1e020c0918d07047a3622000ccdd002e172c0388001052234dc685843f020601e46cf406580c601ac041808b00ca37a2035c06300d6022e00b85cb0035018e0318e891b1501ee61280051935018e744806300d7012402240639d12003c6ea402d8022020c11a4025805a362a008c1050386177c008802500b9004600881c30bbe013c031802300163332032c02f1ba900460e180110bbe018e6c580458016001c5f340118022070c2ef80b28023070c11a80230bbe015c00881c30046177c0358251038e002c00380631c3e2fba013c20702f50096005800717d100460128dc900ca009c012804304b6004428281a50395004603280bf03860044022819880cb00940328d50804f37dc012c105004e08d4017807b0116009421e8d19015a013c6eb408b846a00bc01281d11a3901ee0138235005e379a013c235002e009c0458dc701d601ea045c027046a37bc21e80a704b634840ca804f1bd9009e0458235004e1104299806e804f00e4013408b846a08cc29981d10401009e0138d8a80f710f40294065810208d202ec0271b110116280806b0502099c16a82d7031a0242011c02b004e0bcc011802d804e020c6bb8da10192011469b814904b600b466e837d0c66040c685402d9aee000c6128011000a00b2022c027000600ac6128005193603d41ef8e1d00f6039a016cc9b1ace06bc08e8d0a804f050c01380171b2635dc68583f3008a33741be80651b4201746cf85cb09b200b202ec16902cd01166858d93004e005c0228d670116367c02e80c903a23682045c0e902cd01166c98d0b07e6009c00b8d81008a172c06481891b4101166858d771b3e0864031804503e500b66cc802d1acd0176016808a804f364c6bb8d0b07e6009c66e837d00ca368409480931b3e172c6b3821500ba109a049c37d07e608640a3805d80ba0482013cd0b07e635dc0258c25046a359c10a80270d421bac0f981ef02b2174c1da826b1a6e368421b811302be06dc052404986e201240d7810f0bbd022e26c8d9880f7033c1764073805a366202ec6c90792027a020c3df0b0d00ee00a801b00e201ec00a80408037074c039834700760064004805d003501ce01d8073010b14cc003801918d501ce01d8073000e31940e78c1080e703c401dc00718d2001c0e9807100e60054602808b1862021401d8c39186a0236299843d09ee014a045c347036201dc1e480a9049d021601d81c7186901fe2998c6a80f70a4409f407383a6024c0058bed0006005c0248371035e0d0c14e854880e30144026405d80ee158a02ac1831be90146003800918bd00f601e8196809b00246c940438a6637da020c50303ed00e60038c6a804b14cc6f340098012004c739402382520542004c0230012009428180b10a5a02ca011c009004a020c0588051051a112c02a80230352010a011c023003200ae0a18d80804b0024012802b0ac2020c0ce812d07be045c2b480e1023e0ff407f82dd1cf500ae004802501060772012c025024e05146608005189d00960048083005600947448022804b05140598019016e3612004c0090abe140c04180251d3a028a012c0090106014401280410172044401c8533009a030408c404d8106014401c80b901820592012c55f0a06009402681b901450136281840100fe00942af8085051a0f0c22683d5012a01341a1817902b601ec16a821a8083020c2af840103fe0f5c14680f5089a025402a805d00820eac0bc40558abe10040ff83d700e500e60a28c2d000a3292015c0f701de35ba011c4cd02a50026011805500562fc4002800918da03cc668402b8056008c07984fb0106071404e83df00e23ae404b80e48057008c02a8039005603e4045809b011a0424679409b99ca00245fb408d81160024601814d1801) (q (ReplayFast.packedGroup 5 0xa472486dd006a0c7c0088003001a10fc021803d085604046c3838d08d2124c206825b056600e402380cd00b2085408a4007800200940e94005828a008400380051875002e00080250012002a001c00f000e0514002806900063062007c001004a01a40a28d2f00d2000a005c1451bb9000e00180b28013000401281d300d200ea002c025000301a40008009001601a400780048017001c005801300062f82009c007000a350c0098dbd002a3012009c135003900166da801b000900266db800900650036020800c8023012c0154005800a3804013400580d2004c00f8011000a00fc10a8155036e097400c8004802337ec0164005804600bc00283ad00d2004400b4023805e00141d6804d0045005e00280170092084a017c069000a00bc0188005075a00940038062800b020c0024019808a00fa002cdc9000a006401f4005800a0134019c069006500166e4804d006e014402780531952001461740539b9200dc028804f009a36b40308072809f01a40128d7e809b01a4008403f80d202ba00ac3f30029008e6d3802f1b49003e1858022800706bc040803f08be177c03e805b00050036007800c8093003c02f4047801e02aa022c00f0ba1010e00780d4807b003c1b04039801e385201ac00f03a900ce00d802380463582016c00f0e2100a600782ba804f01a40154019801e0302009c0690001003e2998013001e00140008127035613d466782450031003e0078013000e001401380691921009e013800f024e0072013c013000e14cc0078137024e35b2007c085001e00860348d76803f006c6b34013802601fa00cc08900da0984086401380d2006400f80130055007e016801d8026359a00cc0191849004e00c801a801b004c03480190bae00940198d89003a3634121843f027e021c0068c96803b00640348d89005606b4278801d02da00f40138028803b007c1e48069003209940108d36802701a400e8013014d007603480191c0200aa009c069003200ac0098071006e00d401c801d004a3412007c00f004a01a400c802b1b02012401b8e00808300640348022801f14cc03480251bce003c6d0403380d235f400c8dd88037006c019804f00d5009e2e780268067001c619401b826a00046d4801b026a000401980bb1b6a36ec68883f9008236dc007800b1b5e019465540418ac2076c2664033803604d40008dbb026a00040208db5057639740ea83231a2214ac01981411b71010609a80011b5e34446da83f9026630ca01cc069004a3612018cd6f004b00940cd8025003201a40158031002601140014031804a00640348048804b01a402183df001200e4012804106d2) (ReplayFast.packedGroup 0 0x8025001205140008069000e2d4c5a780050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25449 : (runProg 6 (evenMask 217) (s25449,get4 s25449 0) p25449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h55 h57 h68 h69 h74 h75 h85 h89 h97 h117 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s25449 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4977,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1330 u10 10),Z5694,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2229,(R Z6746 u68 68),Z2229,Z2229⟩,(R Z3180 u54 54)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5080,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1547 96),Z5855,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),Z6932,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3456⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨Z1752,Z6134,Z1752,Z1752⟩,⟨(R u113 Z2605 113),(R Z7307 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨Z1024,Z5381,Z1024,Z1024⟩,⟨Z2021,Z6442,Z2021,Z2021⟩,⟨Z2994,(R (R Z7527 u55 55) u119 119),Z2994,Z2994⟩,Z4863⟩⟩,⟨⟨⟨(R u2 Z156 2),Z5004,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1404,Z5715,Z1404,Z1404⟩,⟨(R u112 Z2274 112),(R (R Z6795 u68 68) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5137,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1579 32),Z5943,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z6958,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3555⟩,⟨⟨(R Z775 u75 75),Z5280,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1809,(R Z6266 u75 75),Z1809,Z1809⟩,⟨Z2671,(R (R (R Z7366 u55 55) u75 75) u119 119),Z2671,Z2671⟩,Z3826⟩,⟨⟨(R Z1121 u54 54),Z5470,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2065 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R (R Z7563 u55 55) u119 119),Z3032,Z3032⟩,Z4915⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5033,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),Z5752,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2314,(R (R Z6833 u68 68) u89 89),Z2314,Z2314⟩,Z3339⟩,⟨⟨Z621,Z5177,Z621,Z621⟩,⟨(R u32 Z1628 32),(R Z6006 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3632⟩,⟨⟨Z927,Z5328,Z927,Z927⟩,⟨Z1844,(R (R Z6334 u55 55) u119 119),Z1844,Z1844⟩,⟨(R u118 Z2779 118),Z7413,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3866⟩,⟨⟨(R u85 Z1185 85),Z5565,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2131 u97 97),Z6644,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3066,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3066,Z3066⟩,Z4934⟩⟩,⟨⟨⟨Z344,Z5063,Z344,Z344⟩,⟨(R u85 Z1501 85),Z5813,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2349 48),(R Z6867 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3430⟩,⟨⟨(R Z666 u69 69),Z5201,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1650 96),Z6050,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2506 113),Z7094,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩,⟨⟨Z979,Z5357,Z979,Z979⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z6392,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨(R u113 Z2936 113),Z7492,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4745⟩,⟨⟨(R u96 Z1235 96),Z5651,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2172 74),(R Z6718 u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3115,(R (R Z7755 u55 55) u119 119),Z3115,Z3115⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4983,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u74 Z1350 74),Z5699,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2240 u75 75),(R (R Z6769 u68 68) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u74 Z488 74),Z5086,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1557 96),Z5861,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,Z6939,Z2401,Z2401⟩,Z3500⟩,⟨⟨Z738,Z5264,Z738,Z738⟩,⟨(R (R Z1763 u66 66) u97 97),Z6160,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2626 u119 119),(R Z7314 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3762⟩,⟨⟨Z1037,Z5397,Z1037,Z1037⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6508 u89 89),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2999,Z7532,Z2999,Z2999⟩,Z4882⟩⟩,⟨⟨⟨Z247,Z5013,Z247,Z247⟩,⟨(R Z1411 u75 75),Z5733,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2281 112),(R Z6804 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z522,Z5143,Z522,Z522⟩,⟨(R u96 Z1599 96),(R Z5960 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),Z6964,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3564⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5293,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1815 u97 97),(R (R (R Z6280 u55 55) u75 75) u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2675,(R (R (R Z7394 u55 55) u75 75) u119 119),Z2675,Z2675⟩,Z3830⟩,⟨⟨(R u85 Z1127 85),Z5524,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2073 112),Z6564,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3042,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3042,Z3042⟩,Z4922⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5041,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z5767,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2328,(R Z6839 u68 68),Z2328,Z2328⟩,Z3386⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5185,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1635 32),(R Z6018 u68 68),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2476 112),(R (R Z7005 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5337,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1858,Z6344,Z1858,Z1858⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7446,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3874⟩,⟨⟨(R Z1199 u119 119),Z5597,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2136,(R (R Z6660 u55 55) u119 119),Z2136,Z2136⟩,⟨Z3077,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3077,Z3077⟩,Z4938⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5067,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1519,Z5825,Z1519,Z1519⟩,⟨(R u48 Z2359 48),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩,⟨⟨Z679,Z5211,Z679,Z679⟩,⟨(R u96 Z1654 96),Z6066,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7127 u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3697⟩,⟨⟨(R Z985 u81 81),Z5362,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u118 Z1962 118),Z6400,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2959,Z7498,Z2959,Z2959⟩,Z4773⟩,⟨⟨(R u96 Z1245 96),Z5661,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2183,(R Z6724 u68 68),Z2183,Z2183⟩,⟨(R Z3131 u57 57),(R (R Z7778 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4994,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1363,Z5704,Z1363,Z1363⟩,⟨(R u48 Z2249 48),(R (R Z6777 u68 68) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3234⟩,⟨⟨(R u74 Z495 74),Z5100,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1561 96),Z5866,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z6946,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3527⟩,⟨⟨Z742,Z5268,Z742,Z742⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6242 u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2647,(R (R (R Z7328 u55 55) u75 75) u119 119),Z2647,Z2647⟩,Z3767⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5411,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2039 48),(R Z6524 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z7538,Z3018,Z3018⟩,Z4903⟩⟩,⟨⟨⟨Z262,Z5017,Z262,Z262⟩,⟨(R u32 Z1420 32),Z5743,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R Z6812 u68 68),Z2295,Z2295⟩,Z3322⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5147,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R Z5980 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),(R Z6982 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5305,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R Z6290 u75 75),Z1821,Z1821⟩,⟨Z2680,Z7402,Z2680,Z2680⟩,Z3854⟩,⟨⟨Z1133,Z5543,Z1133,Z1133⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6588 u55 55) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3046,Z7595,Z3046,Z3046⟩,Z4926⟩⟩,⟨⟨⟨Z310,Z5053,Z310,Z310⟩,⟨Z1466,Z5778,Z1466,Z1466⟩,⟨Z2340,(R Z6845 u68 68),Z2340,Z2340⟩,Z3394⟩,⟨⟨Z647,Z5193,Z647,Z647⟩,⟨(R u32 Z1642 32),(R Z6026 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),(R Z7058 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3656⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5345,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1869 u68 68),Z6362,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2865 u55 55),(R (R Z7470 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3878⟩,⟨⟨(R u32 Z1210 32),Z5612,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2161 u10 10),(R (R Z6692 u55 55) u119 119),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3101,(R Z7731 u89 89),Z3101,Z3101⟩,Z4942⟩⟩,⟨⟨⟨Z360,Z5071,Z360,Z360⟩,⟨(R u32 Z1523 32),Z5834,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z6891,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3445⟩,⟨⟨(R Z694 u10 10),Z5225,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7134,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3704⟩,⟨⟨Z992,Z5367,Z992,Z992⟩,⟨(R u118 Z1969 118),Z6412,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2978,(R Z7513 u89 89),Z2978,Z2978⟩,Z4779⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5668,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R (R Z6732 u68 68) u75 75),Z2203,Z2203⟩,⟨Z3147,(R (R Z7819 u55 55) u119 119),Z3147,Z3147⟩,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4999,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1376,Z5710,Z1376,Z1376⟩,⟨(R u48 Z2260 48),(R Z6783 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3261 u119 119)⟩,⟨⟨(R u74 Z504 74),Z5127,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1575 32),Z5872,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z6952,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3533⟩,⟨⟨(R Z771 u75 75),Z5272,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1798,(R Z6254 u75 75),Z1798,Z1798⟩,⟨Z2659,(R Z7353 u75 75),Z2659,Z2659⟩,Z3774⟩,⟨⟨Z1095,Z5454,Z1095,Z1095⟩,⟨(R u48 Z2050 48),Z6536,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3028,(R (R Z7553 u55 55) u119 119),Z3028,Z3028⟩,Z4909⟩⟩,⟨⟨⟨Z288,Z5021,Z288,Z288⟩,⟨(R u32 Z1431 32),Z5748,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u37 Z2310 37),(R Z6817 u68 68),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3331⟩,⟨⟨Z590,Z5156,Z590,Z590⟩,⟨(R u96 Z1607 96),(R Z5994 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2463 48),(R Z6990 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3617⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5312,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1828,Z6310,Z1828,Z1828⟩,⟨(R u118 Z2775 118),Z7408,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3860⟩,⟨⟨(R Z1169 u21 21),Z5548,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2112,Z6596,Z2112,Z2112⟩,⟨Z3050,(R (R Z7627 u55 55) u119 119),Z3050,Z3050⟩,Z4930⟩⟩,⟨⟨⟨Z331,Z5058,Z331,Z331⟩,⟨Z1482,Z5786,Z1482,Z1482⟩,⟨(R Z2345 u101 101),(R (R (R Z6852 u55 55) u68 68) u119 119),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3424⟩,⟨⟨Z654,Z5197,Z654,Z654⟩,⟨(R u96 Z1646 96),Z6044,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),Z7086,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3665⟩,⟨⟨Z968,Z5351,Z968,Z968⟩,⟨(R u37 Z1879 37),Z6376,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u113 Z2924 113),(R (R Z7484 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3884⟩,⟨⟨(R u32 Z1219 32),Z5629,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2167,(R Z6713 u68 68),Z2167,Z2167⟩,⟨Z3108,Z7740,Z3108,Z3108⟩,Z4946⟩⟩,⟨⟨⟨Z378,Z5075,Z378,Z378⟩,⟨(R u32 Z1533 32),Z5846,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R Z6919 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3451⟩,⟨⟨(R u74 Z704 74),Z5247,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u2 Z1730 2),Z6096,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u113 Z2557 113),(R Z7294 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩,⟨⟨Z1005,Z5374,Z1005,Z1005⟩,⟨(R u37 Z1978 37),Z6428,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2987,(R Z7519 u89 89),Z2987,Z2987⟩,Z4843⟩,⟨⟨Z1311,Z5684,Z1311,Z1311⟩,⟨Z2209,(R Z6738 u68 68),Z2209,Z2209⟩,(R Z3155 u117 117),Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4978,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R Z1333 u10 10),Z5695,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2236,(R Z6747 u68 68),Z2236,Z2236⟩,Z3181⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5082,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1548 96),Z5856,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),Z6933,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩,⟨⟨Z735,Z5260,Z735,Z735⟩,⟨(R (R Z1760 u66 66) u97 97),Z6144,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z7309 u75 75) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩,⟨⟨Z1028,Z5390,Z1028,Z1028⟩,⟨(R (R Z2024 u101 101) u119 119),Z6444,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2995,Z7528,Z2995,Z2995⟩,Z4867⟩⟩,⟨⟨⟨Z158,Z5006,Z158,Z158⟩,⟨(R (R Z1407 u75 75) u89 89),Z5716,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6796 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5138,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1580 32),Z5951,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z6960 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3559⟩,⟨⟨Z777,Z5288,Z777,Z777⟩,⟨Z1811,(R Z6268 u75 75),Z1811,Z1811⟩,⟨Z2672,(R (R (R Z7379 u55 55) u75 75) u119 119),Z2672,Z2672⟩,Z3827⟩,⟨⟨(R u85 Z1122 85),Z5505,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2067 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3034,Z7566,Z3034,Z3034⟩,Z4916⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5034,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5760,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u37 Z2315 37),(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3341⟩,⟨⟨Z622,Z5178,Z622,Z622⟩,⟨(R u32 Z1629 32),(R Z6008 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),Z6998,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3639⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5330,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1845,(R (R Z6336 u55 55) u119 119),Z1845,Z1845⟩,⟨(R u118 Z2780 118),(R (R Z7419 u55 55) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3868⟩,⟨⟨(R u85 Z1186 85),Z5583,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2133 u97 97),Z6646,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3073,(R Z7696 u89 89),Z3073,Z3073⟩,Z4935⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5064,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1507 85),Z5815,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2350 48),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3432⟩,⟨⟨(R Z668 u69 69),Z5202,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1651 96),(R Z6058 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2508 113),Z7097,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩,⟨⟨Z980,Z5358,Z980,Z980⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨(R Z2942 u89 89),Z7494,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4751⟩,⟨⟨(R u96 Z1236 96),Z5652,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2177 74),(R (R Z6720 u68 68) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3119,(R (R Z7763 u55 55) u119 119),Z3119,Z3119⟩,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4985,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u74 Z1353 74),Z5700,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2242,(R (R Z6770 u68 68) u75 75),Z2242,Z2242⟩,Z3207⟩,⟨⟨(R u74 Z489 74),Z5091,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1558 96),Z5862,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z6943,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨Z739,Z5265,Z739,Z739⟩,⟨Z1765,(R Z6236 u75 75),Z1765,Z1765⟩,⟨Z2628,(R (R (R Z7316 u55 55) u75 75) u119 119),Z2628,Z2628⟩,Z3763⟩,⟨⟨(R Z1040 u68 68),Z5403,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z2028 u119 119),(R Z6510 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3005,(R (R Z7535 u55 55) u119 119),Z3005,Z3005⟩,Z4888⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5014,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1413,Z5738,Z1413,Z1413⟩,⟨(R u112 Z2285 112),(R (R Z6807 u68 68) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z531,Z5144,Z531,Z531⟩,⟨(R u96 Z1600 96),(R (R Z5966 u68 68) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R (R Z6967 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3566⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5298,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1817 u97 97),(R Z6284 u75 75),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2676,(R Z7397 u75 75),Z2676,Z2676⟩,Z3831⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5526,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u112 Z2074 112),Z6576,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3043,(R Z7587 u89 89),Z3043,Z3043⟩,Z4923⟩⟩,⟨⟨⟨Z300,Z5042,Z300,Z300⟩,⟨(R u96 Z1456 96),Z5771,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,(R Z6841 u68 68),Z2333,Z2333⟩,Z3388⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5186,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6020 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),Z7006,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649⟩,⟨⟨Z936,Z5340,Z936,Z936⟩,⟨Z1865,Z6350,Z1865,Z1865⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7449 u55 55) u119 119),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3875⟩,⟨⟨(R u32 Z1203 32),Z5603,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2144,Z6664,Z2144,Z2144⟩,⟨Z3078,(R Z7722 u89 89),Z3078,Z3078⟩,Z4939⟩⟩,⟨⟨⟨Z353,Z5068,Z353,Z353⟩,⟨(R u32 Z1520 32),Z5826,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨Z680,Z5212,Z680,Z680⟩,⟨(R u96 Z1655 96),Z6074,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2550 113),Z7130,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3699⟩,⟨⟨(R Z986 u81 81),Z5363,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1963,(R Z6406 u89 89),Z1963,Z1963⟩,⟨Z2962,Z7499,Z2962,Z2962⟩,Z4774⟩,⟨⟨Z1255,Z5665,Z1255,Z1255⟩,⟨Z2189,(R Z6725 u68 68),Z2189,Z2189⟩,⟨Z3132,(R (R Z7791 u55 55) u119 119),Z3132,Z3132⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4995,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1372,Z5705,Z1372,Z1372⟩,⟨(R u48 Z2254 48),(R Z6779 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u74 Z497 74),Z5110,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1572,Z5867,Z1572,Z1572⟩,⟨(R u48 Z2406 48),(R Z6948 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3528⟩,⟨⟨Z748,Z5269,Z748,Z748⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6244 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R (R Z7343 u75 75) u89 89),Z2648,Z2648⟩,Z3769⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5414,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2045 48),(R Z6526 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7548 u55 55) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4904⟩⟩,⟨⟨⟨Z263,Z5018,Z263,Z263⟩,⟨(R u32 Z1425 32),Z5744,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2302,(R (R (R Z6814 u55 55) u68 68) u119 119),Z2302,Z2302⟩,Z3324⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5151,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z5986 u68 68) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),(R Z6983 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5306,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z6294,Z1822,Z1822⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7404,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3856⟩,⟨⟨Z1138,Z5544,Z1138,Z1138⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6590,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3047,Z7596,Z3047,Z3047⟩,Z4927⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5055,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1472,Z5781,Z1472,Z1472⟩,⟨(R Z2342 u101 101),(R Z6846 u68 68),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3395⟩,⟨⟨Z648,Z5194,Z648,Z648⟩,⟨(R u96 Z1643 96),Z6030,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3658⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5346,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1870 u68 68),Z6363,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2866 u54 54),(R (R Z7475 u55 55) u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3879⟩,⟨⟨(R u32 Z1215 32),Z5614,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2162 u10 10),(R (R Z6696 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3103,(R Z7732 u89 89),Z3103,Z3103⟩,Z4943⟩⟩,⟨⟨⟨Z366,Z5072,Z366,Z366⟩,⟨(R u32 Z1530 32),Z5836,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),Z6892,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3446⟩,⟨⟨(R Z697 u10 10),Z5230,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,(R (R Z6088 u55 55) u119 119),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7135,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3706⟩,⟨⟨Z993,Z5368,Z993,Z993⟩,⟨(R u118 Z1970 118),Z6414,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2982,(R Z7515 u89 89),Z2982,Z2982⟩,Z4787⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5669,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R Z6734 u68 68),Z2204,Z2204⟩,⟨Z3150,(R (R Z7827 u55 55) u119 119),Z3150,Z3150⟩,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z5000,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1379,Z5711,Z1379,Z1379⟩,⟨(R u48 Z2261 48),(R Z6786 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5128,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1576 32),Z5879,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3534⟩,⟨⟨(R Z772 u75 75),Z5274,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1799,(R Z6256 u75 75),Z1799,Z1799⟩,⟨Z2661,(R Z7355 u75 75),Z2661,Z2661⟩,Z3799⟩,⟨⟨(R Z1116 u21 21),Z5459,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2058 112),Z6542,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3029,Z7554,Z3029,Z3029⟩,Z4910⟩⟩,⟨⟨⟨Z289,Z5029,Z289,Z289⟩,⟨(R u32 Z1432 32),Z5749,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2311,(R (R Z6829 u68 68) u89 89),Z2311,Z2311⟩,Z3333⟩,⟨⟨(R Z591 u10 10),Z5160,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1608 96),(R Z5996 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),(R Z6991 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩,⟨⟨Z920,Z5317,Z920,Z920⟩,⟨Z1834,Z6312,Z1834,Z1834⟩,⟨(R u118 Z2776 118),Z7409,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3861⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5550,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2115,Z6598,Z2115,Z2115⟩,⟨Z3051,(R (R Z7628 u55 55) u119 119),Z3051,Z3051⟩,Z4931⟩⟩,⟨⟨⟨Z332,Z5060,Z332,Z332⟩,⟨Z1485,Z5787,Z1485,Z1485⟩,⟨(R Z2346 u101 101),(R Z6853 u68 68),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3425⟩,⟨⟨Z656,Z5198,Z656,Z656⟩,⟨(R u96 Z1647 96),Z6046,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),Z7088,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3666⟩,⟨⟨Z969,Z5353,Z969,Z969⟩,⟨(R u37 Z1885 37),Z6378,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u113 Z2927 113),(R (R Z7485 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3886⟩,⟨⟨(R u32 Z1221 32),Z5631,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2169 74),(R (R Z6715 u68 68) u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3109,Z7748,Z3109,Z3109⟩,Z4947⟩⟩,⟨⟨⟨Z379,Z5076,Z379,Z379⟩,⟨(R u32 Z1534 32),Z5849,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z6921 u75 75) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3452⟩,⟨⟨(R u74 Z714 74),Z5252,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6100,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R (R Z7296 u75 75) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩,⟨⟨Z1016,Z5375,Z1016,Z1016⟩,⟨(R u37 Z1988 37),(R (R Z6434 u55 55) u119 119),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2988,(R Z7520 u89 89),Z2988,Z2988⟩,Z4848⟩,⟨⟨Z1314,Z5690,Z1314,Z1314⟩,⟨Z2214,(R Z6742 u68 68),Z2214,Z2214⟩,(R Z3156 u117 117),Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4979,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u74 Z1347 74),Z5696,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2237 u75 75),(R (R Z6766 u68 68) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3182 u54 54)⟩,⟨⟨(R u65 Z450 65),Z5083,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1549 96),Z5857,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z6935 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3467⟩,⟨⟨Z736,Z5262,Z736,Z736⟩,⟨(R (R Z1761 u66 66) u97 97),Z6148,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2616 113),(R Z7310 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3760⟩,⟨⟨Z1030,Z5393,Z1030,Z1030⟩,⟨(R Z2025 u101 101),(R Z6494 u89 89),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2997,Z7529,Z2997,Z2997⟩,Z4879⟩⟩,⟨⟨⟨Z159,Z5007,Z159,Z159⟩,⟨(R Z1408 u89 89),Z5720,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z6802 u55 55) u68 68) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z518,Z5139,Z518,Z518⟩,⟨(R u32 Z1581 32),(R Z5954 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z6961,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3560⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5289,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u97 97),(R Z6272 u75 75),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2673,(R (R (R Z7392 u55 55) u75 75) u119 119),Z2673,Z2673⟩,Z3828⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5507,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u112 Z2070 112),Z6558,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R Z7578 u89 89),Z3035,Z3035⟩,Z4920⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5035,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1450 96),Z5764,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,(R (R Z6837 u68 68) u89 89),Z2318,Z2318⟩,Z3384⟩,⟨⟨Z628,Z5183,Z628,Z628⟩,⟨(R u32 Z1632 32),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2474 112),Z6999,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5332,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1846,Z6338,Z1846,Z1846⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7421,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3870⟩,⟨⟨(R u85 Z1188 85),Z5586,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2134 u97 97),Z6648,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3074,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3074,Z3074⟩,Z4936⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5065,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1512 85),Z5816,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2351 48),(R Z6872 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩,⟨⟨(R Z669 u69 69),Z5203,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1652 96),Z6062,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2512 113),(R Z7118 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨(R Z983 u81 81),Z5359,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u37 Z1931 37),Z6396,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2946,Z7495,Z2946,Z2946⟩,Z4757⟩,⟨⟨(R u96 Z1238 96),Z5653,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2180 74),(R Z6721 u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3120,(R (R Z7764 u55 55) u119 119),Z3120,Z3120⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4991,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1355 u89 89),Z5701,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6773 u68 68) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3211⟩,⟨⟨(R u74 Z491 74),Z5092,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1559 96),Z5864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),Z6944,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨Z740,Z5266,Z740,Z740⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6238 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2645,(R Z7317 u75 75),Z2645,Z2645⟩,Z3764⟩,⟨⟨(R Z1041 u68 68),Z5405,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2032 48),(R Z6512 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,Z7536,Z3006,Z3006⟩,Z4900⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5015,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u32 Z1414 32),Z5741,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2286 112),(R Z6808 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5145,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z5968 u68 68) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),Z6969,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3589⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5303,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R Z6286 u75 75),Z1818,Z1818⟩,⟨Z2678,Z7398,Z2678,Z2678⟩,Z3832⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5537,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨Z3044,Z7590,Z3044,Z3044⟩,Z4924⟩⟩,⟨⟨⟨Z308,Z5044,Z308,Z308⟩,⟨(R u96 Z1457 96),Z5773,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2334,(R Z6842 u68 68),Z2334,Z2334⟩,Z3392⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5189,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),(R Z6022 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2478 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651⟩,⟨⟨Z941,Z5342,Z941,Z941⟩,⟨(R Z1866 u68 68),(R Z6358 u89 89),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7451,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3876⟩,⟨⟨(R u32 Z1206 32),Z5610,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2158 u10 10),Z6668,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3080,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3080,Z3080⟩,Z4940⟩⟩,⟨⟨⟨Z354,Z5069,Z354,Z354⟩,⟨(R u32 Z1521 32),Z5827,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R Z6885 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩,⟨⟨(R Z692 u10 10),Z5217,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1656 96),Z6076,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2551 113),Z7131,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3701⟩,⟨⟨(R Z988 u81 81),Z5365,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u118 Z1966 118),(R Z6408 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2965,Z7500,Z2965,Z2965⟩,Z4775⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5666,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2193,(R (R (R Z6727 u55 55) u68 68) u119 119),Z2193,Z2193⟩,⟨Z3138,(R (R Z7792 u55 55) u119 119),Z3138,Z3138⟩,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4996,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1374,Z5706,Z1374,Z1374⟩,⟨(R u48 Z2255 48),(R Z6780 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u74 Z498 74),Z5116,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1573 32),Z5870,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),Z6949,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3530⟩,⟨⟨Z749,Z5270,Z749,Z749⟩,⟨Z1796,(R (R Z6250 u75 75) u89 89),Z1796,Z1796⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5416,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R Z6528 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7550,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4905⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5019,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u32 Z1426 32),Z5745,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2305,(R Z6815 u68 68),Z2305,Z2305⟩,Z3326⟩,⟨⟨Z565,Z5152,Z565,Z565⟩,⟨(R u96 Z1605 96),(R Z5990 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),(R Z6986 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3615⟩,⟨⟨Z883,Z5309,Z883,Z883⟩,⟨Z1824,Z6295,Z1824,Z1824⟩,⟨(R u118 Z2771 118),Z7405,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3858⟩,⟨⟨(R u118 Z1140 118),Z5545,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6592,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3048,(R (R Z7601 u55 55) u119 119),Z3048,Z3048⟩,Z4928⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5056,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1476,Z5782,Z1476,Z1476⟩,⟨(R Z2343 u101 101),(R Z6847 u68 68),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3397⟩,⟨⟨Z650,Z5195,Z650,Z650⟩,⟨(R u96 Z1644 96),Z6042,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),Z7082,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3661⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5347,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1873 37),Z6364,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2891 u119 119),Z7476,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3880⟩,⟨⟨(R u32 Z1216 32),Z5616,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2164,(R (R Z6700 u55 55) u119 119),Z2164,Z2164⟩,⟨Z3104,(R (R Z7737 u55 55) u119 119),Z3104,Z3104⟩,Z4944⟩⟩,⟨⟨⟨Z375,Z5073,Z375,Z375⟩,⟨(R u32 Z1531 32),Z5837,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3447⟩,⟨⟨(R u74 Z702 74),Z5237,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1723,Z6092,Z1723,Z1723⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7167 u55 55) u119 119),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3708⟩,⟨⟨Z998,Z5371,Z998,Z998⟩,⟨(R Z1972 u101 101),Z6422,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2984,(R Z7516 u89 89),Z2984,Z2984⟩,Z4793⟩,⟨⟨Z1307,Z5671,Z1307,Z1307⟩,⟨Z2205,(R Z6735 u68 68),Z2205,Z2205⟩,⟨(R Z3152 u117 117),(R (R Z7828 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4970⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z5001,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1380,Z5712,Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R (R (R Z6789 u55 55) u68 68) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5132,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1577 32),Z5930,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),Z6956,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3536⟩,⟨⟨(R Z773 u75 75),Z5275,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1800,(R Z6258 u75 75),Z1800,Z1800⟩,⟨Z2664,(R (R (R Z7358 u55 55) u75 75) u119 119),Z2664,Z2664⟩,Z3800⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5466,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u112 Z2061 112),Z6546,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3030,(R (R Z7561 u55 55) u119 119),Z3030,Z3030⟩,Z4911⟩⟩,⟨⟨⟨Z293,Z5030,Z293,Z293⟩,⟨(R u96 Z1440 96),Z5750,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u37 Z2312 37),(R (R Z6830 u68 68) u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3335⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5167,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1624,(R Z6002 u68 68),Z1624,Z1624⟩,⟨(R u48 Z2468 48),Z6994,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3619⟩,⟨⟨Z922,Z5319,Z922,Z922⟩,⟨Z1839,Z6323,Z1839,Z1839⟩,⟨(R u118 Z2777 118),Z7410,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3863⟩,⟨⟨(R u85 Z1175 85),Z5562,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2121,Z6632,Z2121,Z2121⟩,⟨Z3054,(R (R Z7629 u55 55) u119 119),Z3054,Z3054⟩,Z4932⟩⟩,⟨⟨⟨Z333,Z5061,Z333,Z333⟩,⟨Z1489,Z5788,Z1489,Z1489⟩,⟨(R Z2347 u101 101),(R Z6854 u68 68),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3427⟩,⟨⟨Z660,Z5199,Z660,Z660⟩,⟨(R u96 Z1648 96),Z6047,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),(R (R Z7091 u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3668⟩,⟨⟨Z970,Z5355,Z970,Z970⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z6380,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨(R u113 Z2930 113),(R Z7490 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4734⟩,⟨⟨(R u96 Z1229 96),Z5637,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2170,(R Z6716 u68 68),Z2170,Z2170⟩,⟨Z3113,(R (R Z7750 u55 55) u119 119),Z3113,Z3113⟩,Z4948⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5077,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1535 32),Z5851,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R Z6922 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3454⟩,⟨⟨(R u74 Z715 74),Z5253,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1749,(R Z6108 u75 75),Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨Z1017,Z5379,Z1017,Z1017⟩,⟨(R u37 Z1990 37),(R (R Z6436 u55 55) u119 119),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2991,Z7522,Z2991,Z2991⟩,Z4854⟩,⟨⟨Z1316,Z5692,Z1316,Z1316⟩,⟨Z2217,(R (R (R Z6744 u55 55) u68 68) u119 119),Z2217,Z2217⟩,(R Z3157 u117 117),Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4981,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u74 Z1349 74),Z5697,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2238 u75 75),(R (R (R Z6768 u68 68) u75 75) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u74 Z486 74),Z5085,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1556 96),Z5859,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z6936,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩,⟨⟨Z737,Z5263,Z737,Z737⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6156 u55 55) u119 119),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2617 113),(R Z7311 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3761⟩,⟨⟨(R Z1036 u68 68),Z5394,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z6498 u89 89),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2998,Z7530,Z2998,Z2998⟩,Z4880⟩⟩,⟨⟨⟨Z161,Z5012,Z161,Z161⟩,⟨(R (R Z1409 u75 75) u89 89),Z5727,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6803 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z519,Z5140,Z519,Z519⟩,⟨(R u32 Z1582 32),(R Z5956 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z6962,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3561⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5291,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1814 u97 97),(R (R (R Z6278 u55 55) u75 75) u119 119),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2674,(R (R (R Z7393 u55 55) u75 75) u119 119),Z2674,Z2674⟩,Z3829⟩,⟨⟨(R u85 Z1126 85),Z5511,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2071 112),Z6560,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,(R Z7581 u89 89),Z3041,Z3041⟩,Z4921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5036,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5765,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2327,(R (R Z6838 u68 68) u89 89),Z2327,Z2327⟩,Z3385⟩,⟨⟨Z634,Z5184,Z634,Z634⟩,⟨(R u32 Z1633 32),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2475 112),Z7000,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3645⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5334,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1847,Z6340,Z1847,Z1847⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3873⟩,⟨⟨Z1191,Z5588,Z1191,Z1191⟩,⟨(R Z2135 u97 97),Z6650,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3075,(R Z7704 u89 89),Z3075,Z3075⟩,Z4937⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5066,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1515 u89 89),Z5823,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨Z671,Z5205,Z671,Z671⟩,⟨(R u96 Z1653 96),Z6064,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R (R Z7124 u55 55) u89 89) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3677⟩,⟨⟨(R Z984 u81 81),Z5360,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1950 u54 54),Z6398,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2958,(R (R Z7497 u55 55) u119 119),Z2958,Z2958⟩,Z4763⟩,⟨⟨(R u96 Z1241 96),Z5658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2182 74),(R Z6722 u68 68),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3121,(R (R Z7765 u55 55) u119 119),Z3121,Z3121⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4992,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1360,Z5702,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3224⟩,⟨⟨(R u74 Z492 74),Z5097,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1560 96),Z5865,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z6945,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3506⟩,⟨⟨Z741,Z5267,Z741,Z741⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6240 u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7322 u75 75),Z2646,Z2646⟩,Z3765⟩,⟨⟨(R u85 Z1070 85),Z5410,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2038 48),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,Z7537,Z3009,Z3009⟩,Z4902⟩⟩,⟨⟨⟨Z261,Z5016,Z261,Z261⟩,⟨(R u32 Z1419 32),Z5742,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R Z6811 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3320⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5146,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R Z5974 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),Z6970,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3595⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5304,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,(R Z6288 u75 75),Z1820,Z1820⟩,⟨Z2679,Z7401,Z2679,Z2679⟩,Z3852⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5542,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2084,Z6580,Z2084,Z2084⟩,⟨Z3045,(R (R Z7593 u55 55) u119 119),Z3045,Z3045⟩,Z4925⟩⟩,⟨⟨⟨Z309,Z5046,Z309,Z309⟩,⟨(R u96 Z1458 96),Z5776,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2337,(R (R (R Z6844 u55 55) u68 68) u119 119),Z2337,Z2337⟩,Z3393⟩,⟨⟨Z645,Z5191,Z645,Z645⟩,⟨(R u32 Z1640 32),(R Z6024 u68 68),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2479 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3653⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5344,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1868 u68 68),Z6361,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z7457 u55 55) u119 119),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3877⟩,⟨⟨(R u32 Z1209 32),Z5611,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2159 u10 10),Z6672,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3082,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3082,Z3082⟩,Z4941⟩⟩,⟨⟨⟨Z359,Z5070,Z359,Z359⟩,⟨(R u32 Z1522 32),Z5832,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z6887,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3443⟩,⟨⟨(R Z693 u10 10),Z5224,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1657 96),Z6080,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2552 113),(R (R Z7133 u55 55) u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3703⟩,⟨⟨Z989,Z5366,Z989,Z989⟩,⟨Z1968,Z6410,Z1968,Z1968⟩,⟨Z2976,(R Z7512 u89 89),Z2976,Z2976⟩,Z4778⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5667,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2202,(R Z6728 u68 68),Z2202,Z2202⟩,⟨Z3141,(R (R Z7793 u55 55) u119 119),Z3141,Z3141⟩,Z4967⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4997,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1375,Z5707,Z1375,Z1375⟩,⟨(R u48 Z2259 48),(R (R Z6782 u68 68) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3260⟩,⟨⟨(R u74 Z501 74),Z5122,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1574 32),Z5871,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z6950,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3531⟩,⟨⟨Z766,Z5271,Z766,Z766⟩,⟨Z1797,(R (R Z6252 u75 75) u89 89),Z1797,Z1797⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7352 u75 75) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5417,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),Z6534,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3026,Z7551,Z3026,Z3026⟩,Z4907⟩⟩,⟨⟨⟨Z287,Z5020,Z287,Z287⟩,⟨(R u32 Z1430 32),Z5746,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u37 Z2306 37),(R Z6816 u68 68),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3328⟩,⟨⟨(R Z588 u10 10),Z5154,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1606 96),(R Z5992 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3616⟩,⟨⟨(R u2 Z897 2),Z5311,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1826,Z6296,Z1826,Z1826⟩,⟨(R u118 Z2774 118),(R (R Z7407 u55 55) u119 119),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3859⟩,⟨⟨Z1148,Z5546,Z1148,Z1148⟩,⟨Z2110,Z6594,Z2110,Z2110⟩,⟨Z3049,(R (R Z7614 u55 55) u119 119),Z3049,Z3049⟩,Z4929⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5057,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1478,Z5785,Z1478,Z1478⟩,⟨Z2344,(R Z6850 u68 68),Z2344,Z2344⟩,Z3399⟩,⟨⟨Z651,Z5196,Z651,Z651⟩,⟨(R u96 Z1645 96),Z6043,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),Z7085,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩,⟨⟨Z967,Z5349,Z967,Z967⟩,⟨(R u37 Z1874 37),Z6374,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u113 Z2921 113),(R (R Z7483 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩,⟨⟨(R u32 Z1218 32),Z5624,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2166 74),Z6712,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3105,Z7739,Z3105,Z3105⟩,Z4945⟩⟩,⟨⟨⟨Z377,Z5074,Z377,Z377⟩,⟨(R u32 Z1532 32),Z5842,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z6918 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3449⟩,⟨⟨(R u74 Z703 74),Z5242,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u2 Z1727 2),Z6094,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u113 Z2556 113),(R Z7293 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨Z999,Z5372,Z999,Z999⟩,⟨Z1977,Z6426,Z1977,Z1977⟩,⟨Z2985,(R (R (R Z7518 u55 55) u89 89) u119 119),Z2985,Z2985⟩,Z4839⟩,⟨⟨Z1309,Z5681,Z1309,Z1309⟩,⟨Z2208,(R (R Z6737 u68 68) u89 89),Z2208,Z2208⟩,⟨(R Z3153 u117 117),(R (R Z7829 u55 55) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z5002,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨Z1395,Z5714,Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R Z6793 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5133,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1578 32),Z5942,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),Z6957,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3540⟩,⟨⟨Z774,Z5276,Z774,Z774⟩,⟨Z1801,(R Z6260 u75 75),Z1801,Z1801⟩,⟨Z2670,(R Z7360 u75 75),Z2670,Z2670⟩,Z3823⟩,⟨⟨(R (R Z1120 u21 21) u54 54),Z5467,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u112 Z2064 112),Z6548,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R (R Z7562 u55 55) u119 119),Z3031,Z3031⟩,Z4913⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5031,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),Z5751,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u37 Z2313 37),(R (R Z6832 u68 68) u89 89),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3337⟩,⟨⟨Z618,Z5173,Z618,Z618⟩,⟨(R u32 Z1627 32),(R Z6004 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),Z6995,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨Z924,Z5327,Z924,Z924⟩,⟨Z1843,Z6328,Z1843,Z1843⟩,⟨(R u118 Z2778 118),(R Z7412 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3864⟩,⟨⟨(R u85 Z1177 85),Z5563,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2130 u97 97),(R (R Z6640 u55 55) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3056,(R Z7690 u89 89),Z3056,Z3056⟩,Z4933⟩⟩,⟨⟨⟨Z343,Z5062,Z343,Z343⟩,⟨(R Z1490 u21 21),Z5801,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2348,(R (R (R Z6865 u55 55) u68 68) u119 119),Z2348,Z2348⟩,Z3428⟩,⟨⟨(R Z665 u69 69),Z5200,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1649 96),Z6048,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7093,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3670⟩,⟨⟨Z972,Z5356,Z972,Z972⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),(R (R Z6388 u55 55) u119 119),(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨(R u113 Z2933 113),Z7491,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4739⟩,⟨⟨(R u96 Z1232 96),Z5649,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2171 74),(R Z6717 u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3114,Z7751,Z3114,Z3114⟩,Z4949⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5078,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1546 96),Z5852,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3455⟩,⟨⟨Z721,Z5258,Z721,Z721⟩,⟨Z1750,Z6132,Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R Z7305 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨Z1019,Z5380,Z1019,Z1019⟩,⟨Z2010,Z6440,Z2010,Z2010⟩,⟨Z2993,Z7524,Z2993,Z2993⟩,Z4860⟩,⟨⟨(R Z1328 u10 10),Z5693,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2226,(R Z6745 u68 68),Z2226,Z2226⟩,(R Z3179 u54 54),Z4976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25449 ok25449)
