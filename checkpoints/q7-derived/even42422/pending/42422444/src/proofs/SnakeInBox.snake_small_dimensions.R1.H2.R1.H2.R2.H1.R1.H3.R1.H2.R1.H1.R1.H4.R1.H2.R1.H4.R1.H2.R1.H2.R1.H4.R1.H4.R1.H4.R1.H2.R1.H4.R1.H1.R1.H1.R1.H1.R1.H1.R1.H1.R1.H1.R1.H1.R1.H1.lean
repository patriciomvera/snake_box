import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30994 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 837761900606865448) (lf 2113540) (lf 2113540)) (node (lf 7583703057) (lf 10805084196) (lf 7583703057) (lf 7583703057)) (node (lf 8855378520966094717072) (lf 9003083042754686468110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2105593) (lf 1107994367903711268) (lf 2105593) (lf 2105593))) (node (node (lf 95668115996815) (lf 963877534855512118) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416639129) (lf 1071931485487136776) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 134148203773972) (lf 14564384921) (lf 14564384921)) (node (lf 3195179) (lf 8188166182) (lf 3195179) (lf 3195179))) (node (node (lf 119309428007049) (lf 1144046257687216240) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325167) (lf 693631311784656908) (lf 17114325167) (lf 17114325167)) (node (lf 958533) (lf 945838390623223830) (lf 958533) (lf 958533)) (node (lf 3514795) (lf 1098993765584617522) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 6420223629252828135454) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459003467) (lf 693632411296284686) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135041812513849524) (lf 1098962979258777626) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 734173610880778264))) (node (node (node (lf 9463472261) (lf 900814494413422636) (lf 9463472261) (lf 9463472261)) (node (lf 168229171789875) (lf 4563812385) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 84665214124052) (lf 64327135158293) (lf 64327135158293)) (node (lf 3178761) (lf 8188166180) (lf 3178761) (lf 3178761))) (node (node (lf 114910844559497) (lf 1116994973108994106) (lf 114910844559497) (lf 114910844559497)) (node (lf 32439015923739) (lf 74771354435592) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694811) (lf 8188166164) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 115454224400426) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 6862900443329807499280) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 909804095509151756) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 891795197779296278) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277175) (lf 111057922768964) (lf 3277175) (lf 3277175))) (node (node (lf 22542605918217) (lf 6715425577628246376478) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 1071934784022020110) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144050661371592886) (lf 1098962979259252762) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 963859940656201752))) (node (node (node (lf 756688309946753156) (lf 927837191689322542) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1499191) (lf 7453124191697502322696) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 135247849357332) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 115454224252966) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 1080976071694614604) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094009373) (lf 74774978527240) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 693636814174634006) (lf 8389369933) (lf 8389369933)) (node (lf 3457353) (lf 111058862293034) (lf 3457353) (lf 3457353))) (node (node (lf 85837127663781805736280084) (lf 6862900447727854010392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5704818693) (lf 945832893065232396) (lf 5704818693) (lf 5704818693)) (node (lf 132507191861423) (lf 84665214205978) (lf 132507191861423) (lf 132507191861423)) (node (lf 3391869) (lf 135248118464580) (lf 3391869) (lf 3391869))) (node (node (lf 59926403964941) (lf 9298113875234985246772) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967751) (lf 891790796242894862) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827377979483) (lf 3355787300) (lf 69827377979483) (lf 69827377979483)) (lf 963859940924637212))) (node (node (node (lf 112710479093893) (lf 954870335466537012) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252279746710) (lf 7453160220494521352200) (lf 135252279746710) (lf 135252279746710)) (node (lf 1108004270018969750) (lf 130849266024468) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490077) (lf 1071965570347876390) (lf 3490077) (lf 3490077))) (node (node (lf 118209782161559) (lf 1135023665269669972) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 639588115719241740) (lf 4228341791) (lf 4228341791)) (node (lf 729121) (lf 945838390623125526) (lf 729121) (lf 729121)) (node (lf 3277139) (lf 130849266237490) (lf 3277139) (lf 3277139))) (node (node (lf 105014032031887) (lf 9372062965723380514840) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120453641) (lf 1071934784021889038) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443662547) (lf 1071941381091803162) (lf 16443662547) (lf 16443662547)) (node (lf 774708755769425936) (lf 134148606820460) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 131403519221903) (lf 2818842644) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465169) (lf 78072573886478) (lf 5436465169) (lf 5436465169)) (node (lf 69827243729007) (lf 134148203626532) (lf 69827243729007) (lf 69827243729007)) (lf 927831144039825438)))) (node (node (node (node (lf 1597587) (lf 963862690173468712) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 115454224138273) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 82465922400276) (lf 185823505580115) (lf 185823505580115)) (node (lf 3219847) (lf 1071967769371164708) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 1116992774085738550) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 74769609572360) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 945864778902454292) (lf 16711885001) (lf 16711885001)) (node (lf 3326251) (lf 1108019656671526950) (lf 3326251) (lf 3326251))) (node (node (lf 7969822190145161576584) (lf 5756068777307456864272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 76968632811532) (lf 516145) (lf 516145)) (node (lf 16712081577) (lf 1107967979624480790) (lf 16712081577) (lf 16712081577)) (node (lf 3260783) (lf 135247849947186) (lf 3260783) (lf 3260783))) (node (node (lf 3557105701) (lf 7895963155152276619294) (lf 3557105701) (lf 3557105701)) (node (lf 981897982156300482) (lf 693632415188598798) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528440148023) (lf 1071941381092048922) (lf 66528440148023) (lf 66528440148023)) (lf 774708756306296856))) (node (node (node (lf 40133852274697) (lf 963864889196724268) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 17247862852) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771155) (lf 84669643309076) (lf 134704738771155) (lf 134704738771155)) (node (lf 3244303) (lf 1108019656671526948) (lf 3244303) (lf 3244303))) (node (node (lf 7674638256168252833928) (lf 918844288233209928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466222637210) (lf 1107960283043020808) (lf 104466222637210) (lf 104466222637210)) (node (lf 120410684874907) (lf 134148606820372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506497) (lf 135247849619498) (lf 3506497) (lf 3506497))) (node (node (lf 120409073885339) (lf 7895918111459421437968) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 76969169731596) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1957999) (lf 909809596288811030) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 111058862293060) (lf 3424633) (lf 3424633))) (node (node (lf 11879653513) (lf 7896017198347805163550) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 78068681326606) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950812216) (lf 1107970178916728858) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144003925751349272))) (node (node (node (lf 1155085) (lf 963877534318641198) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 639585922064695304) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 111055640772628) (lf 135804250415315) (lf 135804250415315)) (node (lf 3408153) (lf 135247849472038) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 954876383787122766) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 909801898767892488) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 82467935780886) (lf 6376087631) (lf 6376087631)) (node (lf 3244363) (lf 130849266565162) (lf 3244363) (lf 3244363))) (node (node (lf 87971467575436) (lf 7822131139562495524888) (lf 87971467575436) (lf 87971467575436)) (node (lf 179225630408775) (lf 76974001782796) (lf 179225630408775) (lf 179225630408775)) (node (lf 1144046262788374702) (lf 909811792090529818) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359103) (lf 9076743949046417866822) (lf 3359103) (lf 3359103))) (node (node (lf 12617908397) (lf 74775448141832) (lf 12617908397) (lf 12617908397)) (node (lf 113813078204559) (lf 1098956382188945422) (lf 113813078204559) (lf 113813078204559)) (node (lf 13946306041455445753914) (lf 115454224187428) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 756694358199435294))) (node (node (node (lf 918828891648401540) (lf 981891933230809140) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655861) (lf 9076473698983914684424) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 4563812372) (lf 5973401673) (lf 5973401673)) (node (lf 3473695) (lf 945866977925742630) (lf 3473695) (lf 3473695))) (node (node (lf 819742003801809042) (lf 1080981569252753494) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341879) (lf 675616911396077580) (lf 8523341879) (lf 8523341879)) (node (lf 1777825) (lf 82471559675926) (lf 1777825) (lf 1777825)) (node (lf 3359063) (lf 909835981346619442) (lf 3359063) (lf 3359063))) (node (node (lf 855771900802187414) (lf 7379409283991684235292) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12101460473106039078920) (lf 675618011981463566) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727597867061) (lf 84666959085594) (lf 68727597867061) (lf 68727597867061)) (node (lf 837759150552727568) (lf 1108019656939978868) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 130853696299150) (lf 134148203487252) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436416017) (lf 78073513410574) (lf 5436416017) (lf 5436416017)) (node (lf 115457138711701987074490430) (lf 111055641018404) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 963877533244899358)))) (node (node (node (node (lf 2483101701) (lf 1116999921246863400) (lf 2483101701) (lf 2483101701)) (node (lf 11879653521) (lf 134148203511841) (lf 11879653521) (lf 11879653521)) (node (lf 8043744303020015894674) (lf 891795194289242132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 115455969345572) (lf 3293443) (lf 3293443))) (node (node (lf 82209907429036952849072136) (lf 918836589504331834) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 909801896485896200) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 1107994367903711252) (lf 1794139) (lf 1794139)) (node (lf 3522863) (lf 108856349179946) (lf 3522863) (lf 3522863))) (node (node (lf 50029859676187) (lf 6420151563962208682000) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056825) (lf 909804095509135372) (lf 1056825) (lf 1056825)) (node (lf 16644964520) (lf 82470620397590) (lf 16644964520) (lf 16644964520)) (node (lf 3375473) (lf 1108019656671526962) (lf 3375473) (lf 3375473))) (node (node (lf 3020201989) (lf 7822194193255813709854) (lf 3020201989) (lf 3020201989)) (node (lf 1679437) (lf 78067876003854) (lf 1679437) (lf 1679437)) (node (lf 140204444672215) (lf 7748524308352129875994) (lf 140204444672215) (lf 140204444672215)) (lf 810737553325326360))) (node (node (node (lf 84122371432581) (lf 1116987276527599660) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412517) (lf 1098993765584617505) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376307922) (lf 3355738132) (lf 16376307922) (lf 16376307922)) (node (lf 3440913) (lf 111055640805414) (lf 3440913) (lf 3440913))) (node (node (lf 115459056910483) (lf 981894680869027912) (lf 115459056910483) (lf 115459056910483)) (node (lf 1548349) (lf 74774038855688) (lf 1548349) (lf 1548349)) (node (lf 120410617757850) (lf 693636809342795798) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162439) (lf 1071965570347876394) (lf 3162439) (lf 3162439))) (node (node (lf 981886983818403986) (lf 6346382606463792283672) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412161093) (lf 76973062045708) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438094895) (lf 82471560249366) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539321) (lf 115456908869700) (lf 3539321) (lf 3539321))) (node (node (lf 163830319906859) (lf 9297996769550045495326) (lf 163830319906859) (lf 163830319906859)) (node (lf 43435743043599) (lf 945833992576614414) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775554777) (lf 108856349081636) (lf 136905775554777) (lf 136905775554777)) (lf 783715955829489692))) (node (node (node (lf 42334217805837) (lf 1135002774548742190) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 74774038609928) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415255) (lf 134148203528212) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522841) (lf 7248314406) (lf 3522841) (lf 3522841))) (node (node (lf 47832447049751) (lf 1117005968225271886) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 74774978854920) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 82470620135446) (lf 8523604055) (lf 8523604055)) (node (lf 3391821) (lf 1108016358136594474) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 963883583378350274) (lf 1098955282677858316) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 111225898279995991998988336) (lf 1107970178647621658) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3506559) (lf 9076743951245441122378) (lf 3506559) (lf 3506559))) (node (node (lf 1433647) (lf 88520081571852) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 891790796242960398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 114852675792889672658288700) (lf 135247849406500) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878297595452440606))) (node (node (node (lf 43432789811215) (lf 1144013272338382900) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639465) (lf 74769341120520) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 130849266090004) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 1107996566926999590) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 1144031964036055126) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 76970377510924) (lf 12819325111) (lf 12819325111)) (node (lf 1925283) (lf 909809593067323414) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 1107994367903711282) (lf 3359067) (lf 3359067))) (node (node (lf 270367) (lf 7895918118056491204636) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 7453160223793056235534) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852433461) (lf 84669643440154) (lf 7852433461) (lf 7852433461)) (lf 963859940119330832)) (node (node (lf 3288719405) (lf 82472029683734) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 909805197302775822) (lf 16174948559) (lf 16174948559)) (node (lf 140754603065534) (lf 134148203773988) (lf 140754603065534) (lf 140754603065534)) (lf 1134996726899245086)))) (node (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 7248068641) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 1071939182068416532) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 115456908869668) (lf 3449251) (lf 3449251))) (node (node (lf 114908697059465) (lf 963877535123947578) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064422427) (lf 1098953083654029320) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 1071972167417741332) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309875) (lf 134148203626538) (lf 3309875) (lf 3309875))) (node (node (lf 1270064574955225115) (lf 6198817656675055681552) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564857) (lf 1098955282677268492) (lf 1564857) (lf 1564857)) (node (lf 15973834954) (lf 82471559921686) (lf 15973834954) (lf 15973834954)) (node (lf 3506545) (lf 945864778902454340) (lf 3506545) (lf 3506545))) (node (node (lf 161631296618535) (lf 7379481342685233922078) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551710733) (lf 891790796242845710) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204310192311) (lf 9076707896060143026202) (lf 140204310192311) (lf 140204310192311)) (lf 900809545872900120))) (node (node (node (lf 92919001391241) (lf 819750800632234030) (lf 92919001391241) (lf 92919001391241)) (node (lf 12617973941) (lf 639585916427550728) (lf 12617973941) (lf 12617973941)) (node (lf 65426781003847) (lf 115454224138260) (lf 65426781003847) (lf 65426781003847)) (node (lf 3178773) (lf 8187625510) (lf 3178773) (lf 3178773))) (node (node (lf 46730922074117) (lf 1144024267454660680) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107771) (lf 74774978379784) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 7748326147769501958166) (lf 6241869853) (lf 6241869853)) (node (lf 3293511) (lf 945866977925742634) (lf 3293511) (lf 3293511))) (node (node (lf 33537051025429) (lf 6198817661073102192664) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734143692805) (lf 1098955282677383180) (lf 46734143692805) (lf 46734143692805)) (node (lf 140203907735787) (lf 9076897045045469675542) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277179) (lf 8188166212) (lf 3277179) (lf 3277179))) (node (node (lf 26941055131685) (lf 9298113870836938735660) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 1107963581577871374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114361) (lf 130849265991716) (lf 16712114361) (lf 16712114361)) (lf 900809546141335580))) (node (node (node (lf 112709673787525) (lf 900818892459933748) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322647) (lf 675614713446580232) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 4563746836) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375389) (lf 8187838502) (lf 3375389) (lf 3375389))) (node (node (lf 87421443301523) (lf 963886881576763476) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091037) (lf 1098953084057321480) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 82471559659542) (lf 8523603999) (lf 8523603999)) (node (lf 3440975) (lf 108856349327410) (lf 3440975) (lf 3440975))) (node (node (lf 86441664369572614550798350) (lf 6715425574329711493144) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 78067741655054) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 84666959052826) (lf 16175194289) (lf 16175194289)) (node (lf 734172510832263184) (lf 115456909082706) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 61026049810471) (lf 693632416597884942) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1071934784022134798) (lf 1712209) (lf 1712209)) (node (lf 140754468896956) (lf 111055640870948) (lf 140754468896956) (lf 140754468896956)) (lf 878304192522305566))) (node (node (node (lf 96217938927759) (lf 927841589735833654) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 891787497707962376) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 111055641018388) (lf 8120901657) (lf 8120901657)) (node (lf 3326247) (lf 1108000964973576230) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107194376) (lf 1144034163059310682) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 675616917167456268) (lf 12819292335) (lf 12819292335)) (node (lf 133056612024482) (lf 1107967979624415254) (lf 133056612024482) (lf 133056612024482)) (node (lf 3408225) (lf 1098989367538040882) (lf 3408225) (lf 3408225))) (node (node (lf 1319071) (lf 7896026204447548293148) (lf 1319071) (lf 1319071)) (node (lf 972891882211819656) (lf 675618017618608142) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104664330421) (lf 891797393312727066) (lf 139104664330421) (lf 139104664330421)) (lf 1116982327450206224)) (node (node (lf 3288703017) (lf 10804871204) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 9002956941965119864846) (lf 14027432081) (lf 14027432081)) (node (lf 1056889) (lf 945864778902454308) (lf 1056889) (lf 1056889)) (lf 878297596123529256))))) (node (node (node (node (node (lf 1204357) (lf 900812295390167080) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 8657600548) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 9076870019049658892302) (lf 1728595) (lf 1728595)) (node (lf 2105585) (lf 108859839004708) (lf 2105585) (lf 2105585))) (node (node (lf 113260302041231) (lf 981884785264377910) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622839) (lf 1098953083654012936) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 135247849619476) (lf 14564368585) (lf 14564368585)) (node (lf 3244331) (lf 1099009158747635750) (lf 3244331) (lf 3244331))) (node (node (lf 828750302635278472) (lf 1135043456478969976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325151) (lf 693631315676971020) (lf 17114325151) (lf 17114325151)) (node (lf 958501) (lf 82470620250134) (lf 958501) (lf 958501)) (node (lf 3539297) (lf 1108000964973576242) (lf 3539297) (lf 3539297))) (node (node (lf 24741763391493) (lf 6862945487022662680606) (lf 24741763391493) (lf 24741763391493)) (node (lf 181425459019851) (lf 7305604285601620901902) (lf 181425459019851) (lf 181425459019851)) (node (lf 2023543) (lf 909811792090791962) (lf 2023543) (lf 2023543)) (lf 878288798956634136))) (node (node (node (lf 9396355205) (lf 918828892922937388) (lf 9396355205) (lf 9396355205)) (node (lf 168229171806259) (lf 108856349327393) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135043605) (lf 84665750994964) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211529) (lf 1099009158747635748) (lf 3211529) (lf 3211529))) (node (node (lf 7674566190327676371080) (lf 1135009371618508858) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924949035) (lf 74774038790152) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072629275) (lf 1099009158747635732) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375425) (lf 7248314410) (lf 3375425) (lf 3375425))) (node (node (lf 120407194837147) (lf 7379409277394614468624) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 76973062012940) (lf 1548449) (lf 1548449)) (node (lf 62129722466349) (lf 7748542320551616135190) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309943) (lf 1071967769371164740) (lf 3309943) (lf 3309943))) (node (node (lf 10920724719606218145828) (lf 6862999530218191224862) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13960323274) (lf 1098956382188896270) (lf 13960323274) (lf 13960323274)) (node (lf 1144050111280234678) (lf 84670583504922) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 981874339165716504))) (node (node (node (lf 900803498022609028) (lf 927848737299611694) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339772796967) (lf 639585921125171208) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 8187576340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 7248166950) (lf 3293463) (lf 3293463))) (node (node (lf 10182981046451145187332) (lf 1117004868713644108) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8389107757) (lf 8781541966586139164680) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 82465922514966) (lf 6241755165) (lf 6241755165)) (node (lf 3490121) (lf 115455969345578) (lf 3490121) (lf 3490121))) (node (node (lf 85837127663781805736280076) (lf 7379409281792660979736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868503918762827780) (lf 76973062258700) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 140203773485263) (lf 84665751076890) (lf 140203773485263) (lf 140203773485263)) (node (lf 3416479) (lf 7748542346939895201862) (lf 3416479) (lf 3416479))) (node (node (lf 59926403915789) (lf 9371783759039157452854) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 909805195020812302) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827377979451) (lf 4563746852) (lf 69827377979451) (lf 69827377979451)) (lf 1116982328255512604))) (node (node (node (lf 112711552966797) (lf 963869287243235380) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287310998) (lf 675614718144200712) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108003719927611542) (lf 134148203560980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3359007) (lf 1098987168514752550) (lf 3359007) (lf 3359007))) (node (node (lf 100615985488019) (lf 1144030864524427348) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 639588117464072204) (lf 8523341883) (lf 8523341883)) (node (lf 663585) (lf 82470620151830) (lf 663585) (lf 663585)) (node (lf 3293523) (lf 134148203774002) (lf 3293523) (lf 3293523))) (node (node (lf 105014031999119) (lf 6198817663272125448220) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964745) (lf 1098956382188765198) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577880275) (lf 1107970178647638042) (lf 16577880275) (lf 16577880275)) (node (lf 783715955024183312) (lf 135248118464620) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 131404458745999) (lf 4563673108) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 1071934784022282254) (lf 5436448841) (lf 5436448841)) (node (lf 69827243728991) (lf 135247849472036) (lf 69827243728991) (lf 69827243728991)) (lf 954852741804097566)))) (node (node (node (node (lf 106663500726404) (lf 981891932425502760) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879686313) (lf 7248052257) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 82466190835732) (lf 185823505596499) (lf 185823505596499)) (node (lf 3227907) (lf 1098989367538040868) (lf 3227907) (lf 3227907))) (node (node (lf 9346855575561) (lf 1135007172595253302) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 74770146443272) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 108858899480596) (lf 14564270233) (lf 14564270233)) (node (lf 3457325) (lf 134148606820390) (lf 3457325) (lf 3457325))) (node (node (lf 972878685320454280) (lf 5829855753602429288464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 499761) (lf 76969169682444) (lf 499761) (lf 499761)) (node (lf 16174882985) (lf 891795194289618966) (lf 16174882985) (lf 16174882985)) (node (lf 3285391) (lf 8188166194) (lf 3285391) (lf 3285391))) (node (node (lf 2751766533) (lf 6420241643651337650206) (lf 2751766533) (lf 2751766533)) (node (lf 1053955576194228418) (lf 8781343811501069385742) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826975031351) (lf 1107970178647883802) (lf 69826975031351) (lf 69826975031351)) (lf 878296495538143256))) (node (node (node (lf 40134926016521) (lf 981879287706239020) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661834773) (lf 134148203773985) (lf 33538661834773) (lf 33538661834773)) (node (lf 14497259730) (lf 84670582833172) (lf 14497259730) (lf 14497259730)) (node (lf 3293455) (lf 134148606820388) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 927851485340483656) (lf 10403111059) (lf 10403111059)) (node (lf 12752224443) (lf 74774978314248) (lf 12752224443) (lf 12752224443)) (node (lf 14698561738) (lf 693636808403271702) (lf 14698561738) (lf 14698561738)) (node (lf 3522881) (lf 8187838506) (lf 3522881) (lf 3522881))) (node (node (lf 120409073901723) (lf 8043492064049366286352) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 76970377691148) (lf 1630403) (lf 1630403)) (node (lf 69826572574799) (lf 9002956946363166375958) (lf 69826572574799) (lf 69826572574799)) (node (lf 3449251) (lf 115455969345604) (lf 3449251) (lf 3449251))) (node (node (lf 12416524425) (lf 7379535385880762466334) (lf 12416524425) (lf 12416524425)) (node (lf 44535523139655) (lf 78069889286158) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710259286072) (lf 2818883620) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 734173611149213724))) (node (node (node (lf 24740957921293) (lf 981880387217866798) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 74769206771720) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 115454224154644) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424537) (lf 8187691046) (lf 3424537) (lf 3424537))) (node (node (lf 30238650343447) (lf 963883583041880142) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 8781559980984648679432) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 891795194289356822) (lf 8523604059) (lf 8523604059)) (node (lf 3260747) (lf 134148204101674) (lf 3260747) (lf 3260747))) (node (node (lf 103364831715482) (lf 7895918115857467949080) (lf 103364831715482) (lf 103364831715482)) (node (lf 179226167279687) (lf 891789699281633292) (lf 179226167279687) (lf 179226167279687)) (node (lf 1080995317913600174) (lf 945840589646364698) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3383707) (lf 945864781586907206) (lf 3383707) (lf 3383707))) (node (node (lf 11812577420) (lf 639588115115261964) (lf 11812577420) (lf 11812577420)) (node (lf 131405532717199) (lf 1107963581577904142) (lf 131405532717199) (lf 131405532717199)) (node (lf 1702428837122097210) (lf 7248101412) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 774708756708950046))) (node (node (node (lf 918828892453707908) (lf 1080962877555081268) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655849) (lf 675614719083724808) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 108856349179924) (lf 8120901719) (lf 8120901719)) (node (lf 3490079) (lf 111057922768934) (lf 3490079) (lf 3490079))) (node (node (lf 963857191877664914) (lf 1080981571400237142) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 76968230027276) (lf 4228243487) (lf 4228243487)) (node (lf 140751985574048) (lf 82466727870486) (lf 140751985574048) (lf 140751985574048)) (node (lf 3424599) (lf 945864778902454322) (lf 3424599) (lf 3424599))) (node (node (lf 855771900802187406) (lf 7526983236581629083676) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14027399367) (lf 675618012249899022) (lf 14027399367) (lf 14027399367)) (node (lf 66528305913909) (lf 891797393312661530) (lf 66528305913909) (lf 66528305913909)) (lf 900809545336029200)) (node (node (lf 1071961176731410574) (lf 82465788272662) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965201) (lf 8781541969884674048014) (lf 7583965201) (lf 7583965201)) (node (lf 140204310388927) (lf 115454224400420) (lf 140204310388927) (lf 140204310388927)) (lf 981874339568369694)))) (node (node (node (node (lf 4630585349) (lf 1144006675268616232) (lf 4630585349) (lf 4630585349)) (node (lf 16174686377) (lf 135250735710244) (lf 16174686377) (lf 16174686377)) (node (lf 8929188018558074372242) (lf 909809593067159572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3318163) (lf 1071972167417741348) (lf 3318163) (lf 3318163))) (node (node (lf 79724190736521) (lf 927843788759089210) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 945830694041731080) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 111057922768916) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195187) (lf 115454224252970) (lf 3195187) (lf 3195187))) (node (node (lf 50031738724379) (lf 6641512492847125954576) (lf 50031738724379) (lf 50031738724379)) (node (lf 401441) (lf 945832893064970252) (lf 401441) (lf 401441)) (node (lf 16107765928) (lf 1071939182068793366) (lf 16107765928) (lf 16107765928)) (node (lf 3441009) (lf 134148606820402) (lf 3441009) (lf 3441009))) (node (node (lf 3557072901) (lf 7895981169550786134046) (lf 3557072901) (lf 3557072901)) (node (lf 59928551710789) (lf 78068144439310) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204444672183) (lf 9076689881661633511450) (lf 140204444672183) (lf 140204444672183)) (lf 819744752580083736))) (node (node (node (lf 92918464454789) (lf 1135001675037114412) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987412501) (lf 630578715964833800) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376332501) (lf 4563697684) (lf 16376332501) (lf 16376332501)) (node (lf 3457297) (lf 7248101414) (lf 3457297) (lf 3457297))) (node (node (lf 29139004497941) (lf 1080973872671359048) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 1071931485487251464) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 693636810550755350) (lf 6241869909) (lf 6241869909)) (node (lf 3211591) (lf 1098987168514752554) (lf 3211591) (lf 3211591))) (node (node (lf 981886983952621714) (lf 7379400274593406222360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5167980613) (lf 1071933684510441484) (lf 5167980613) (lf 5167980613)) (node (lf 1648386740367253550) (lf 9003083047152732979222) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3187075) (lf 130849266565188) (lf 3187075) (lf 3187075))) (node (node (lf 163831125213227) (lf 6862999537914772619308) (lf 163831125213227) (lf 163831125213227)) (node (lf 61028197556239) (lf 78072573640718) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130777) (lf 111055640772644) (lf 16712130777) (lf 16712130777)) (lf 810737553593761820))) (node (node (node (lf 9887652997286160605188) (lf 1144009973803499566) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65424633159703) (lf 1098953083653881864) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 135247849373716) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244315) (lf 130849266237478) (lf 3244315) (lf 3244315))) (node (node (lf 1252030385236410391) (lf 1135020366734786638) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091061) (lf 9003083039456151584776) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1071939182068531222) (lf 6376054815) (lf 6376054815)) (node (lf 3457357) (lf 130850071887914) (lf 3457357) (lf 3457357))) (node (node (lf 17044242358287) (lf 7600833261072361553944) (lf 17044242358287) (lf 17044242358287)) (node (lf 113263121064130) (lf 1107962482066817036) (lf 113263121064130) (lf 113263121064130)) (node (lf 13577380161132323012656) (lf 84670582915098) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539327) (lf 111058862571594) (lf 3539327) (lf 3539327))) (node (node (lf 26941189349415) (lf 76970377617420) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416656526) (lf 909805195020877838) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 114852675792889672121417788) (lf 8187625508) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 810737553727979550))) (node (node (node (lf 43433863553039) (lf 837769597188259894) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 74769609555976) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 134148203626516) (lf 5973385241) (lf 5973385241)) (node (lf 3227943) (lf 111058862293030) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 1144031966183538774) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 76973061865484) (lf 12819325103) (lf 12819325103)) (node (lf 1990851) (lf 82470620184598) (lf 1990851) (lf 1990851)) (node (lf 3490139) (lf 108859839004722) (lf 3490139) (lf 3490139))) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 13490512009) (lf 675618016679084046) (lf 13490512009) (lf 13490512009)) (node (lf 139104933028053) (lf 1071941381091835930) (lf 139104933028053) (lf 139104933028053)) (lf 963877532305375248)) (node (node (lf 3288719401) (lf 1107967980363235350) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 8781559984283183562766) (lf 14027448465) (lf 14027448465)) (node (lf 1153061708850118846) (lf 135247849619492) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 1144003926154002462)))) (node (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 1378133375436881971) (lf 4563746849) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51132995624981) (lf 1098960780235292692) (lf 51132995624981) (lf 51132995624981)) (node (lf 3482023) (lf 130849266565156) (lf 3482023) (lf 3482023))) (node (node (lf 114910844559503) (lf 981886984287633466) (lf 114910844559503) (lf 114910844559503)) (node (lf 67624059232299) (lf 1107960283042988040) (lf 67624059232299) (lf 67624059232299)) (node (lf 52232909905995) (lf 1098993765584617492) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326259) (lf 135247849472042) (lf 3326259) (lf 3326259))) (node (node (lf 1270064576834273307) (lf 6346391609265000529936) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564849) (lf 76974001520652) (lf 1564849) (lf 1564849)) (node (lf 7584194637) (lf 891795196839772182) (lf 7584194637) (lf 7584194637)) (node (lf 3539313) (lf 108858899480644) (lf 3539313) (lf 3539313))) (node (node (lf 161631833489447) (lf 7527055295275178770462) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551661581) (lf 909805195020763150) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050661371822294) (lf 909811795312066586) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 918823944382414872))) (node (node (node (lf 110511187435657) (lf 837765199141748782) (lf 110511187435657) (lf 110511187435657)) (node (lf 134153036562613) (lf 639585916695986184) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 7248052244) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 4563812390) (lf 3277077) (lf 3277077))) (node (node (lf 46732801155093) (lf 927853684363739212) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 74774039003144) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 693636813235109910) (lf 6241820749) (lf 6241820749)) (node (lf 3342663) (lf 111057922768938) (lf 3342663) (lf 3342663))) (node (node (lf 51129237069845) (lf 6346391613663047041048) (lf 51129237069845) (lf 51129237069845)) (node (lf 4899512325) (lf 1107962482066341900) (lf 4899512325) (lf 4899512325)) (node (lf 132507192090831) (lf 1098960780638715926) (lf 132507192090831) (lf 132507192090831)) (node (lf 3309947) (lf 1108016358136594500) (lf 3309947) (lf 3309947))) (node (node (lf 33538124898341) (lf 8043618181331607306286) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300615) (lf 78073513164814) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641107641) (lf 134148203528228) (lf 136905641107641) (lf 136905641107641)) (lf 918823944650850332))) (node (node (node (lf 95118293082253) (lf 918833290969448500) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954168982) (lf 675614713715015688) (lf 104465954168982) (lf 104465954168982)) (node (lf 1108004270019068102) (lf 111055640805396) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3391773) (lf 909835981346619430) (lf 3391773) (lf 3391773))) (node (node (lf 100615582834835) (lf 981901280086278228) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 1107960283312078856) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 82466727837718) (lf 778333) (lf 778333)) (node (lf 3457359) (lf 111055641018418) (lf 3457359) (lf 3457359))) (node (node (lf 86441664369572614550765582) (lf 7822230218754297856024) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 78068681179150) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174948529) (lf 909811792090546202) (lf 16174948529) (lf 16174948529)) (node (lf 734173610343907344) (lf 1098993765987549266) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 61026049810447) (lf 78069889245198) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465229) (lf 1098956382189010958) (lf 5436465229) (lf 5436465229)) (node (lf 140754468896956) (lf 115454224252964) (lf 140754468896956) (lf 140754468896956)) (lf 900809546275553310))) (node (node (node (lf 113810124972175) (lf 927848737836482614) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 909801896485879816) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 115454224400404) (lf 14564384981) (lf 14564384981)) (node (lf 3424553) (lf 115456908869670) (lf 3424553) (lf 3424553))) (node (node (lf 101715094462601) (lf 1144034165206794330) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 9076473701182937939980) (lf 12819292319) (lf 12819292319)) (node (lf 958573) (lf 82471559708694) (lf 958573) (lf 958573)) (node (lf 3440993) (lf 111058862293042) (lf 3440993) (lf 3440993))) (node (node (lf 1319069) (lf 7822338307344378200092) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 693632410356760590) (lf 1663051) (lf 1663051)) (node (lf 1135043461982863572) (lf 945840589646479386) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1144003925214478352)) (node (node (lf 3288702993) (lf 3355738145) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 9076743918260092289038) (lf 16174948553) (lf 16174948553)) (node (lf 1056881) (lf 108858899480612) (lf 1056881) (lf 1056881)) (lf 810740302842593320))))) (node (node (node (node (node (lf 1335429) (lf 918826693899681832) (lf 1335429) (lf 1335429)) (node (lf 11879702697) (lf 17247535140) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 1071934784827932686) (lf 50033618231379) (lf 50033618231379)) (node (lf 3162371) (lf 945866977925742628) (lf 3162371) (lf 3162371))) (node (node (lf 113261375783055) (lf 981891933365026870) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416622761) (lf 1107960283042971656) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 8187838484) (lf 16711885013) (lf 16711885013)) (node (lf 3260715) (lf 1108016358136594470) (lf 3260715) (lf 3260715))) (node (node (lf 972865490711134344) (lf 1144050655733727352) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9371806279240076607646) (lf 693631316616495116) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 565285) (lf 1071939182068645910) (lf 565285) (lf 565285)) (node (lf 3211631) (lf 130849266565170) (lf 3211631) (lf 3211631))) (node (node (lf 3020234789) (lf 7379454321087469649950) (lf 3020234789) (lf 3020234789)) (node (lf 120410416455883) (lf 7453178238191565750286) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827109511255) (lf 945840589646626842) (lf 69827109511255) (lf 69827109511255)) (lf 756694357796782104))) (node (node (node (lf 1122313) (lf 927836092177694764) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 115454224400417) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 84666958954516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244301) (lf 1108016358136594468) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252850316) (lf 1144016570873266234) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67623924949019) (lf 1071931485487185928) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357961242) (lf 1108016358136594452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440961) (lf 130849266237482) (lf 3440961) (lf 3440961))) (node (node (lf 102814874558611) (lf 7526983229984559317008) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515697) (lf 1071933684510408716) (lf 1515697) (lf 1515697)) (node (lf 7315497005) (lf 909809595349286934) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 1098989367538040900) (lf 3375481) (lf 3375481))) (node (node (lf 10920724719606218145800) (lf 7379508364282998194206) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114362968260748) (lf 1107963581577854990) (lf 114362968260748) (lf 114362968260748)) (node (lf 2039929) (lf 9076870025646728658970) (lf 2039929) (lf 2039929)) (lf 1116982327987077144))) (node (node (node (lf 900812294115631236) (lf 954858789453594670) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 65424767508519) (lf 8781289765007005958152) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 3355754516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326231) (lf 130849266090022) (lf 3326231) (lf 3326231))) (node (node (lf 10182981059645284720644) (lf 1135019267223158860) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8389107741) (lf 9002902895471056437256) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 82466190950422) (lf 8389369885) (lf 8389369885)) (node (lf 3539273) (lf 1098993765584617514) (lf 3539273) (lf 3539273))) (node (node (lf 85837127663781805736230924) (lf 7526983234382605828120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1098955282677530636) (lf 1630279) (lf 1630279)) (node (lf 140203773255855) (lf 84666959036442) (lf 140203773255855) (lf 140203773255855)) (node (lf 3473789) (lf 9076707920249398837318) (lf 3473789) (lf 3473789))) (node (node (lf 90673421238059478307602444) (lf 8043735281518988918842) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 78072573673486) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727731871803) (lf 108856349114404) (lf 68727731871803) (lf 68727731871803)) (lf 1134996726765027356))) (node (node (node (lf 774704907479523460) (lf 963877534721294388) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135252682399894) (lf 8781325793804024987656) (lf 135252682399894) (lf 135252682399894)) (node (lf 1777753) (lf 135247849406484) (lf 1777753) (lf 1777753)) (node (lf 3408159) (lf 1107994367903711270) (lf 3408159) (lf 3408159))) (node (node (lf 118208171532435) (lf 981902377450422358) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 639588120148426764) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 1071939182068547606) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342675) (lf 135247849619506) (lf 3342675) (lf 3342675))) (node (node (lf 7010483411371519295630) (lf 6346391615862070296604) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135164195684672269221896) (lf 5682272792713718054926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007157) (lf 84670582931482) (lf 2007157) (lf 2007157)) (node (lf 810737552788455440) (lf 1099009159150338158) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 104465417232526) (lf 8657600532) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448785) (lf 1098956382189158414) (lf 5436448785) (lf 5436448785)) (node (lf 115457138711704186634616894) (lf 8187691044) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 954870333990141982)))) (node (node (node (node (lf 1089541) (lf 1080956280485314600) (lf 1089541) (lf 1089541)) (node (lf 11879686289) (lf 10805411876) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 82466727706644) (lf 120410953392339) (lf 120410953392339)) (node (lf 3260675) (lf 1107996566926999588) (lf 3260675) (lf 3260675))) (node (node (lf 82209907356971112272592904) (lf 1144014371850010678) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 74771354402824) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1071965570347876372) (lf 16711884953) (lf 16711884953)) (node (lf 3506477) (lf 135248118464550) (lf 3506477) (lf 3506477))) (node (node (lf 1269787) (lf 6198790635077291409424) (lf 1269787) (lf 1269787)) (node (lf 499745) (lf 76970377641996) (lf 499745) (lf 499745)) (node (lf 16711753897) (lf 909809593067536406) (lf 16711753897) (lf 16711753897)) (node (lf 3309935) (lf 1099009158747635762) (lf 3309935) (lf 3309935))) (node (node (lf 29140078338053) (lf 7379472335485979164702) (lf 29140078338053) (lf 29140078338053)) (node (lf 1053962173263995074) (lf 9076491716680959082510) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1684412239320891446) (lf 84670583177242) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 783715955561054232))) (node (node (node (lf 40134926082057) (lf 981891932693938220) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299827) (lf 135247849619489) (lf 64325524299827) (lf 64325524299827)) (node (lf 134154915848402) (lf 2550431764) (lf 134154915848402) (lf 134154915848402)) (node (lf 3375377) (lf 135248118464548) (lf 3375377) (lf 3375377))) (node (node (lf 14161207443) (lf 954873083104755784) (lf 14161207443) (lf 14161207443)) (node (lf 12617998490) (lf 74771354501128) (lf 12617998490) (lf 12617998490)) (node (lf 14698561690) (lf 693636808537489430) (lf 14698561690) (lf 14698561690)) (node (lf 3547567) (lf 945864778902454314) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759250) (lf 9297870661063897497616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1663171) (lf 891789696731267084) (lf 1663171) (lf 1663171)) (node (lf 69826572574767) (lf 9076743922658138800150) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473785) (lf 1098993765584617540) (lf 3473785) (lf 3473785))) (node (node (lf 101166882300040) (lf 7527109338470707314718) (lf 101166882300040) (lf 101166882300040)) (node (lf 52232104534087) (lf 891790796242862094) (lf 52232104534087) (lf 52232104534087)) (node (lf 13872528070710125068344) (lf 3355754532) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 878288799225069596))) (node (node (node (lf 42333143965709) (lf 1080959579020197934) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258007) (lf 74770146295816) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 7248068628) (lf 135804250415303) (lf 135804250415303)) (node (lf 3473689) (lf 111055641018406) (lf 3473689) (lf 3473689))) (node (node (lf 47830836387863) (lf 981897979403911246) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 9002920909869565952008) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 909809593067274262) (lf 6376087583) (lf 6376087583)) (node (lf 3293515) (lf 135247849947178) (lf 3293515) (lf 3293515))) (node (node (lf 846764701413228684) (lf 8855148807692109463576) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 179226167328839) (lf 8781596011980690964492) (lf 179226167328839) (lf 179226167328839)) (node (lf 1144045712696787118) (lf 84669643391002) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3441023) (lf 1107994368172539974) (lf 3441023) (lf 3441023))) (node (node (lf 103365905588364) (lf 675616918576742412) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 78073513197582) (lf 131405532684431) (lf 131405532684431)) (node (lf 1702429936633724986) (lf 130849266024484) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 878296495940796446))) (node (node (node (lf 1171471) (lf 1116991674574110772) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 693629111821877256) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 115454224252948) (lf 5973401625) (lf 5973401625)) (node (lf 3522847) (lf 1071967769371164710) (lf 3522847) (lf 3522847))) (node (node (lf 963870386017198226) (lf 1117010366271782998) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341871) (lf 76968364245004) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 82467935830038) (lf 1990891) (lf 1990891)) (node (lf 3473751) (lf 1071965570347876402) (lf 3473751) (lf 3473751))) (node (node (lf 855771900802154638) (lf 7600770212876601507868) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 114912455614601) (lf 675618012786769934) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389566517) (lf 909811792090578970) (lf 8389566517) (lf 8389566517)) (lf 918823943845543952)) (node (node (lf 130854635823246) (lf 82472029470742) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027448525) (lf 9076689875064563744782) (lf 14027448525) (lf 14027448525)) (node (lf 140754603131118) (lf 7248314404) (lf 140754603131118) (lf 140754603131118)) (lf 981891931754414110)))) (node (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 1409392645) (lf 1409392645)) (node (lf 16174686353) (lf 8187576353) (lf 16174686353) (lf 16174686353)) (node (lf 8929206032956583854226) (lf 945838390622994452) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3326211) (lf 1098993765584617508) (lf 3326211) (lf 3326211))) (node (node (lf 97316511015053) (lf 954865386523361338) (lf 97316511015053) (lf 97316511015053)) (node (lf 33539064487979) (lf 74774038757384) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978131) (lf 1107996566926999572) (lf 67626206978131) (lf 67626206978131)) (node (lf 3227955) (lf 7248166954) (lf 3227955) (lf 3227955))) (node (node (lf 50031738740763) (lf 6862873421732043227152) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 76973061996556) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16644636840) (lf 1098960780235669526) (lf 16644636840) (lf 16644636840)) (node (lf 3457393) (lf 135248118464562) (lf 3457393) (lf 3457393))) (node (node (lf 10773132750418941878276) (lf 8043555122140730982430) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 42336231399437) (lf 78068681310222) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775308983) (lf 891797396802551834) (lf 136905775308983) (lf 136905775308983)) (lf 837759151089598488))) (node (node (node (lf 110510650499205) (lf 1144008874291871788) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987297813) (lf 630578721870413832) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 108856349065236) (lf 1761367) (lf 1761367)) (node (lf 3490065) (lf 134148203560998) (lf 3490065) (lf 3490065))) (node (node (lf 46731190542357) (lf 1117002669690388552) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 1098953083654127624) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 7305604289999667413014) (lf 6241869901) (lf 6241869901)) (node (lf 3227975) (lf 1107994367903711274) (lf 3227975) (lf 3227975))) (node (node (lf 1286173) (lf 7600761203478323494936) (lf 1286173) (lf 1286173)) (node (lf 42336097181701) (lf 76974001569804) (lf 42336097181701) (lf 42336097181701)) (node (lf 1648379043718479918) (lf 9076870023447705403414) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3219847) (lf 134148204101700) (lf 3219847) (lf 3219847))) (node (node (lf 163831125229611) (lf 7822230229749414133804) (lf 163831125229611) (lf 163831125229611)) (node (lf 61028197523471) (lf 1071934784022036494) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712130745) (lf 115454224154660) (lf 16712130745) (lf 16712130745)) (lf 819744752848519196))) (node (node (node (lf 9887797121270329483268) (lf 819754099167117364) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407757334) (lf 5682272789415183171592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 8187592724) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 134148203773990) (lf 3277083) (lf 3277083))) (node (node (lf 1252047979033067543) (lf 1144027565989544014) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12684992669) (lf 9076870015751124008968) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 1098960780235407382) (lf 8523604047) (lf 8523604047)) (node (lf 3490125) (lf 1108019656671526954) (lf 3490125) (lf 3490125))) (node (node (lf 86440483642843358226989070) (lf 7895981166252251250712) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117661167575234) (lf 76974002110476) (lf 117661167575234) (lf 117661167575234)) (node (lf 13577380161132188794928) (lf 84665214222362) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 734170311808974864) (lf 9076870052035007725642) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 34637770743847) (lf 891789696731193356) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416623758) (lf 945833992576712718) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 114852675792886373586534460) (lf 4563812388) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 819744752982736926))) (node (node (node (lf 43433863667727) (lf 900819991971561526) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 74770146426888) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 135247849472020) (lf 8120901705) (lf 8120901705)) (node (lf 3260711) (lf 115455969345574) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107210772) (lf 1117012565295038554) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 1098955282677137420) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 1071939182068580374) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 111057922768946) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 14027399305) (lf 8781325797102559870990) (lf 14027399305) (lf 14027399305)) (node (lf 139104933028021) (lf 84670582964250) (lf 139104933028021) (lf 139104933028021)) (lf 981874338628845584)) (node (node (lf 3288719377) (lf 84670582890522) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 909805198242299918) (lf 14027432137) (lf 14027432137)) (node (lf 1056895) (lf 8187838500) (lf 1056895) (lf 1056895)) (lf 774711505823563816)))) (node (node (node (node (lf 4630683653) (lf 878301994438541356) (lf 4630683653) (lf 4630683653)) (node (lf 1378133375436881971) (lf 115454224187425) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158341) (lf 1107967979624251412) (lf 64327135158341) (lf 64327135158341)) (node (lf 3514795) (lf 134148204101668) (lf 3514795) (lf 3514795))) (node (node (lf 97316510998665) (lf 981891933633462330) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638576115755) (lf 74774978281480) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626072694859) (lf 134148204101652) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424565) (lf 108856349327402) (lf 3424565) (lf 3424565))) (node (node (lf 1270064576834289691) (lf 6420178585559972954128) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564833) (lf 76970377658380) (lf 1564833) (lf 1564833)) (node (lf 7584194605) (lf 9002902903167637831702) (lf 7584194605) (lf 7584194605)) (node (lf 3211639) (lf 1107994367903711300) (lf 3211639) (lf 3211639))) (node (node (lf 161631833538599) (lf 7822203200455068467230) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344237589254090412032012) (lf 945833992576598030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144050661371822262) (lf 8781596019677272358938) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 927831143637172248))) (node (node (node (lf 110512261177481) (lf 900815593925050414) (lf 110512261177481) (lf 110512261177481)) (node (lf 16376070325) (lf 639585918440816648) (lf 16376070325) (lf 16376070325)) (node (lf 65426781003799) (lf 130849265975316) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326229) (lf 108856349179942) (lf 3326229) (lf 3326229))) (node (node (lf 46731190509573) (lf 963882481382768716) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 1071931485487398920) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 8781343815899115896854) (lf 8389369941) (lf 8389369941)) (node (lf 3375433) (lf 1071967769371164714) (lf 3375433) (lf 3375433))) (node (node (lf 85835946946058649289785356) (lf 6420178589958019465240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5704884293) (lf 76974001635340) (lf 5704884293) (lf 5704884293)) (node (lf 140203907735759) (lf 1107967979893473302) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342715) (lf 130850071887940) (lf 3342715) (lf 3342715))) (node (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967755) (lf 78068681359374) (lf 131405666967755) (lf 131405666967755)) (node (lf 16711884985) (lf 135247849373732) (lf 16711884985) (lf 16711884985)) (lf 927831143905607708))) (node (node (node (lf 112710479126669) (lf 927840490224205876) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682408119) (lf 675614714251886600) (lf 135252682408119) (lf 135252682408119)) (node (lf 972895731106496662) (lf 115454224187412) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3440925) (lf 945864778902454310) (lf 3440925) (lf 3440925))) (node (node (lf 100615985504407) (lf 1080980469741125716) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 639588115316588556) (lf 4228341815) (lf 4228341815)) (node (lf 778273) (lf 82467935797270) (lf 778273) (lf 778273)) (node (lf 3195219) (lf 115454224400434) (lf 3195219) (lf 3195219))) (node (node (lf 87421577519247) (lf 7896017195049270280216) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166964805) (lf 78069889138702) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153054011731607728) (lf 945840589646381082) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 878288798419763216) (lf 1108000965242306642) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 61026049777679) (lf 78072573599758) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 78073513263118) (lf 5436465225) (lf 5436465225)) (node (lf 17181941948) (lf 7248166948) (lf 17181941948) (lf 17181941948)) (lf 900827138461597726))) (node (node (node (lf 113811198713999) (lf 954863187500105782) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 945830694041714696) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 7248314388) (lf 14564384969) (lf 14564384969)) (node (lf 3506473) (lf 130849266565158) (lf 3506473) (lf 3506473))) (node (node (lf 119307280507017) (lf 1117024659922944112) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 693631310845132812) (lf 17114325175) (lf 17114325175)) (node (lf 892997) (lf 82467935895574) (lf 892997) (lf 892997)) (node (lf 3473761) (lf 115455969345586) (lf 3473761) (lf 3473761))) (node (node (lf 1319065) (lf 9298077833243826683932) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 693632410490978318) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135043461982863540) (lf 84669643505690) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 734172511369134104)) (node (node (lf 3288670225) (lf 8657453092) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 945833995261329422) (lf 14027399313) (lf 14027399313)) (node (lf 2105599) (lf 1071965570347876388) (lf 2105599) (lf 2105599)) (lf 819747502097350696))))) (node (node (node (node (node (lf 1335443) (lf 927833893154439208) (lf 1335443) (lf 1335443)) (node (lf 11879702673) (lf 108856349065249) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 82465788182548) (lf 185823237144659) (lf 185823237144659)) (node (lf 3195139) (lf 111057922768932) (lf 3195139) (lf 3195139))) (node (node (lf 113261375897743) (lf 1080963977066709046) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416622745) (lf 74774978265096) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 909835981346619412) (lf 14564368537) (lf 14564368537)) (node (lf 3309867) (lf 130850071887910) (lf 3309867) (lf 3309867))) (node (node (lf 972878685320454294) (lf 1144052854756982908) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516157) (lf 76968364376076) (lf 516157) (lf 516157)) (node (lf 16712081609) (lf 1098960780235522070) (lf 16712081609) (lf 16712081609)) (node (lf 3244399) (lf 134148204101682) (lf 3244399) (lf 3244399))) (node (node (lf 29139809902597) (lf 7600815249972386922526) (lf 29139809902597) (lf 29139809902597)) (node (lf 129207314800843) (lf 7748326143371455447054) (lf 129207314800843) (lf 129207314800843)) (node (lf 69827109511223) (lf 84669643653146) (lf 69827109511223) (lf 69827109511223)) (lf 878294296514854936))) (node (node (node (lf 22541666230281) (lf 954857689941966892) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 10805411908) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400518164) (lf 891797393312530452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211535) (lf 130850071887908) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252850312) (lf 918844286085726280) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924883483) (lf 1098953083654062088) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357895706) (lf 1108019656671526932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473729) (lf 134148203773994) (lf 3473729) (lf 3473729))) (node (node (lf 120407060603027) (lf 7822131135164449013776) (lf 120407060603027) (lf 120407060603027)) (node (lf 1450145) (lf 1107962482066243596) (lf 1450145) (lf 1450145)) (node (lf 68726792233005) (lf 8781559988681230073878) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408249) (lf 1107996566926999620) (lf 3408249) (lf 3408249))) (node (node (lf 10920724719606218129416) (lf 7600869293167915466782) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13960323212) (lf 78073513148430) (lf 13960323212) (lf 13960323212)) (node (lf 13872528070710259515480) (lf 1071941381897699354) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1134996726496591896))) (node (node (node (lf 900812294652502148) (lf 963865988708352046) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638307680295) (lf 9002650693891923230728) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 4563714068) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375385) (lf 134148203626534) (lf 3375385) (lf 3375385))) (node (node (lf 10182981059645553156100) (lf 1144026466477916236) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685107381) (lf 9076689871766028861448) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 82466727821334) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 115456908869674) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186381) (lf 7600770210677578252312) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 1107962482066489356) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144046262788374734) (lf 891797393312612378) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3506557) (lf 909835984567877702) (lf 3506557) (lf 3506557))) (node (node (lf 103365905588364) (lf 9298113888429124780108) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532717255) (lf 1071934784022069262) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827243499579) (lf 111055640805412) (lf 69827243499579) (lf 69827243499579)) (lf 1144003926019784732))) (node (node (node (lf 918820095555379332) (lf 981883685752750132) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 9002686722688942260232) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 8187625492) (lf 5973401685) (lf 5973401685)) (node (lf 3440927) (lf 108859839004710) (lf 3440927) (lf 3440927))) (node (node (lf 118209782210711) (lf 981902379597906006) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 8781289767206029213708) (lf 4228309023) (lf 4228309023)) (node (lf 1777873) (lf 1107967979624382486) (lf 1777873) (lf 1777873)) (node (lf 3391829) (lf 8187838514) (lf 3391829) (lf 3391829))) (node (node (lf 720663361889681550) (lf 6420178592157042720796) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12101460473106039095304) (lf 675618011847245838) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727597867093) (lf 84665751126042) (lf 68727597867093) (lf 68727597867093)) (node (lf 819744752043212816) (lf 1108016358405095534) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 130854635831471) (lf 115454224113684) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965257) (lf 1107963581578117134) (lf 7583965257) (lf 7583965257)) (node (lf 115457138711704186097745982) (lf 108856349327396) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 963859941058854942)))) (node (node (node (node (lf 1409359877) (lf 1116985077504344104) (lf 1409359877) (lf 1409359877)) (node (lf 16174686381) (lf 17247862820) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056162730178) (lf 82467935666196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3285391) (lf 111058862293028) (lf 3285391) (lf 3285391))) (node (node (lf 82209907429036952849072140) (lf 900822190994817082) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 891787497707978760) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 1098987168514752532) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457327) (lf 4563812394) (lf 3457327) (lf 3457327))) (node (node (lf 32437673631771) (lf 6346364587667236257808) (lf 32437673631771) (lf 32437673631771)) (node (lf 466977) (lf 891789696731217932) (lf 466977) (lf 466977)) (node (lf 16644964552) (lf 945838390623371286) (lf 16644964552) (lf 16644964552)) (node (lf 3342703) (lf 1108016358136594482) (lf 3342703) (lf 3342703))) (node (node (lf 3557138469) (lf 7527046288075924013086) (lf 3557138469) (lf 3557138469)) (node (lf 1053962173398212802) (lf 693632416128122894) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1684415537855774774) (lf 7453376403172240179226) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 878297595049787416))) (node (node (node (lf 9740205143287027277828) (lf 1080958479508570156) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 29140480991253) (lf 909835981346619425) (lf 29140480991253) (lf 29140480991253)) (node (lf 134154915848402) (lf 2818867220) (lf 134154915848402) (lf 134154915848402)) (node (lf 3408145) (lf 4563746854) (lf 3408145) (lf 3408145))) (node (node (lf 14161240211) (lf 963880282359513160) (lf 14161240211) (lf 14161240211)) (node (lf 12752216218) (lf 891787497708077064) (lf 12752216218) (lf 12752216218)) (node (lf 14698496154) (lf 693636808805924886) (lf 14698496154) (lf 14698496154)) (node (lf 3342661) (lf 108858899480618) (lf 3342661) (lf 3342661))) (node (node (lf 981871590655615122) (lf 5829873772398985314328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1728707) (lf 909804095509184524) (lf 1728707) (lf 1728707)) (node (lf 62129856700463) (lf 945838393307840534) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506553) (lf 1108000964973576260) (lf 3506553) (lf 3506553))) (node (node (lf 32438747504683) (lf 7822257243650597011486) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 909805195020779534) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130805) (lf 4563714084) (lf 16712130805) (lf 16712130805)) (lf 774708756574732316))) (node (node (node (lf 42334217707533) (lf 1116988376039227438) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307581975) (lf 74771354255368) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 130849265991700) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490073) (lf 115454224400422) (lf 3490073) (lf 3490073))) (node (node (lf 47832447000599) (lf 1080977171206242382) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 1071931485487726600) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 945838390623109142) (lf 6376054863) (lf 6376054863)) (node (lf 3342667) (lf 8188166186) (lf 3342667) (lf 3342667))) (node (node (lf 103364831715468) (lf 7379472332187444281368) (lf 103364831715468) (lf 103364831715468)) (node (lf 118211393167559) (lf 1071933684510982156) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 1071941381091786778) (lf 1974385) (lf 1974385)) (node (lf 3473791) (lf 8781596046065551425610) (lf 3473791) (lf 3473791))) (node (node (lf 12617883788) (lf 76968230133772) (lf 12617883788) (lf 12617883788)) (node (lf 1071971074416656582) (lf 78069889384462) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2072701) (lf 134148203560996) (lf 2072701) (lf 2072701)) (lf 783715955963707422))) (node (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 693629111956094984) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 7248166932) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 1098989367538040870) (lf 3309861) (lf 3309861))) (node (node (lf 963870386419851410) (lf 1135024764781297750) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 76969169551372) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 891795194289405974) (lf 1925315) (lf 1925315)) (node (lf 3539287) (lf 1098987168514752562) (lf 3539287) (lf 3539287))) (node (node (lf 1318945) (lf 7822131141761518780444) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 675618013994729486) (lf 14564270279) (lf 14564270279)) (node (lf 68727329169461) (lf 945840589646413850) (lf 68727329169461) (lf 68727329169461)) (lf 927831143100301328)) (node (node (lf 1450033) (lf 82467935756310) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 7748542316153569624078) (lf 14027448521) (lf 14027448521)) (node (lf 140754603131070) (lf 130849266237476) (lf 140754603131070) (lf 140754603131070)) (lf 1116982328389730334)))) (node (node (node (node (lf 2483134469) (lf 878297596391964716) (lf 2483134469) (lf 2483134469)) (node (lf 8855234388183685070992) (lf 4563714081) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206034056095482002) (lf 82470620020756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3350935) (lf 1108000964973576228) (lf 3350935) (lf 3350935))) (node (node (lf 114908697059469) (lf 963872585778118714) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624059232307) (lf 1071931485487153160) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626206978123) (lf 115455969345556) (lf 67626206978123) (lf 67626206978123)) (node (lf 3277107) (lf 130849266090026) (lf 3277107) (lf 3277107))) (node (node (lf 1270046982769180699) (lf 5829873768000938803216) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564861) (lf 1071933684510392332) (lf 1564861) (lf 1564861)) (node (lf 16040943819) (lf 1107967979624628246) (lf 16040943819) (lf 16040943819)) (node (lf 3482023) (lf 909835981346619460) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 6641611579735509680158) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 78069889269774) (lf 51132458688525) (lf 51132458688525)) (node (lf 140204310421719) (lf 909811794372542490) (lf 140204310421719) (lf 140204310421719)) (lf 878304192119652376))) (node (node (node (lf 92919001325701) (lf 810743601377476654) (lf 92919001325701) (lf 92919001325701)) (node (lf 93091568025198314593222676) (lf 5534662808028219293704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641470535) (lf 111055640756244) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522833) (lf 135247849406502) (lf 3522833) (lf 3522833))) (node (node (lf 29138736029701) (lf 1135017068199903304) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094124061) (lf 1107960283043086344) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 7453178242589612261398) (lf 8389369947) (lf 8389369947)) (node (lf 3260743) (lf 108859839004714) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 7895909108658213191704) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704851525) (lf 76973062111244) (lf 5704851525) (lf 5704851525)) (node (lf 1648386740299874350) (lf 1071939182874443798) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3244411) (lf 135247849947204) (lf 3244411) (lf 3244411))) (node (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1098956382188912654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114393) (lf 7248068644) (lf 16712114393) (lf 16712114393)) (lf 837759151358033948))) (node (node (node (lf 86321394720901) (lf 837768497676632116) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669463) (lf 675614713312362504) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 3355787284) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293467) (lf 135247849619494) (lf 3293467) (lf 3293467))) (node (node (lf 1252047979033116695) (lf 963886879429279828) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091053) (lf 1071931486293049352) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1107967979624366102) (lf 6375989279) (lf 6375989279)) (node (lf 3359055) (lf 135248118464554) (lf 3359055) (lf 3359055))) (node (node (lf 86441664369572614550798358) (lf 8043555118842196099096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570228418) (lf 9076897039547911536652) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175194321) (lf 84665751093274) (lf 16175194321) (lf 16175194321)) (node (lf 878285499884830736) (lf 1107996567195795530) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 25841409253391) (lf 76973061971980) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071970524325265550) (lf 78072573739022) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17181942004) (lf 108856349179940) (lf 17181942004) (lf 17181942004)) (lf 837759151492251678))) (node (node (node (lf 1216014783430770703) (lf 918834390481076278) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 74771354386440) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 108856349327380) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 1098993765584617510) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252200188107210760) (lf 1135026963804553306) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 76974001389580) (lf 17114325179) (lf 17114325179)) (node (lf 1597603) (lf 1098960780235456534) (lf 1597603) (lf 1597603)) (node (lf 3375457) (lf 1071967769371164722) (lf 3375457) (lf 3375457))) (node (node (lf 270353) (lf 9371657643955939688476) (lf 270353) (lf 270353)) (node (lf 14564270217) (lf 9076473702282449567758) (lf 14564270217) (lf 14564270217)) (node (lf 136905641074869) (lf 84666959151130) (lf 136905641074869) (lf 136905641074869)) (lf 1080953530431176720)) (node (node (lf 7583703087) (lf 84671053381658) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 8781596013080202592270) (lf 16174948557) (lf 16174948557)) (node (lf 1056893) (lf 909835981346619428) (lf 1056893) (lf 1056893)) (lf 783718705078321192)))) (node (node (node (node (lf 4630814725) (lf 837764099630121004) (lf 4630814725) (lf 4630814725)) (node (lf 168228903354419) (lf 7248101409) (lf 168228903354419) (lf 168228903354419)) (node (lf 46734814781461) (lf 84664811470868) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 135247849947172) (lf 3547567) (lf 3547567))) (node (node (lf 114908697043081) (lf 1080966176089964602) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576050203) (lf 74770146476040) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 135247849947156) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359031) (lf 111055641018410) (lf 3359031) (lf 3359031))) (node (node (lf 87421711769747) (lf 6641539514444890226704) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548473) (lf 891789696731234316) (lf 1548473) (lf 1548473)) (node (lf 68727060930637) (lf 9076689879462610255894) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 945866977925742660) (lf 3252619) (lf 3252619))) (node (node (lf 1384489) (lf 9297942726354516951070) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 78072573624334) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117028513516011702) (lf 945840592331096090) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 954852741401444376))) (node (node (node (lf 110512261243017) (lf 918829992434565166) (lf 110512261243017) (lf 110512261243017)) (node (lf 16376103093) (lf 7305550239107557474312) (lf 16376103093) (lf 16376103093)) (node (lf 65427317907527) (lf 134148203511828) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211543) (lf 111055640870950) (lf 3211543) (lf 3211543))) (node (node (lf 46732801187861) (lf 981896879892283468) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 1107960283043233800) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 9076491721079005593622) (lf 6241820701) (lf 6241820701)) (node (lf 3424585) (lf 1107996566926999594) (lf 3424585) (lf 3424585))) (node (node (lf 85837127537679366701088780) (lf 6641539518842936737816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5167947781) (lf 909804095509397516) (lf 5167947781) (lf 5167947781)) (node (lf 140203907735727) (lf 84664945770522) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375485) (lf 134148606820420) (lf 3375485) (lf 3375485))) (node (node (lf 59926403964965) (lf 9297996781644673400884) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300559) (lf 78069889318926) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445854497302812229816) (lf 8187592740) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 954852741669879836))) (node (node (node (lf 112711552868493) (lf 954862087988478004) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287310998) (lf 7305586267904576503816) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108004270019068054) (lf 7248101396) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3473693) (lf 108858899480614) (lf 3473693) (lf 3473693))) (node (node (lf 118208171548823) (lf 1117009266760155220) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 639588115450806284) (lf 4228341807) (lf 4228341807)) (node (lf 761889) (lf 891795194289373206) (lf 761889) (lf 761889)) (node (lf 3227987) (lf 7248314418) (lf 3227987) (lf 3227987))) (node (node (lf 105014032031895) (lf 7896026202248525037592) (lf 105014032031895) (lf 105014032031895)) (node (lf 40136939708425) (lf 78072573493262) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577896691) (lf 84669643407386) (lf 16577896691) (lf 16577896691)) (node (lf 756694357259911184) (lf 1108019656671527020) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 91277957943850287122137102) (lf 2416189460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 909805195021025294) (lf 7583965263) (lf 7583965263)) (node (lf 2089087) (lf 130849266090020) (lf 2089087) (lf 2089087)) (lf 918823944785068062))) (node (node (node (lf 113811198828687) (lf 963870386754863158) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 74774038741000) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 130849266237460) (lf 16711885015) (lf 16711885015)) (node (lf 3522857) (lf 134148204101670) (lf 3522857) (lf 3522857))) (node (node (lf 119309428007063) (lf 1135039058432458864) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 693631311247785996) (lf 12819226783) (lf 12819226783)) (node (lf 892965) (lf 891795194289471510) (lf 892965) (lf 892965)) (node (lf 3490145) (lf 1071972167417741362) (lf 3490145) (lf 3490145))) (node (node (lf 1319057) (lf 9298113862040845713436) (lf 1319057) (lf 1319057)) (node (lf 181424653697099) (lf 693632410759413774) (lf 181424653697099) (lf 181424653697099)) (node (lf 1117027414004367540) (lf 1071941381091901466) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 878287699444989976)) (node (node (lf 7583703081) (lf 4563697697) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 1071934784022609934) (lf 16174948497) (lf 16174948497)) (node (lf 2105597) (lf 1098987168514752548) (lf 2105597) (lf 2105597)) (lf 878301994170105896))))))
set_option maxRecDepth 524288 in
private def p30994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc2ec45d78bfe175a834c17f20d141860be90608d4b0c54352867b8e5619ea3a2c2230d2e06ca355c31509ca1d1435546a38d460c52852c3150d5a1aaa7f2c223036a1a5e7f28696a147057404150a1879a0d5a84fc09300d141e60559078a13b0e0c84dc6c9081507b621c849d1f7507a60f4831b03d91cee2b084f884bf02b412f46cd8b9a1cec366460d8c1a000284cc0212089425e2508408a12b090421a906e8c571bd4315509388820d32848c4a10815182e30580008ddb1b6c38b86eca11f12a41c747218e161c8239cc70b0e7142361a68f7b0d013efe7df819ca10b42141a647078e3e1c1a845c49d1f233e441c1508989460e0a843c2a52045421635a85e10e3e1c1c29b5083875241da840c19d20ff184433b507d800206d4341860aa0f702ac0ae80eea0f3057409946898d121734350873ca0ef0d34359c0010d661cd4303500b8e6a402a83ac5e10a6d41ce0ae80868e0b1cd4382507187520e0a837cfc3033941661cc81c11fa73f4c0d9465181f20d9c82c8650a04f17ec813506d841a0292835c53506fe3e2c386506987fe0854053506785b21772803c3ed200d198e010814886170564331874b0c5a1964047830b028541961fa84ea8aa717ec2a945db87fa02922bcc5790bb5053e0bd814e839b08340e644db89be136c0668f8f02ae418e81986468e7f40cc39f506181c20a0482d505f88fa0fbc275505d8a0e1424022439f86620f8c1cf503789ca40dc0ad436588de0cc41b24f8f88da033407a4c6b846208d4635411780023e3c08b463389ca18cc07a505b8902041a33cc6790335416635686c4a0af1c6431ac7010c69414e10083eb011d0516262814520a6175282ac17504f611e407a903d0b59414e3a386618e021982828c55f09f119b619584f88c3f187c3364fd59faa1552827c2a70365412e0b9904aa09b11c40b9827b016a412e07c865b02811d0616284c50ba21d042d45049881a10aa823c27502e611e405980f4a08b02ac0055043862a03dc352864b8e56192a80bd01706294106325872b0c611a7e3a5869e8df31be40a1503f84f616a407c903d8e5e193e380864ea07703847f14145858a051281cc4e5011e186c37e5037a0661bda319c64b0e561bea30dc61b0c6540d638890338e96198a818c58f0d261c7639a871ca05f101c7d3821e945319d47ca821e941f28a450746378c3e18da514c5051451196e32d87430c911c5630d8714a05b1cb4360c7170d8119fe30f867ea05714140d3502984020fac2aa47418e4e1b9e3a18740884b159c23884bd0b5a10943738726a04f07fc2aa502585463ea27e0c40b0dc30004370870b0c191cce0ae812e8c431ccc31046798cf23f041a55023849219c2810c45506ad407e057800aa03b1274204501b8bfa13aa80cc46b0bf209bc17285890e51405e30c86a4a02b1be40a24125824a002a37fc2d1029705ec0a5442789ca1bfc21350118bea12cc2e384e520221792809c4e51fb640467fa86f6a01f0cbc22e4729862a1ca435247498e921d2c39f500d82f60b2c1788328a0171acc1a5442d890610b2804c3850745401e1c283d0a00b1a247e08348a00708140f25001895e10427fbcff706293ffe1928ffd863207927fdc24918a525862fa85f912c13e8e15182228e8b187c381463f9f4618fa394c5ab0c33186439446f989ca196c3a186f88dff1be4373c7430dcd187630e86ff09c91b56700843b1c2d1a3616184c10a4e07141cf868d0e021b52345c68b0e2e1d127fcc2690b160c547ed8ff78d463fd63a587489fe71cd431f4ff19c32127c7074fef8dbe194e38f86529fdb0a947474feb84160b3c0e3469d862e072211bc2370cba1cac34e410382fa040a0b2c17902c93fa617882a89f6f3edc31f4fe78caa3f9638586849f1b0dfc7c681b2821305f424581089fc705f408446c98d921b7a39dc6f50e753f867b986c69fbf01dc33986298e3e18a22f4c5f509a217a2304c3490d661824363837e86af0cac1ab435186560d427eec5f509aa17a27edc5f50bd13f663a1865a9faf17ec2a98fd5862a1c5438b86a68c1f092430747378dbe190638f87368c1f034c320860f0cea066a374c74b0dd11b5e3a586d69fa73e341c04fd183ae3e067c081b09f9f1c2c3204fbf9f7e0d2235cc6f50d713f360eb81b49f9700547d980011f1f3e3c32946178c2e1a22309c6870c23000430986109f930e0c7e3cf8d03693f1630b86789f8719e41a68fc18c2e1aea313c7350c4d19c6338819c9f3b092c7ce8fb49f7f1ae437a86769f7b3ee41a64fbb869a102c7dcc6b31f6f1cd436e46c98e3e1b227dac24b044518e639986389f6704dc08d4fb1849610e47d44faf84423e9c20446e38dea1b8a7d6c70b0dc13eae0ec81b09f53102c1118fa78dc61bd434c4fa583ba06727d1c7350d253e860cd86718ce2182434982229f3f086c7cec19d1ee61a4a7cdc21f0d261824338819a9f3308e42be4f97846208827cac70b0d2d3e4e1c08f9180021b247c7c71f0c153e363438f8b8dea1b327c4c39307013e1e1d78383069a3dec3634f858542088a7c1c09301093e0634086090ce20662502c4fd09fe28127bfc68703693df60cf85109ef71cd435946838e3e1a0a7bcc1d91ede3dde0ce8f758d023dce39a86709ee30ebc1a64f6f83b206d27b6c1d903393dae1f381ff0aa5) (ReplayFast.packedGroup 6 0xbec073816ca32b0ea40448084a327082c16482aea3230d3c2cd463d8c7a1b92322c0d7069a191435d518f88f60ca28c6c2f5025605a28c5c249228546260498021213e019c8c3c2d50295461605684570ac6104a0d1c67f214a091c0d15183816611b407a518185fa16642f7517f85ae17728bec48d051e042a8bdc47d091603b28bcc48d020d433e010814ea0cb11641ab505f8602151a502ca05219d403650290649847281482f44eb940a4032194ca0509d50abe5028328855b0a8c1538c22847f0ab418b82ae847b08fc18f823ca2ef12441d4838ea2eb01941d35173a1fe088a8b8c32b001506c60e081b0941f0bbc2f34a05940a283a86bc07100de435a8b7c093008545b60a186030cbf186c32f516b84f611e42d5872d8aa61c5439651698c821a0c0d985270b95459e15381b4a2cb154c82b8090a2c711041298678a2c30a8c7f2515f88aa105a8aec4a3054e3f2284fc021213d456e24f8408a2b31864354515789520e32315c62b00ed45560e480648c130ec43045153829e04b237cc1730582014437c5055849641ba7e3cfc706fd3dfe82a8f7ea2a31034255514f8d363e5a86bd0d706fd1a2634481b4a29b07740cc514b90a614ac42646018c02415c3015149825a015c0405147870a12aa8a2c5c10e05426e24e909aa28741fc0cd51418e2a1d3a89fc6db0e9d44f61518744a27708242ae513985fe05aa89bc48308f60d42359c6b3069144d61ac8512a2670be4898c28104b944be10380a88b1b16942c64f8183b23e02896c1d92255146e1d7851aa2570a848685129835e0882893c61303654496312860a9fc33f841bf512380e60242890c24d0445447e1298b6ca03f0cbc80f511d8c1a195408c511b8746019a88cc6130361445e11990aaa22b10746285113850e44462438106a21f083c2ae510d8e4219d2885c5590a2144260a880d6a20f10e41a551058a960854042510387f23daa02ac1c100a9435e86b86ce8a4b10d4858451d802629c228dc51d0a36149429a81b10c2e1c3a867c45520420d541f790cea203004c30550cfa19e0d5287fcf950c1943f687e8013001e30ca87eca77003a292a87dc021008d43c68788066a1f30f0487bc36b06a51a5e0d982658d2e0882130c2650632098287ac2a11f6943ce00e8c30a1e30b540e450ef84962972876c5130a1e0a342df46c186d21b0437b50eb8036311a874c1c11615188e07986070c4600ba873c3af06fe1b1c7b8cf7b1ee143961f8855ca1c70e0c870c6c90811437e0078a82a1bb13ec5d150d5a1aa0dfa315c62b0d0d436e3708406a1b313f46f7506b840e079a28ec37f20d61b3c28e90d78c2e06c286ac6cb1f5a101a869c253033943461258fe4a137426c1c050cf86de13aa866c4fd1ba9432e0a88086a1930d4c23e845ea18f12441c14f7789fa2e5a355c1d7033909467bb81b0848b094412286aaa18b1b6c37b50c388fe16fa860c4ff1b6142fe27e8daea17b007c0088a8ca177097414080eaa173075c0d84f8f9f1e179a85bc093008942d61a590b39f72101a858c0f3001e42be06a90ad9f9e1832855c6110d32087a854c6150d9e0dfa853c00f0c2941b60ae8080a0cf087c05d8406a0b70fe405347278e4e1b9c2e85055801e1842829c419044a15fa826ca570026332281fc383204f10d480ac3a906ad404624f835306aa0ea421a83830d921caa805c421046640ba800c1d103613fe615087449f1f18743a8474ba016181a05cc0c10172087c31f80d48e870cac822474187320dfa39ac49f05420e0c111869b0d9d1cae24f840a861705cc185471f85d23fe2328c4770ca11c5e0b990148e170b8c80847038bee1d020a2c17302891c062fc903e8dfb0cbc80046fb897e4132212c5f708491bd62fc905486cb0f8c1b246f382ea3e3a1cfc4bb073d1ab613f825a8b5b17e42d645ab8bf216aa2d3c5f90b4d050e0b98142828305cc0a0413d82e604f209fc173027d17962fa85e48bcf17d42f3408d82ee02322d4c5f90b51023e0bb808e8aab17ec2aa40f982ea03e207ac17501e903de0ba80f68ba317dc2e845d58bee17522e9c5f70ba515462fd85508d231ab434846c38e021bca350c7010d8519ae380866a8c2b1a8430a469b8d421a6a322c6a10c8918f6350863c8caf1bd432b46438dea190a36dc7170db51b4e38b86d28d1f1c5c34746eb8e561baa35fc72b0d7d1b463a186d08de31d2c37846558e16195231dc70b0c75189638f86248c471cd431144e58e06139237bc6fd09c91aa637d84e48d4f1bdc27243158d520c52302c6a70629000630280008c2b185400046078c0e00020abc17102ad05660b8815882ab05c40aa409182ee02420adc17102b5198e1f390268bff05ec33145798bfe15e2814c5ff20cd3dae0bf906c8bb705fc2ed417d82fa416a301c17720a518062fd9028815305fc05440a382fe028a053c17f014d02960bf80a4829305ec0a4414d82f605321c5c32d071505b60bc816c82d305e40b4455d8c061572209c32f082510461978410881f0cbc20745fd8bf63daa1aac32b06a90d4e1958352882b0cbc20a4417865e105a1c7c32d071d042e0be810a820b05f4082410782fa041a1c4c32d07110e36196838c8be717f42f945bf8c0216fa0b3c17902cd05ae0bc816a8be317f42f845ef8bfa17ba2f6c5fd0bd917762ff85dc8bb3)) (q (ReplayFast.packedGroup 6 0x184e3098f6e9bff08cc6ff52e188b2428296fc3010a8a17c296ec6131f994b6e12490aa9627006458952d984a631d2816c5ab205a0d9a62ec42318b94b5e1e18328a5274a4c11151ffa3fe0112800c1b720011cae24f86e50d9e40fc39552d5893e0e0c3649154a173184485c52d1837e4b42969c09300cd4b460ed9118a59f17c42ce52cd823a034411152cb8caa0472808c37320211c8e3718722a5930a847b752c7889a0dc61b88354a33f05e48cf52c584923e92961c2a51d6d4b060ec8670a57f06fc93d52bd85fa17c295dc24d23bd46ae1b7844d06a9467e8d583c9233d3e2624f8f88a57308541098044a56f37ac0568cc8a48f139c92352b58722427a959ccc901563512958cc0f015a31ea957c2a303694ab68f38c97a07a03da60bcc97015a305a761cec3015e35c2955ce11015a3342954ce11015e3532953c61923cd456e20e915aa54b007c00c8b10a5474a84586529f80324a7a950c017002a30ca783c2351e0d4a0694085a2a53f00745754fb9a4be3ee477452858c220a84942529d842247ea94dc0410bb6011a94ac41f25291d1e20f841d19391b0e361874695eb08bc57a52998cfe1c6a94bc231045e318a94ac41d18c530966a2801b18494a4e08e86570d314a46241848722dd4a3e6ea801b18d14a36640801b1be143ce00f90f2a517007c00e8c2ca513007c00e8c3ea50f09f411c52858d0e06ca85cc68721714a0e7558d8d05423b9a940c5df0a6d49fe0498040a4fb024c032527b854206ca8bbc6bb0dca45da614cc290156305a93cc35f069140c612690308e7b1a6c39e40c78c2a031c3728408a4ef10ec3a552718126000c9385209893e482293ac317063649ce0e49258a4e345bc8fed1fd008949be92e8040a4db081c157526b8022006c527526988760d32933c1d922313ef621d8fbd1dd1499604992639f06020c930c2ff02d1497e21d834aa4bb040c083848b0089496e23d842aa4b3052c0325257886a487a92ac3ed0745494e107821500d1416e032905b00d5494616781c8a49f0b1c11d4fa79f4e101a926c09f00d1492e1ba8044a4930c042ce5247874601aa922c3a10651490e1af834aa483461c03449bd8596052a4d0c63b065125664de89a1019a256291ecb8517160ebc5c1495da47a26a4065895ca47f2db45b582a116c948f606880cf127d256e03382d500d110ce2198412820b04144ad523b85fe05b291cc207014d48be9178b63045e2f6a91bc447246b0dbc1aa5233860217c2398c61f0e6148c62ef859ca45f08c411a8b5aa45b127c1c04fb79f6e0352915c3c7233e0e2a914c2a71edd489e1b7844f06a948961de83a10715488e2258412a2ef0d348bb840aa4430ea40e7521f86e60d5290ec49f1f25486e22c8354a43316cc2cd521784622f2290ac2a509423ea2909c2a509423eba908c48106a1483e10481e4a41b0f1c0e7520b8876436a904c6e10811068e13581a28e3f17d438f504382ea410a7eac1771fa91ca60ba87288df3130c37c465182ea1942385c4cb0e1547be16e91eea36305dc8d84145858a0512380c1750e0147d610091f4a3db07dc8f6518384e6460a8b7c02122dd479e23c91e68aa30fac2a851af88f246ba8afc0ad22bd423e197908e8d5b0be4356520785ee17c28e9c2fb23a5474616a91d0a40b0c0c2f75203860605b28bcc28f22f1480617b85eea3ff002c02180ab23fb0a2c08351fb87e6029233ec5030a02069c1b486a10cf947e61da81dd20dd47de18d832504b547d61f5808f20ae15428f9c4750b5547c610181e4a3df0acc1348604a3db14bc2a951eb840a47a617c81e48d3f0c94190823884ab03dc12a869f0c8d479e13d85aaa08711e413d9042a3cb13142ea4fd584020fac7ea4639893e3f02000c6390001478e2b18453082d1cde1e58736a3c3161c8374551840215428efc5e10b1d477619683a28cb31bc432c44a7896e171425351db8b5e143a8ecc5af0a2142ce859834c8e5309ec23c8728941f136450747278e4e16b22bac5750bb11aa635486eb0885475e8d68328a3ab475461f841f1be1475620e8421186525a60b9817702e2245c01d896880a705cc0bb8052a3a7039c0b450fb814a43ec05351d180c6053a8e7c35507de0d5a8e6c2cf047118ae31581b48c770e341f6838e818f183431d8f95018e044c11051cb8396208a399c0030e6547262768416a2ab107c20447378a2e0e3a191c021001505fe20487370b9505ee002817f02f60c8c1939154a01710ec124900aa38f10ec1248fa8944f0d640cf851482f305fc0bc83c90105280650084ff144d47161178220a38716bc2be51c189b20bbc0ac465f8286197c04751bf8a0a13f450651bd8b5e14528d3c3f3234d458e1af9162a37705740559152839f0dcc1a941cb83960c840e751b9808e010423e83fd065146de10083eb0aa51ffe13e82850ffd410613d847901ee410404851b5865e0cac23e845aa3670cac19683ef07a146c61f284bb0d5146be13d85a8a35b120c23d83548af30b4c2bc51ab87920e2a8d4c51707960e2a774c43b080d2f465e891a907660ed477451a99dee0ec47764bd3860605aa5e8cbd917a20ebc5e951a7840e01f405251a585fa17ba8cfc353233e0d5a871c49d21c5468e168806aa343127484e519f88fa40328cec3b30705466e20f8c30a3330b2c094814aa32f) (ReplayFast.packedGroup 6 0x436a09dc1ab0521031e063813b18be13f43574c5f98be328400e841f24153286650813ba64a007409d5325a666031c99240c382e605d406153338276107c9058c5ea4ef11ec2cf4c5f8a0a4ccc626c4fd1bf530a60b8817501a504ee06384fd185213f4637813b24ee1a6427e8c5f0546088c1248c4ca5cb0fdc7d952778d721b8c92f83371dd1470e0cf8512a1cb14547d9c2130ab904ee999813a818f031c2829336828b0d0419d8fb8827313f474040c7818e051427e8c6f0a0213f4282841f0271071628b9050828b4d1c063c14521ca031a0a2c1c524ee12842828fb309420a947d88565188213f42af8145081210641a085d58baa1832759c55f2385317e27e8c5e828b0a9436f86e50ca6190475985cb0bee051408d52778a0212842828c3f1f6700749854eb38032185273fc50109fa3b2a71ac5011c69398e27e8e7e9a3b157c2d7857a8d173acc68e933f1cc517567ca87390baa08820e2d333038a04ea2ead2e50b95071620f93330a0a13f428081391d5d05fe19b9276827713f464541398942425c15386df02fe194c3418fb30236459c0d9813b027207c42ea868b03894d5e24f8ec09e8f12847a3533388064cca391c43d0e454d5620f9208a6a714146f05351893e0e0a9a7c6131b651cae30a872aa69b0844053534b8abe4d262d792bc8e47094c391534789fa3a529a2c49d22a91a262f08688a6670314282932b89fa377297ec73d0b99405680a9074818b14140625135a1fe43d2062c0c5069d3d860cf9134818b3d8420f801d263e031497e9333087a436a97ec50526624bf427e932b0d3243d46e5534384fe09729a0c2a522e54cfe1509172a67b14046dd533b89fa2e7a99cc43d049a18347e08fcf1f2a035c08a9120a1cb107c8729096a66f13f471053358a0a13f42808e1ca6671414998c4fd1c3d38a62808e28a65f076c8b3532d8a9e14d2995c41f09fa1b8c84b8e20a65313f46db52fd89fa4bf2993c6e522a94c9627e93238a0a4bf666880ab1a993e9683f8fa49fdf3fbc7d950e58dca007430a46af9b4602ac69843438dca1abc8aa8407092210d41c6835507220d641a14723893a477c391840a9f5303cc06a4f5989fa3492506c4fd1cd518f624f82a10e6a409c7d440c789fa3132062c0c70c7a13f450680c50a0a140453f92fd1c393b0e71092d51c35283627e922b0a0a283273ac55f21c9384627e8e108c7b18f4063c4fd018e3d8400e80c9016204347ac8e751d860a8c8b9463d8c7a1414082c4fd1c0d03168d58f61083e031c27e80f3018a10c411e8105045e08cc70e463d8c7a3d82082c0c9004a03cc082463d803a13f428293111c4103168d58f61083e00742af85af21ca4af41128435018a18f420353218a0a372a98fc4fd263b14146db531b8492076484053198026184298bc153023948b62828e049c23141470850e1893e43849165173849245ca966c2a51d9d4406880860d1f82194c7ca92cca62b0a2c7f1531383b606d2988c49d261f18547e086cf207d4c361ca81bd1fa53d862828f60a5ab092460b4f6189fa30ea6d0c2a322e5324e29885cc982f0a8c96040c789fa031c00e8c93182d328627e8ca09927031c00e8c93003a007c00c84fd0682140462182a50942425c0bf86df0bee0514329811a992713f46144b89893a2d7e1518fc8818f141406349c58dd211123a3c22f083e484a1c3c1d922b9031e063834f89fa3842063cd5f09fa002400380c709f2157c1c38747069e10be3709096870f02ac27e8da0869f14047b040c79abe116490d90650156031c27e8009000e13b4649851707920e1c11f92bd09122e245af841f1c420a9425089c5069e10ba5afcca118be4b745af4b899b4635c496e8b889927031c6af906508b202ac649930c9ea7127c7c84c9389fa13b41d485190a860f342d1824119264b547a98ebb25ba2fc2649cc930e6a317a986c4fd1b4630a46cb849d26171b848aa4da18a023682984c1d91f914c1e27e8d4ca5bb0a8c96e53058a0234ea981c1d925c70a8c83e4d5f89fa33424ddc41f093a102485386e48d93185c39540c789fa4c046af8e7520ca02ac27e8009000e1b244dd84f90abe4b8c20f80c7242608cc73f40c79d1608cc06352e38a0231424ddc3c707920e1c7198e811cfa2ecc11f81e90542076c25089ba8d930ea4004800725c613e42af86c8a5c70ea427686c9189a107c96a8e73054a128490985af02fe0894971530189fa338a737c49f1ce51b26364841f25aa39cc737915b8466484a364cc551892314425083830d92456a6afc4fd19c602ac6af52ff841a494280bd0170b514bf60048007069e073a974c2a71f994b2e12692e8a1cb10ac8c8434f869e41422cbc5970c193fe60df8ff89f4f054c965860c869f13b430f85af069e4af230fc5af23b6145410990e48b2f3f3c06b44e983b641f222fc43d1f4e4482193c55f23210c7630f875282f30f1c28b922b06ae13e418e832709d205e40f2845f0b2e15328c8c5af0afd14ee004800720a214ec2a1855f23b616bc8c852fb8b5e166a97cc1d722c14bde2518380a5eb092c8ef52f3a2fe15f2978c3cd039d4bbe1518d64a5db0f240e752eb84a6066a95ec59f257a166a915c51724554ba665f82491ac54b962e792e4a5cf0a841528dd2a5cb08942c04f79854209247bc52e38b9e15f27b7c2492101))) (q (q (ReplayFast.packedGroup 6 0x26664d581af1331267e4e981bd13fd26764d781af1339266e4cd81af135910460df81c1139d103e7f489bd007600e40189187143e0524024809d00ba104420783170295262e3e587cd00151a363eb87d90015103e14084eb09c60c4c0b7817104820abc16c82d10d1a06bc3eb87d9135a26ac4c189b1081e268a346c28102e21f2c3e6800b01b6096a208c9bd029202748c3817102960c5c168841103ca262a208c14b1fd226f401c80310292017404e80490076138c189817104820c5c16c81e50fa2266c4cc89810f9e265c4cf840f8016060434680db13d60cd4856425f8822103c2b1825e937b05240bb81710042461c48d8a1f24b226f418b8321124206bc0f2891c93bb28640eb89dc9fd305d40bb817112163fa49bec2d500b605327f4c17702e205d44858a1f12763fa44a081af26fa24f29c0c20703c93dae02d8f6aa6ff01740a6537d840e47a29bbc09326ed4dee0108035006628ac2895379808209fc9b6537785f605aa9aec939146306045054119893e0462515c3ff26b927a619884051449279e4f48a2513ce108c51849e993d2278c2108a2a93d3107420f89e8a6eb01741d3537385a208e29b8c0e300154db616a82af04164db29b7c1211fd30b2c7f4536d841a0102856d0ad1851287e50f84fd14354dae168814ea6d305d40b9817702e224bc018891692bb0a044ae503b850240ea9b3c2eb02b1005600a860684cb0a84132927aa6cb07640cc536385421a1c34c927b22b7063c110463f8842456a2e6d0750bc21732069c21f0c7e034a4aec481207525664ae8958a3af2e1c5f784a317f936166c28d8d9b1a127c2508f289b1b3cc42518f1e9b0b36346c2849d1b053fc673d8d531a9612746a44e7b9fe2128c2508e049cdf1b5466b4e6ba3ae0f52590ce6b1c9a0e6c5904e699d0e35842518e6c9ab7356c73d8d5d094639a26adce6f094212746ad4e6f9cde359239cc385095d1c266b0815319c917362e687390e11445638290749897312c7278e550842311a625d363222a312a9b1c423083e39da864d0c908c54d860b48080a6bf09c435146918d221d4a9aec21501494d6e17c8209055d4d6623d89a0a51b4a342bd534787de4ce61f8850ea66723148e5852111814cb61fb83f50a1d03fe07e80ff264b1454950c50f042606b2946c2d3047116ee2dd848d01da03ac944c2fb04b94a1e31d901aa4c70b449434e339c6613fc6d55231847e0aac17a812ea44b0b1c11c51918a0a38ba761c27f0359347614282890a29317642c885d068e218a4fcc1c310411abe75281dd1c5d172620e8c5c82f3075c0ee8e96828b031c0bc814509e20034990434389fa29420bdc15100ed05160bc814502f2007400f8019018e0d0c61a800d065a48ac0bd800a868705e400f8c4d018e05e4006919f08be007c009833b09fa43f40f4832d0016347470d81d906e620f20bcc17f0a0a05e428b910109fa3b0a0bcc5050686313435780050192100c196919f02f246421a1c505068631344fc922a868714146268c2f083e467c2e48342a42b418c0ac46af82fe1aba2e4cfc50b9119e61af81a10cf11c7e268871e9fab17ec7ea514980064522909d2892519484600c92a0a3db0f7c8f6520d8a2e489285bc021216d1abe063850518be1abc90684f1264148368cf84fd1ede075c5cf5191a6363dbc0eb8ba0a20313f46e545338bf617d4299505383ba3dba811c48b24213e26143823a9f0b01dc2488ecd852638de0a881329c17098441c4d1d8492350453989f91726487c915843503d217246e6867703ba1b8c338883908160a4c8cb84910265321e0eb8f6e95330a8c7334a1381260f34931473d89fa29fa345c1d7204517265c992c51b990f1e1e3835688bf05fc28284fd08be17240098341067e438400e8c871b66347475d45c98b921a2a19ed209067a48722e4c73d0b9214146df933f1ba51cf622f85010a0a1cf454c8e0a8e7b140439e45cf886a284a22fc17f08be13f428285cf0c7b004c53f45cf89fa14142e745c9894217222e7d2e722e636da22fc5cf0192098406385051c6e00341a0833b08be0dcc31e824d10ea45c222fc45f1c0138de2e7868b8d164ce471b468ba67246422e7c50509fa14042e783411d9a1a2c2034ecd8dca1a6c6db8dcb04923e122e7c5cf0d1710d490f8dfa8b9f00942e7855f0b5e36dc96d905321b5173e06485cf0d15284e2508fc088bf117c1508dc48c7b0074629801f0492284c31e4e71893e3d5a509c01f142538de7668e3705423e24738849f2202404454d4f8985423e242508e8c9f133e9c8808bb925da2a6a766d33f241a3afc30a86cf1f123b32906d33f1dae4cfc12484a1054a48547d3843524162f2a31ece0d0c7a3742509ca131ba23de49158e24a323399499f8eb48b9f2a0c90685ce9533127c31c8615086a1b3c90f8f89153244041508eca95332a6499f8aa68e7b032434545c98b921064152873c9a3b0a8412482230d321b8c2038435243e29ea4e8c1cf06e6187a0bdc17b13a1173e6e78dbb1ef2388a2e4c5af0abe0a94250909724261b7c37282250c821a6c75982230b9e090491885c88fdb054c3f6473d8abe464468e82250b9e088439e85caa6430cb4005520b87920d5a7b0d32d052132861a0833b2169317e27e93208d5f141462642919ef63dcc1a48f61033105fe0a2843b02fe) (ReplayFast.packedGroup 6 0x17ba0f5c287020d069626885c30bca1d242e84037806e363c7a38f42806f00dc7a584a31b2100de24f849d1b2900d601a8281006e0bec20740db868e0d9a060c28104b500de0b9803702e200d43d587ad26d203042c1800b01b60982092c347077103060b88173006e009401a80c126d225a40bb8917012602643d587ad0502138c270830f0016036c888896f024a0da419883a712d5049606d86a10e5e16ac8bc8974818300d401b8a1f09c60c4c0b9817702e2009409280c1122e25a401c8a2b12c625cc0f5896d23f6469c106896712ca069433d87130bfa15540ed81c113950696189830f034a069c0eb81bd139507ae0bb817102e6245c27184e106a225dc17e826323da17f44b38529040e07aa131c2fd05021c643508367068e25c4070859904c50d4627184e106260c3c29585530e321c6c350867f20560da20b7d1410bcd049601a805302e600dc0b8803502ee245c01c8963013a25a450f84e309c20c4c187802523d2259c4ee812506d21b1433f84ff034d049627e89dc818300d4029c2fb01ba05b201ac03702ea05cc0b8892f05f600d40b68037006a05cc0ba8171125e014c3be877f26e1014e0b9817502ee4dec484403582e605d401b877d02ee24240b8892f0efe287c049807b126a030407180e7001624dc006803512660d441a389d5140e06f48928052818305cc0ba803702ee242450f80c11262024c20840c182e605d40bb80371212024c060831f09bd03060b98175006e05c449782fb04b500de01b81250182047c0a440c1a4c6049401b82fb0d8603040b7814d02ba096a0b7c0c10d8613ac26e8125006e0bec50f82cb04b605743c584eb09ba00dc50f817500f217fc18640c189d61374092803705f6287c0ba8177232e05bc19082cb23d2198c0b58123014a176c8fd83f907120d4420880c082df00dc36184eb09ba049417d8a1f02ea05bc3ab82af219e1e0a3c5c17502ee10444874783824e097c103875d840a0102361c4eb09ba049401b8a1f04820c9418f827f0d86433c94d46c3829a1d5c0ae86c28eaf04840a646c38d8601e40ba90cf061b049c12fc25f061a002a361c17502ee244c486890f0082060400690ad13d5198e488890f035e2452275c1250395137e19281c689bb00dc17d84a48823104450581bd13ad049601b82fb024a1296140840f81ba096a092c021006e0bec0ba8177024a024c3ab87550016038c08f8168824b00dc17d816f024a027420782af028e05aa207ca1f006e049404e936f00b6008417d817526ee047c093840f0016079412f440f9ffe0c363c481af0f19097e3c581af0f1d049e3ca879700150496010803705f6287c0ba816f02ee4de4020890f23d624440d7936f122903060ba895712a625544a8894f06fa0d1c517403782ea00dc0b881771216030402d893b013a024c20780210f061e0450f8125128206bc8f4893c818305c40ba80370f061e042078a1f061a097c49d84110182049c16582d1128224fc0d7893d26ba41143564127943e103c01b817102ea0c3412f893b01821e0c3c08125143e103c01b817102ea0c3412f893b018205dc48587830f0205bc4a081af127a034c13e827f127e24e40c08127203e04cc50480c7133d097e16a81c6818305c40ba8177121600cc49c80351286000c0b780250822267c86782cb05a22504099893f035e060449e89df04be469c4a6894707fe03044a4918f12960d441a38a06818305dc0b8817512160cc420f8945141212a4060430d82ee05c40ba80371216287c190820d040e24ec49e81af1282433c207817102ea00dc3c187810249097e189830f0cc64a640d340d385f249b2060c3f9074900de01b80310182034c12f828102e2121c083814f01b60b544c5425f81a600dc01d80310182103c830828102e2053c18b82d50f961f34093825f061a0fe41d3430d82e2264c4c68923131d034e1409373006e00ec01c80c120c2287c0b884a505960c344d289a9134606bc4cb91a7134e0d4406944a58182053a186c2cb082205c41868a3113050c3620881af146205c44c289811312469c1a8898701a70d1c4ea81bd140d00de06090610502103c50f817702e224a40a782d505960b64168891b1242247c0698487020e0c3401b89190302285415189fa861b05c40bb875d0eb64112069c17102ee247c496875d0eb6043426f830d124e15bc25281271256171406986c30ba1049e093800a894b05c40bb891f125a249c2b78037133e24640c089df1422107c50485610b01034e26f84dd0b8a101425240c1881e0a0483087e5124a008450f817702e203043ad875d208a049492e89210d5a06bc48e40c1881e0a0483087e5124a051c50f816f02e2024c01d809d00ba13ac15782f901821f640d787d0818305c450f899913360084140824101822674243810701b6426434681af0f9d03060b8833113b6034c3e790450181034e0eb8a16818305d40b889ef13c6288485680c101a52496010817702e2246c3e587cd132600ec02e9099203e002c4c6898f024e4444491c99513d226423f2c40f00424184140817702e2018c02d89250eb61d744949099020e122c2438923203e249c19889ef144a10ec1aa8a22881f103c0ba817702e205240108093121602043f2828101b61ab492e47e582ee05c43ad875d00151f763f287e300151f6e3ed87dd0015)) (q (ReplayFast.packedGroup 6 0x204c2988ad395022b4c55950ad9e120ca2844cf09051a41fe83f83289e133e6c144828d0ff616e40028283051e11fc24480471e1141fe1f7906787e2144a569c23115a53c263c2800701da3c2452b8a5d0462299a7cdc5b5051a0a3c3c290612036201c2de82890ff60a0c3fe85b9064a0c6483181e70be61fdc409853120ce144c40183ff1f35419e3fb880709e20ff41fa836b0ebe02141c5807317a22ed41258c02a0c70e5c3c281750ffa001c278831f063214a487c85570a96118440690ed1ffe03a42fd83fd02ba1d7c1548201236e200438a91ee872f201c1ec878502ea1ff400384f1063203b44048f09099e11b4815858b102617cc29485570a9620348768fff0bf60ff41fa806d0ebe201410091b70e221c6436b86350c3a0edc1cb808ea0c316f4194503f99fe10e4680502b9a12335c1188d38a0370fcc1f7875f201b00a44014fe9900a20343af800500d21fd4027852314693f7e126824915353f4e3b3877b043248043b44fcd91560ff43b7402b80561e624b5c82312d623127dcc88310ce086444d4fa786fa129a7cdc0290ebd2aae15282a115553e5e4038803068e2022530c027005a1daa52aca6b14c2296c4d88a54827b0af409e4f8d88e611dc4564f4b9c660a8c54e4f478fee060440a4f438492092c60e4f218ffa00b443a4f098ffa033c4044f07904a0d1c4144ebb9d7621fc06587e69d77033406787d48f731ee43e083470f7939ae05d80b30f7d338666f8ce7087233826cfc785032e1e32160c2b705820af44d9431d853a136415082a302ae0c742f24d9189a613644784d8f8ad609d42d44d6f9bc613fc7844c9d800e08fc179893898cb092441c4c23a41e151a5a1c31d1fb52cbe15285da945713d40038a2a965708bc7cd4b0386aa113c48b41039552374474d8c65045e38cc1308cf9049203cc42a81030f252c0634f836703cd29361178c64946337442828ea8945f21fc1a388749457120c23e8412944b0d4c511c3c10651288600380eb226603ba50fca1719ad28662818d38942f141468b4a118342004436146e7837a005c88c462f8052009c42c850d0ff5174e1f284c1011e174c373862e9417075c0ec91f494130fb40344a07817e02ec3be4a0587e6019a500c90311c215ac43749fb89ea08f4143928c93df001c002889b02221a324f5c48b05164a824f4c20b03590d461a8816a93c70b3415549df914a14c441d49dda40a0c0c22b816893b714046ea49d7846637724eac3b9139d274e8ea8deb1c2a108c61c49cf9bca4b9c6a949cb8a7a17c24dec1c30732472a4d8c4a3054e226a4d7c5051d1d26b674c823518ad17262e48ea1084231624d5d2951d4d26a634386570235269e10589a58592071a4d1c28b000a01ac033820b134300e40d6499f85ae267610781c89337266c1178f06933731bc1188c9c841b001416481cb00ce08340e44999800e48c24cbc3db06fa0eda4cac20303cd264e1b9921a93230b24098498fa3d2212a4c6c4f50b0231424c5c505188d26260eb81a10fed261e4b68dca930b42fc6db4983a6ae3b1a4c0cd6d093a35ba4bbc007058e48c24bacedf072a3bd24b9c971167a0a845824971854e0a8c580496f92de06fc5958393165d25be5868393162125ae44888c70b8625244b581c30382374a4a4c969129238824b6c4fd1b85198618a8661028125ae58d81bf166925a65aa8b3705462cc237ac6f51add259e45188a10ace22524b2c965038606f46b84965960606fc57f4963809601344114957804a03da4aac5051b19254e2a081e692a3001403392ff00d5253e2828f20929b13f4586494b929606f475d83951d45252e6f683951c0d25260de8ece928f2d0c2828b148f8b1f1429387ba928b306c628824918e509e613c85aa928708040484103850e040a4a0d1810a9924fe869893d82a63f7a3d6c0eb01de121c3d6493b82ba03aa49cc12f05960aaa49bd1cf065124d634986dd20cd24ce16c814a926324c453a8a830466292a498c931156a08d45264931846208bc529492f895e105a496c4ff1a8924a64948d408deb367c1518d7a8c57075c315425f84be049c37a88a084bf24ac12f81af0dea20c2495c78d0dea213a494c5051ad121ee43c887b0015249e1af8fb891530ec48d048a79f8606623c7c8a7115213e2069c78f01a524963c7935a92471e3c9ac49218f1e4a1a48fc78f134124763c7918e92371e3c73549198f1e4db248bc78f25ad24563c7924492271e3c91549118f1e46e2487c78f232524363c78a0492171e3c80649098f1e308a3f2c78f20350ca63c78328855f1e3c15747d987621aca3e8c15d20f61f3607587ad8502042a381c5c30e051e0e30a86cf0f060e0a3d5c49d1f811e5e1d790888f1f46fc500478b89463e9a3c1c07520f91dfe0a9911c8eaf0e547c9474983ae20520aad06302a91c4e2ae850e8d8b107c86d46c3a0fe0662355c017037a449a350c1bd1f19154e2a98fcc8cff075c895467b9f2e198e00890fe8bff06840cc45fd808606b428a45dba1fe08822e8c453086516661d981db20e915561c88fd28aa73dd435544eb835a144a271c6e31f1640fc20544e1851605f226fc411020d13762428412882312042438412881f2ebc5da83af17590ee615382a31a850d9e18c831704710d4617d80ed02cd0c4e16985d8861f03b40b442638b3e) (ReplayFast.packedGroup 6 0x283e2f38a0f09a21f9a5d8d38317610a2626b8288a71f017c0e6538d85e209729c5c303010d4e2651c8a97076a2a3a9c3c151086a3aec06887928b5b13642d65385887a094c43f538396fa2ea45b4845f1755342e2828d0aa603333c2828d0e8dd7162c37582c2a5fb479c23c903da07a03d2945c02122e124fe0ee893ea4c34bf4890514d95ba07045cf4af595ea08cc1188aeaa22b164c8d250eb9f360d52827d31303b644543404fef8ac6105a695c4a11fde425a636d04f054e26a260ac35f075e1aca608d30119b9271e94590eb1b5d27060499360937f081417c81e6841f083c8ec49b98496066a4dbc3b5229a077433987070a6926d60419261010926ce70a82331bb525f6608897d183925fe4bf8c1b1a2a107c695497f883a30542118d0e8bd333546638233180d1076210841d181d0b0e2c585e8857f0afc4db82b5137d0afe16182bf057226ca15ec2bd13720aec4e042bd85860afc4da423784e60af40598237028125f621c8c1492f7134463644c1898225ec25e84bf12f925ee260897b098a271a260c4bb0982130c4bf516580524592891c32b065a01ec1e8501380f244e2762c22f046a341a636c5f5202515d61698574935702cc05a885e915b3d0c60646f784c222e4456885910ea1e6445780bb019e162c60e46d383e6009c89145ad87c612ec2d6439f897611bc37b86d3073d17262e489ab1d892ce66368c73083a31a258ccc39193608c463645e985d217a2375c6eb08852bd658c8af516714dee2fa84d10b16404a9bcc4e708b94dde903859ca4834904033537187de0ff4041536f8abe16bc2cf845106514db61df838aa48b02b422580fd01d905ce32f924520f104660b98171023148e611890aa9437121c19440018002286a595c1a1165527861aa91cf22f60ca2061c3f3247100069b689e10002107c061536d803a27829b4c4470651438619f834121c12a0e2808a82a6bb0a8c34b4343802600741a1535b803a00640098a329d7312842518eb8a6b3139c1e8535784060722984c151086a03ba97fc00325af114c94dc4132533473c8d683288ba3158c2e85295845e3c0420f8ee2a51b07e415d8314a50f139c1d2527785e6243a8c1c0b3057a460c32d8140a4db0fb41945133890a49da39fc73f2265498e18b832103c949762b1841308920ca2922c2cb029d40161da9004a47301f491c4ffd840a3ff40d646eb8dd61d32918c28304ae167a915c24b0cf1483e1ba8042a3df04bc87681308c130e4c3044371889e0dc2491c9230829479604c8082a127424c22086b70e424aea8eac30302d12d2e2688b4aa37f084c13f82ae824b0f74092463382ea12fc05a863284eb15ac13a4e8380f6480a348cfdb0d22077a604c28b03590a268f6807505d60a22582cf431d06302257fc3010bdd25c657f8971160940d68e09035236d46e60d091a784962caa8c9c47d0651463e197832d0955459602680b31465415e8db905712850c46318861b0c961bdc18880f6a2830a341575133858a47922d6c46f0662109a13ac2750b5944962f881c50bdd44762d98328a23317bc8ed85d695fb16dc19445bf8ae616fa4b2c96515fa35040e08d4c9b1f032c13680f688e311c46c744c7880a131c35450ef851e12347f14365a3621afc1b250ed85ea05b2399c0dd02d1197e3999044860f0c24183865e9d5f008484f82d500cd2d2e2c585e4824b133c092494387d6250a596d0ed16963abc0e18b2ca1db37ec58781c11b892d2e0df81bd169542fe2408328a15b033407b507f83ba07645e65061858e0bcc1575031a1f23fee91b83289fa70ebc9844c93a062448236fc49d0546438c20486df0d06190464981b49f9b162c4234f9b891229861f783288b7b419c194428385060a342de907e8057298401587549d0709347fd4e299d0608c47224d9f926221522f9c5f321de29a2590c841119e14b446a462f97a208644ef430d800e001418645f39fbe094c55b43979b3e1e4a141c28320c10aa615982bf11450a2681a815a85070e5c144828f05060aa43c8862f005a1d941fe885885070a342f9828307fe144a141c28f05120a342dc8f9b0be60a0c42a8397064a0c6459090cf03cd17ce1478289051a16e47cd828310aa0f641cb83fd07f61d9443581fd0be62c863b2885d106e02140cb8073147117ce19283191ffe079c036852922c916e6002804107fa011a154c3970b7213c41468283051e0c7c18c90bf0be642b47ff90ed06b20ff41fa83fb0106151c2da82a90342276c1258e291be5276e4ed8de085530aa410c81891b590aa6278838b1642009c7e687690eda3f4c154812b1c7e0df43ba4b2189e20e2c00380050f3a049c3cd82a90256048459087a29fa7177c7e94b2186fa019c59050ed8be60a34867c5570a2542b683185f28cf71e3401387628be70a3c1468397064a0c640f38283217e42b42dc84f10b6a17cc876835907fa0fd41b580850716433c7e6877b0ec62f4429882191d0619ec6dc50cf804e1e74867878ca1db13c4289835307fe0fdc530808507161e743c68755219f01cc20750bf8f263c8401383fd0ecd42b66cf8197005a009c41e83fd0ec542260ec8838a0c713c42ab854a9f3716e44984f0989e2155c2a343978b720014146828905060a3c19283190ff63e6c2da8f092112201c856839720c624440f385f30fee)))) (q (q (q (ReplayFast.packedGroup 6 0x7645e05445916614bc4554a3b8a0a2f8a51cca3b03b228e2a21c47d08fe27a4287831f133951065c98bc983b22e425dbcbc903b22eda1b2c46f06c927be4f78082a8070fb41ea89d7889a0ca23ebd4030a1d1d6e3ad87e10ede01bc420464f8fae1da4037883a8c932f8c2828ba084eb275c522413f8c92193c7ec872f027e1ecc3e182750f7d50f6194848128794d4e9a98ee2a87f0a0c287543d814a028c1088910a87709244bf885f04322252a1cc1ab12214a5e61785c9252e217a5a8cb15166e08c45a8486b8eca180443554378b221182a19cd1d26494fbe9f79432a8070a0ca01543589ea15ec11e5433800a010c287828309d54ab64c58c2c9cd70fc4599c32908fe1452528ca5109fe292a592c24904964ab2573c1f704021d8a3a4c1cb15ce2ccc58b8749164926ae73589ab0f6550c61ba8328a85f013c4b793f2a85b0bfc0f3542b8b2a14526ffc2fb0b660972635cdff1dde31ac6eb503d847a1e843d287910f321e9c3ce8569068e37fc7774c9784f640f48d745a78b4e09ec64b430f860612342c9830ea85321e441c8531111927ae24689eaa8435084670542582ee5092a13c53d0a1d50960ba8754a8474a240765421a07e2cee57d8249167519860f88660a83f0924781541d8916143a882c4f103c24412a0dc1dd03b638ca263c4b3098d26ae73589ab0f2150662bf8a06a82f001c076917b091a03fa806c583091a44c4482478580561d7c8068784a82b38cc6258895104e06bc4224f0d99463c341178e22940f001c07684f50b3e281ca0a87a50f221e7c3c9856b1cd62512a0ad4151112215443e856b0176329aa0ac0cf19ce22b481589ab0f65281e00380ed11da21fc46b88630ad6281c4a254139a3e40ac62e541186ae338481f80cf1a3e335c68493fb1159503e03d90faa81b50241944e6b940e39ac3cf4521800a019440c87b30ff621ac4378765009614849f9540b85061452a04c4830a29501e1c783a2a80b3b1460653dd90c6215481f8ce0a1b34f743ce5089a1b2386a5a9c32103cd2c5e58b8b33037e2d3a291c523118e14b441f496396a62c8c5988b37049642223acc75912c6208aa01c9e90a25500627885490a8e0f1417f83ef03ca08142894fe987de00141f980451fd21e127c0c1bd1f014ffe03f81e8a7fb20d4417852d10294eae71285051e7544c617d9130920b4eac48288eca7f708bc62e53aba75623c42c3887ea7f30bec9a153cf85fe4f3a97ec27b25f94fde12d901b84fe14427f4c3ed20363fa29eec7a10f324f743c4425f800e001412f53e39e0e2082820c02720812fc63d7881901661e224b1c75912c61eba3ddcbf117c20e5457247598eb2012c9f147598eb2013c3dd53f58ece08643b453e392c61db2293c52727c54fce5918b15034228d24b1c96300a21d829f8c3f50a254fbe1058512a2db258c8b653ed8ec200a43c449a18422268206dc46901b54fae3d787b916594fa6141832109d548c627a9230a7cf08240f353e5810a480a8fac04f0a4647d29f1c82f0a3e20ca9f0c28b277d43161ff90c4a7bf1dc43b0876f0ed64f761a38b2ca7b722441fa888ea7b30b5403381caa7af155c288850f040a0fbc83150c589e20fcc38a80790a951c5627883f32702152a047c61b0db61c5404783b7073215424cbc997096a43129eac02520ad4f4e1e284f1010a0ffc2a5409b878a078404d80849e073bc421d8f02a7a3155c288850f06ea06b28f2c205035a47940f253cf840a079a5b5cb6b16d207645ba475ba79e1f3c039875aa79f01d40388762a0bb0ffc002905ca79b00141ff83fb00894f2e67c8ce703ae2dda9e4c08107e6021a25cc4b9096a1eea7c9cdf90a0a3c624bec4f5091a167c003841106aa33842438f931a12335c6968d1712fa27ec20f822f10bd3e4e24384f5000e10449e48e011e923c747788145003e09247a2887510fa0cc42028f92a79313d40038411087639e69cc8e169cbb27ec2bf4ce199c23974732843b1cf1397621e84411cb940fe1258253207d342e24583289997342c6654d019a5a092c68053c783ce07a41038082a78b13d488e859ea70f4e1c75d8780a7871f3c066878c93d727ac28a53bf8a2a0fec28853bda77e4f0c9de8ba8a787075c0ed8e44a77f4efc71953c183d2211a9dfc17917794ef60ec8bd8997f38cc1258cf8995b32b41258cbea777444446b458590a6161442753b9914a161445053b78a0a35029dac0390a254ece4528853035e20d29d8c8a1035e213a6ffcdff045e08c46474dff9bfe30d258ccb19136608bc58c53af90e2161443653ad9026161440749af935e370277ecefd09fe376a9d5c5850b122232482c9050b16222249bc355091224da681c4ff1a0533f667e8505198d447e88f8ba8a7530ffc2a353a787f20ca29d2cde3003631d29d1c41106514e863089362a73f03441248897273b0a847194c9f89fe327a9cbd3971b794e6e9cd8c41003a37ca9cdc01f0036320a9ccc5051e5d286650c8cd6a72f141472b5395877a0efc0f4539188ce4e44457514b897e12ec3dd49d783422ed24e2c3f5074523fe234834707ba271435345278a46149c47f499b933630ec4eb8e1c96430fcc02249019642452c298852f1201485e90b8bbca7272ffc573839b17c54e46237846911ad27be1e28328821f27bc089810f0fd54e0e2fd85f911f9) (ReplayFast.packedGroup 6 0x226a491c4f5000e13c44918416a9bf17b49de81e910a6212c2e3883a9fdb14147f654d58a0a3b6a6c0c4ff1b4526b625794d50a0a26b26bbc89311aa170c46949ada59a08fc6bb8edb1d1e12bc4d842ada9ba4b344d682a71b020ab2a6ec9d51b81536e11e8007000a215c3468897024e03346068ec5198d360611a8d80a9b308f411f865929af31ac42b54d5a59a08fc6a18dc113623762a69c4f10a9a2f42a68c4f5000e104422594cf86a203aa785c4ff1e154b3678584ff1bc9368ea678da3259a35c26d1c2a30542368aa67ce951e160a9c6be54cd837a3f4283ac2f303cd41ae839906b2145409e83a902723bd1a76101869d03cd47261fd8328a2af02bc8e49156a5870a94110526187de1f92718c3bf06512ebe5d781dd03b638c25d7cbaf03b22f0a779c3ff01093a4628b838b077a0ca23e6c7cd01dd36569ec81c89ad702b43d646fd865211fc24286fc8db31afc36c4ac78bc2498232cc6591d224b0c6b546598cb2532c1538ef28cb335e41518d94896f01ec02144a7958e03cc6484113858a12dc08984a70cb2050aa65c2a505423ada98bce4d225a3a7a7f3c2a722ce3f9c98b54c99dce178477054c7a21a3a7aa62c44f0651530e901937886df473c1b783549b0f530c688492d925a361aa61c4ff199153060c5861496bb2d740078a3c9ec713f47b154bf874e0e2a589c01f16254a0e2f781e50a9945369418fed9fda0a9c1518d769fdb3fb46b4510d85461a2a2c7c25321a644342c744fb89fa13ec27f8df0936708d44d94bc59d1e2f3c0eb8e3a95c345345708bc5172552f6485835286df0dbc1944eaf81263aba90bc1bd242d52ee13d80f6a2831414640465d841645020a0c141254e19726a4c737079641cc256445f9bb23524702845f1999393e72c849d1c9d52e60ce83a903a241caa5bc56308260cbc82892fb269216bc214853906520dd428754b5886a41ea846c3b5211a4c4a0f6c3b103d94be612592f8a58b03c4074493d83ba24f496254b38876035aa58c4911f9552be0109320a95b037c0b454ab88fe4e9a9bdc46926f51fe63fc87f7001500e614580391fc5403e195900e806700cc01c87910015440e26b815880bf017c88154a989ae055aa53c47d08b91b0e0eb86c28aab019403381b70aa952961d981db1f9142062cb86150d760d3403a9080a9474814a50c4ab026542d621c90b4a93f0ed4359549d818e0d3a70ac5011c29526e1a78deaa9234cc46f954738c86510649a80d4a7af12048b752e5a1e20112946cd8701563442940c241250144961249490a1cb05440404b358a2a4b942874973a1ca143a357c6af28822eaa357c6af03ae076c729497189060ca22e9c1fb009e174a2a8c97312e22ca41528b3482df05bc2a846918406081c92c463385da1a42239c4730c65131e1969124862305d418842b988ce131a12ac26d04a9069615c81a49fd310c4a394bb7976e30025e8c3d717a13e9e1f88fe8995b4b2c65646eb89a21baa138c271251913262648fa68fa302ac3e852cb81924b2a2b7c4190add4f469eb93d08da70f8436949bd809226f2856c46d2159071619681c4a8cb0bbca32539188324e42a4cc3f707454bee2af92fa8e670bec39949538412254a2dfc4850b7d24ee055893a96970ba45a552ff859a177250ec56325fd0c2e241890a8003000450e4307860e0c2aa4bc5af0abe15ec1698326a69b02ac075421b8542086a878c1cb041643c201ec3fd007a4d327f0c1d707623f840cc4623803a188aa4ace5109fe36baa49cedf09fe3752a48c24d1cad4de62d1859d26f25132a47c22f17412f8627f8be0a91b031c63f548b85fe0be40745489800a010ca3085410a1d25860128029005a030c950875e8f030a1411c45ada8ea1e043cc879f12c21ea42d6879aa90f09b413d8888a90b06ec85254839ffe08e2a40cd770a0a350a4d4c2a1135206d245dc8bb0fbe01c43b6547f8f9620940388760a29b45340de81bf15c950be00280690fee205441f942f0ec551f6278854b07fe1d6a730d45d03ae39f47368e61037e0ec4412545da83651721cdc1d1180251f456f8bc510461eec1cc839b17bd2f160de81c3178951f65ff8bf3137a1d22a3dc35f20ad51e6150907ca547006c00e92a2a8ef20643c480bb104d51d60b881750f0115be2b78a010ace21b2a35c4f106524ea4801946aa7530f149d489eea0070bcc8015473847a4a5c62b5471882a43222fbc5f70bf2240aa37c527133515be2b78a008577205415d8836a8db001402293cd0e2b026438a546b8a920fc42a64a25944a11342278260a8d311f428a546790ba14c441b546589b2056a94ac23525291f8e41388450fc621f43cf88df11c60aec0f882e70b0e17e43945463800e03a43e9885510be1e44065897ea8c301f40f44adfa8362b7c0ec8ae09cd739ac4848512a8bf08140d6831903cd51766e681d71b71516e0e181bd1d91516640a8763009e20fa488c04512220fcc85f45bd88fe16f2a23c329089a0f3aa20d44717c531965c88b95180231945b34bb7a77a08c45db4c01a8822e825dbcbb71801515e23f84810b3a03a48645455906e217403a87d2a8a711f41fe8328a8a31f5443c80751071513ea26850e97a32f449de8840a89b11fc194544b83b23162a24d43f13d151161a98a39288a2f041af8bab288f07645df4bc1975a)) (q (ReplayFast.packedGroup 6 0x436421993eb01d64cb414185730aee14840d68ffd20c616bc8fb875b0bda3aec4808b748a430014021814903961e1429080b314a11c4e3c28a36870b13d400383850852104c23f857f0af60b4c2ee438594560d4ca6882ad0cb2139c02684f5000e001411e83850826317424282190ab209848fb859b05fa096c13f804721f61e144984559945e21e21c2c23d09e20e3ca6882ad1456139c206844908fe45341c289ab02960c5c19092830e250e16130804d160a21d419b887c855b28ac1a984f1071e013411f8007000a223c0938893055a08f4a6c8857068e225c2068449112a098405d8b0510e50ab6273804d047e13d400384290826497444a847f04c215ec4398933160a063e05a87b6809b08fc27a800709e226b40c7892103a20e1402693bd055a0e2c2a5854d07ee2f4c19484ad10a21044a6884130852536a156c921009a4ef41c2818f135a08fc27a80070e7212b47488413082210a4a688351047a536c15688630f221f4c0668cdb19d6075c5b6404d831e26b427a8007095a15647188411070a063c25689ad0ab238c400384f5082610a411e88f70e7208fc002877f096e01ec9208149009a224444781270ed2215c8b287b6809b0e140c784ad135a15647188739000a49040a4800709ea104c214823d055a154442d87b3009a1d923bfc385031e12b44d685591c62001c27a8413085208f424283cb257a17b411f80eb04c2536c48282ad12b234222acc385000e13d40c7892103a212b420989ad09e2467c11f838b010a214418583f9111e224c44b8329068e10a4a6c4385924207440c789ad09e212b42068559070a1dfc043808513ba0fe49d3854d217e112c0b4831706324dfc11c8c708eff26b40c78559070a2484256840d03a2001c27893bd0a9615341fb90bf24ba17bc18b8319047224840a58c568ab326b46bc91a9031e12b427a800712422ca4194841109e20e2c4848937081a001428785150ab21dfca199443014e01a40a48c568eff08fc4d6818f095a1034003892116524974194844b04c207446bc91a902ce13c41c58909126e143c29e83050ab2145427a8005178a104424881ab00860abca1e8951026a3dac1688b5b003a3a546b38ceb0efe2ef274ad47703a206bc1868d7f912a02ec42b495192a2315e4d58b5b98ae31140eb8b5a9af326b40c784ad12422ca4194844b088e13c41c581d107aa35e46bf855c98e326ac62b8c4503b231c26bfc31b042a4d826bcc9ad031e2484278838b121224dc2874b2989e20e2c9b683bd277924de278847f065224dc748936d277924de23f832903a213c41c294ab07ee02142a593bc924326b411f84f1124224dc6bc838b1afe11fc48a8b289aff248411f89ad09e235e41c588a11afe4cb41944d7f831e24dc256823f124220ec224844b15fe098445288730b0e3a6c9d2907c9af308fc490818f126e12b42068895000e10d441d89ad07521ce496f8909272a2244452888f06524974198844708fe38ec76c8ee523c2228249bc23f124220ec0c789ad09ea001c6bc8937272a12b426ec4dd065124de11f89211afe22946bc84f1112624dc283889f0a8e14ac7708e971bbe007c83e4b298396207c5948dc121d23772594ceeb1d2a070c5944eeb837e06f459b4937924208fc44988971af224dc44783471c83375c2828ed89aff063c6bc8937047e248444b883b135a13d400384f125be12b41c5889308260c2c242888f122a0d1c5968d7d8396207a6bcc23f124220ec0c789ad09ea001c2788d7925be48cc29f84ad0716104c185850e9af308fc490889709ea166c9dc8d6e9aaf23c41a388b89963161c7244bd5800a143c28a854128be518402149f9907e2114198883c924353747f692cc91ef0fbc4b84851831e12b400384f508264a6432c94dd135a0e1418588f7122a21446d185510396070c78348f7800e13d420992990cb210a411e82ad18b9214648a8da30aa2072c4fc41999082211c1a3883c831f26b4966823f12463baca408d790332226c47294dd10a20a9c74984391d36248427a88f90b36170c47b917f0aea20ac0c7886692434b3411f81991136214415389ad1dd652046bc88e512463a4c21d8ceb09e20e3c00389211af6537c075853d17031234a0e4851847e066444d94dd135a13c41c792cd1ace355ca72882b22fe23dc2e188f912424b7ca6f884b0796075c5c04199847e4b344d6892309e20e3ca71885117aa074496f88a50b82228c8bf881f0332350c0df8d7c833312848b38ddb1c821a047b9818503312f5642889ad1246538c278838f259a08fc41d8cb1094239040ec81d71dfe0f2c5ea4d7b86062f4c1e585f09963214411f883b1dd6225c4d6892329c64b34a408d791af6355c21d81d703b232c45c08d491afd21464d6892329c613c41c792cd29ba171c2e282a71aae5394a73892125be537c1e58b8103ae21448bf8814a9cf241c8bf8834a9cb06fc6d154e3a59a359c2508e92a9bf3bac4d6892309ea17b42f892bd062e0c6417e8303090a16c4246823b055a518aa40c4f1071e13d48cf83c706aa4ef40f48f9b109620ec95e85c70bda214a775c9ad09e218ec966823f1dd635e48cf891313ae537a775c4f1135a0e3c21a892307524b3411f94811dd6226c1538fbb1d253bae2508edd1bb6007c83b4d79935a248c966823f1af2196477594e18942) (ReplayFast.packedGroup 6 0x79411381ef0629154602584af038623340dc8149009a13d40038415082e104419485511aea2e3c6b281d7108207a47848149009612bc1b3800709ea105c0dc918115fe28bc22b88f88aa3001c00285c70b8a235446991810af221ec10c885c8387233402581b9029201341508115126e0d9c3f0404b8372052402684f107160e3c02589250742072c2a88da3104a070c97389648a5f263c5e6404b89e20e3c0a4804b12490df66ab85310331012e278838f071606e40a484e707420fdc1fc83f5095a072c2a883530cb20df40f492631ffe44e42a3814d15fe0c048f2946d1fc6115c9ef87b900964f8a1bec37d039606e4278854b102a25641da8ae086fb072c0dc84f103a2152c4ac83b50a5e2b8441741b9829208fc278889306fa0e2c1c781b91076248449283a10b7e35f2492c4f5000e4e8c25645bf836e0d5c278838b07420fe41fa85bf27bd248685f83a107f2072c3b4881f0b7f01cc57041b989e20df41c7838b047e224c0a481e924c64d5c40f85bf0a8e06e41fb90be8b7f001c11f800522721a3427a8301095a4e042088769122a01c457041b9847e225c003800522721a340b8926326ae207c0f48529009a13d445289250bea0bbc43985a301de03442c582c3197e339c66b87530372090ca42437d895e001c11f800513061a3444981491136248424085bf0652250441d807514a217b42c88b8d06fa4cb44484b8d975e2fca528c48120c60ca24a0cfff15fe0c042c891e5277d16fe0a48921090208fc44d8893000e00144c1868d09ae22944a082ef03d23ffc492852910e616fc3a8866b14a2041a2dfc23f1136013427a80070bce3f6c2e085830496161c4518d5b114216fc20a4a518192498c177823f295204445284921800e08fc00289830d1a13d420b892101de2e344928940971b2e3400384f5082e260c49080ef0b262fbc0f491e923d6442a5f7c149047e224c44b800709ea105c44d8357006e0d1c447848b126e1ecc278883b03b22f148e4854a971b0524003898309ea105c49080ef050208fc002868d1442097417e89409307059c11f84af113605241b3893717a6229444984f501be03741ab88970b4621cc01b858b171a260c7388f5c971b2e341d88d98930726c42508f5086cf13d4003816701be105a0a4c23f09e205241b38bbd178615344c188931076277c257889b1cd22f147698ebd094635ca5e2c23f03ae2e2c5f989b118092f0e00384f103d2522c611498386ce2ef40a484f1130615344ac4bbd800e2f4c5bbc0eb16db46040744983809a2db47198b77054a3b045e6907f13052dde6b68b7f2836260a5b6c04d05420a8c6cd8d65171e07644c1c3b310812566026898305420a8c6d3492589e207a49318fff124a151a4a0c23f112613c441d854d13be01d45c58bf3180a26c45e34367829208fc003800512b20d9c093894116b712bc44d46eb8dd621ca4a0c007047e059c002868d11262d6c41d807512822f345bf84a31785250611f8893000e059c002868d16b620ec03a84f50922105c4a08b7710e6032c5b68bb193622dc25bbc23f1126001c0b380050d1a20ec03a84f5082e13c4130918123c615344ef923d13622fca4a0c893107601d42788b791776032c0ec8873128230125adc491000e08fc0b380050d1a498c4af887301962d6c5b6c04d000e32dc6568b650762478c65a4b5b821e29460a587b693bb33c465784a319f50d9e4ac8167029201340038367092223e44ee895f145e38cc12488790faa04546b68b7f1aea0ec42e38659111a478c57f4a2f800e13d42488417082a11ec02682a10546366c5c78d65049221e43ea837d00e221dc9d3876693bb23e42488167009a001c51782a10546366c5c78d650492075ca28884113ba0982517c8f9000e13d4248841702ce01342788e33049228bc15285c716fe51448c0854d10a6506c6b94a2f91f2013471982490922059c0038ec1179a35d4a28811504c21f844eed1e30762196247cc04d11f20a841528cfa91f3013465782a319810d9e0b3814911f248fc25788cd0fd601c43ba836700ea212a1b3c4f103d20d9c82f938086cf3ffc931804d047e082449281e506ce3ee24d6cd37054633d247cc149095e23e24c7c2a516fd260e0268d73054a3b4a4c0d3c3108d257e8fb91e891f325640b38149009a13d400384f1082e23343d187eb0196220c13091f72302478c8f488f90a9a212c03a8531247a0a845e349598292059c490c7b30962013411f8007000a248444d868d126e1a2c4a884a30942348c8868bee92a3254424f8bfd02a634ba4a8cbf502a634a2345c23f0962226c49b87b3009a2544660868b171d25464a88b87221a32e24a8c49d196e1a2c5c24937926626046ba49339d72260a490c4b1009a214449082a51d823b1c67d8bcd093e054c3f5492190a21ecc258804d0dea35d46578d6d16fe127412488cd0fd6220c03a91f7131d21463d9804d05420a8c4ea8cc1171e321c00d8c2a8f6712c4026823f1ab638cc44d877f85424bba0a4c4f1071e052425645779d7609249c3895e8a4301345d88bfb17ce05145bb438592021d6c522414989e20e3c1c583850652242c48a83f707f20524290840d0a2600140218ffd0a1e418c14181ad06361a7c0b585f113561d6c4808b608a430524002832907f2010c0e5835307ee13d4003841306a2))) (q (q (ReplayFast.packedGroup 6 0x89c14e804d0492147c25784f5000e24bc428893709d6220a28fc87309d70d8c1304497912e0334346436389ea0f444eb90eb0b350a76257823f11f220ec44d89dd03ae2dc45b284a316f1089e087804b095e000411f84f5000e00143f28bd3177a4d648d684150f66089c47c868d1076226c345893712a2075c5d8422789ea012c2578007021e1f949ac91ad082a1ecc0008bbd009a08fc124836f230221cc0a4c88310a224da087c04b095e000402684f5000e139c1f983ef021e05245de822714460a7488a835d286e24bc2bb87b286bb0014021823f000e23e452a835b824e223c0148768853b4d1c02542278292012c257800707ae0a748f185ec8293043c02583ed07e20fcc257804d047e13d400384f10a920f5c14e915f23c609840a48227195a21cc41c833982de0d9a0a4c04b09e20fc42a483d7000e12bc14e91e309ea457c130810f07e6013411f8e33067223e417082491aea0524441433989e2152441d864f114a227c2968bc685c338cc02583a9009a0a944ac88f9127a2f3214ec10f0002012c1f9800507de010c257804d047e0a7449b851f11361e8c458877500522aaa14ec7b3021e012c1f683f107e612bc11f822705c220ec0ec8bc4844f12bc026823f0542227c44d829d1121043e000804b07e600141f7804307e205ac18c831b09d50006025800709e2043c5e9913902ce014c06f89e100020d6c1eb83f10a9100060878bd309ea012c0b380df00a6168c89c8001044e0ce41ae8329201a362c2828d5086bb13c41f783ed0c760ef4248835d1ac235941b38d6328361a221aec23f03ae20ec41e883f06664532113c0011251043e000810f044e24a2087c10f009607a49ca854117020ca2113c10f0002012c19c82271b022752113c23f1076193c0eb83f3124a248c44d83291aba1204243822686730004025804d047e2e3c5be82a3107607645c583bd124a0ca4491889b0902121c5c38227912e101444a410f8002012c11f84f5000e0014257810f06ba1a3444d883b02e213341758551044e2e145c7815916fa276424e8497206607648eb8b8b125e0ce41ad890917060f641f983f1111e1a9c3b4889f06c6415a113c10f047e0d74113804a8aa308fc025835d021e00045bf8227844e193a1aec00106b90b868a682e10a3f12bc5bf89370fd6212c037877486bb45349db82e18a0a27520b7c2a303ae2e3a087c001009607a4087833906b60d9c32c81e90a52012c2a092df095e13d427883f307de0fb41ae876d117e1f7c463878f118245340a482e1099a51ec4e78d751b3605bc0df90d686cf01349778e3286bb012c1f7914d07b219640f4852925be07441d4804d000e0d9c1ae824911f203bc21a88a7033e433a1aec7d5111a220c7df817105c213342fa85c7096a0d747c7436780960fbc0f491eb219d0ce61e0835a8293013427a80070546171c2e28d41126e241c20a8579021221c2087c1e90a52012c2a092df24c612bc11f8007000a1a3444d88a5113e133417783390292089c3b4816f0b82043a19cc23f009622441f6835a844f0fcc1ad41498a3e043e2ee88a28003012c026823f00020a840a484af06b60fcc113810f0f6e0ce4327926302950ce611f8001009a0a840a4804b095e226c1ad83f307e2227c1f68891044e0a74294810f0f6e1da48fa9187103d0a763b481e91076193c3578b8d072a0e4c2518a0b1775089e025814906b60fc400384f117a644e40b380530a92037c4f083d68293013400082a1047e012c27a80070292104419483ef111e248c39c8891077a4e5414e4149809a0004150804b047e13d425681b911360ca42328481090e122c2468897112a223c1aa88a1080a0f542948149021e1edc37f82270afe15ac5fc8f5b1e5a39dc19c92dc8293013400082a1047e2f4c0b38053114a03243754001809a012c11f8149000212bc499889b054a3b04763835b047e226c1f783ed116222fc8a68335066248221adc32907a212042458354800301340008d8125cd00060a481b9124a08fc44d832902920004719804d047e1204243848b091a0d5444b8895111e22842028ea10bf23ab419c861106b645cc34c8fb5057106e627884ad0c750526025823f09ea001c208832907e20fbc1f68149095e4e541de83bb0372223c448829d90760ccc35741b9809a4b9c719804d00960ea4152914d12b219645e6801f28360a443034149809613d4003841106520fb411f84f10c7610541b3810f0372052411385790dfe0a1c8e687b70f5e1f146d1422790ae1f4c08a88668373013411f92e71ba6371c251889a8293013411f822f18ce0a9444d84a318b5050e9319482821308bc610404b809606e40a4804d0286042415082a51d822f341d883b32996256481181c28213050c02584af0372052402684f5000e089c208836706520a741518b8f0212366a14ec04b037205245bf8d6d02130ec41d9865912b20d4c810836d28fa3ffc08442278286012c0dc86f5044e24dc5bf8d6d1a820ec432c8357086a3f0414ac01f2299089e02681b90096050c1518851171e366c1d883b30cb225641ab844f038743e41944143809612bc0dc804d119a070c2a887b31fe224dc37a829d052a0a8c42889f5171e366c4fb80c903ae126c24988410dce07a489c85290fc2055c332866b1fb21d440a185e70f7a235437f830110ba) (ReplayFast.packedGroup 6 0xc5c11f8005000e1204093847f114209ec23d88950d1a05c48c088a505da17d404093c909e21124a2384ad071a226c9bf938f09661edc40f8239022202d41608660822711fc484811306c6096a089c47f12121144066d3430a29012e0e88001047e03343ca84810096043ca5683290606044a087d3c90651012e11f80cd0f2a21cc0e88001009a09240cb804b1002037c14589a10101033611f887305ca0744000804d09ea001c078817504da033407481630be222942fa81090652043c08984af0496065c44d88010996045422b859d126e3fc40ec81d31fb61d4c85282b10376197440f4115822a28c40ec8f670946369208acebf03b23d52084c0c9009a08fc232844f08a2112c23f847d095a2284447889b0b0e04240a981151b163d042508f2e82a7364c7a684a11e910456136835f1649042612a8e5706be3992066c23f10e601340038005019a032c124824d0d1a47540848113065211249cb4113847e22940e88001021e12bc44d8e6913be14b444983f1113d043e278936d077e0fe40424109a3aa000427a84f10f66467c9bc8462819b3044025c04b03b2017e662850519d9012e0268cd3197a33d49b1861100363062000c23f000e0014000805f02ce044c093868d022a21cc065804b03d220ec5b5941b02121c22025c001047e00140038113024e017c06681670d1a045443980cb00962424447810f09ea0ef4194847f02a620ec7ff92df291225842ce85f314b1054e11f8113019a012c08783bd065211ec44a847f121200144898001000e049c02f81670d1a045443980cb111e01340a984632796248c125873919ba0cc44484153914214a427a85830b3a14f444f81f707810456000823f000a001c089812700960334484888f08ee017c0b3868d021e46044af82610b2a229441d858311420bb426c827b022a14a41de8fdb06521d3423d8619112a16a4238856512ce0c4c42b4115822608fc02f895f1076098402580cd1212223c08784f128060e3444884ad081a1abc19888948227033421a805f021e012c1d4804d11f2044c150816f06ce0924837865912260eec4eb81e91c15044e02f88f9019a10d4087804b009a38cc1248113022a07a44ac81dd23f220e432c82610776275a08ac1151a82044c02f88f9009a38cc12480cd086a043c4898659052a420208ac11300be23e40268e330492033421a810f00960ea417082a502a6244c3228eb6822714bc026410983ae33d2066c05f021e0004025804d047e13d4003800506a251d408a84031246104c248873911ee033409388970d1a22441f3888f08da134c1f18113066632cc66e8b6f13e2075c4d4867f0211044e1f18001047e0014003812708da017c0268e33195e33b44f683350c22182c34c86531f6a046c084c4c30d510336087804b000e13d408a841311ee0014491873900020d4402f88f9229a052c4af8981022603343ef83330fb503360b7804b021e248c39c914d00be23e4000804d019a1e6c3cc833502120a940a98bcc821338cc0268d4102124b6a089c007021e012c27a8115082623dc4918739229a044c32c88bd115e0cd40b5416f809a0a8419c416ba106012a08ac113000e00041a8805f021e012c1d4804d047e13c40dc84ad065205ac113824112be0f1c4c083e70cb2125c21d88e50fce04541b3835d02de45dca608d40892f013437a82a1054a3b1a1f3c007000a125c09343c780be012c089810f03720ca40b5822707aa08fc47c84f5053a166c29e85eb27ed0f061f3916a853b12142d8897f1129089e27a85b30b3d05ae2568113000e00041a8805f009a08fc130814b11f2226c4398897195a3384680824b094234f20a5cebb270e1e82089c00700020d4402f810f009608fc27a8005078e0eec1aa81e912363e6c20992bd0bda098448285210226049c41d8ebb2795044e0f4805f000223e44ac941b1301017e0008007299e012c089890920ce044c0258001000e017c074816b06360c644848329281e11fc14e411380960004003805f01d205ac18d8319062e24241138bbd0192043c1bd804d047e13d400281ad00860fcc8fd83290472052c02494d108f611fc2bf89ab095a143c2ec92971f7226749d9825f099628042b7896702261efa02fc04b1212043c000800500be0fcc1f881b90086115c289827f035a0c6c9a1405f80962424113832929a2113c228847f00be0d8e13f851480bf043c278804b095a0e34194847f08f62424120843500020ea411f84f504ba0c5c18d829d00be43ec0cf82390afe5364a0a835d9f86066a14ec001000a17f2113c10f0002012c0038fff272a522c0b5832901d603a4228825c821f00040258007021e089c89c829d06c603aa14ec04b095e000411383ef000a0fcc021810f1ffa1e141e09139009a257c1ae829d086a15da1e0c23f1c662a7453789b115210d8e7ff8007291603a412e8595268d0a76025810f03d2089c1e083ef07e6074425780010752013411f895f06ba0924439906f0cb1089e08781e9009615041138909289d089e11387b30096043c96f8001009a001c1e8836306a20d5451082611f3615dc0a4c905143d043e000804b000e043c11387b30292533ca6283d0844f012c27a8007125e4da41e84149844e043c02584af009a08fc14e82490a3e13ac48483d106520f4c2238a25029113ae11f804b021e)) (q (ReplayFast.packedGroup 6 0x56c33386690c961a3c0ef8243032e20044d081ad12ae049a028c007047e0014346804b0a52000403684f10bbe1364177805102a621cc13080c928ca199c334866b0c961a3c3a885e702c620ec04393c90a920f2c257832911361704451899f103e07c40ef80e1112e03ac24693b881c3012c000832908ca08fc1e584af11360f340648873000e001421a80e108fe112c09388a11fe200dc13d80f70cf236120b1c007047e0014346800100da01440a9887304c20324a3286670c9619ac17785f502e2012c17c8a2103c209749a180e1063e0a0c13e8801024e228442b8479297609c48238027103e1edc3b4805b038d054e11f85df00960004278858b0b0e225c450847f01eb4ea41944051800e08fc002868d05de13640258529000201b40268fdb0ea219aca3281590192098443980cb04924e7c3ca8e331b7a120408789ef03a200e483e88010306061c132404b800208fc003804b112e014407a889306ae054c2f688a502c605ac043887301de162c69a8d1f0a560d1c44f888f07f644ea0b1c23f02a617b4452804b112e058c9dc858b05064a24439416382a617b407a823f112600040c78163275622944ef852b27ce227a0c7c1530bda08fc07a889300a234d40b482ff13bd05f60c8819326b9054e2c1823f01ea224c025800100da13d40038005022622942d1859b02d60bec0b780dd024e05f480989bf27ce1da40a9880082fb08fc00080f50226229402588971126133c036883b010a277c1768fdb0e9e1b6c092888f07fa04562448328822717c4919938a81eb012c00084f501ea044c2d192df0be20c0c9e493c4822708fc025889701ea21cc2f688a50b1613442fa818f02fa00040368f9b111e11a40dd8e31065212bc08a83d907e60fc41f6889b10761da444f8891022605dc10084b5207106ee11f887300a2012c02684f5000e123424280ed082632b469e8d2d095a53820c7c2db05d217c4452417d847e03d4450817d0f2a012c44b88730b1209bc2358001009a001c0c780ef00fe01ec41d876902ee06ec08a81f5037238c41148856822b012c11f84f5000e12bc49787b3022a226a114c48713f506ee6de8e2503b237420dcc5f9046208a480b418f847e012c44b80f510e6162413783a900a201346568cd7197e339c69a8d3d24520764340868510761c147ca84ff28c214d4110876904523f520bec23f0096225c439858908d60144026800701e203b46568cd7197e339c69a8d3d24521a142818f95238a325a07ac051047e012c44b8001009a001c00280f500fe01ec17d816f10761da42f880dd03ea229409385f505da05f412e9343050609f4400804111424ee442b8027208608a4542417d847e012c44b8005000e03d40b780dd024e11b4000807f10760bec2f888a505da134403d876903ea014403684f50b064af47cd888f07d200a4048862d06223fd437485e50886100c24a84ad113503d61208051047e012c44b800100da013427a8007000a1a3426980f50be2229417794650cd61d440888583257a3f6c141825b01d6123471884af125e1ecc44d92c1126d044600390bb04c103d611f804b112e001c002868d09a60144000806d09ea0b6c18b831905fa0be40ad88a510764f2404090330cd61d4407a826101d624944d0841711360444245814d891a1452088c0011c62245c3d98937006e04540ec8439141e36742518f4e81eb22942fa889709a605c427a8583257a3f6c296889f0a124bec400823b0bb207cc42b82a926bd014611f804b112e000402684f5000e032407a824910e609848fb811102de0f9c0b58281075212bc49792bd04b6226c24690ef062e0be47f88937122e20ec040803703b2024c21d81c7029a2d347a7881f0f6e0144350416f84c213d48ea82fb0b360a0c12d416b82de021a088c4f1022205ac256838e82df0be49e3416b819208fc02680f5049221cc130804b000213d471892bd0506123412d82fb07cd0446064823f009a03d4124887304c2012c00084f5000e104c0888e31090a4af2088c00709ea105c00084f102dd03d6064804b000213d400384f101ea044420b816b02df0e2c4da83f906522494156416b8096001c27a80c901ea0444209823f112e00040028e310822121409392bd019e098443941118002012c11f889709e2467c27a8ce103720ca495e84850b62312c44a40f5809613d4003892f0f65012e11f804b1076000407a832902220ffc1fe809902cf517c2894111847e0444449804b107648cc452800100da001c00289b501061da40b193cf01be4f9c400812702a7227c013852b20ad044607a832907b208fc025883b246622942fa800100da001c0028e3112120fcc1f883ed27fe12bc4478769113e2244346889b02ee080425a84d902221e5408990390c0611d431688a120660a0ca3280c902f9044e448804f0d3a207a088c17708ee00a42728637128503d611f804b1076120423f847d17aa08fc00280070902049c025883b2466229407a887305d2042427a847f0b3a11ec8648415055a12ba07ac23f009620ec17c91d302264f1a025c00100da08fc003800509e20744025918123a6229404393c901021a34087890908ca120423d847f024e2254450827b02260c5c088826101922c0c2259465079e12b4333838d0c964dfc0c780f48223012c00081d123a6021c08781130632) (ReplayFast.packedGroup 6 0x17ba093c3fd219d042640688130a56201a000c00101eb368c27e914c81d70b4ca1a40e1a8ce21c2047d3f90a2901464d08514809b0fc4779404b8b66508a000c001047e13d4003804b00a203ac07a85eb011e4f4c194804d113e14f404391d508a20c3c131404d847e014427a80eb0096000404793d3065244cc44a846510e620ec172858300da0134003800509e2153c0fb854b079612bc44d84150f6609240cb880102121da403d82110d1a13340ad80e10cce0a0c1428619114211c442b4109847e03ac439804d0096000404784f10a9e152c1e584f500a203d49e983292266001c25784150f66092444d85fb112a17ac2c1808902ee0fac9b082b908a2225a047c04d047e03ac439804b0002078402880f50bd613d4084826305060abc158808f0a7e227c2fd8127031e01e43b4817700da14a40a9880104d618141238e33236e1c6438d86350346180c02481bd1af9054e9ea81ac811f08fc000812700f21da4028804b01ea13d407585eb0212098c003830f0652063c2a28893112e133c29f889f07be14a403686db011e04949ed4127847e012c07a85451126042444b84cf00a213d407585eb04c621cc294800100da001c002868d05ce03440ad86690db60494447848926e20ca2084c23f009603d42a288930a7e227c1ef85fb00a203ac43985830a5200040368007000a1644450826f02121a34041817109ae0b9ca29888f23e611d4392872f0dae40cc30e83b702b20dec24c8b5a821308fc02880f50b2222840258545112614fc44f83df0bd6160c2948007000a063ca56916b024d03d611f80eb10e601442c1804b0a52000427a8007000a13c445285a30b3a17d408482e9050620ec0f081e3055e0ac407a8079295a01fc3b481271126151c7ee850910025094136875303fa429207ac0eb09ea01442ce85a308fe012c00084f101e903ae0288583009614a4000806d047e001c00281690612054c45080eb2302474c452868d0212136441d8fdb03c61d343a8866b28ca032412d8281254e049a0a9c051047e164c0a988a481d705a4028804b047e13d42d2859b01d64b7c29e883b03ee227a075c051009613d42d2859b0bd605a4000823f01d605bc12d808704fe14fc40081ff113d03ae11f889300a2012c27a85a50b36225c23581690b0614a4000806d000e03240ef888f0372063c07593711a1506e6278883b0a9607cc2858800831f012c000823f0a7e01e444f82010ed105a60288583009614a411f8007000a05a445291810b26225c45081b90e6647540938257031e09ec0ba91d5019217e42358051009617ac2c18529000201b411f883b27a60ca40dd8893220a133c15782b103be223c5158483095a352444a889b0f66101449b844303aa429437741df899e0d1c09286ed088906ee0ba91d5019217e40288583009614a4000823f079614f403d84af113e1da444d83eb07820ae44478483112906e611f805102d222942c988a12302225c2358001009617ac00381b904b603ac0dd8087010214f44d08510837701442c1804b0a52000411f85450a7e224c041889f13420f7c400872d04f106e6003823f000a1a340288169114a164c45085f92302225c2c1804b0a520004036804d04ce0a0413e812707ce215c0b582eb1076063e2a2853f1126227c1ef916a82d7134c0b8815b0cce40cc32586a304561bca0b4c0510b06012c294800100da013411f84f5000e00142ef85f5021220ec0f181531142166c8e9868d02e213641778fdb0e9a1d447fa86190cd65194064825b04ce0a0413e86a3024e215c11691ae82a7090402885950bbe012c00084f5000e13c40a98417082612bc2428e310716058e19483f70a8d054e000804b214208fc44b81090bbe13c4256889b0e6e00dc6ad819d0cea3e540a98329078a4ea4a00889307f60d1c447415380a2013411f84850b6222542028b19043904262ef80510b06012c2948001047e13c40e882ed27a615341e584af0652226c2658fdb0e9a18642d9823f065201442c184f5000e0014450859b0902479c093405180960004026823f09ea001c2788051240a2294084883b27a615341768329079601ec23284af0ed2226c0bb81f502a621cc8e99289112e24bc133828304fa3fc445093b90372215a0a9c23f00a24814452804b09e204242a68001079612bc44d84cb10764f4c194846505da1524294804d02a6092c12181971fb620043a685090c3216ac4504153847e014490288a5009613c4084854d00020f2c257889b099620ec03d876903ea4f4c294806d000e18cc3d985870dfa2282084c05105fe04240648168821308fc028800100fe224c03c876907c201b40038005021244c494493f9024e0a0c40088a103fa4102084c23f00a2000403f889300f24814452804b0a5201b40038873136a054c194917b111e042444b82c3227e0492084c23f00a2481445282e9000e001406f8109024d054e11f8051240a2294174800100fe224c03c876907c205dc26a804b09e2151c2fa852900da0fec1fb888f07162244257889b096a265c9bd8477112e037c3ca4051847e01444528aff047e01444528007000a1a340258001009a20ec043808127920f2c29e87e5095e46942f7889f08ca226c4398319063607dc26680e12596032c9cf84810f29038611f887310760bac0258529000201b40268007000a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb41f981610a2606b44f485af064201a411d85d9055625aca378765057e21bc293885710e220642e185d282eb02a499240cb815205d4194847f01964c92132cf210f2505a62f981691515093e0a382ae819705d4194848108fe02a404881d1000a12dc287824f01960c140acc53d0bd9032e18b8329090245bc01282f704720ca423d848108fe11940368001021a13d4003857f029e176409789ab02b2100c25483a504e2521c07c82670c8e032c81991c11119093e0ba83290902001402380a9035245bc25b802508f611fc232806d0002001c2f782af0562093c16382cd059604bc4d58159080612a41d284c104ca09c63cf856f0b590996000810d290e099c82580cb0f69093e054817506521204002804703520abc2f7916f096e009423d847f08ca02440e8806d000204340038133025a246416882d902b2100c25483a512d6093ca4382670196222442a887d04ca222a133c007000a1fbc3e987dd0fe2099605d8424849f0014021804709ee001c3ca87990f261e7c019830d06620864747415989e2118c8cf84aa815302440e88001000e001418c831f050608ac054815902ea0ca424081df896e45bc8a94159800213d400380050b3a17c49e983cb0652120422484b7294102a6141831909ea02a42ce89cb0a1d02a6141815901521e943c9822b0f2a0c6427a85ef02ea1ea4194858708f61e7c28a82850f2215fc10c856b1e2102a614180a90a2905d627383c308c105a62f98fdf14b102a60ac822b05060c7c18c809103a213d4142850f009a272c194859d08ca11ec2bf85d9015205a42f9816f02aa03cc67594431d2905be7a192d9115905a618f828309ea15fc2ec822b04ce22244398855111a21f444582b30ad6170c25e872682ab35fc0aa885510e221bc124824b0b8634f20aac219017621f2054c0a902aa21cc42b889501762c120aac0a91c663d2c1518ce901e63152054ccdb151603cc622409189ea05bc41e8091015205643c68155107239ac0b4831905060a14115884f0a1e20dc41d89cb0432214c2ce8cb082d306b418d832104220aac3b1883b00523d2c545415584c247dc2ca8ec30a2902a60b7883d00da00040868005004a02a425b878d0f9e11dc06581df1071032e17380cb02aa363a054c00509020ca41f98168812302a421a83a9000a229c0cf8911086a0ea405488a7033e41bc0b7883d02b21e3404883f316650246016847702ea09ac036800101021d8c0b083e903fa024431886350c9603dc124824f15722a7c4e4831505620a6c155883a82df02a421a83a909ea001496f807d02de41bc4538241033e01140ac802b0be616f42ce416f8452124403e80a9086a0ea40008e3302de056410e878515163d2c7e48a9109523eec549421d840a2f540b3c283035905664ae821c8153059c0b7815902ce08a413283cb09e2467c03e80a9043a2a3ca2f878484cb124471983a90956095471e8e6716be396a12ac447122d08a603f8001000e08a4099416782b220f40b380a9107208743c68255122e0f0c1e689d708fe17b442788530b0e314c67380f31535095666f8a8f019600a43e7807b0ec5087627a848121de3f8c194891708c20c641e292ce82cf056471981670902087448b883b153238f20b3c1591c66001425b916f0f1a4f2408787cf02ce38f466f8e671b622c7c065818f837a44f20b3c47b09e2467c22383a5095627e44258e4f1c99056600284f102ce063c8cf891707860f3422389d702b246b423f8481240e12ac13084b722de08a441c87cf074a213c3c688530196161c4fc8d16831f059c0c7800502de20ec10e8047008645bc10889a5045b2cb440a421d80da0004086800509020ca408783f107da0fcc0b0812b0242213402287630556212c3d884b90516243c158916c82df001403e804302d313840224167831e13d4054816f09ce0f141f883c307e6118410e92df28be167487781670f0a05a210ec4f5107620f441c876326ee05a487780290f1905be05484f10652120410e816f233e111c0ac84ab045220f43c688390be600b401487f70ec608440d6822b86320c7c155422980fe32720b7c32908f6120423f84f502dd0876194847f0152063c27a859d25be20eca139376815309842ca93470152080617882ab03ff0c7c12d418f8526063c1308595268e02a60ef91f704c216540dd91810652119423d844901522f541308583107a213c3c6876304f60fa4014902c815301b4000810d000e01f403d80a9107a214c3e78845026604b4024805d238212ac41f89f90cca0dec1f184bb0da20e720efc2610b2a06ec2c1918100da00040868005096e011c02186ad07e62474427878d10a61f3c7c6827b23821cc42d541bb890206e699c8328831f0a4c0ac800109ea001c0c784810652117423083f107da0fcc0dc883910ea221c43b876725be01fc2fd859d111a04cc3ea90ef09b21034012836510f906e60dc81a2831f0a4c0ac81a3031e0ca41e283f107e6059c0dcc2491c81059e002804302ce20e20c7c29302b2068c23f847b031e2f5441c418f831e01f403d878d01961f3a0d1ccff19de0a8c690418f89ea0014021816fa8662f5441b857f18d505a6557824914bd05660008007000a13c48cf89170786111c4eb84ab09020984099807f00f612dc41e878d10721d8c01485f282a713c42a3850f0b66) (ReplayFast.packedGroup 6 0xfcc1948029027e00cc27a807d091e17747cc843080fb098418b81df02060fcc1948029018604fc01983550a1212142db823b03de01f491d814b03e3518c4bf902b11ae21f42c588e283df000427883050a9205841ea41df82060fcc1948029018608440d6813f00660d54000800725be3a0c096816b062e0bf4113814b02b217b428781d3090a16dc7b5823b12fe5054a3188d710fa40fc815416b89ea096c13181fd0bdd040e014813f018600cc00084f5000e0014021821d035a4a8418d832123ee0aac08185a303fa17c49e983bd02da5282081c0290186001402181ad06360c8415591f7042607bc4f4821d027e00cc2f781030d3e05aa081c0050086001c081816901960d6c002804302d2509410c82b303be4fb40d78e331d263a6c9c28cea83bf22e445788b30a5a1c7a081d425107221d43c98873111a1d9c44383e904e60b7c159852d1fad00a6061803309ea001418c828304fe08ac142859f0bde2414a1f89530206010c0b5802902d22adc56d887305462aa2014c0cb03be21d43c980290ecd077ea1281df0f421d543d2879503ea07c20efc4f50b3e077c01481f5115e22d444781f1856640620efc77127ea033c684416b800a010c42a88590f221d9401481688207030c0b58033050609fc18c822b09ea167c2f78905050a0c940d580a700f6040c0a58c1d1a1234f466b822f03e1074e0008007000a12dc1e594a082d70a0c99c413f82d64ce40b584f50066030c0e9827f0b3e0a1409f8007082e0004254841306aa0f44194842903be05a46cf41df84560c7c0008007000a077a0e9c16b000e00cc27a8417000212a40618355000a4a84021850f07e60f441e784b70a7a166c130814b029105ae09f80c3033e00cc00282830a1208a41f683f3008606b44f4832100d217740548ab1152a2aec531935b231504fe003803309ea105c00084a90186067c1aa8005004a087409f82830a1208a40d689e907da0fcc18d832123ee01a42ee80a902d6168c2d785f104764f4c048810f01f22dcc6928d1b19c63f84679416b89e217740028069015217bc2a4814f0eb2258c5a7413f8186009410e8007006613d420992a10a1e0c6418f827f04560fc44e5859f065224142148103133a0c3450c80f3193e3102061c16b027e030c01981d30a2a0a0c114825b05f24f220e9c13f0186074c00041f18546215a0b5c13f0402030c000800702d604cc0e9c1612816096a0b5c033018604fc13084f5095638c41e585b3257904fe01980c3027e01ec0a5947500fa0fcc0368005008e0d54000810d0a2a07f40f882650452093c67083971a0240fc136846d13e6347c67c8d091a7a335c21b82470546068440187f70f920d840e9903702d6136c24a841b1f5d093e40487a1005a22ba114c4f5000e13720f8c14b14be29640f8839683fb13d42d185b30fc907c652c8a5b000204340b48a690ffa20e443f87d5087e09dc0ea9215215904fe0618005008e00cc1d484f50f0a1454289813f0102052c0e892df0452150452e8a5b14d6168c2488a6505461734534413f87e2000427a8161139607c2061c0c303d2150428940c3800a011c06187850066001c28983f1027e1454127814b14ba296c5358a59146e0a8c1cb81d725f2154c136883d0ec61fe4534847707d207f433e85af14cd093e27a920303e30ca42d185b702d208f46cf413f8a260fc4019835509ea098419483d50a7a4862087c4f50b46480c0a540c380660d5427883f30186029c834831b23ee0ca41ea8549044e17ba019c0331666419c019c4e1006503e64a5946f103102a6293933281232d5459b8ae516622c8c8868af8806702440028001000e00cc19483f107da0fcc02194490a1e01a414181ad06360c840b682ab22a500ce054847b08fe139c0198091000a000427a8007021e4a8401280432912143ca1e815901f243b40b682db062e08e42bf85d9027e47bc127899d00d504fe2fb84f50afe000400381231ed6017420a8463282a0d1409f947704ce172442288e311be1e7c43e82bd03e2161c39442679d2a0c3442280bb106d04fe7f4816f061a21d443b948707c6194207cc0a908fe043c950850f02b2001404884e7008650f402481a92912009423d803309ea001c0dd829304ce0c5c11c857f0bb203e48cc8f6b082a518c3f1856f12fe274c6259213252a45cc59c40f988f611fc2328001021a001c09789ab049e1304138813f290e03e2133c001000e0014157890f059604bc035824fa00e111c8a341bb8002001c0968305049d043e2738091000a00040038319064a0c7c115816d026604b40a781ab014e510c8048068819720f43c680290ec502a623f84e70066024427a844d0b3a509c1ea4033833e024400284350752000427b84f5000e09044af919704c247dc2ca820104fe04cc0968583035a009428783f10652275c48e84650902112480380431ed640a42bd9373282a0d746358859006621b442d83e304f640b2048c001000e0014048826123ee165410081bb015209fc0d6825b096e45bc13340a9812250ac1304091800a043c488810f019602440e8800109ea001c00280a9009a1424194859d090214f44e584b722de4ddc133c31722a505d61868701276220c2054d44f021e02a400284e707e6041c021410f819602a404881d100da0014000817508fe1644194810f07e2)) (q (ReplayFast.packedGroup 6 0x52427a813f04564e342cd89cb0a21052627a92df1ffe166c12e413f890613d42bf802900022424245934d02be001c8bd893b0a22272c2cd9289063e17640198141027e02d401f93ad101105062b78a010ad2237a05ac4f50b3615fc060813f007e02d42c28846827f13d42cd857f112e4ee43ca8d7f194d03066318e99045e373a05ac0b51c8e075c5ed40b585460624715403f9e223da41518ed48067218c42b885f106e4ebc438886f0ade0b7c25e81a4805300cc13084f5005224247cd859b05fa096c95e853d203500ce014890909ea00cc7cd859e806700a4484803f033e00cc0608489120a0564288403380523e6c01f80330052242405a80c1145604fc1bb81488183298401440b580520fbc05a832906ee00a205ac03f111200cc01483ef1212000408680c10f260ca42418a2b10fa05249c39205111a055c43981bb1106451c091914b0f6a02d415b81408377171c2028f5c82af000427a812b024225dca0c414999ce335c0d08a6881a3052c50f40c180520fbc685403f80520fbc1948029121203043fe850d01a2241450f888d00662224245803f0f264e1c0b6807b00fe1d9c41c81f50a16221c29683eb22d503461f787e5007e17ba060c03300520fbc48480c1240a0ca40688a1f145604fe1b78103a83e3382068c9050b16143440940c1806600a41f789091f360ca42459387143e24142c485ef101e00fe18c831b007d00ce01483ef121213d401988f10fca3e6c2cf826302b20c6418d8f7d101200fe1bb81ac806700a448485df00663e6c48240338052242401f8809006613d42ef85a307de0304685807c818323940008007026225dc4cc886305920b3441488ef03021704716403f806600a448485df00de1434482807d091600fc98a407d91ca13d42ef85a310fe01f444b85c71e2a3a341248d3c80fb239426584f50bbe168c43f82e900020434090814b193a1f9c67c8ce702ae211c0ec8b4280df0fbc0008007026226641158321035a0ddc194403389ea00a448485df0b4621fc1f78f9b0652241424584830f42235c01987c1016a31d47a18c52806713d42ef85a3000204a4091889702961f9c67c831d1a1100a6000810d006600a403e80c105162684081813f0292269c0e980d1115e1dc447888bd10520f942fa804f037604ac09487e70f82364426186f9060e1194036806f28d64f020ddc28b13421dc445e804f0bea0f940bb84f1071a23944b784cb073e4eea068c9a709ea168c14589a106aa001c0dd888d118e22e43bd883507c611a402780d1082e5082068c001021a04ac09487f30f8e134c06889cd0df106ee4d384f50b460a2c4d08355000206ec2c5897d03be04a43ac8b3b164d077e2c589a7033e000427a8007082e33840ef8b3b0eb20484a3541bb89a217d4000810d09e221d43b38877103611a41f18177009e1be43da81bb02520e7c1c6896e83a70304014828b03a5077e670858b1676507c67c8cd71f0234d20a4c02901820a2c0a481d3820e040c01480c10516268403e803309ea001c232848d0822121c482914713f625f4457877111e223b446b886311ca0fa40bb85f508e212cc2659158829304fc01480c10516268401983550002001427889a300d20484094927701020e349ac8106827f00a4060828b134200140a4813f02d743c40344149820600a4060828b134201f401984f5000e0fb41948465091a10442438905228e27ec4be88e50afe22bc3b888f1112e235c4f383e90e1504fe03e84f50066040c2d1802901820a2c4d08355000e04fc0b584192722104c67081d3097607bc0a4876b0ece0f8c198858b05d228b40ef41ef99c2223445c903f06623b941248d16829313d42d18355000e10642098ce127220524439888f05d207ba0a4c17727220f9425d85f509a218743a884f50b460d5400384190826338417181ef10ea162c5a581490546092467c41ef89a217d48d886bf07ca05dc25d84f50b460cc40f7890503bf077c77241efa1de00941b441df8bea134430e875112f6179468b92d51d51074e03e84f50066040c2d18355000e10642098ce1272200a4060828b134213c43c788770eda224446383e90b1605dc385897d117e0ca42558e31272a20fc9e58249165105ae01480c1051601f40b5911111c505ae081802901820a2c0b581bba22221f20b5c13f0066040c01480c10516162c4be81068293162c6b7413f80fa13d401981030b4600a4060828b134221fc478889727761dc445783e9117a00149c884bb066204fc8788828827f17d40bb804f03f60ad45a38b1d1692178c1224103805201f401984f5018709848bc859a818314548bc802880fb00a403e814d006600a403e80c1063200141948b211fc5030627a85f10186030413140c3891a43bca36832880fb00a401984f5051601f43f2848d0186096c13140c389ea0bf42cf81590a1d01f6014828b09ce041a014c0330052040c1f9807d01860bdc0b540c380fa080427a80330b46040c1f9813f0652030c876814b03e20522061c07d040213d401985a3052600a40618103042206b409f800522de12dc0a581f1120a33e466b86ab15f501f601480c3020608440d683f3027e00cc002832903be07bc130807d037612dc0f881d312e507c60f78261029612142db823d03e106ee108816d253a07940dd41ef89ea486203ec3170206) (ReplayFast.packedGroup 6 0x11f400081d3090203ac0ae8bc313c603241149397046e27e40ec8a30846f00a42788271044e0ca42408001007a074c123823508fa03ac0ae8bc30a9a2cd2114c02909e2153410693bd045209141258e3305463a1ca0d8bba845300a443c87931112223443e887507ba521c2fc84d508e640a43da40eb805213d42ce89e30002001c86484150922048c11480eb052a00a41a984f50b3a0004086857f135617640b782b105ae21e43c98889111a21f443a88550f6a206c1ee94870bf213542b58c6b097e11cc11b86fb0302458c64040eb8a2a03ac4d592ac81d703ac3c04229845208ec6298313135508a614d8de31ba238b411482a310e50a6e64f89ab052b03ac11c82850a2909c6123803d120a08d427a832904e20a5414d857e80fb01f4478429b81d6177214ac5d906260b645034271834a175a11ac247000e247411a8a1b01d908d6123803d123a241427a859d143e091c01e891d120a00a41ab857909ea16740e989e3065209c4241825f04da317411a8e491b7a08c4744423582de092478882351bc509e601483571c6633847248e8d0546225a138c02906ae001c19484830852121c076825f04da31746b7802906ae2c1410c822f1cde225a136cd1f1cca0924778425f80520d5c42a855919223bc41178e00848f089c0e9803d04be09fca06824684bf13d412e825b01ce166a123c4f5063e09f42bf85d8843b001c10e8000848b22842c388a4847713d47198e491b7a3a3472b82a3003e1752114c249143d089e003800103a608764f1902902590856106911f049a2daa09fc029010e2154a149451027d0836429884f0b0e20e20fec24d03ef08bc42a41d3862e17720d2c4f5090e39720b4c001000e0bdca51413fa91e2d8207fd22b17c501ee014835302d2156452f403d95fa175a014c07b007a0ca401485d6807b074c09f80ff000a069401e807b0aea0a0c1f683f303ee010c3ac85d70bba15cc19089ab035a1e145194029807a00a4003847f0b6216ea03dc07b03a704fc07f803d050600a400080070396074c0fbc1a5000a0fb4502407b80f604fc07f803d050600a4000800703a70ca423f804b269901ee0d2813f01fe00f4141802907520004003800507e20fb41f9806900861d6405491c312d22cc45918fa700f606b49a680e9063616549a141a5834a074a0faca3515760e5456441a5827e03fc00281a5007a11fc19483f300860fc49f441d3827e03fc00281a5007a11fc19483f300860fb41f8814f0fae01a20d2c13f01fe00f414180290002001c278934d01da048c94481a50c7644720d2c03d050604fc07f802900024d3400380ed2512164c49d835507a20f5c1f89400827f3e6c01e40ff805203fc06f8001000e04fc096803d091a0ca41f683f3041a4bfc3ac800506520fb41f9806707e2023a09fc03d091a03fc19483f307da0fc401480df000213d4003813f0266074c0a382d505b20b4405490490b0206944cd804e83a700f4246832907e60fb41418005029e01a4972810a827f00f424680ff06520fc401480df0506000427a84f1059604a411c82ab123e327417b854927920f5c90d84552186496c2ee858081ff00f42468329005203fc01e848d0506000427a8007000a0fc41f683f3008a04fc81490f100d24dac0a780a9062e0b2c0d2804f13361604759842b04ba105c09180ee8377206c40f8823043225d2027c7651032013c42d41a5962a2cdc4b48af3045e215a09fc029000a0fb41f9806707e200f4000800709e2072c3ac808f0bba175c18b82cd0ae604b4a4b815d01ba446493185490e92258c56f93fd0a462132047c1cb011d03fe8be803c811f02a44a3407b82a205743158ae4807b03fc01e800500f6011c0d5813f005201ec002803d008e069404782150192000427a8007291206ec0af815d13960abc94e814703a603b4922847b01d626ac2bf8fe90bae077c0f7c56f0282217a0efc92b16c6075c62841d389ea465c2cd93f88377023c0148005007a01ec0239489033e04fc1b883a9000213d4003934d01d210d423d8451089609049a1938d062e04b411c857f029e016ca0a81af06ba31aa03dc08f034a00f4014800720d201ec0748515037309fc950408f827e00f401480c909ea0014047848108f6112c02181b9043a4a8468e831f045615fc2ec9443035e24c40a080cb01823a5412f41af90be215c41b8819035e17220dcc03d0a29023e0d2813f09ce00f4014800109ea001c1aa80ff12764d3407683d50a7a166c04740ff827e00f407f8028834b00f42874149927204ca09fc03d037101be18d8321055500f61f78329121200a40648001021a13d400380050916120c515917b12764d340af8149027e09fc9a1803d0b06166ca1289cb00de23b43d288df034a451c095812300ce452c0e987c31fd6460c436406f800200a4484848b127604fc91a935901924d34003917b04fe057c9a1858309ea166c4e5814903be01bc09583770906122c0d689e903761a7c3cf89ab25f9077e9c1848309160004278812102460e348e881d311ba2254422879f104e07dc16f82b50e51074e1bb81bb9456120c24584f5035a0c8434f857f0bb217242b7826704bd06969c188ed11be23f447a877907d60ae209fc029000e45ec241813f04fa0566075823882af0b1c155413f9212001c014917b0002122c49d934d02be))) (q (q (ReplayFast.packedGroup 6 0x97c067889711da23bc068c8630ad200fa066c06300fa0ca423280010246463401e84f5047a50d42b28429123a46b48999205120a033450f82790206092444b88ef11e2170c78a40cd8f262224445888d10e61ed4a43870280fb00f400084f5000e01f411e857b0652120c06689770261033668e937280fb018c06882ff007a13d40148001000e0ca409f920503a603ac1ab8417120a048403e80cd143e120c0818f030daa07dc0b7413f805213d42ce859f0be211f429f815281a300f427a857d00c6034419480eb0b3e44cc23e81ef13561454909898d18e6306c0cf918a81d7119427a857d0052001c90281d306ae105c4828a07085a40f4066948711da23bc47887c110c623942b4914481a3018c0008121007a13d42be80290652119406885830b3a167c89989d70892480c21a81ef010a016c0609415191e318c4a28c3f190219e40ba405b85aa016c0e640d18002048401484f5000e48140e98357082e241403e80cd143e120c78186d5006608bc0b740cd80520d5c27a857d207a504412f4063807a000427a800700c604bc0998c9d04560b2c9b982ab0afa0bdc178859d01d2033419481d301a1033601484f10a9a021c10693bd027e0854125945528ba506c7144063807a00a400084f509e21244031891d23260ca42bd823d03de03ac0aa89ab0252068c228844b09560e2c8e880c105f20332060c23d035e099c06041a389ea00f4031891d0af608f4248800523260ca40f780eb02aa26ac01484f104c247dc28a84490d5a06e4255808700860e2c02e80a482ab0904014843518c631446548c73054640942a98c9b0a2a2d8c22586ad010d03ae031891d007a13d42bd823d03de03ac8a08c3e81d700f4031891d23260ca4075800701d213d42bd823d03de484c0148353086a000427889ab025207fc0aa8515089212aca31838b018247441338205060207949ba808282ab08f40148aff007e021c0d181550452341c7778bdb04a64202114c155047a092c15180c110a905561148e3281d7001c07484f50af608f40f784650bee00a400084f10b3a515c84780eb02de07fc0aa82379c663a2c114c2a31c8d07fe6bf879482ab00fc0aa935283fb14147714155849605543c941a39e2634ec0fe8e2a82df13d42ce857b047a068c0b78889111621cc44688550ad2170c65441a389ea15ec7198c51188a3154151896681d708f42488001052604a44d580eb0092068c0b78b051889068e01488791116223443a87b5058a131426a83dd0e2d03ae07581ff034648446169173186107fe11e8aed15de2bd40b788548347005c2828c6922e6311a075cc13180e302c574930d181d018e01e800109ea4d3403181a303fe052c2cf8229120a03ac60e8afb1a12335c1498017046b08bc2ed422989ea167c0008007240204b41318317029d07fe00084f5000e07fa0d1c03d00c600049a684f5000e068c100826123ee04b42cd814705fa25c41b182ae844f08f401483570ff63e5c63541a3807a018c000934d00520d5c27a80070296167c0d1812d0456480448283291a3e30746848cd7090608bc9128c5c834713d42cf814b007a018c000934d00520d5c094814701d625c41318319047215f410e81a329ad0876014855918ba17a4a028ec5160905060148357282503ae27a859f029600049a6802906ae00f448283291a3e33e469e8d0909060a8c6bb888f068e225a031c001269a13d4003857b082608f407580630296167c10e8141120a34b48158d39083a217a0a0c001025208f4014800709e2528c57f838b010e0174a31875b245e17a2031c4f50af608f4003841300520004278820104c247dc096859b028e0bf425582af0716018c02e80831ffe1d6c0d78141245e2e8a075c001269a13d400380eb03ff0804130812d0b36053c17e81fe81d700049a684f50296167c10e814f02520c5c16a80ea843b13d42cf823d0002001c0968a0724022412075c0eb0bde2412051c029014644bc04341d3805213d4003847b28e103ae69e8cf91a12335c57d82a3037a207a01ec1d301d60ca42f784f5046e44cc01e824504b500f62ee802909e2074c075800713c600048148131007a0ca42f7821d025a08d411b815d0bae089c255838b22fe159406485790b061194002832124c60e9c82d80250452317a11bc03d03a603ac19485ef09ea08ec228923102b208da11dc03d03a603ac00389e3000240a409685f1005205b4882823b048b0c7c2ee423b89ea0abc1698236846b13d424084a50b3d08760e989e30002001c10e90290261087611a821d095508d601e81d301d60ca42f782270bad087601e81d301d60ca42f7821d000213d42ee831f05a608d40ae825b226608de2bf85d6846b17741698321005245fc0e980eb0be2244c000803d065217bc10e81230b0611944f184f502da079406484510b3e014c2eb85650afe25c428a81b9004a08a462c8e9d1d1e4fec6e1422982ea0c345f885a72761089e27a8007145611242088429091d03ae0e989e3007a00a400084f509e2089c123859d046a09c421a832908fa12041a980eb019205745e1854d045208dc7728be71d523c747a08f3b0546423211bc4f5007a091c2ce802909e209c41138329090200040e9823508fa03ac0ae8bc30a9a278c0648229046e1414712423789ea00f4123859d04e2089c11a80290652) (ReplayFast.packedGroup 6 0xac14180350096016c284806f035a14340e7807b22de2694194847f090a16dc2d9893b00fa493c1d3938d0152266c9ee8f5e80f700aca26805b0056143403d80290056016c28484f10096400c2a5803500020bdc17a82f112024d340a583290b6e34ca03dc04b00de0014015828300b606b402180a500521424278900300020aac48782cb00d601ec095940680f700a4278854b000213d49a68201240e052c2d189011a6a34dc67a8ce51a0a4be45ba405b809600d4015803d0052016c194847f090a029c05a80870b6601ea05ac0a7000a011c00082f3193a055c09480ea814f00140238001024204ac4bb80ea80f7001c015832908fe012c141938d01da121403e800500b6011c014835321da052c03d8785049e09940538ce1040e0e5c34f941080b70454015404b806a00ac05a804b0652001c0008133026200a427a800509e2122423f84850086011c20b805b0b6e16cc28492050a8e4f3c06080f280970ca40038001016a04cc0988035005600f427a847f082e012c141937309121214014835308fe13d42c085b3240a098437b80cd18d624c42ac821d06be449477140cd84c200a41a9885f0f224f7462e84a712fd012e003847f000204cc141804a816b00ac141944d016a0ca40668dff282d033600080b5024600140158329090a122401a803d01ce033c91d807916024f3c02187850199033e01e802b006a02d400081230652039c0028485091200a406780470b6e16cc284823d240a26ac079c9011945033e01e802b006a513405a800102460ca401484f1090a01f4255838b000a0a0c06781ad13d208448ba40cf890a122406780eb89ea16044d580cd044e31440d08c3e81cf00a427880e70a9a16cc90240e7800a12142448283005248ec03c9105008606b43c280cd019f16dc11e40cd89ea16044d58a52816b00aca268001269a0a0c05a825b029600d4194848500fa03342f781f0816b00a405a808706020004015944d269a0ca4242807d03e102d618d8001005651349a680350052001427880b505fa0c04194814b0912121403e80cd0bda152c28490fb008e1d6c38940cd8b620a7469d8cf70546341a05ac31b000200aca26934d00520d5c27880b505f207a42a3802b0a1213d400285a30296141c87d80470f0a01ea05ac31b062e000401a802b050600f401484f509e2153418280b5047251542ae89011e1a160448e934d0b5e098205ac035005602d457e8bda816b00ac00080b509520ca423f934d03e102d6182802909e2153418d82db092200ac01e8001021a001c00280b5178e2ed46028beb17e60a8c6bb83ad0d1a2294881866b0ea23f6c2c18fb104c22fdc9a6840d00f902d6014802b007a001448085090a0e011c87d8785149228fc52083af1aed02ce0148ba118022e6c5cc83af1081018e8a786e4806b00d42808503186500d62b2802b007a08f401a806311c215b442f40638056159401a807d047a108c21089b30056018c03ec4f5000e5134209406380560ca4014848908fe0d4c62e8f18806b1214194402b807a018c03e824105f600ac100826104b60c7c13f827d006a0ca4059940903dd02ce23284f50afa160c05a9409016502d66398c6318a232a461f82a311421e5440081a10e0102ce00084f5000e26ac0ff8123029e105405a9469016502d6002927e816702cc11b80cd165602d456c40cd80520d5c6838eef1e022ad421d80f30f4102d6059823716560a8c55340b39bc238ac1518dce806b098427a8033a32e480c2cd402b80fa0904031803d0052000427a84f102ba039c19483570066095c015857b091e05641ac81ef016600d44d5812302420e3c0ff8237016a006c86f40b5806a00a405a80cd045e2cac42e8a47158a0ec456640cd974638ac96e8dce816b3bbc77c87d917b500d66398a5318c6314461f8011006902ce015807d00c60ca40738377091d00d665492dd16c500ae031807d01ce00cc12b85830652119401480c9007a17dc241802b047a4dcc2b29433004a00d405a85a70f421e743cc87a701661df205ac5f7005223443e188ed116a240c059c4cf098a23fa015c07d0066160c00080630652119401480e706ae057417d803d09ea00142be903d00564e048f580430f0a24c405a402b805201f403180e706ae00f427a857d207a0bec00080330b3617c4194846502ba032400284f10a9602cc023822720d209dc01580f71262193442e88370eca186c36940b3805201f403180e706ae00f427a857d207a00cc2c18001065211940ae80c905f6043400281b9237e084c0128043014a01240a380b518d609cc3dc80f70166196c09e40b58052317442e886d10b209ec1ee902c80670004031832900fa039c0ae803d005248149fc9289178608ac13e940909ea15f401484f10a9a001c002803303de02d47868807102614c43fc407d80c600f4014800109ea001c278807d01920574076832908f61144227857b240a08f45e181ef0a9a03340918121071e534c06781ff007e08341148e8b20fe3d92067cc6318a232a45b192f9194d033627a857b047a07bc4d581df18c501f6031803d000213d403e849102460ca4066857d019e167c8998449086a07bc4d58c631952251463990251935033e066806300fa0ca40008123231a00f490280cf123a26ac0b740cf89ea15f40148357120a281c241903d0282)) (q (ReplayFast.packedGroup 6 0x485181e9120201e401280350056139c05380b3297a4cb414181ad064201bc05a83a10bba39847698eb11d7a0ec46bb40b5814e51740f4874928b6022c3b040b3a8ba00ac01484f1071610041b58e6109fe3b22053c1e900560014065876307ea022c034874880f300fc0148001214607a401a802b000a01e43c2804b07ea01a4570875b02be17c44808b1728b6022ca2e876280f300d401585b9007e00a400090a303d201e40af803b070901e60f480290be224045228a9715022acc5528ad70546075c41d8f4702ae20da01fc035005600a4000800709e2151c2a58aff060200ec0ae81e5040a00fc076805b8b224efa025c7890ec2009c3fa403f805644549df403b806a00040038b6d269900d60158029000a13c401a803f01f600ec1fa83f707f2011402585470a960c048f2404b805200d4015803b07f2020c27383f7019207a43ad804b122a072c57088250f962054144882e809700ac01d83f9006a00a404181e90eb6139ca5e83f700b500ee01a803f009600a4278838b005601e49b8803b06da01f40f4875b00b702cc02d80350002001c2f685f1240e096409980ef08ae12aa03ec0290002001c00284f10a8e152c9318301055647c40968069029d01e6014802b276a1002025c02909e20e2c0158005279a0ffc041855703d243c43ad806900f900fe01a802b09ce00a4000800709e201e401f83f70716012c22b84ab0185012e01484f100560fdc1c5804b07fe0fec273903b0aae00a4278838b01060d4c21a81e917a217b43ad80b3018200a4278838b06a607a45e89429014a21044fc840f04962f9a052c02906a62e340528a39014e1aba025d1510056139c0008007018500fe01f80b503d200d4014802b019a0fe43ad84e7297a0fd40008007019e04cc025891503962b8440a88210ec220bca2280a528f61aba067c06f1812144a066c0350056139c0148001000e13c41c5804b018704cc115810a809700fc05a81e900f210d401a80290956408422b8bd10bda2404025875b016603065da8a4517d603fc601404b80560ff42878283009502d601a802b0052000483990a3278e014404b8317237500fe03c8035005600a4000800709e2151c2a583010bde115c05a90a307f20e2c255803e816b00a427885470a960c0401585ef0b223ffc9e840a7875e0d7c45540a597822faa03cc007006a00ac27387cc8097268428940358056139c01a804b064a042a025c02901be00040af80dd02ba00ac27a81e50096168c83185f0809700040af815d03ca00d4604802901be0d5c06e802b240a01e402580a517722ed45dd8bad0bc2240446a83fb06f90296000815d01ba037c01a8c0902be0794902807900960294047404b8096029405380b502f2075ca2e824b154a06843fe40b590a63f3441c40a795aa3b444c48e24814b00a41ab802b09e22404a14941b07f60fdc4298841108e06641c583b30b163d12025c02906ae00ac278804b120250a41fd83f70716534c1258bed179607640cc404b948a300c5d08bd90342092c3fe40358052037c1ab800102be03740ae802b09ea03ec01a85a3007a079403c82af0096241482e83751202144c0cf808f014a2fac5ec824b0ab102960148357014a37f464691a71dd9029601485590332092c0bc408f9c6639146278db91d0e006c117807b8546176a025c02906ae00ac002804b1202153c1fd93cd07fe0fdc0cf895b00f6506c02e81991cc901ee0e5802909e20e2c1ab8bed0736066202ec1cb283626dc116404b994a3a147b38c031e1e3b44712801b25b900f601580a1000a06a49254035805200ac27a800509e2098c2f8905d218a152c93181e523e20814a3683f500d2053c2ee808e805700ac03d80a3014a00a40258357006a00ac00084f5000e13c48bc859f014e02d490183290bde1044243848b034a00f418b82f702d227ec9ee812d071631ac0a791d100ba1564a0a875b0496447a05ac04b014a00ac8bc8905065200f602584f5014a00ac8bc859f007a121c24581a513f607bc0a0825f1d12092478840a7809613d4052802b22f2167c01a803d000e3ffc0a181072222137c2be848b03de2bfc0a68905200609e412f943b1e210296025802b09ea0294061807b014600aa047c759011d0296015828100f60bf412d80a381fa0ca203ecae10736205203dc02b1a1600ac4f5832880f300a400084f102be4a0a02dc9011475012e85f802a806b00ac85f8034807f327409940358056342c0158035009600ac014800109ea001c01f859f0b360a0417e825b02ba41cc851812d01a60ca40a380fd014500fe014800100b600fc0b08086807f016c17c8301007d016e01585ef007e0a049448110807f241401e800120f6016c025802b09ea01e444b88ed00f6444c2bd88d70ace00fa03dc8ed09ea15f40684079800241ec015897d0651016e014835711a623bc45b888b00f2240a025c05b0096014203cc3470b1209b202dc22b005600a404289a1029a0ca2028c06f00520bcca1693c68097012c037822b005600f4014800109ea0014278805b0402167c900854d120a0bcc83082ab0afa0b2c1648051025601e41c7832900ca121c94381ef0eb22d5a028c029009608ac01580510105016e025822b005200ac00084f502ba41cc51090a30b36268429f8512809700ac01ac48d065100ae01e80290002) (ReplayFast.packedGroup 6 0x3192025c0390ec605dc5738035004a00ac1ec802920ae3f5c3ad826900a620e2003c02900560fdc278854b07f200e43b1884d006a0094013816d0be21d6c48090568003012c01a8039005600a42788007107e00040508099007d000602491cb039600a400087592052231402780830242048c44888bf0b8a2522027d1cb007220fc0138029247622ec570404b8092072c1c88007005213c41c58049006a0094000810d00961d64814894b106620943b0882f009e01b404189430242048c316881f10561bc4264404f8072205401484f107220e2c01387bb247651fa025c4f10722001c014838b006a00e401580a10132252c40a803f83d2417c0f24007809200d4013802b0002001c0e580a90bba40a416683170eb204b404c816c806b00ac01a8557006a14a4013802b00520014278854b0a8e2bfc0258ffd0d5a081401f806d035a0c7c141822b050a4cb428783fd02d600ac28783fd005213c4996838b0b060f640e385dd01523acc028804f01f206ec3cd88c10eda230c0fd916a80a32d44435404b806a00ac093803f006a012c028802909e2152c013802b24761e141fa807c80a300a427880350a8e152c180804b23e2498c013802b000a144c1fa80690bba02a45218ab114c62a8c568910d1529012e015802909e2012c9f8838a80970144014802b006a026c278854b0a8e2bfc180800500ba1e141fa91d90a220a0c157895b0396175c02580a927e61d644a582d11336216a02ec0510056144c1fa802b006a026c01484f10a96151c57f8301004e00148ec851105060abc4ad81cb0bae02a45588a6315462b4454a8a7f27e609240c74051805600d404d806d0a5220343af90570ebe2034015878507ea20148fa806f009500d6015802900020014278803f00ba01cc28983fd07ea0e2c01a81e900a248cc0418161285a265419080690bba02a44b581f50096252c5a793f3021100d601484f100560174039851307ea0e2c1fe93bf007e01e401c802709ce1fdc042867b17a200d4480803b0bda50dc88a875b021e28da039c05d007e00aca2f807307fa0292039c039109a009c0148001021a02cc3b1808502da17c43e7875b120240d4429405d807e01e401c802b00520014278854f07f60ffc1fb855b00b60e2c420808501962f4401a938900de50bc0348815033e0174570406f800a365202dc02b07fe00a400081e927ce0584041403b804e00a49f28900807300e401581d10052021404c93d30226013401f808e80730744013802b0052418c9de8039007e016c01a80790076517404583fd00de1d6c0d090ed1c663a1c1518072811700fc0138029011602943ad80b302d9029601583ff0422059c287408b8056144c1ff878480df009c015802909e20ff41fa875b071605b4059806e8077016c01c802903a200ac8318c0104ea00ea03cc02b005243da02dc039007e00a40e8802b20c6009ca0d8b6b00f2240490185ed0be20c6418d82fd035a016c0a54079a83600e401481d10056418c27883fb07ee0e2c052403f804e00ac2738fe321de4f8201cc02903a200ac831800509e20dd401c83ff07ee4f34021838b033e43c40788069007e506c1cd40398052073c015837503a2418c01384e70a26143c0cf808b07f200e4047809f0bda50dc88a81cb021e2daca0d8078811700ac1ba8513033e143c01481cf03a2418c01384e7000a010c078803f1202506c5e085ed0be250dc2d783171f122edc62e403f805207440159063277a009c01d875b02a243b403989ad007e38cc1518e8680e700a444980730ed100fe01481d10056418c30793bc807700a40e8802b20c64ef40138b6b176a30145e3824905463e8201ac027148a2a5c5528ad7221a2992013c02b007e155c01484f1005600fc1fb838b00020ffc8518035000a0fec02181e9004e00ec3c2808b0ab63654a17408ba83628e201dc02700520004015803f07fe428c27883f707160fec1a981e917a200ec01a80050086084c0d6827f050a08aca1480e1043218bc449402780520004015803f07fe428c27883f707160fec1a981e917a200ec01a8005008613d40538069004e142410981ad04fe0a1418f822b0e9217744b5804f0afa4e4c9fa808b15a5009e0148001005600fc1ff90a303d213c41fb838b006a00141fd804306a61e145228ac31596009c1d8876e814f00ac01f83ff07ee00149ec899d007d01be013875e807f00d401f803b00de023e01484f100560fe41c583fd0a26143c0cf8211050606b404c809f03d224040e5874900f22ffc5d089bd17e501e60f4874900f202a42ba90290bae15cc4d5808f18c2533461e40799c3639f4a668ec880df00fc01d803500560f64014800109e2509485181e9120201bc9f783f506d60dd41c58bd100f219243ad802702be1dbc3af87630ef61d543bb91ed03e6135417682770e223f5c7fa82b10bce0aac14b8768804f00a401388410fee19ec56183b11595009e01480730f3a201c0138a9703ae2a9203cc02b006a01bc9f783f5000a43c2037c029007e000485181e90076240401a8079014e07a400280b50086143c5228a9715662a9456b828303ae0a8c0d6806f107502d6015802909e20d641fa836b06ea0e2c5618abd148a2b2c3048ace816700ac00283190636483c0d6403b8be20c0c01d40a7807e00a400090a303d224043248029007e)))) (q (q (q (ReplayFast.packedGroup 6 0x6c00f8c0e855309240c5819314524baa14dc01d18850a5e28e8dae822b00f414b829b251e04546fa81d3a21a370a08ac115221a074c7a0429b852e00f400f801d1862007c880910d266d0a5e4e3803c852b18541d981dd1f4a1c3c94041118222524201ec03d050705d41bd845305064bea01ec03d00df049413d403d807a05dc10e403d82ea0a5401e806f052e0a6c66c829da5f2331214dc03d1ede075c4c3429799ae38b48868dd0852b05d401e807900de0a5469e8c871dad0a5603792dd19f2293496d41a5852a14140d2429599aa140466441cd839a276a0aac10b02a90a0e2b184530656013c1ab91cf050505d627d828902ea37b2144c5010a0a3872141c54307a509f672c91251b4109ee8668ddc84f3043c4c3427789fa2eaa069c33701a509d6190869080030c0c000427386862d72138d323251909be00f929e84db12a48ab4269865e033a133c3f3224505c60b8903680fb09bc03e42658026305201dc5612536111c01d4263a67a36ba12fce631ca900f601e8e3284ab38ec127c4fd1c85091e1178c46848b128c563423b89fe3ce211bc023001508c6282822d89fe3942115c5011a6508a699b8df4843b3ddc5cf40b99bde413c6f9403d817200f4113821d1309089e09c8e58843b115490f82a3131608bc27f82210cc62a5205cc03d0172016c150821d172236fc3c58cc2843b0a843058653043a33a45b484a30f06047210ec6110d0e4afc740821d176502e605c898483d714145f441c38a0a3cf20d6c2310a0a3cfa05cc03d017214a4057837b035a070a028c51900a1070e60881c317764b4474041c3854613a46d0824d177102e601e80af01724a6c2b081ea8173114c05c8447038507ae28285031ca902e66728e8701d63a1201ec0b908aa07ac01e89da83d702e422a803d039902e605c8b95198e379410e8d43015e00d46f1903103d6377a05cc0b900b6089c5ee861509460a9c30586cf25ee45a45eb42279a063c2c10ec2a70f1502e61bd80af017214a410e81ad88a6158c9a481ac843b39245d48e4b03d71664308870c817340c40f540b7817240bc20380b71f6d085635b8f7b1f9e510205dc43d04924b6c85780bb21b5084e87f821a84230904962420f812649bc18c831f26c2400492c4127824e2bc2106c69321e9081e64480c518f5080674e92f1154107fe77a84fd1db507f600f93a0832b08bc894819483f7092430392db1ee607de0c4819a83eb06f430890ab0cde1b9c0cb819483e7074486541f189fe141479941ef89fe253a0f5c5051dc1077e0d4820e83a7075c125819104a1073628181fc839713fc2818eca838f2f3c27e8bd6838b0ebc9a841bb9dc206e627e8f04835f1eb420941ad88a6174420984e707a644da0d2c5031a2901e63038f73049601e44dc41a3845e4b6a0ccc5af25f642542ce418f8322062c7e8417984824c220bbc50517c105d62818f3482e730d400e8de682df0ed483b416d828a3312030c09b00c2030a0b4c5011c45059e6af8cc882b331346f34157a25a335a0aad0dd173d054e6f680191629053e5cc8913174105366e289131b99052e15086128287107c6174141801a02ca09fc505025504f600f812b89fe3caa094c50509fe3442093c0a7149d049628284ff1dbd045600d8c588227007c93541118a0a13fc79b410f8a0a13fc751410b8a0a140c5f24109802e06f485c4107a172061436141038a0a13fc78d40ff8a0a3c7207cc4351fdd03de8bd837880a3158402840f3a6321a62075c24d1b41039e366838280770ca41b5803a81c3076450840dd80364b6a06dc5af0abe037406d40df8c0e499c7b9818526c903762af805120ca11642a192fa81b7116495e40d386821f62068c22f043d000600084c6819f000439d40cd80024a2a065c00102e5030e000865e818300040e240b5800245c2059c001264102a600091fe814f000419140a580024262050c001203d026e0009044812300043a1408f80024142005c001001502160ec83af0109022e22b80ad009902163828f6080fb11e4592403f8e3a00fa03cc189215501ce90f84350f5501be22a803c807f163401f403b80760d5202ed3071a89016e4968505260d014e8d58e7480a30004336404f800213e2026c001296d012ea4b8239064d00fe7bd8f730696289c0cd40398072360a01ec561015a4a6a01dc25506a500e627e8d96806b158c96b402b886a4d2a014c42924b9009e00094ae800f47f402140058b660ddc2874001806a00ac00083f5000a0fe4021802709ce47f2000c035005600a4003800106ea1002000c029000e13c4000854b0a8e0c0401a871500550006003802909e20e2c00080350072009c01583750802027c04c81cb012207a440a896f107d001e01484f10716000401a8039004e00ac00283ff279a155c02d90f1009a20fc034881512de0242000c03900560124003800107fe155c02d81cb28b1001e01a802b06ea00f403c8025004e139c1ec802909e20fdc1fc932d000e01b40428083285a14a42a39437007e415c3b5876f00761dc201fc03500560dd401283d9005222cc46788e90077049436c80da800f00ac1fb8035007a00a4278803f006a00ac1ba800507f2010c99683f7007a012401c802709ce00a4278884d0a96001c16d8317038e20540f588370576012c480803b0bda44543ad91db242e) (ReplayFast.packedGroup 6 0xec99f8a13057d059e74f81670cfe343406d8f268373141409c8e4c82d3371c9648e0882af04e401a8f1f027200d49164139a02203ce01a80f301eb00d470840f3825637aa075d0e1067900c60ae809b127641ec07d803104ba0be4040405f848241ea01ac90d0069014679393171e4500ee0dd8e4c806b00d422991cf1ff500d60288d6f00a233f4028805f006a00ec97890a1086a03ac12984fd156242c463740eb84a62ab48588c688077017c02880eb01e603d409c8efb1dee076428090d31df219cc01d8683245200e209cc05100be03cc07a81b901e600d4028805f01ea094c0ec90d304a219dc3398675036e3e2c38387210272409c02f80f303b2434c33b805101ea4c6455c4139a43e073c21a83a923be0dfc1c88395213e2cf207ad4c91dce3b840ec90d30b1e19cc21a8707202903ce02889ae80bf0954028c05f143e017c09c824914620144050800d1b423d8c7a04051806a0144978805f0272092451880f3068636847b140f3a29a2afc8b9800f1905017e07580f3057a00d4028813901e6017c11d824b02ae05a427e8d3101ea32ea0b4c2a3054233020abd14d1966346407ac4a302ad03ce09c805101e6092c01a90a1086a0f340b480f5014200341704169a14210d41e691211fca1a4c0e88ff3058903ce125803525e20d140ee816909fa3b3c6b880f3154505a6100914d055a45ca09cd397027230420abc3cd1fca07cc9494139806a0144850843525e203ac126813902ae39cc5488fa30d263fcc7d48c4882af093401a92f102ae028401d800d0572368491c8dbe82af1dfc89086990d2a3e2c0ab9319153a29bc1228a9482af356472c8e51094645a497b4139806a4bc47178a891c7203cc6aa803b1c6901460288a1f00a204e41248a3102ae07ac6d28f3b267e007c712415b801a0282028c139049601440b4815b0076074c0ec822b1a25074e8b093051a31056e01a813900a205a42f680eb04960984036823f03a609f465e8d37054243d489584fd0a02270c34c869503aa178c32b864102b6128c693415ba526056c08d873f0b9509f6125912d19820a8c2f089c2847700ec0d241d39a2644b4659416980be014609c824b03a601440abc0a10076003498d8da1047614047b2405183a604e413e850500a2055c0b4405181d6014213ec24b229a19c48b981d9055237ba0e9c139049603ac0e981dd83ba00ec73f41dd8142003401d81dc83a7074c0288e7e83a7074c7524139a72e304471981390142003413e80a1001a00ec12685010573368474541399c6617b412680eb04c21dfc11f89c3057204e417142b99cda178473941398efe448434c8f8b26320ae42f0813885730dec54b8e6905710b8e72985e11cb10b861248f6f0c1a07447e782c5a212021a122c39325ed055e02d8f7902ad08ee6d08f3c83a7074c6b441eb9ef24b546d440eba46e03ac19441dd9d4e445c62c403b815e00ec01a41d3821a45347558e8f048a3a7a079c2a501e644820e3c5e11925070e5068e4c83773c8c7bc8e9e82cf3b6ca638f28829b37d400c8b1a81d70eec87b4035806a244c162403d9bd20afc00980cd14f500d607581c7006a03ac0a6890d198d00d607581bb01d600d4001803d029a37940e18dac829b03ac092403d81d600f40ff40eb82ce00d450e800d03a63894075890d19a503ae01e8e091c4e0d14075814c83a707c40b3c167043a05dc0b3c03503ba074c486816683a707ac11482e503a507ae0068229058e36aa0eec035029e0034163810e829f141411d4035806a053c13d41c383ba070c6a184a923c6378c2f0858f039a10d42b08416838707740e18de304a624fc7d283a9039e0aca0e1d1e309223f9c6e0414f824a00d61628345038607ac0a78e271b720b8466980ad006a389497c814c85c30d140a7910d029907ae0f58b91174e0b845b380ad01650b8696a8b9283d707ac17082e3016602b427e8cd1221a372a172d10d22010b8e99482e1880636bc0ee80b3015e02b495b8d4505d64d020f5cdf51b7e077405980ad1886336400e8f6e83870b140f580b3015a02bc0e185051ca631fc6c48d1300364d020f5c2e1015a0b9417181ea85cb0b8405680af08060b9428282e703ba0bac82992b105b632ca175cc25210e0a0a173cd59138e0b6c62342e5815a141472c8d19190a077400d8f6e85c714145d58b6f25aa2efa170c0b305890b7e27e92aa85b708bc59742d5837a1d12169c2a109d10b361178c48858f0a8c27442c5807a0b0401e81ee8587271403442c1820a37a215fd2a5167e005c6f442bd9eb2343215cd071039d0a0e141801f003a301a15bcdef003a30f2141ccc90036303a139cb95003e2f3a01ec2830079045608990fc807b0454139811500790a7690892a304de2bc208ac11508aa487a14bc29718b2006c6e14297803e0074617403d807a003408a809100b60a5c15982b7053a19fc6f98011157d0a7614e8aa0856f007c0098a850cfe29ca14bd0bd052d045608a82b7007a2d9c00f8b6e84e709cc01e42b7822a00f400680a100b60adc15c8b97172a2e9c5d282a51f6a0cfc34c82bb9f164bda15cc01f17ce0aa45e742b79722007c5d542b386862ab40078c68855b004c14ec00f18b1045601e8115053a331c00d8c0c853b0ab41598cd9053a335a159c01b183a0ac6125818b032628a44dc42ad9986)) (q (ReplayFast.packedGroup 6 0x8de1638bc920f908ce25481dd26564cdc15182c717222e940ec8f9c83f3055c6f241c5838a012c11941d39bca36b41dc8612838b0cbc11b41579b7e052c6a9411998822d64039c3b5209d012e19784a90095018621a908c809701841368389089638c2017d089293609e401780a902fe357a017c04b1bd600bc70283af187200740ab402f8096376c6f58dc9005e009c5898db503b24b8c70c404b83f20ebc01780731b8636ac0258d4121c23d4a025cdc3075e0a5c617841f023242cc6e884351cfe157c2d782950b3e2e4c12b893b009603f4215411988720962039c1f9075e01cc02d81c5093e1b1c36586cf1ee61c1432a86170232074c1508735213a05e60bc811c80e707e413e807321e605a2039c02f03f209f41d7837b068a01cc1eb81e9050607640b48843014a09ba141c9c702ad01ce039843509fa09ac6db407389fa01ca13ecdaf03b2146c6f6426b83b20ebc83d82411eda3f9433b82931f16431c83c407380e609662038f710db907e613c823b005e07e4121c00d003a02cc61b41f9a656069e012860b0c0e1a0c3838f73265207647d58f6d26ca14cc83e82b505ba090c0fc82a3034e285435242518c2a1aec21c9107048b0cdc86d423b9baa37a4059800d1b5e07649718df4805f00bc8444085812a008a017c279005e021408a8169875e055e3598333215102160178daf022a0214303402f805e055c6f48a7b00b6004c30886871b6605a46ec415782ae0cb4005800d0467182c34182331a8636b49148de48467182c341932903b24b246a983b920f9055e196800b001a351430886871baa4b246d7402f805e37a47028a7b00260d7ca4f8b9b046633340ab8926846700bc6f48a7b06be381411d8a7b06be08ca11dc435087241ec7068db3048209640ec8fbf075241aa119c34b0d6e3eb42038157883e30da017c02f02ae02a2115ca75150e29c496a8a5682af0d3c39e8d5f02ae249a108c2a3038d02a66648dd51bea4b546d7402f805e02a207bcb9126062e9a054c0b3001a017c99d83b50d660d7c39e405f9baa37d41638b96805f02a404a83a901ee02a402f8e15005e2a0a02fc9d31bd636bc6ea8df1186637d485981d904660a8c21a805f1f3d03de1df83a901ee376c6f58a7d1c3236d41af82a303b23efc7ce824126de385a07bc3bf075202a407b802f14ea292c538822b083e076433890b3025b0904a5a402f865a026c1af92790d621ad435b86bb1ef618843838f951f8a13f46ee8049001a0574036812d03a214d4300802f01e224ec074843504823db449a8c2c825b00340ae808122920224149802f0422088a07bc3a9068a36bc6ea8df503b20a8c11d8671048203dc30f4095865a026c0ae80872146015c04a9075025908ee11d90851be508ee6f584391be502a619680a884570a8c5434201a4ea27020ffc3f924da428a0f5c49103bb115c7f741d3875e27f46d681d91fa63db49b292291f563e1c29b8299053e09ac0fc8ff71695039e15380e68373301c7bc8c2c83670a8c2f080e6835b0b1c70741a3950e003c62141678492497c21d821481eb2c3c0538a7880534834014832881bb44bc85140cd837a1a5a05dd227086a1f4203cc2b100f102a6011809a80ef46741d981db1f0a4c4a031cecd00ed00ee01d803d1bb200f401d94d4807b00ec01e921f039e10d41d4806321e614143628c3080c74684773403d806a3bf201dc063006a0cac06680f501ba37a406280a7007a2c440d1803b1c1a059c90f931b08b2333201dc06301ba37a401d8039019a03d40548035018a00f419580a71622068c5cd8c37083e160c12580bb199a00c421a84070dca1a6c7d18e0e8347075c30886870362381a07ac0631b8e037603181ee819b018c0e140a9806a48b478f40638152018c06683950a0a03d2066c063015203340d1801d0a0a1b8406e41a3a43e073c21a83a923422bda0abc4fd00e5042621a8030819b00d406280cc81eb03d492b909a81eb310c20f921f039e10d41d490d481bb2bac9a28b1a815303d40314073883e30ea031c13900c606e419580a901ba0a8c084829d034601cc96e81d302ae00c421a92212341055e5f38ae304960b52084c0351bd62d0490f8017037a45cc0d98d0f0d0a11647ca8fb51e5d037601a8f311bea2d2490f81cf002e042421a83a903f62fa484e8d1925e2124422c8f3d20f23d040ec829321a102a619580a501520a8c0ab81ad0506332406e81d2835b12741248fa309c61a620abc0351bd607746878f2f055245ca054c32b014a00d47988df501523d0464281571a31068e14e81dd00e6037690f81cf086a11641d491a1190a068c68c40a98656029c01080a5258e487c1b981cf086a02a493883a9013e0f4c8d0853b190a34640d680dc83bb00d46f58c7b243e08bc00d845925b6343a039c0731be9074e90f81cf086a0ea48d08f41190a02ec68c41bb80f23cba0dcc1b909fe370a0dcc0351e56487c0e784350752468479c4157849610f405b80ba82734c7ca4a406380b600ee09c803b03fd01461528d2a807704e401d805100c6055c0dc8e0d0272043401a899308bd06e6896867f02cf38249788b9a82af04e46e34063807604e46f44051807604e46d9403b8a0a055c09c810d1e52453490f8435007642440318f24807704e40dc816717be00ec97880db00a100ee74f810d1a1a) (ReplayFast.packedGroup 6 0x39e013908881bb00d408140db809a37f2069c0271bdd033e0818de6818b4ad41c040bd803608d205dc49d22d20e02054c4ff16a902561518f3c80ef0a8c7d186990d2a3e2c1c091691bf5017e049802124dd01760498021008101462518756804f14a4013404b815a077201ec49f1f95009e0268027006a0562015c0350195009e0158027186237946d68dc11a86376c25092290d0e1b8c02f40278196012c01d805d00ee02540138c39173a37246f58db5003a4b72013c0a9018a009c14e803d185e2d6496e8c2c807b107c0288b09007a2b72054cc33172e00f46e140958056310c6e98157003a37d203bc0cb00964bb401d404b8056012c6ed8c311bca0acc6a184a10c2a1b9402fd1551ba9012e025802b00be30e453e8b9d1a96003c1698dc880bb00ac02e405f809600ac03b80950942045405486150dca455402f8dc2815330bc1698b58812b35045bd8a6d183e0ee40ed8f7e80ef068c6a98ba705a6374a025c0cb005608a40258ddb18620acc6a180771bb24d546ea40779bb601dc6a1404b819603cc114802b0176016c1528ff1022a013402580a9185e29cc04a8dc28177526c0658115045200ac02e80778b9e482a025c085269e371a01ec4a1265e076c343868513521b8c7ca8409017e4b0a015c04d009600f408a802a80af30bc0078a72807b0dec01e8c351bae380c6fc8dc50dbe107c6f3402b8096015c03b8057009600ac6ed8c311bca29d44dd8dd4812b429c993402b81e6025424e80a9185e29cc6d58dc322aa1b747f9871d1cfe02ec6628723049237440158fa88177489c06d87d11ba210d497a40a98dbe4c0c616841f1b5d02560798dd31bea310c6df841f2636436c05d8cd880ef025407993111ba62e9c6fa8611018a185430386870d9e189c03b40959bb64c446f24057809a02f4701404b809a012c0068085065a04540b9829d0166029402b80c521e502166fb8c370076003c53d404b809609ec11480f704f1012e026804b1bee371c6ec8e0f1b6600ec15181d925aa333491386710fa2092c22c8e0c8097032c1e481cf04f6032c042804b015603140544085819602141e480b50046025402b80cf1b9205b46d540cf819e333c96a8db4819f357c0a29328810b0f2470c8de51bea36fc0a280c519b2021405a40cb809a0562061c0dd20e502f66eb8dc5260636c205cc32f09fa033c144408f81a6438a039c0fd08a224ea031c08f02e90186057805a809b005402680af015a01846e68ddf056e353c669933f1b7101860308279265602b40578063003a06e460f4063815a02bc0d64061815a015e0548dc2809b00540268def018e384a026c015293a37ac6fa801500963754151804d015236bc06481d9256630cc0da84a10d0e26a437180bd212d013600a804b1baa01cc00a804b1a8a02ac054404b9b86031c6e44015802a4222018c04b03f1005600a8278805f10a49114015806200bc00a80a902d2018487981db01520ebc02682a3067e3f1a026c29b015100be00a8031005e0ebc02b804d03ba12441c186c71ef60d2419d8168809b05a400e90f3009a310a02bcdd51bea2e5c15180b903d65292026c2a3023100c600a802f0062013419780a701520a740b4404d815209941154031805e0cbc02b80a700c600541d7803100b601346f283871b59013602d83af009a030c8ae850103b236ec0458dbc818705340ab404da25a030c6df4031805e0cbc02b80a700c600540188b0b072a0734873808b021100c6197809b001a00c406580e70ac6115c8c2893b090e013421940e7a60636f2065ce2d1b7e115c1354031814e0ebc2c18031086a039c6df81b30922032a073c1d920a9015e0318015005e0ebc073805700b60ee43cb84a31fa61b1c7bd927914e1015e1d7832f00ae12441c18f870d8e10d47bd8f7320f649e41208f6d14e1015e04d80570045039e1328a868017003400540c38bc2128c0734063802a018c0174073829636ba031cdd51bea36bc1518c171fa6092c24881dd1be5005611d810502820052030cb67174e07141394015802a08ec01780c300e612a403081c7076a076c07c80631fde10d4846834d05261ad4099862902f503e66f281a702de03e471641c780c22e545d381c5a5aa2e42030c4a919b2331c5b38063054601847f74063838a08cc031844104222e520e2ccd700c62d9a061c0150476030c0e981ad82ae06b4655814b198506b696a9328834f184434c9121049a11041498e370b2d030e11d9337265600bc00a823b0546030c0d68563034d06b666b92d51b79069e017823b002a0a8c06184a9082a105c23d811102ea12a42d78e3106520e241fa8b348187030c2768561034d030e25480c2834f423c1d490930349030e20b8435038e357a00ac23b048600546ec8015018606b45cd40c3802a376400a802f1c1e36cc0ec81c4802b030c11d81a7005e0054039c07303a603de16380f680e737946a982d3174d005601384a903ba12a400a823300c603dc5ca406380c601ca119cde3058e2e92031c2a32655005658d8ba718860ed40ed801520fa189c03141a7818608ec013802f03f2069c0e941f9865e12a406541c5a8f2016c15186711f3a0904706845720f5030e11d81c50209015e0ae907901860b2c02b82ab05e602020e2c23b005e071411981f9077208dc53a8d43172a36b41af90052451))) (q (q (ReplayFast.packedGroup 6 0x14140838177065601e49cd8f1d02da3d02083c32f027a06ea02fc32f085500ce00480fb04fe03b2002c005062e0c6411c8005062e00cc2ee8eb28067041c0a44005803e13cc010805f000a04ec01982af029216bc979807c8293072c02b413b80be0cb4010813b055e0b3c0a4413b803e002412b80fb01da10d402b832f06560cb40a7813f020607bc4548176800b017c0029251000a017c00f8033055e0b5c75981748067095c07d813a800b01bc00f832f09e600840198107064e39d403e80fd06ee001489991bf008d041e02b850302aa484c083407d865e0cb47598e7505b2491a019c01f00be00cc02b832d004208f42d7807d055e0526168806500d6027c1d1407d804a095c07d807d030a205c0cb881c80fb0a143ff881100fa1e1a09dc5b50275017e0ba81df013a00cc01081a9008a0cb410b806907f60e8a019c32d0042079404e8203040a0b0c022401f8042007c18c831f00be079c2da81e90066463c02b800902920aac0d7805a83d316d4279859f201e0404a1c403389e600ca0f3c32f09e60cac07f81dd0b3e1174a5393d681ff0a34147805c80bf0cbc195846304c2017c0f3805f065e0984980832f0656118c0fc405f943e0cbc130832b08c6017c1008ef11c02092407f888080bf0cbc73c401f865e0cac02f846304c207a450f8e79065608047788e011e9a3c74124801f1b423ad2100c43b110209246b741e9865e017c130832b08c6079c0f481f9999610e4440824b19f907a6197930083cf0cbc19582531102110421e8f9281ff0cbc50b9399065610ec07f41b5865a0e8c757405f83ce06d4197800909e60cac01081e901263e0c040816104b6463c9bc81f90be20f1419682af00be082c1d1909e83d3079c1978009065a07a412d82f105f652820f4c1e7065e0024279832b298607a48c7814883ff0cbc004832d028e12ac09741e9865e13cc19594c303ce002419694a105ee4de20f3c1b503d2079c02b41e9865e13cc1958093138202040eb91d526f1079e196832f0962016c11f81af9b02079c44e4143865e002419681af0285079e197832d12a906d60da814383d200840a181e5013a08149374143865e13cc19582f90bd6050c0bd41b583a20cbc004832d036a06be0ff8201035e0584a5041af835e079a100c2f316a60aaa0ffc32f00120cb401081e103c612ac15781f9828e264493e41b580b601bc13c82a1036a1a1c196805b065e12c411f889d1cf6363400f861083ef08fc196832f0962127c44e80eb229907ae434880b030220b20eec28104fe01720edc287050a01720ebc2f905f602020e9c9130075073e0df928500dd071e15082a51d8107166698def028a384a0c7c0271b7105e62318c4b19c2236207ac09302ba27ba072c2771765038e124805703ee087a009c01f00250366128833b068242d202cc0592145029604980a501b2038c8368f83079e0fb48c440e381b2024c01080f501c603940ae909f216e4dc41d140d98126008406c8f83079e139c1f7800681b306bc06c40e5840a0362071c20301b3024c0f3831705fe07240419255213d02960498021065a02cc0bc80a501ea02047c180e501b2038c02e916f0a1a35ec2d04179804202cc0c78093016205e47c18081077e047c93e92d3221e07120bcc021035e079c18b83190392017c84f81791f6607160028914835f0c94102805e831f024c010832f0142029c056820101eb09d40f3831724e50316049802109460a9c06240138026006407a413584de029c1a1411b831e041a062c555026a046c6368655036e1b2c0624039893a00e2017c561005d025e19780a70ac205740d7844b0652025c4f7402f82ba00bc04cc329013227ba00ac0151bcd015600686110c2a182c34386cf0c4a0152025d18508ae012c6b5815d095d06e61e592648367523464c417b85f24922096cf7b02f604b4921411d893e0472061c0c3036312b439b4039894200e20d6c08102ba49ba05bc249087602da0ccc2a30331030e1e591a9011e030a0d3c6150dca0a9484b84a1083217520ccc55f0c221a642ed8223044a066202ac1b107321d040e8919500a9068e22b934a8333090419391331ce903de07b860c82f73dec7b994b924f105e61d0924c82bf09247d041438b4616cc22e40918922012a047c4e703fd02160f8908880af00ac10e404f82be0aba015c02b2936015c0278db1004e36e44898db3185a36fc24e8daf138e4c2a02bc04f02b2039c02780571226371c7078dd9010a4b7202bc05700b6023c14b82290d924ba2047c6110d0e08a421792e90285015e489803b011e003415981a300ae0244886904c811f184430a86870dca08a480e8179011e050a0bcd19b1ba9050e0a18dc282df18f46f6404f8056013ca4d408f83ae4aba027c985009e05bc6f2808f1ba905be1d8816f09fa023c710416f9bea370c0eb8b88811f0ec4047404f809e09ec0b7827881830304026404f82f60132015c279005600d40ac8179009e05ee0ba80c10581013e0bc8563065e0ec44c281d704f608a40ba804f255e06643408539052105e64c2827b02df044497c822882d3158c0b4416d8762422a0b4c32d0a2e013a0abc51704d103de32a8f9501ed053622e859e82830a8c08cc611224e1a648ad4109840e031c63b40f9854606fc89340f79f5a0a94250909102f2088a079c43d2575) (ReplayFast.packedGroup 6 0x70c0dc873729622c1a01cc2a500ae128c7e58b07018a36aa007c255006e08c4a4a803d00720d7c0078009015e34fc02b8b071b5604dc15094790c46045c0e8808921c900f601c835f001e002405780c9000634fc02b8dab28f24a1431181d1036e022492c831726c100e601a8db0806f04fca4d401f824a08c4117801b003d00ce0048249043e04443498441007d007e96d8009803e0024056803302564ada019c01f0a0a0b7a00fc01f001201bc019803b022a02ac063805b006e1cac6f440378156031c02d80ad1b0a00e2019c0c7003e244c0698033003e244c13c80850012031c01b801f1226034c055914d09fe4b243428f95044208bc63e40398076044c063930f022631e416d8f28806f031c01c8dae80432794213401f84f200dc00f80210073031c1164037803e00840638dae8043031c00480ab00423514019c4ff04e1008603780c7004230cc9d0817d1909008603782a1018e02ac05680bd00ae013401081b11bd1008603782a1017a015c063849f007a3ec45868df31bea18fc0628df1022a157c0d3401f818e033a004cd8709fa14146684007a182397a002c0a7065e002427984ef065a008400f80070066010c03680050a9a151c10481e523d20bfc0bd85a328ae52642838329013e03d2002c04300da00cc00f80050bd6010404e8039008a0abc01b80410072027c0514037a40607fc01b4045865e13cc19580fb020216d4140814c8073007c01985eb008601b4002832f00120cb4022831f055600e412b9203294200de197832d006e016a01cc033008a00842da8039008e010427994530b3d0116019801f0bd6010404e82af004200e40238045047a013c1859496808b00cc00f85eb0082027415780210072011c2778007008a152c021806d00ae0014197832b065a0124074806b05ae0ddc759805f189621844648c6b076201ca024c14726fa029201cc041013a027c00f84ef000e01142a580330bd60014197832d004206ac28482af09560e8c0278049028e4df46ad807d00710126197800909e60cb403592f30091013e8e691a28083007c2778007008a152c010804f00ba0102027c01f09de001c022854b006617ac19680212572013c157895b0aae0e8a024c90f0091017600f84ef000e01142a5848b2391012609880ec808b007c01985eb008601b401081e5040a080c038809d008a01a4245890a8087001c00280e50126010c851805c8087007c0038f8303c6024c0418033065e13cc19581e704b64de40a191d48067001c00f8529000a0cbc1958049004a010c03680931f0600cc608846304c2338446588810ee60f84046862d1fea0194479853f20ae23aa032c2e91fba093412a4033803e001c0218f8303c60784277803301fa03ec1578eaf02c6010c0038093240a020a021c01f0042010c04e81a922160114244943080870194003801f09de010c2a5830103c9010e033801f0aae028c021920500c9010e004806516ee019a020c0430a160102038c0210602079404e875c80cf0194002832f01ca001c195846319c2480c46587e900ea01c44248773060202740f24065800a001c00f84ef0a9a151c931820923d207941798319065e039402b832b065a08e4032846319c2232c440889910ca086403983b11c79019617f832f00120caca4580ef01fa116a003c007000a0176196805b065e12c411f8d5b113a45349ce824e806f12c4197832d006d013e022828b0085001e004832b065a00840328067010204cc098814700ba4d641e891b307da0114021800700d20a2c105804e80bb002403280810262051c00f807f0266019c0028021078a41b40b0832925224774034805d055e082c0d6405d83b603fc0f3805c8103019c03f801f065a008408383c50102048c88d410780ce0cac0109007236603d60b5804480cf0cac19680f480cb0cac19680f500fe008400f8065065613bc196808126b2019c0a3810700d204842a482f724c20114021828b121d048692981c8820f0cb492a40678012019c097406584ce0bd4090806505920aaa074c32d2931019e19580670102401a03fc02101d20cac19682ff04ce01fc8f88a0907a103a6195832d01d203d604f809307a103a6195832d004203a48d983d1008a0fb40b540e9803e151400283c503c2078c4f781b5055e076c948800909e6040407f81dd01d2167402e40ed9ab600e2052c32f065a12c46ad81ea806f356c01b4073859a38fa02ec32f09e60cac2bf817880730cbc625843111b500de0728c1102ca1fb200fc0050462063a002c06f000a0cac01b80a5006e001400f832f065a12ac039805b047e01740fb81c7113a39ec01c8d8d03fa3b0202ec01f000a00dc039805b00ba1414197832d1e3e3a840628f3080e701cc07a405d865e526a01bc0050126007c197832b006603ec07e810700ba057422d80ed02760cbc196922d02760cb402d8037192a3d5c3a38e0c806f0cb419784b10656092c4408885087200da09dc32f06560cb478b8f1f1e4e10e42588d8511cd03b6197815d065a016c00480ed240a12c46c288e711f622142c5939b1e5e03dc7a040ed865a016c19784b10a0a3fc4442824b01d6385a02ec32f00120cac22d80ee8067024c004805d22de46d40768033020f075c12e4005800a015c19681ef00ae1414197832b020e2f3c76c8ee71dba07b4772410780ae)) (q (ReplayFast.packedGroup 6 0x1b3c305801909fa004c71093110011006613c8df51bda0a8c05d40138c0e015c0bf812d1abd0046195800a8013040c0ac4007800e00240bb8009021e04e408d800980ae001e00c800712da004a003c01309fe04e403780070026004400d82a3001207043a2803f09fa00f41259059012237ca004c0130012253200dc01309fa37d2009c139003201bc00380351bf6002458a80111bda010c00986071a9a04b453f802f02e900660ba813900de001c008803f003e022c0254009801209540048e3300120cbc005801900f6089a00cc009130a14141234009801215940ba4009801200a4037400980120cbc00d800b0032004413c8df11be60074011805a8053002400fc0790221006600c801b800e01ba00cc00900220cbc00581750046141402d8279003a4cc2004c01102d200140258011000e00240e64011803200440374019806a0374065401384f2004c00c806f250a07040de8e208027006402884fd00de09e400c931d003a4e8470f93350182381a008c04d0a0a0134009801b0052464454680070022140c12f85611ca6007c0e1803127423562014c013009a00a4026801300663cf40708ac080670cbc00581410099006e0268007003600cc5df86af17d20a8c7ce810b03462f9a019c04d0026006c08d8029800e2a8462c850323723a9c0d18ea88037004c02680e51c5e394c85e82c7044d004e00d804d002600140038029229a01e43558503168e068c5a240298036013400980a1001a046406f80948037004c026800700f23aa40d181ca802701348c88005009a2c74623822f019a0a8c11340098052006a003c0330036001c01b80dd006a0cbc6e280571c06002406d87370952351c00780131bcd00de003801b0066092401b8047229a19c413c817503b2055c0424047895200e40a7827902ea0024134851703e100e602b8737009900de00d8505009a145c05c40078036001c118804d02ae098a019c033057a069401b815702520132019c37b0035008e197809b007200bc011401b803600f413c815b00661414037860d1f2a011c27f8d111e7209247d14047844e03e4728403384f62614023803309fa33441248fa31c41011e02b8cc9008e00140508b0d00aa37b2023c249022a01166d08df4807b07bc1604037806a332a00dc01b0a0a4ca402d801b0a0a261c19780370079010e0b7800502a500f627e800f19a100ce1978699006e184200dc05b003637546d78de9199209246e182a11bda37d411184a30d321a548b482ba8037016c021801b138e38ec94281bf1ca1006e03782a10d56006c0e78d11007a01ba00dc32f0022006c01940439c5e3a3c676914d02be062c0fd4041800a0a72003c035000d007e1d78f9120ee10d4248801e807f055c0ba4003800603da01cc003012d00de00181348027000c009401580060052017c003005d00a600180288017000c00540338006049a016c0030169008600180b2800b000c002401f8006105a00ed13500dd003e99f806e80134b540374003801e031ca4a801f004219dc016801f001e031c619801f0006007400784030212007401080090492003c28186751f2a087c1128721003e031c2018c85190203cc0298c828043007c00e80090492003c0638021033a512c016c003003a003c0638403186604240d981d302261842010c01f001e007400482490d32087c063802d0335000e00e80090492003c0638021033a066c0018699043e00b60c48c328007067c0e88009001e10ec00e8249018e000c35c8643069649a4a5980d506b20ea40a8807501e200b4043804714790086004800f0876007412480c70cee19d435c86430dc63e541a59269185252cc774840b043e11bc1ee84cd096615c4010401f803a0024124800f006e10ec00f86771ee651ca00fc03700720024007801d2016031c6f88057049210ec10a834d0752059c1ac8403019202c400f8345033a066c0e8819f010e46f408f826108c600cc05f897880730074007800902ce092421d8215069a0f7420180c90162007c23780b72102043406380d100721a4c34c83691fe63dcc37186bd296606742059033099a4d9a01bc01d0012092400780c7006e0344349871d0072140c27f803f008200ec55d404189fe003c0638f39122613fc00e800f018e00240f88f35157603cc4e88f36807f00740048249020600da01cc01d001209245954037801e031c00480571bce034c0e990a10a4a29da00fc01d00120924007843b1dd23ef436e86e507523fcc7b9869b01ae06740f980e2803b003c0639492801f01bc13c800f0012092401b80af006a007401c801f184e3fe4645401f803e00e600e8009001e00dc05780351a8e05cc99f401d803a1a6401f8610803b003c00e8039001209247d18c42807f003c01c800904921a4c34a8f730d06066c0cf8057006e02bc00480c900060454107829c8073003c0048249007200fc020821b0d261a547b986830336060c93d4041849206340c3927b1eea066a01fc009007b092494282130302462a01cc061006d007600f800f006e02bc0048039003a4cfc6a284fd255100760078009049200dc057939b003a110401f820d184900e601b800f006a032c02b80af02d2016c01c92a3022a00746fa80c51bd100e699f8008801f4ab412a8037046202bc01a800f019629c46df80571a7e002406482a50072) (q (ReplayFast.packedGroup 4 0x5c08c82190312450a001c27900de04e4000801703e900064c28007293609e4000806f001e37a46fa82a3065a000c00480150072145c2488fb100c637ca001c91301a50006037800300160514000800d0012244c073400d800e015c02683cb2352357c010805901850006037800b028a015c0018005004e00340658517079646a428094bf09ce0fdc04780990a8e000466a400d83a60212005c00f0209000e0078003001200f400384ad0071000e02d800704f201bc005802112260034001814b0389000e195827900de0a8430980031c4d002e003827900de0a8402b832b001e117c0058613003a38249708e0c801f003c009837b0032004400d800900761cf200dc2450e9500460088ca1001100660078019022a0014137401980ae039c21a90a10012003c06c84fd1c3e09e4003800f00de13f471081992669003e13c801306f601bc0158057140629dc01d80090032003c02d801b086a10ec664907b0482011200dca0313fe3f0483b90db0e96124c24d83ab08de1b0200cc013008229da007c27900de0a84306800f243a3d4c904863928f219541ed84bb08ce133c0ea81710239004e009805b01d6001c13c837b0026016c24f806f054212c411f889d1bea000c664800f0492471c006802d00ed000e0058002802701bc01281150c2a) (ReplayFast.packedGroup 2 0x85050006001409c806f000209e408a81190c220a8c33786770d322b0464281a1032a17fa001c06f04f20004003800305464d740c881188007000400180a8800f00040378279000608bc00382a315ed001e03782790002064c08c4003800609e403780010272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30994 : (runProg 6 (evenMask 217) (s30994,get4 s30994 0) p30994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h69 h74 h82 h83 h85 h89 h98 h110 h111 h115 h116 h118 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s30994 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4270,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1221 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2079,Z7167,Z2079,Z2079⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7537 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4492,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),(R Z6802 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),(R (R Z7254 u74 74) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3519,(R (R (R Z7626 u83 83) u118 118) u125 125),Z3519,Z3519⟩⟩,⟨⟨Z611,Z4718,Z611,Z611⟩,⟨(R u96 Z1607 96),(R Z6935 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7346 u89 89),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3763,(R Z7715 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z894,Z5194,Z894,Z894⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7071 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2997 u114 114),(R Z7441 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6493 u89 89) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R (R Z7190 u74 74) u85 85),Z2146,Z2146⟩,⟨Z3351,(R (R (R Z7560 u82 82) u118 118) u125 125),Z3351,Z3351⟩⟩,⟨⟨Z398,Z4542,Z398,Z398⟩,⟨Z1483,(R (R Z6819 u85 85) u98 98),Z1483,Z1483⟩,⟨Z2314,(R (R (R Z7286 u74 74) u118 118) u125 125),Z2314,Z2314⟩,⟨Z3613,(R (R Z7645 u85 85) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z647,Z4773,Z647,Z647⟩,⟨(R u96 Z1649 96),(R Z6963 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,(R Z7369 u125 125),Z2749,Z2749⟩,⟨Z3855,(R (R Z7743 u98 98) u118 118),Z3855,Z3855⟩⟩,⟨⟨Z992,Z5235,Z992,Z992⟩,⟨Z1954,(R Z7091 u82 82),Z1954,Z1954⟩,⟨(R Z3050 u115 115),(R Z7480 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4098⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4390,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1360,Z6740,Z1360,Z1360⟩,⟨Z2209,(R (R Z7213 u74 74) u82 82),Z2209,Z2209⟩,⟨Z3427,(R (R Z7581 u83 83) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z479,Z4606,Z479,Z479⟩,⟨(R u32 Z1533 32),(R (R Z6847 u98 98) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R Z7306 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3656,(R (R Z7666 u85 85) u125 125),Z3656,Z3656⟩⟩,⟨⟨Z694,Z4926,Z694,Z694⟩,⟨(R u50 Z1732 50),(R Z6994 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2823,(R (R Z7399 u82 82) u85 85),Z2823,Z2823⟩,⟨Z3874,(R (R Z7768 u98 98) u125 125),Z3874,Z3874⟩⟩,⟨⟨Z1105,Z5636,Z1105,Z1105⟩,⟨Z2009,(R Z7109 u85 85),Z2009,Z2009⟩,⟨Z3108,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3108,Z3108⟩,Z4166⟩⟩,⟨⟨⟨Z291,Z4444,Z291,Z291⟩,⟨(R (R Z1410 u83 83) u89 89),Z6771,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2240 u111 111),(R (R Z7234 u74 74) u85 85),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3456,(R Z7601 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨(R u32 Z1575 32),(R Z6889 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2467 48),(R Z7325 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3703,(R (R Z7693 u89 89) u98 98),Z3703,Z3703⟩⟩,⟨⟨Z764,Z5055,Z764,Z764⟩,⟨Z1825,(R Z7049 u74 74),Z1825,Z1825⟩,⟨(R u113 Z2927 113),(R Z7419 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3990,(R (R Z7847 u118 118) u125 125),Z3990,Z3990⟩⟩,⟨⟨Z1184,(R (R Z6185 u74 74) u85 85),Z1184,Z1184⟩,⟨(R u48 Z2039 48),(R (R Z7132 u98 98) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3222,(R (R Z7519 u82 82) u89 89),Z3222,Z3222⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1236 96),(R Z6373 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7175 u74 74) u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3320,(R Z7542 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z353,Z4502,Z353,Z353⟩,⟨(R u96 Z1452 96),(R (R Z6806 u83 83) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z7258 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3525,(R Z7630 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z616,Z4733,Z616,Z616⟩,⟨(R u32 Z1629 32),(R (R Z6947 u82 82) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 Z2672 116),(R Z7351 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3822,(R (R Z7725 u89 89) u118 118),Z3822,Z3822⟩⟩,⟨⟨(R u50 Z898 50),Z5202,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1919 u69 69),(R Z7077 u118 118),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3009,(R Z7449 u98 98),Z3009,Z3009⟩,Z4062⟩⟩,⟨⟨⟨Z159,Z4346,Z159,Z159⟩,⟨Z1312,(R (R Z6552 u98 98) u118 118),Z1312,Z1312⟩,⟨Z2165,(R (R Z7197 u74 74) u118 118),Z2165,Z2165⟩,⟨Z3385,(R Z7564 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z405,Z4556,Z405,Z405⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6827 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2339,(R (R Z7291 u74 74) u125 125),Z2339,Z2339⟩,⟨Z3618,(R (R Z7650 u85 85) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z654,Z4778,Z654,Z654⟩,⟨(R u96 Z1658 96),(R (R Z6971 u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2787,(R Z7376 u125 125),Z2787,Z2787⟩,⟨Z3860,(R (R Z7747 u98 98) u125 125),Z3860,Z3860⟩⟩,⟨⟨(R u116 Z1034 116),Z5241,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1977,(R (R Z7096 u83 83) u89 89),Z1977,Z1977⟩,⟨Z3075,(R Z7488 u125 125),Z3075,Z3075⟩,Z4118⟩⟩,⟨⟨⟨Z247,Z4400,Z247,Z247⟩,⟨Z1374,(R Z6747 u125 125),Z1374,Z1374⟩,⟨Z2218,(R (R Z7219 u74 74) u83 83),Z2218,Z2218⟩,⟨Z3433,(R (R Z7586 u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨(R u96 Z1547 96),(R Z6858 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R (R Z7310 u82 82) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3665,(R (R Z7678 u85 85) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4930,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7000 u98 98) u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2835 u115 115),(R Z7403 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3880,Z7780,Z3880,Z3880⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z5987 u89 89),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2016,(R Z7115 u85 85),Z2016,Z2016⟩,⟨(R Z3128 u57 57),(R (R Z7505 u82 82) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4190⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4452,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1414 32),Z6777,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3464,(R Z7605 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R Z559 u67 67),Z4678,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1579 32),(R Z6901 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2483 112),(R (R Z7331 u83 83) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3716,(R Z7697 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R Z773 u111 111),Z5063,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1844 u52 52),(R Z7055 u83 83),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2959,(R (R Z7424 u85 85) u98 98),Z2959,Z2959⟩,⟨Z4006,(R Z7852 u125 125),Z4006,Z4006⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6221 u74 74),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),(R (R Z7136 u98 98) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3236,(R (R Z7523 u82 82) u98 98),Z3236,Z3236⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1244 96),(R Z6389 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2131,(R Z7179 u74 74),Z2131,Z2131⟩,⟨Z3325,(R (R Z7547 u82 82) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z378,Z4518,Z378,Z378⟩,⟨Z1463,(R Z6810 u83 83),Z1463,Z1463⟩,⟨Z2295,(R Z7263 u74 74),Z2295,Z2295⟩,⟨Z3543,(R (R Z7634 u85 85) u89 89),Z3543,Z3543⟩⟩,⟨⟨Z622,Z4737,Z622,Z622⟩,⟨(R u32 Z1638 32),(R Z6951 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7357 u98 98) u118 118),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3826,(R Z7730 u89 89),Z3826,Z3826⟩⟩,⟨⟨(R u50 Z902 50),Z5215,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1924,(R (R Z7082 u82 82) u83 83),Z1924,Z1924⟩,⟨Z3031,Z7454,Z3031,Z3031⟩,Z4070⟩⟩,⟨⟨⟨Z178,Z4358,Z178,Z178⟩,⟨Z1316,Z6641,Z1316,Z1316⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z2187 u74 74) u98 98) u110 110)⟩,⟨Z3394,(R (R Z7570 u83 83) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4570,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1519,(R (R Z6834 u89 89) u118 118),Z1519,Z1519⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7296 u89 89),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3642,(R Z7656 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R Z669 u69 69),Z4906,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1723,(R (R Z6977 u85 85) u118 118),Z1723,Z1723⟩,⟨Z2807,(R (R Z7391 u118 118) u125 125),Z2807,Z2807⟩,⟨Z3864,(R (R Z7753 u98 98) u125 125),Z3864,Z3864⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5266,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1990,(R Z7100 u83 83),Z1990,Z1990⟩,⟨Z3081,(R (R Z7492 u82 82) u83 83),Z3081,Z3081⟩,Z4134⟩⟩,⟨⟨⟨Z267,Z4414,Z267,Z267⟩,⟨Z1378,(R (R Z6759 u74 74) u118 118),Z1378,Z1378⟩,⟨Z2225,(R (R Z7224 u74 74) u83 83),Z2225,Z2225⟩,⟨Z3439,(R (R (R Z7592 u83 83) u98 98) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z531,Z4638,Z531,Z531⟩,⟨(R u96 Z1557 96),(R (R Z6877 u118 118) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R (R Z7315 u82 82) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3672,(R Z7683 u85 85),Z3672,Z3672⟩⟩,⟨⟨Z724,Z4957,Z724,Z724⟩,⟨(R Z1812 u115 115),(R Z7028 u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2864,(R Z7409 u82 82),Z2864,Z2864⟩,⟨Z3885,Z7801,Z3885,Z3885⟩⟩,⟨⟨Z1148,(R Z6046 u82 82),Z1148,Z1148⟩,⟨(R Z2025 u111 111),(R Z7119 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3181,(R (R Z7510 u82 82) u85 85),Z3181,Z3181⟩,Z4200⟩⟩,⟨⟨⟨Z309,Z4466,Z309,Z309⟩,⟨(R u32 Z1424 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3500,(R Z7610 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z565,Z4690,Z565,Z565⟩,⟨(R u96 Z1599 96),(R (R Z6907 u74 74) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2517 113),(R Z7335 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,(R Z7703 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5067,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,Z7060,Z1853,Z1853⟩,⟨(R u50 Z2966 50),(R (R Z7429 u85 85) u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4026⟩,⟨⟨(R u32 Z1203 32),(R Z6255 u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z7147 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7528 u82 82) u98 98),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1255,(R (R Z6429 u83 83) u118 118),Z1255,Z1255⟩,⟨Z2136,(R Z7184 u74 74),Z2136,Z2136⟩,⟨Z3333,(R (R Z7551 u82 82) u125 125),Z3333,Z3333⟩⟩,⟨⟨Z386,Z4532,Z386,Z386⟩,⟨Z1474,(R Z6815 u83 83),Z1474,Z1474⟩,⟨Z2304,(R Z7274 u74 74),Z2304,Z2304⟩,⟨Z3560,(R (R Z7640 u85 85) u89 89),Z3560,Z3560⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4768,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R Z6956 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u125 125),(R (R Z7361 u98 98) u125 125),(R (R (R Z2731 u85 85) u118 118) u125 125),(R (R (R Z2731 u85 85) u118 118) u125 125)⟩,⟨Z3831,(R Z7734 u98 98),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5225,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1934,(R Z7086 u82 82),Z1934,Z1934⟩,⟨Z3044,Z7466,Z3044,Z3044⟩,Z4082⟩⟩,⟨⟨⟨Z184,Z4374,Z184,Z184⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6735 u83 83),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2203,(R (R Z7208 u74 74) u82 82),Z2203,Z2203⟩,⟨Z3412,(R (R (R Z7577 u83 83) u85 85) u125 125),Z3412,Z3412⟩⟩,⟨⟨Z474,Z4586,Z474,Z474⟩,⟨(R u32 Z1523 32),(R (R Z6838 u89 89) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z7300,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3649,(R Z7660 u85 85),Z3649,Z3649⟩⟩,⟨⟨Z677,Z4921,Z677,Z677⟩,⟨Z1727,(R Z6989 u89 89),Z1727,Z1727⟩,⟨Z2815,Z7395,Z2815,Z2815⟩,⟨Z3870,(R (R (R Z7762 u98 98) u118 118) u125 125),Z3870,Z3870⟩⟩,⟨⟨Z1096,Z5492,Z1096,Z1096⟩,⟨Z2002,(R Z7105 u83 83),Z2002,Z2002⟩,⟨(R u116 Z3093 116),(R (R Z7497 u82 82) u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4150⟩⟩,⟨⟨⟨Z286,Z4430,Z286,Z286⟩,⟨Z1405,(R Z6766 u83 83),Z1405,Z1405⟩,⟨Z2235,(R (R (R Z7228 u74 74) u85 85) u98 98),Z2235,Z2235⟩,⟨Z3451,(R (R (R Z7596 u83 83) u98 98) u125 125),Z3451,Z3451⟩⟩,⟨⟨Z539,Z4652,Z539,Z539⟩,⟨(R u96 Z1561 96),(R Z6882 u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),(R (R Z7319 u82 82) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3683,(R (R Z7688 u89 89) u98 98),Z3683,Z3683⟩⟩,⟨⟨Z748,Z4979,Z748,Z748⟩,⟨Z1818,(R (R Z7039 u74 74) u82 82),Z1818,Z1818⟩,⟨(R u116 Z2873 116),(R (R Z7413 u83 83) u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3978,(R (R Z7826 u118 118) u125 125),Z3978,Z3978⟩⟩,⟨⟨Z1161,Z6111,Z1161,Z1161⟩,⟨Z2030,(R Z7124 u89 89),Z2030,Z2030⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7514 u82 82) u89 89),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩,Z4212⟩⟩,⟨⟨⟨Z334,Z4482,Z334,Z334⟩,⟨(R u32 Z1431 32),(R Z6797 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R (R Z7249 u74 74) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3506,(R Z7616 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z591,Z4706,Z591,Z591⟩,⟨(R u96 Z1603 96),(R Z6927 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7341 u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3759,(R Z7709 u89 89),Z3759,Z3759⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5132,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1866 u98 98),(R Z7067 u125 125),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2991,(R Z7435 u89 89),Z2991,Z2991⟩,Z4038⟩,⟨⟨(R u32 Z1212 32),(R (R Z6354 u82 82) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z7155,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7532 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1229 96),(R (R Z6363 u82 82) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,Z7168,Z2083,Z2083⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7538 u82 82) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4494,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),(R Z6803 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R (R Z7255 u74 74) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3521,(R Z7627 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R Z612 u74 74),Z4722,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6941 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7348 u89 89) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3764,(R Z7716 u89 89),Z3764,Z3764⟩⟩,⟨⟨Z895,Z5197,Z895,Z895⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7073,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2999,(R Z7445 u98 98),Z2999,Z2999⟩,Z4056⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4334,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6533 u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R (R Z7191 u74 74) u89 89),Z2156,Z2156⟩,⟨Z3352,(R Z7561 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z401,Z4546,Z401,Z401⟩,⟨Z1484,(R (R Z6824 u85 85) u118 118),Z1484,Z1484⟩,⟨Z2315,(R Z7287 u74 74),Z2315,Z2315⟩,⟨Z3614,(R (R (R Z7647 u85 85) u98 98) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z648,Z4774,Z648,Z648⟩,⟨(R u96 Z1650 96),(R (R Z6966 u83 83) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2750,Z7370,Z2750,Z2750⟩,⟨Z3856,(R Z7744 u98 98),Z3856,Z3856⟩⟩,⟨⟨(R Z1011 u52 52),Z5236,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7092 u82 82),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R Z3051 u115 115),(R (R Z7482 u118 118) u125 125),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4102⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4392,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1362,(R Z6743 u118 118),Z1362,Z1362⟩,⟨Z2212,(R (R (R Z7214 u74 74) u82 82) u125 125),Z2212,Z2212⟩,⟨Z3428,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R Z481 u9 9),Z4610,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1534 32),Z6852,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3658,(R (R Z7668 u85 85) u118 118),Z3658,Z3658⟩⟩,⟨⟨Z695,Z4927,Z695,Z695⟩,⟨(R Z1734 u33 33),(R (R Z6996 u98 98) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2827,(R (R Z7400 u82 82) u89 89),Z2827,Z2827⟩,⟨Z3875,Z7769,Z3875,Z3875⟩⟩,⟨⟨Z1114,Z5662,Z1114,Z1114⟩,⟨Z2010,(R Z7110 u85 85),Z2010,Z2010⟩,⟨Z3109,(R (R (R Z7502 u82 82) u85 85) u98 98),Z3109,Z3109⟩,Z4178⟩⟩,⟨⟨⟨Z293,Z4446,Z293,Z293⟩,⟨(R Z1411 u83 83),(R Z6774 u118 118),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R Z2241 u111 111),(R (R Z7235 u74 74) u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3460,(R Z7602 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z550,Z4670,Z550,Z550⟩,⟨(R u32 Z1576 32),(R Z6891 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2469 48),(R (R Z7327 u83 83) u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3704,(R (R Z7694 u89 89) u98 98),Z3704,Z3704⟩⟩,⟨⟨Z767,Z5057,Z767,Z767⟩,⟨Z1827,(R Z7050 u74 74),Z1827,Z1827⟩,⟨(R u113 Z2933 113),(R Z7421 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3994,(R (R Z7848 u118 118) u125 125),Z3994,Z3994⟩⟩,⟨⟨Z1194,(R (R Z6193 u74 74) u98 98),Z1194,Z1194⟩,⟨(R u48 Z2041 48),(R Z7133 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3223,(R (R Z7520 u82 82) u89 89),Z3223,Z3223⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4296,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u96 Z1238 96),(R (R Z6381 u82 82) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7176 u74 74) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3321,(R Z7543 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z354,Z4506,Z354,Z354⟩,⟨(R u96 Z1456 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),(R (R Z7260 u74 74) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3531,(R (R Z7631 u83 83) u125 125),Z3531,Z3531⟩⟩,⟨⟨(R Z617 u74 74),Z4734,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1633 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 Z2673 116),(R Z7353 u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3823,(R (R (R Z7726 u89 89) u118 118) u125 125),Z3823,Z3823⟩⟩,⟨⟨(R u50 Z899 50),Z5208,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1920 u69 69),Z7078,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3018,(R Z7451 u98 98),Z3018,Z3018⟩,Z4064⟩⟩,⟨⟨⟨Z160,Z4350,Z160,Z160⟩,⟨Z1313,(R Z6557 u98 98),Z1313,Z1313⟩,⟨(R (R (R Z2184 u74 74) u98 98) u110 110),(R (R Z7201 u74 74) u125 125),(R (R (R Z2184 u74 74) u98 98) u110 110),(R (R (R Z2184 u74 74) u98 98) u110 110)⟩,⟨Z3388,(R (R Z7565 u82 82) u125 125),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z443 65),Z4558,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R Z6828 u85 85) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z7293 u82 82),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3619,(R (R (R Z7651 u85 85) u98 98) u125 125),Z3619,Z3619⟩⟩,⟨⟨Z660,Z4779,Z660,Z660⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6972 u85 85) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2795,Z7380,Z2795,Z2795⟩,⟨Z3861,(R (R Z7749 u98 98) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R u116 Z1035 116),Z5258,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1978,(R (R Z7097 u83 83) u98 98),Z1978,Z1978⟩,⟨(R Z3077 u52 52),(R (R (R Z7489 u82 82) u83 83) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4122⟩⟩,⟨⟨⟨Z261,Z4402,Z261,Z261⟩,⟨Z1375,(R (R Z6750 u74 74) u82 82),Z1375,Z1375⟩,⟨Z2219,(R (R Z7220 u74 74) u83 83),Z2219,Z2219⟩,⟨Z3434,(R (R (R Z7587 u83 83) u89 89) u125 125),Z3434,Z3434⟩⟩,⟨⟨Z518,Z4628,Z518,Z518⟩,⟨(R u96 Z1548 96),Z6859,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R Z7311 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3666,(R (R Z7679 u85 85) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4931,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7004 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2836 u115 115),(R Z7404 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3881,(R Z7781 u125 125),Z3881,Z3881⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6029,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2019,(R Z7116 u85 85),Z2019,Z2019⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7507 u82 82) u85 85) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4194⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4454,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1418 32),(R Z6778 u125 125),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3465,(R (R Z7607 u83 83) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R Z560 u67 67),Z4680,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z6903 u74 74) u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z7332 u85 85) u89 89),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3719,(R Z7698 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R Z774 u111 111),Z5064,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u116 Z1850 116),(R Z7056 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2962,(R Z7425 u85 85),Z2962,Z2962⟩,Z4010⟩,⟨⟨(R Z1198 u85 85),(R Z6237 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2050 48),Z7141,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3255,(R (R Z7524 u82 82) u98 98),Z3255,Z3255⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1245 96),(R Z6394 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2133,(R Z7180 u74 74),Z2133,Z2133⟩,⟨Z3326,(R Z7548 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z380,Z4522,Z380,Z380⟩,⟨Z1466,(R Z6811 u83 83),Z1466,Z1466⟩,⟨Z2300,(R (R Z7267 u74 74) u118 118),Z2300,Z2300⟩,⟨Z3555,(R (R Z7636 u85 85) u89 89),Z3555,Z3555⟩⟩,⟨⟨Z628,Z4738,Z628,Z628⟩,⟨(R u32 Z1639 32),(R Z6952 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7358 u98 98),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3828,(R (R Z7731 u89 89) u125 125),Z3828,Z3828⟩⟩,⟨⟨(R u50 Z903 50),Z5216,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1930,(R (R Z7083 u82 82) u85 85),Z1930,Z1930⟩,⟨Z3032,Z7459,Z3032,Z3032⟩,Z4074⟩⟩,⟨⟨⟨Z179,Z4362,Z179,Z179⟩,⟨Z1317,(R Z6714 u74 74),Z1317,Z1317⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3395,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z471,Z4574,Z471,Z471⟩,⟨(R u32 Z1520 32),(R Z6835 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R Z7297 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3644,(R Z7657 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R Z670 u69 69),Z4911,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u50 Z1724 50),(R Z6978 u85 85),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7392,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3866,(R (R Z7759 u98 98) u118 118),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5432,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1993,(R (R Z7102 u83 83) u118 118),Z1993,Z1993⟩,⟨(R u116 Z3086 116),(R (R Z7493 u82 82) u83 83),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4138⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4418,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1380,(R Z6761 u74 74),Z1380,Z1380⟩,⟨Z2229,(R (R Z7225 u74 74) u83 83),Z2229,Z2229⟩,⟨Z3445,(R (R Z7593 u83 83) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4642,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6878,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),(R Z7316 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3675,(R (R Z7684 u85 85) u125 125),Z3675,Z3675⟩⟩,⟨⟨Z735,Z4958,Z735,Z735⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7029 u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z2865 u52 52),(R (R Z7410 u82 82) u125 125),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3886,(R (R Z7811 u118 118) u125 125),Z3886,Z3886⟩⟩,⟨⟨Z1149,(R Z6061 u98 98),Z1149,Z1149⟩,⟨(R Z2027 u111 111),(R Z7120 u89 89),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3182,(R (R (R Z7511 u82 82) u85 85) u125 125),Z3182,Z3182⟩,Z4202⟩⟩,⟨⟨⟨Z310,Z4470,Z310,Z310⟩,⟨(R u32 Z1425 32),(R (R Z6794 u82 82) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3501,(R (R Z7611 u83 83) u125 125),Z3501,Z3501⟩⟩,⟨⟨Z567,Z4692,Z567,Z567⟩,⟨(R u96 Z1600 96),(R (R Z6912 u74 74) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2518 113),(R (R Z7338 u85 85) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3739,(R (R Z7704 u89 89) u125 125),Z3739,Z3739⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1854 116),(R Z7063 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2984,(R Z7430 u85 85),Z2984,Z2984⟩,Z4028⟩,⟨⟨(R u32 Z1206 32),Z6287,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z7148,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3262 u111 111),(R (R Z7529 u82 82) u98 98),(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6453 u85 85) u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2143,(R Z7185 u74 74),Z2143,Z2143⟩,⟨Z3335,(R (R Z7557 u82 82) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z389,Z4534,Z389,Z389⟩,⟨Z1475,(R Z6816 u83 83),Z1475,Z1475⟩,⟨Z2306,(R Z7275 u74 74),Z2306,Z2306⟩,⟨Z3561,(R (R Z7641 u85 85) u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4769,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z6958 u82 82) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 Z2746 50),(R Z7365 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3832,(R (R Z7736 u98 98) u118 118),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5226,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R Z7087 u82 82),Z1943,Z1943⟩,⟨(R Z3046 u115 115),(R Z7467 u125 125),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4086⟩⟩,⟨⟨⟨Z185,Z4378,Z185,Z185⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6736 u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2204,(R (R (R Z7210 u74 74) u82 82) u118 118),Z2204,Z2204⟩,⟨Z3417,(R (R (R Z7578 u83 83) u89 89) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z475,Z4590,Z475,Z475⟩,⟨(R u32 Z1530 32),(R (R Z6843 u98 98) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R Z7302 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3651,(R (R Z7662 u85 85) u118 118),Z3651,Z3651⟩⟩,⟨⟨Z678,Z4922,Z678,Z678⟩,⟨(R u50 Z1728 50),(R Z6990 u89 89),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2816,(R Z7396 u125 125),Z2816,Z2816⟩,⟨Z3871,(R Z7764 u98 98),Z3871,Z3871⟩⟩,⟨⟨Z1100,Z5537,Z1100,Z1100⟩,⟨Z2004,(R (R Z7106 u83 83) u125 125),Z2004,Z2004⟩,⟨Z3094,(R (R Z7498 u82 82) u83 83),Z3094,Z3094⟩,Z4154⟩⟩,⟨⟨⟨Z287,Z4434,Z287,Z287⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6767 u85 85),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2236 u111 111),(R (R Z7230 u74 74) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3452,(R Z7597 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z541,Z4656,Z541,Z541⟩,⟨Z1572,(R Z6883 u125 125),Z1572,Z1572⟩,⟨(R u48 Z2456 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3684,(R (R Z7689 u89 89) u98 98),Z3684,Z3684⟩⟩,⟨⟨Z749,Z4984,Z749,Z749⟩,⟨Z1819,(R (R Z7042 u74 74) u89 89),Z1819,Z1819⟩,⟨(R u116 Z2885 116),(R Z7415 u83 83),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3982,(R Z7831 u125 125),Z3982,Z3982⟩⟩,⟨⟨Z1164,(R Z6129 u98 98),Z1164,Z1164⟩,⟨(R u48 Z2032 48),(R Z7125 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3207 u110 110) u125 125),(R (R Z7515 u82 82) u89 89),(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩,Z4214⟩⟩,⟨⟨⟨Z335,Z4484,Z335,Z335⟩,⟨(R u32 Z1432 32),(R Z6798 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R (R Z7250 u74 74) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3510,(R (R Z7617 u83 83) u125 125),Z3510,Z3510⟩⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨(R u96 Z1604 96),Z6930,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7342 u85 85) u125 125),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3760,(R (R Z7711 u89 89) u125 125),Z3760,Z3760⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5158,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,(R Z7068 u82 82),Z1871,Z1871⟩,⟨(R Z2993 u114 114),(R Z7437 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4046⟩,⟨⟨(R u32 Z1215 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z7156,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7534 u82 82) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4278,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1232 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R Z7169 u125 125),Z2084,Z2084⟩,⟨Z3317,(R Z7539 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4496,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),(R Z6804 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z7256 u74 74) u98 98) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3522,(R Z7628 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R Z613 u74 74),Z4726,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1624,(R Z6945 u125 125),Z1624,Z1624⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7349 u89 89),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3820,(R (R Z7723 u89 89) u118 118),Z3820,Z3820⟩⟩,⟨⟨(R u50 Z896 50),Z5198,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1899,Z7074,Z1899,Z1899⟩,⟨Z3005,(R Z7446 u98 98),Z3005,Z3005⟩,Z4058⟩⟩,⟨⟨⟨Z141,Z4338,Z141,Z141⟩,⟨Z1307,(R Z6541 u98 98),Z1307,Z1307⟩,⟨Z2159,(R (R Z7192 u74 74) u98 98),Z2159,Z2159⟩,⟨Z3375,(R Z7562 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z403,Z4550,Z403,Z403⟩,⟨Z1485,(R Z6825 u85 85),Z1485,Z1485⟩,⟨Z2318,(R Z7288 u74 74),Z2318,Z2318⟩,⟨Z3616,(R (R Z7648 u85 85) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z650,Z4775,Z650,Z650⟩,⟨(R u96 Z1652 96),(R Z6967 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 Z2753 50),(R Z7372 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3858,(R Z7745 u98 98),Z3858,Z3858⟩⟩,⟨⟨(R Z1014 u52 52),Z5237,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7093 u82 82),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3052,Z7484,Z3052,Z3052⟩,Z4110⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4394,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1369,Z6744,Z1369,Z1369⟩,⟨Z2214,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2214,Z2214⟩,⟨Z3430,(R (R Z7584 u83 83) u89 89),Z3430,Z3430⟩⟩,⟨⟨(R Z483 u9 9),Z4614,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1535 32),Z6853,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R (R Z7308 u82 82) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3660,(R Z7670 u85 85),Z3660,Z3660⟩⟩,⟨⟨Z697,Z4928,Z697,Z697⟩,⟨Z1765,(R Z6998 u98 98),Z1765,Z1765⟩,⟨Z2833,(R (R Z7401 u82 82) u98 98),Z2833,Z2833⟩,⟨Z3877,Z7774,Z3877,Z3877⟩⟩,⟨⟨Z1121,Z5733,Z1121,Z1121⟩,⟨Z2013,(R (R Z7113 u85 85) u118 118),Z2013,Z2013⟩,⟨Z3115,(R (R Z7503 u82 82) u85 85),Z3115,Z3115⟩,Z4182⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4448,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z6775,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2242,(R (R Z7236 u74 74) u85 85),Z2242,Z2242⟩,⟨Z3462,(R Z7603 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z551,Z4674,Z551,Z551⟩,⟨(R u32 Z1577 32),(R Z6896 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7328 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3706,(R (R Z7695 u89 89) u98 98),Z3706,Z3706⟩⟩,⟨⟨Z771,Z5058,Z771,Z771⟩,⟨Z1840,Z7053,Z1840,Z1840⟩,⟨Z2946,(R (R Z7422 u83 83) u125 125),Z2946,Z2946⟩,⟨Z3998,(R Z7850 u125 125),Z3998,Z3998⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6195 u74 74) u98 98),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2045 48),(R Z7134 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3234,(R (R (R Z7521 u82 82) u89 89) u125 125),Z3234,Z3234⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨Z35,Z4298,Z35,Z35⟩,⟨(R u96 Z1241 96),(R (R Z6382 u82 82) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R Z7177 u74 74) u89 89),Z2110,Z2110⟩,⟨Z3323,(R Z7544 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z375,Z4510,Z375,Z375⟩,⟨(R u96 Z1457 96),(R (R Z6808 u83 83) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z7261 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3533,(R (R Z7632 u83 83) u125 125),Z3533,Z3533⟩⟩,⟨⟨Z618,Z4735,Z618,Z618⟩,⟨(R u32 Z1634 32),(R (R Z6949 u82 82) u98 98),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u116 Z2674 116),(R Z7354 u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3824,(R Z7727 u89 89),Z3824,Z3824⟩⟩,⟨⟨Z900,Z5212,Z900,Z900⟩,⟨(R Z1922 u69 69),Z7080,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7452 u98 98) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4066⟩⟩,⟨⟨⟨Z161,Z4352,Z161,Z161⟩,⟨Z1314,(R Z6561 u98 98),Z1314,Z1314⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3392,(R (R Z7566 u82 82) u125 125),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z447 65),Z4562,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z6829 u89 89) u98 98),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7294 u83 83),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3620,(R Z7653 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z665 u69 69),Z4782,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6973 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2796,Z7381,Z2796,Z2796⟩,⟨Z3862,(R Z7751 u98 98),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5259,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1988,(R Z7098 u83 83),Z1988,Z1988⟩,⟨(R Z3078 u52 52),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4124⟩⟩,⟨⟨⟨Z262,Z4406,Z262,Z262⟩,⟨Z1376,(R (R Z6753 u74 74) u89 89),Z1376,Z1376⟩,⟨Z2223,(R (R (R Z7222 u74 74) u83 83) u118 118),Z2223,Z2223⟩,⟨Z3436,(R (R Z7589 u83 83) u98 98),Z3436,Z3436⟩⟩,⟨⟨Z519,Z4630,Z519,Z519⟩,⟨(R u96 Z1549 96),Z6860,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),(R Z7312 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3668,(R (R Z7680 u85 85) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R Z721 u110 110),Z4933,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7018,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2839 u115 115),(R (R Z7406 u82 82) u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3883,(R Z7796 u125 125),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6039,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2022,(R (R Z7117 u85 85) u125 125),Z2022,Z2022⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7508 u82 82) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4196⟩⟩,⟨⟨⟨Z300,Z4458,Z300,Z300⟩,⟨(R u32 Z1419 32),(R Z6779 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3467,(R Z7608 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R Z562 u67 67),Z4682,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1581 32),(R (R Z6904 u74 74) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2515 113),(R (R Z7333 u85 85) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3721,(R Z7701 u89 89),Z3721,Z3721⟩⟩,⟨⟨(R Z775 u111 111),Z5065,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1851,(R Z7057 u89 89),Z1851,Z1851⟩,⟨(R u50 Z2964 50),(R Z7426 u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4014⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6247 u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),Z7143,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R (R Z7526 u82 82) u98 98) u118 118),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1247 96),(R (R Z6397 u82 82) u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2134,(R Z7181 u74 74),Z2134,Z2134⟩,⟨Z3327,(R Z7549 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z382,Z4526,Z382,Z382⟩,⟨Z1471,(R (R Z6813 u83 83) u118 118),Z1471,Z1471⟩,⟨Z2301,(R Z7270 u74 74),Z2301,Z2301⟩,⟨Z3557,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z634,Z4740,Z634,Z634⟩,⟨(R u32 Z1642 32),(R (R Z6954 u82 82) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7359 u98 98),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3829,(R (R Z7732 u89 89) u125 125),Z3829,Z3829⟩⟩,⟨⟨(R Z904 u17 17),Z5217,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1931,(R (R Z7084 u82 82) u89 89),Z1931,Z1931⟩,⟨Z3035,(R Z7460 u125 125),Z3035,Z3035⟩,Z4078⟩⟩,⟨⟨⟨Z180,Z4366,Z180,Z180⟩,⟨Z1327,(R Z6726 u118 118),Z1327,Z1327⟩,⟨Z2189,(R (R Z7206 u74 74) u82 82),Z2189,Z2189⟩,⟨Z3397,(R (R Z7575 u83 83) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z472,Z4578,Z472,Z472⟩,⟨(R u32 Z1521 32),(R Z6836 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z7298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3645,(R Z7658 u85 85),Z3645,Z3645⟩⟩,⟨⟨Z671,Z4913,Z671,Z671⟩,⟨Z1725,(R (R Z6981 u85 85) u125 125),Z1725,Z1725⟩,⟨(R (R Z2810 u51 51) u53 53),Z7393,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3868,(R (R Z7760 u98 98) u118 118),Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5436,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1996,(R Z7103 u83 83),Z1996,Z1996⟩,⟨(R u116 Z3087 116),(R (R Z7494 u82 82) u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4142⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4422,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1385,Z6764,Z1385,Z1385⟩,⟨Z2230,(R (R (R Z7226 u74 74) u83 83) u125 125),Z2230,Z2230⟩,⟨Z3446,(R (R Z7594 u83 83) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4646,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z6879,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),(R Z7317 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3677,(R Z7685 u85 85),Z3677,Z3677⟩⟩,⟨⟨Z745,Z4960,Z745,Z745⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7030 u118 118) u125 125),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2866 u52 52),(R (R Z7411 u83 83) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3974,Z7813,Z3974,Z3974⟩⟩,⟨⟨Z1159,Z6065,Z1159,Z1159⟩,⟨(R Z2028 u111 111),(R Z7121 u89 89),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3184,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3184,Z3184⟩,Z4206⟩⟩,⟨⟨⟨Z320,Z4474,Z320,Z320⟩,⟨(R u32 Z1426 32),(R (R Z6795 u82 82) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3503,(R (R Z7613 u83 83) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z588,Z4698,Z588,Z588⟩,⟨(R u96 Z1601 96),(R Z6914 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2519 113),(R Z7339 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,(R (R Z7707 u89 89) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1863 116),Z7064,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2985,(R (R Z7433 u85 85) u125 125),Z2985,Z2985⟩,Z4030⟩,⟨⟨(R u32 Z1209 32),(R Z6345 u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z7151 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7530 u82 82) u98 98) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6465 u85 85),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2144,(R Z7186 u74 74),Z2144,Z2144⟩,⟨Z3337,(R (R Z7558 u82 82) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z391,Z4536,Z391,Z391⟩,⟨Z1477,(R (R Z6817 u83 83) u125 125),Z1477,Z1477⟩,⟨Z2312,(R (R Z7284 u74 74) u118 118),Z2312,Z2312⟩,⟨Z3566,(R (R Z7643 u85 85) u98 98),Z3566,Z3566⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4770,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),(R (R Z6961 u83 83) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2747 50),Z7367,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3852,(R Z7739 u98 98),Z3852,Z3852⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5228,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1946,(R Z7088 u82 82),Z1946,Z1946⟩,⟨(R Z3047 u115 115),Z7470,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4090⟩⟩,⟨⟨⟨Z186,Z4382,Z186,Z186⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6738 u98 98),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2205,(R (R Z7211 u74 74) u82 82),Z2205,Z2205⟩,⟨Z3420,(R (R Z7579 u83 83) u89 89),Z3420,Z3420⟩⟩,⟨⟨Z477,Z4598,Z477,Z477⟩,⟨(R u32 Z1531 32),(R Z6844 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z7303,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3652,(R Z7663 u85 85),Z3652,Z3652⟩⟩,⟨⟨Z692,Z4923,Z692,Z692⟩,⟨(R u50 Z1729 50),(R (R Z6991 u89 89) u125 125),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2821,(R Z7397 u125 125),Z2821,Z2821⟩,⟨Z3872,(R (R Z7765 u98 98) u125 125),Z3872,Z3872⟩⟩,⟨⟨Z1101,Z5592,Z1101,Z1101⟩,⟨Z2006,(R (R Z7107 u85 85) u89 89),Z2006,Z2006⟩,⟨(R u116 Z3098 116),(R (R Z7499 u82 82) u83 83),(R u116 Z3098 116),(R u116 Z3098 116)⟩,Z4158⟩⟩,⟨⟨⟨Z288,Z4438,Z288,Z288⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6768 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2237 u111 111),(R (R Z7231 u74 74) u85 85),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3454,(R Z7598 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z544,Z4658,Z544,Z544⟩,⟨(R u32 Z1573 32),(R Z6887 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2460 48),(R (R Z7322 u83 83) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3699,(R (R Z7690 u89 89) u98 98),Z3699,Z3699⟩⟩,⟨⟨Z761,Z4985,Z761,Z761⟩,⟨Z1820,(R (R Z7043 u74 74) u98 98),Z1820,Z1820⟩,⟨(R Z2890 u118 118),(R Z7416 u83 83),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3984,(R Z7832 u125 125),Z3984,Z3984⟩⟩,⟨⟨Z1167,(R Z6149 u118 118),Z1167,Z1167⟩,⟨(R u48 Z2035 48),(R (R Z7127 u89 89) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u125 125),(R (R (R Z7517 u82 82) u89 89) u118 118),(R (R (R Z3208 u110 110) u118 118) u125 125),(R (R (R Z3208 u110 110) u118 118) u125 125)⟩,Z4216⟩⟩,⟨⟨⟨Z336,Z4486,Z336,Z336⟩,⟨(R u96 Z1440 96),(R Z6799 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3514,(R (R Z7623 u83 83) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z600,Z4710,Z600,Z600⟩,⟨(R u96 Z1605 96),(R Z6932 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7343 u89 89) u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3761,(R (R Z7713 u89 89) u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5163,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,(R Z7069 u83 83),Z1873,Z1873⟩,⟨(R Z2994 u114 114),(R (R Z7439 u89 89) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4050⟩,⟨⟨(R u32 Z1218 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z7157 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7535 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4282,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1235 96),(R Z6365 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7174 u74 74) u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3319,(R (R Z7541 u82 82) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4498,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z6805 u82 82) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R Z7257 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3524,(R (R Z7629 u83 83) u125 125),Z3524,Z3524⟩⟩,⟨⟨(R Z614 u74 74),Z4730,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1627 32),(R (R Z6946 u82 82) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 Z2671 116),(R Z7350 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3821,(R (R Z7724 u89 89) u118 118),Z3821,Z3821⟩⟩,⟨⟨Z897,Z5200,Z897,Z897⟩,⟨Z1911,Z7075,Z1911,Z1911⟩,⟨Z3006,(R (R Z7448 u98 98) u118 118),Z3006,Z3006⟩,Z4060⟩⟩,⟨⟨⟨Z158,Z4342,Z158,Z158⟩,⟨Z1309,(R (R Z6550 u98 98) u118 118),Z1309,Z1309⟩,⟨Z2162,(R Z7193 u74 74),Z2162,Z2162⟩,⟨Z3384,(R (R Z7563 u82 82) u125 125),Z3384,Z3384⟩⟩,⟨⟨Z404,Z4554,Z404,Z404⟩,⟨Z1486,(R Z6826 u85 85),Z1486,Z1486⟩,⟨Z2319,(R Z7290 u74 74),Z2319,Z2319⟩,⟨Z3617,(R (R Z7649 u85 85) u98 98),Z3617,Z3617⟩⟩,⟨⟨Z651,Z4777,Z651,Z651⟩,⟨(R u96 Z1655 96),(R Z6969 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2754,Z7373,Z2754,Z2754⟩,⟨Z3859,(R Z7746 u98 98),Z3859,Z3859⟩⟩,⟨⟨(R Z1015 u52 52),Z5239,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z7094 u82 82) u125 125),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R Z3073 u52 52),(R Z7485 u125 125),(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z4114⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4398,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1371,Z6745,Z1371,Z1371⟩,⟨Z2217,(R (R (R Z7217 u74 74) u83 83) u98 98),Z2217,Z2217⟩,⟨Z3432,(R (R Z7585 u83 83) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z484 u9 9),Z4618,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1546 96),Z6854,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3663,(R (R Z7672 u85 85) u125 125),Z3663,Z3663⟩⟩,⟨⟨Z705,Z4929,Z705,Z705⟩,⟨Z1770,(R Z6999 u98 98),Z1770,Z1770⟩,⟨(R Z2834 u115 115),(R Z7402 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3878,(R Z7775 u125 125),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5800,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2015,(R Z7114 u85 85),Z2015,Z2015⟩,⟨Z3121,(R (R Z7504 u82 82) u85 85),Z3121,Z3121⟩,Z4186⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4450,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1413,Z6776,Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R (R (R Z7237 u74 74) u85 85) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3463,(R (R Z7604 u83 83) u125 125),Z3463,Z3463⟩⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨(R u32 Z1578 32),Z6897,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2481 112),(R Z7330 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3708,(R (R (R Z7696 u89 89) u98 98) u125 125),Z3708,Z3708⟩⟩,⟨⟨(R Z772 u111 111),Z5059,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1843 u52 52),(R Z7054 u82 82),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2958,(R (R Z7423 u85 85) u89 89),Z2958,Z2958⟩,⟨Z4002,(R Z7851 u125 125),Z4002,Z4002⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6205 u74 74),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2047 48),(R Z7135 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3235,(R (R Z7522 u82 82) u98 98),Z3235,Z3235⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4302,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1242 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2130,(R (R Z7178 u74 74) u98 98),Z2130,Z2130⟩,⟨Z3324,(R (R Z7545 u82 82) u125 125),Z3324,Z3324⟩⟩,⟨⟨Z377,Z4514,Z377,Z377⟩,⟨(R u96 Z1458 96),(R Z6809 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,(R Z7262 u74 74),Z2292,Z2292⟩,⟨Z3540,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z621,Z4736,Z621,Z621⟩,⟨(R u32 Z1637 32),(R Z6950 u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7355 u98 98),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3825,(R Z7728 u89 89),Z3825,Z3825⟩⟩,⟨⟨(R u50 Z901 50),Z5213,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1923 u69 69),(R Z7081 u125 125),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7453,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4068⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4354,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1315,Z6569,Z1315,Z1315⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R (R Z7203 u74 74) u82 82) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3393,(R (R (R Z7568 u83 83) u85 85) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z450 65),Z4566,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z6830 u89 89),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7295 u85 85),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3641,(R (R Z7655 u85 85) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R Z666 u69 69),Z4904,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6974 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2797,(R Z7382 u125 125),Z2797,Z2797⟩,⟨Z3863,(R Z7752 u98 98),Z3863,Z3863⟩⟩,⟨⟨Z1044,Z5261,Z1044,Z1044⟩,⟨Z1989,(R Z7099 u83 83),Z1989,Z1989⟩,⟨(R u116 Z3080 116),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4130⟩⟩,⟨⟨⟨Z263,Z4410,Z263,Z263⟩,⟨Z1377,(R (R Z6754 u74 74) u98 98),Z1377,Z1377⟩,⟨Z2224,(R (R Z7223 u74 74) u83 83),Z2224,Z2224⟩,⟨Z3437,(R (R Z7590 u83 83) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z522,Z4634,Z522,Z522⟩,⟨(R u96 Z1556 96),(R Z6874 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),(R Z7313 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3670,(R (R (R Z7681 u85 85) u118 118) u125 125),Z3670,Z3670⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4956,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1796,(R Z7027 u118 118),Z1796,Z1796⟩,⟨Z2840,(R Z7407 u82 82),Z2840,Z2840⟩,⟨Z3884,Z7799,Z3884,Z3884⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6045 u82 82),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z2024 u111 111),(R (R Z7118 u89 89) u98 98),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3158,(R (R Z7509 u82 82) u85 85),Z3158,Z3158⟩,Z4198⟩⟩,⟨⟨⟨Z308,Z4462,Z308,Z308⟩,⟨(R u32 Z1420 32),(R Z6780 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3495,(R Z7609 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R Z564 u67 67),Z4686,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z6906 u74 74) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2516 113),(R Z7334 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3724,(R Z7702 u89 89),Z3724,Z3724⟩⟩,⟨⟨Z777,Z5066,Z777,Z777⟩,⟨(R u116 Z1852 116),(R Z7058 u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2965,(R Z7427 u85 85),Z2965,Z2965⟩,Z4018⟩,⟨⟨Z1201,(R Z6253 u98 98),Z1201,Z1201⟩,⟨(R u112 Z2061 112),Z7145,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7527 u82 82) u98 98),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1250,(R (R Z6409 u83 83) u98 98),Z1250,Z1250⟩,⟨Z2135,(R (R Z7183 u74 74) u118 118),Z2135,Z2135⟩,⟨Z3328,(R Z7550 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z383,Z4530,Z383,Z383⟩,⟨Z1473,(R Z6814 u83 83),Z1473,Z1473⟩,⟨Z2303,(R (R Z7273 u74 74) u118 118),Z2303,Z2303⟩,⟨Z3559,(R (R Z7639 u85 85) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4751,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R Z6955 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2719 113),(R Z7360 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3830,(R Z7733 u98 98),Z3830,Z3830⟩⟩,⟨⟨Z941,Z5222,Z941,Z941⟩,⟨Z1933,(R (R Z7085 u82 82) u98 98),Z1933,Z1933⟩,⟨Z3037,(R Z7463 u118 118),Z3037,Z3037⟩,Z4080⟩⟩,⟨⟨⟨Z181,Z4370,Z181,Z181⟩,⟨Z1333,Z6732,Z1333,Z1333⟩,⟨Z2200,(R (R Z7207 u74 74) u82 82),Z2200,Z2200⟩,⟨Z3399,(R (R Z7576 u83 83) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z473,Z4582,Z473,Z473⟩,⟨(R u32 Z1522 32),(R Z6837 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7299,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3647,(R (R Z7659 u85 85) u125 125),Z3647,Z3647⟩⟩,⟨⟨Z676,Z4915,Z676,Z676⟩,⟨(R u50 Z1726 50),(R (R Z6987 u89 89) u118 118),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7394 u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3869,(R (R Z7761 u98 98) u118 118),Z3869,Z3869⟩⟩,⟨⟨Z1095,Z5441,Z1095,Z1095⟩,⟨Z2001,(R Z7104 u83 83),Z2001,Z2001⟩,⟨(R u116 Z3092 116),(R (R (R Z7496 u82 82) u83 83) u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4146⟩⟩,⟨⟨⟨Z284,Z4426,Z284,Z284⟩,⟨Z1396,(R Z6765 u82 82),Z1396,Z1396⟩,⟨Z2231,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2231,Z2231⟩,⟨Z3447,(R (R Z7595 u83 83) u98 98),Z3447,Z3447⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4650,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6880 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),(R Z7318 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3680,(R (R Z7687 u85 85) u125 125),Z3680,Z3680⟩⟩,⟨⟨Z747,Z4961,Z747,Z747⟩,⟨(R (R Z1817 u67 67) u115 115),Z7034,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z2872 116),(R (R Z7412 u83 83) u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3976,(R Z7817 u125 125),Z3976,Z3976⟩⟩,⟨⟨Z1160,(R Z6081 u118 118),Z1160,Z1160⟩,⟨(R Z2029 u111 111),(R (R Z7123 u89 89) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u125 125),(R (R Z7513 u82 82) u89 89),(R (R (R Z3205 u110 110) u118 118) u125 125),(R (R (R Z3205 u110 110) u118 118) u125 125)⟩,Z4210⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4478,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),(R (R Z6796 u82 82) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R (R Z7248 u74 74) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3505,(R Z7615 u83 83),Z3505,Z3505⟩⟩,⟨⟨Z590,Z4702,Z590,Z590⟩,⟨(R u96 Z1602 96),(R (R Z6916 u74 74) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2520 113),(R Z7340 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3758,(R Z7708 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5072,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1864 116),Z7066,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2988,(R (R Z7434 u89 89) u98 98),Z2988,Z2988⟩,Z4034⟩,⟨⟨(R u32 Z1210 32),(R Z6347 u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z7154,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7531 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6473 u85 85) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2145,(R (R Z7188 u74 74) u82 82),Z2145,Z2145⟩,⟨Z3339,(R (R Z7559 u82 82) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z392,Z4538,Z392,Z392⟩,⟨Z1480,(R (R Z6818 u85 85) u89 89),Z1480,Z1480⟩,⟨Z2313,(R (R Z7285 u74 74) u118 118),Z2313,Z2313⟩,⟨Z3572,(R (R Z7644 u85 85) u98 98),Z3572,Z3572⟩⟩,⟨⟨Z645,Z4771,Z645,Z645⟩,⟨(R u96 Z1648 96),(R Z6962 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2748,Z7368,Z2748,Z2748⟩,⟨Z3854,(R Z7741 u98 98),Z3854,Z3854⟩⟩,⟨⟨Z989,Z5233,Z989,Z989⟩,⟨Z1950,(R (R Z7090 u82 82) u118 118),Z1950,Z1950⟩,⟨(R Z3049 u115 115),(R Z7473 u125 125),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4094⟩⟩,⟨⟨⟨Z187,Z4386,Z187,Z187⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6739,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2206,(R (R Z7212 u74 74) u82 82),Z2206,Z2206⟩,⟨Z3424,(R (R Z7580 u83 83) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨(R u32 Z1532 32),(R Z6846 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z7305,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3654,(R Z7665 u85 85),Z3654,Z3654⟩⟩,⟨⟨Z693,Z4924,Z693,Z693⟩,⟨(R u50 Z1731 50),(R Z6993 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2822,(R (R Z7398 u82 82) u83 83),Z2822,Z2822⟩,⟨Z3873,(R (R Z7767 u98 98) u125 125),Z3873,Z3873⟩⟩,⟨⟨Z1102,Z5606,Z1102,Z1102⟩,⟨Z2007,(R (R Z7108 u85 85) u98 98),Z2007,Z2007⟩,⟨Z3101,(R (R (R Z7500 u82 82) u83 83) u125 125),Z3101,Z3101⟩,Z4162⟩⟩,⟨⟨⟨Z289,Z4442,Z289,Z289⟩,⟨(R Z1409 u89 89),Z6770,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2238 u111 111),(R (R (R Z7233 u74 74) u85 85) u118 118),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3455,(R (R Z7600 u83 83) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z545,Z4662,Z545,Z545⟩,⟨(R u32 Z1574 32),(R Z6888 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2464 48),(R Z7323 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3701,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3701,Z3701⟩⟩,⟨⟨Z762,Z4996,Z762,Z762⟩,⟨Z1822,(R (R Z7048 u74 74) u118 118),Z1822,Z1822⟩,⟨(R u113 Z2921 113),(R (R Z7418 u83 83) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3986,(R Z7846 u118 118),Z3986,Z3986⟩⟩,⟨⟨Z1173,(R (R Z6177 u74 74) u82 82),Z1173,Z1173⟩,⟨(R u48 Z2038 48),(R Z7129 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3211,(R (R Z7518 u82 82) u89 89),Z3211,Z3211⟩,Z4218⟩⟩,⟨⟨⟨Z346,Z4490,Z346,Z346⟩,⟨(R u96 Z1444 96),(R (R Z6801 u82 82) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R (R Z7253 u74 74) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3515,(R (R Z7624 u83 83) u118 118),Z3515,Z3515⟩⟩,⟨⟨Z601,Z4714,Z601,Z601⟩,⟨(R u96 Z1606 96),(R Z6934 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7344 u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3762,(R Z7714 u89 89),Z3762,Z3762⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5176,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7070 u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2996 u114 114),(R Z7440 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4052⟩,⟨⟨(R u32 Z1219 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z7163 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7536 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30994 ok30994)
