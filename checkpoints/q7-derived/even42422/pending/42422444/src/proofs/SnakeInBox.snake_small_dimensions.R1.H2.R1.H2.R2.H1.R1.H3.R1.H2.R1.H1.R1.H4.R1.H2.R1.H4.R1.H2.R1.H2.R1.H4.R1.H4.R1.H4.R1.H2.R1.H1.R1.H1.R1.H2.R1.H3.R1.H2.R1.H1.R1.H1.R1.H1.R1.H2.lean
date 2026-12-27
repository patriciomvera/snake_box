import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s42531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 891820483057057842) (lf 90117)) (node (lf 10773096719422698307588) (lf 1144031961552699459) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9445588753034933305504) (lf 9371900852629469298742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 17248698450) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793767399556) (lf 3391803) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351112876781576204) (lf 9371765728147973521432) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 128106595147913) (lf 9150666042126304673878) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 8781397851398063046664) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 3309929) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 6862963501421172195358) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448521) (lf 141296773808142) (lf 14027448521) (lf 14027448521)) (node (lf 132507192074449) (lf 9002956940865608237068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738724379) (lf 1134986279256612880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 7896134297435675148328) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 999917878962176198) (lf 945846092506480676) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204713140411) (lf 7748371185964799000602) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 1071972167417741362) (lf 4630618117)) (node (lf 127005338443943) (lf 5829873768000938803216) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 9150485882748046737466) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 1157552661676752978) (lf 14967070935) (lf 14967070935))) (node (node (lf 42333143932933) (lf 3211591) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 7822131141761518780444) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 141302814277665) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110232232) (lf 9002902895471056437256) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7674638256168252833928) (lf 3277173) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405351) (lf 7527109338470707314718) (lf 3691405351) (lf 3691405351)) (node (lf 133605361361107) (lf 1157540562485264398) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675407238955171892) (lf 108861181181966) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 837756402579759250) (lf 878304192522305566) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685058205) (lf 6715425586424339398702) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 17248337958) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025498824769596) (lf 134150754304026) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 130855172161606) (lf 13355835527)) (node (lf 31338833174537) (lf 7379517363785671557136) (lf 31338833174537) (lf 31338833174537)) (node (lf 113812943986823) (lf 9298276008120105762874) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056849) (lf 7231754255613330292744) (lf 1056849) (lf 1056849))) (node (node (lf 17043571204107) (lf 3490127) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040452239) (lf 6863008536317934354460) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806735) (lf 9127075848) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856929871) (lf 1125976880844029964) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12147990661) (lf 3219847) (lf 12147990661) (lf 12147990661)) (node (lf 3825639465) (lf 9150512888952648220702) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429731908) (lf 115459526115350) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523538487) (lf 945846087204503574) (lf 8523538487) (lf 8523538487))) (node (node (lf 17044242358287) (lf 1144006672785104936) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 9150512897748741242926) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 2105394) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061709118554334) (lf 107763145932836) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 110510650499207) (lf 3424553) (lf 9003056058540317540434) (lf 110510650499207)) (node (lf 128104447385737) (lf 6715317487938654404632) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 9372081008709192351820) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 6125012661583527231496) (lf 1712289) (lf 1712289))) (node (node (lf 113809185431687) (lf 3318163) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686383) (lf 8043708243428550230044) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378695822) (lf 738678858970333196) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140203773452495) (lf 945832893065084940) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1252047979033067543) (lf 702640709056036880) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1531963) (lf 9150395800859894513704) (lf 1531963) (lf 1531963)) (node (lf 16443482325) (lf 10335035418) (lf 16443482325) (lf 16443482325)) (node (lf 1153058409375531192) (lf 1044942872669356054) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1318945) (lf 981891933633462330) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967331868826) (lf 1157555959272161348) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3219847) (lf 945847186716246054) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1071964470836232242) (lf 1106053)) (node (lf 95119098552453) (lf 1117024657037197379) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 9298122883533751631926) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 17248878696) (lf 14832738461) (lf 14832738461))) (node (node (lf 1197971795471335435) (lf 3408193) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 12684992677) (lf 9371909843336049639448) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 9298239996915272777818) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098120) (lf 945830694041829384) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072136) (lf 3211631) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 7600842271570151194654) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 747686058359308302) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 6051225688587089690638) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738707979) (lf 927825091357073432) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 8855401018067335692328) (lf 8389107771) (lf 8389107771)) (node (lf 122060220809414) (lf 1098968479837356068) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204578660539) (lf 91269800181786) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 7748524331441874059332) (lf 11074084997)) (node (lf 127005875364007) (lf 6346391609265000529936) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 8043708259921224646714) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 1157562557281550418) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3408201) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 9150296715071022415900) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493409292) (lf 725156514947497992) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 199019792810091) (lf 130851011411976) (lf 199019792810091) (lf 199019792810091))) (node (node (lf 10537345171) (lf 3211639) (lf 10537345171) (lf 10537345171)) (node (lf 3691307031) (lf 8043618172535514284062) (lf 3691307031) (lf 3691307031)) (node (lf 8929206034056162730178) (lf 1157562552718147598) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 127552879132686) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952621714) (lf 1116979577060089886) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980091037) (lf 9150404811357684154414) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 1157552658723962918) (lf 16711885013) (lf 16711885013)) (node (lf 16980599005) (lf 7231871364596804927524) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 9002956972751445442630) (lf 13745036271621)) (node (lf 89464347826477860678582280) (lf 8043618164838932889616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827033) (lf 8559919828922833928200) (lf 1827033) (lf 1827033))) (node (node (lf 43432789811215) (lf 3277139) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719401) (lf 7379535384781250838556) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330831) (lf 945844441561317384) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856700463) (lf 7231862344203410636812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 810733705035399300) (lf 3375485) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639529) (lf 8855419026968287068190) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 141302814277654) (lf 14564368595) (lf 14564368595)) (node (lf 205617130815542) (lf 891803990382395414) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 52228882915343) (lf 819750794189783086) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 9150548926545760272430) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 141303216980018) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 108862657576996) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92918464454789) (lf 3506477) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 6198817661073102192664) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 9371909873022863589454) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 8559982879317617229832) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911367) (lf 3473761) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879653521) (lf 9371909845535072895004) (lf 11879653521) (lf 11879653521)) (node (lf 1071978770998018190) (lf 141296639819788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144046262788341966) (lf 107761535320076) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10330573028833030774806) (lf 774698303698001936) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 34638576115739) (lf 8855256902879259574312) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401683) (lf 1157552657918656538) (lf 5973401683) (lf 5973401683)) (node (lf 69827377979483) (lf 1071965570347876374) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 1117002666804314179) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 9371783759039157452854) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 13288874054) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 9002893904764476096550) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1071965570347876402) (lf 1597575)) (node (lf 98967590576260) (lf 1144050653250650179) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 9371927874227233570870) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 17248927854) (lf 6376087631) (lf 6376087631))) (node (node (lf 42332338626571) (lf 3522881) (lf 42332338626571) (lf 42332338626571)) (node (lf 1548461) (lf 6198817663272125448220) (lf 1548461) (lf 1548461)) (node (lf 8560262142083443769540) (lf 9372081016405773746266) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 107761266884616) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114908697059469) (lf 3342703) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154597) (lf 8043591150937750011934) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 1157532865903755278) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 7748371179367729233934) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426501148682) (lf 774704900767768604) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094009373) (lf 9372026945722454507560) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 141298384650278) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 10335174682) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 127556503011396) (lf 13221601413)) (node (lf 1035927981128999046) (lf 7379409277394614468624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1157559260625666158) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552868493) (lf 3375437) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 8043537106642709839900) (lf 11879702695) (lf 11879702695)) (node (lf 14832738501) (lf 141296371154952) (lf 14832738501) (lf 14832738501)) (node (lf 16980222125) (lf 8781695088973470040072) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295474323) (lf 3342711) (lf 14295474323) (lf 14295474323)) (node (lf 12752191671) (lf 9371783745845017919518) (lf 12752191671) (lf 12752191671)) (node (lf 8929206034056095482002) (lf 141298384551958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 8560235084195285319694) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10478164998020239958042) (lf 819747495654899752) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 7600959373956556062766) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 1125991177113255974) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 8781397866791225835556) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 137453047332946) (lf 40133852274697)) (node (lf 92919941079177) (lf 8855364976076177129488) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489772093634) (lf 9371909869724328706120) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810649) (lf 7305550239107557474312) (lf 1810649) (lf 1810649))) (node (node (lf 43433863536651) (lf 3391829) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288702993) (lf 8043618171436002656284) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 1071945231127920648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541573198) (lf 9002749775282748817420) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 954862087519223940) (lf 3473789) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416639129) (lf 9372026940224896368670) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 141304022384662) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121032793) (lf 108856349179926) (lf 8121032793) (lf 8121032793))) (node (node (lf 86441664369572614550765582) (lf 927841584031383587) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516157) (lf 9372080992216517935150) (lf 516157) (lf 516157)) (node (lf 122610245066907) (lf 1157533969039278148) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 115459727441956) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187435657) (lf 3162419) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 7600770210677578252312) (lf 12550791341) (lf 12550791341)) (node (lf 99135754527527676485861384) (lf 9372081009808703979598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 7305649318299359805448) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908614) (lf 3162467) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11289668611578937106466) (lf 9371927859933582409756) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5436465169) (lf 9396297740) (lf 5436465169) (lf 5436465169)) (node (lf 1144045712428351662) (lf 7748524300655548481548) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14563877001) (lf 918813493921341456) (lf 14563877001) (lf 14563877001)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5839151175) (lf 90170758414372) (lf 5839151175) (lf 5839151175)) (node (lf 68727731871803) (lf 15972810774) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 963883575726948387) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9371846809433940754486) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 1157552660871446598) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 9224263840848648126502) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 872488965) (lf 3457297) (lf 15972810802) (lf 872488965)) (node (lf 1324087979945549858) (lf 1144052856904466556) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 11953832472922519257092) (lf 9372062982216054931510) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523604055) (lf 17248977012) (lf 8523604055) (lf 8523604055))) (node (node (lf 42332338626565) (lf 3260741) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879686285) (lf 6715326497336932417564) (lf 11879686285) (lf 11879686285)) (node (lf 8560262142083443769480) (lf 9372081032898448162936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 9002893888271801679880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655831) (lf 8043600158137004769310) (lf 3825655831) (lf 3825655831)) (node (lf 1522266157712302146) (lf 10805690382) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727329169461) (lf 9529868302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 981870486714081308) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 8043618180232095678508) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 1157533967026012198) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227619420) (lf 8560181047596826542106) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 8560235113882099269700) (lf 9597689991)) (node (lf 31338833174565) (lf 6715371526736136437776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762355195970) (lf 9371927876426256826426) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 761945) (lf 630578716099051528) (lf 761945) (lf 761945))) (node (node (lf 918828891648401540) (lf 3539277) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745419407) (lf 6862972507520915324956) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989720716) (lf 882794046778015752) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 138554572898476) (lf 7748272099076415275020) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14295474329) (lf 3473785) (lf 14295474329) (lf 14295474329)) (node (lf 1515577) (lf 8043699237328807100446) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 141300532297750) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982617780) (lf 10334978070) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12684861581) (lf 981891932425502760) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978075) (lf 141300532297778) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186097745982) (lf 11006263332) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 9740205152083120300036) (lf 3260711) (lf 134156391448686) (lf 9740205152083120300036)) (node (lf 101716168335497) (lf 9372026932528314974224) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466157489704943750) (lf 9372026963314640552008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777873) (lf 74770146312200) (lf 1777873) (lf 1777873))) (node (node (lf 9961593105863934074890) (lf 3440987) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703057) (lf 9371783744745506291740) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 725157614727577612) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192058031) (lf 91268860657676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 7895990182247599030312) (lf 16711622837) (lf 16711622837)) (node (lf 14564368581) (lf 88521021210650) (lf 14564368581) (lf 14564368581)) (node (lf 136905641238745) (lf 137447141163030) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999887088878043278) (lf 1144014369366392867) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 499761) (lf 9371900851529957670964) (lf 499761) (lf 499761)) (node (lf 999920078253867162) (lf 17248583748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105585) (lf 137449960325156) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7379382255801213173892) (lf 3326259) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1523884) (lf 7895963151853741735960) (lf 1523884) (lf 1523884)) (node (lf 110514274869385) (lf 9372062998708729348180) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 9224110701968642834440) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310790) (lf 3309923) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1044923633632083980) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161131920359472) (lf 130851279847436) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17044376608779) (lf 963877532305375248) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325083) (lf 9371783751342576058408) (lf 12819325083) (lf 12819325083)) (node (lf 5839052823) (lf 11006148641) (lf 5839052823) (lf 5839052823)) (node (lf 67627146502203) (lf 1071984262045827094) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1351717) (lf 1144027563506122819) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 9150512902146787754038) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1157562556476244038) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 134151559610406) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 13153894450) (lf 548869)) (node (lf 10773132748219717271556) (lf 1117012562409111619) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1597507) (lf 8043744286519220420662) (lf 1597507) (lf 1597507)) (node (lf 16980353237) (lf 15570108449) (lf 16980353237) (lf 16980353237))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 11879686309) (lf 8043618169236979400728) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035269) (lf 9372026971011221946454) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 882780298319118344) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3342697) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299813) (lf 7527046288075924013086) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948559) (lf 725164211931660302) (lf 16174948559) (lf 16174948559)) (node (lf 16175145169) (lf 9529638926) (lf 16175145169) (lf 16175145169))) (node (node (lf 32437673615371) (lf 1143993478645571600) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124085) (lf 8855364989270316662824) (lf 4094124085) (lf 4094124085)) (node (lf 122060287959250) (lf 1157540563961659428) (lf 122060287959250) (lf 122060287959250)) (node (lf 139105067229371) (lf 8781388854094412939290) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 1098993765584617522) (lf 4630814725)) (node (lf 127005875314855) (lf 6715317483540607893520) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 9298059835337991585850) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 1157555960211685458) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 7895918118056491204636) (lf 61026184060967) (lf 61026184060967)) (node (lf 1495245659191222340) (lf 141303619682337) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1117020816129196200) (lf 9224263824355973709832) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1269907) (lf 3309941) (lf 1269907) (lf 1269907)) (node (lf 3691405335) (lf 7600896314765679738910) (lf 3691405335) (lf 3691405335)) (node (lf 133605361377491) (lf 1157552657113350158) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 7748524301755060109326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 981871590655615122) (lf 963857187447791646) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091061) (lf 7600878309163263246382) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 945847192018108454) (lf 16711885015) (lf 16711885015)) (node (lf 16980599029) (lf 137449289236506) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 134153707094086) (lf 13356032135)) (node (lf 57727112241161) (lf 7896026197850478526480) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 9372062984415078187066) (lf 127008023060679) (lf 127008023060679)) (node (lf 663585) (lf 7305541231908302716936) (lf 663585) (lf 663585))) (node (node (lf 25839664226315) (lf 3162451) (lf 25839664226315) (lf 25839664226315)) (node (lf 131404458746023) (lf 7896026204447548293148) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330887) (lf 10805641224) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856929839) (lf 6051225687487578062860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295474309) (lf 3244411) (lf 14295474309) (lf 14295474309)) (node (lf 3825639449) (lf 9371873817837565493278) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230546) (lf 115457378631702) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 205617131094102) (lf 1071946878649925654) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 34636696870935) (lf 819749694678155308) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 9298086850338686091310) (lf 17114325179) (lf 17114325179)) (node (lf 12765696389844770185298) (lf 115459526115378) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1153061709118423230) (lf 7748515306650433257508) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92919001325703) (lf 3457321) (lf 9003083080138081812562) (lf 92919001325703)) (node (lf 128105521160329) (lf 6862891440528599253016) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 8855401038958056620110) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 7305604282303086018568) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686313) (lf 8043735265026314502172) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416623758) (lf 1157515273583230988) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203773452463) (lf 1071933684510507020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047979033116695) (lf 711647908310794256) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 33539064487963) (lf 7379517376979811090472) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443416773) (lf 10805788698) (lf 16443416773) (lf 16443416773)) (node (lf 9445854496202495295672) (lf 13288128534) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270367) (lf 963880284506996808) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 7896044233139708969014) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1157559257807093828) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 1044926379994791974) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 13288128562) (lf 1204357)) (node (lf 98967590600869) (lf 1144046255204073539) (lf 98967590600869) (lf 98967590600869)) (node (lf 1614019) (lf 9371909859828724056118) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 15972810785) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 9372026936926361485336) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 9372026973210245202010) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098088) (lf 1044909887320375304) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849055752) (lf 3244399) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 7895990176750040891422) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432081) (lf 1157516373229092878) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 84671925010446) (lf 16443662547) (lf 16443662547))) (node (node (lf 10404224882845128286218) (lf 963877532842246168) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094074925) (lf 9150548923247225389096) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 1157559255659610148) (lf 5973401685) (lf 5973401685)) (node (lf 138005018534075) (lf 7748380193164053757978) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 819750800968704134) (lf 6420178585559972954128) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 918844288368394372) (lf 8043735281518988918842) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587351) (lf 1157555961688080488) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017453136196747268) (lf 3424585) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61027123585039) (lf 9297870667660967264284) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027432133) (lf 725157614459142152) (lf 14027432133) (lf 14027432133)) (node (lf 16980517069) (lf 134149546344456) (lf 16980517069) (lf 16980517069))) (node (node (lf 12147957907) (lf 3252619) (lf 12147957907) (lf 12147957907)) (node (lf 93694038668630720082395158) (lf 8855274911780210950174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8043744303020015894674) (lf 88521021014038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028021) (lf 130851414065166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 1144001175226966046) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 9297978763947629002798) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 1071947981584711718) (lf 14564368537) (lf 14564368537)) (node (lf 16980598973) (lf 7305658340891777351716) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 40133315338245) (lf 3195173) (lf 127557442535506) (lf 40133315338245)) (node (lf 89464347826477860678565896) (lf 7600959357463881646096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393151111) (lf 9371900862525073948744) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 9002641686692668473352) (lf 1827025) (lf 1827025))) (node (node (lf 43433863553039) (lf 3293523) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 7527109337371195686940) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879407095878) (lf 1157540562082611208) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826438324303) (lf 7305649320498383061004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954848893111255172) (lf 3391869) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639513) (lf 9150566932148176764958) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 141303216979990) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 11140382742) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 963877534318641198) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 141303619682354) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 7748524313849688014884) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110510650499205) (lf 3522861) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 6715326495137909162008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 9150666037728258162766) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686377) (lf 8855419025868775440412) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 891801246301208588) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788341934) (lf 7748515293456293724172) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 84628054252200188107210760) (lf 774698305241579536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450035) (lf 9150404808059149271080) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401623) (lf 1157559254988521498) (lf 5973401623) (lf 5973401623)) (node (lf 69827377979451) (lf 1126008766681628694) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 1144024264971190339) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 7600959378354602573878) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 17248600134) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1126008766681628722) (lf 1597587)) (node (lf 1368103) (lf 1144050657881211000) (lf 1368103) (lf 1368103)) (node (lf 46734143692805) (lf 9150666024534118629430) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604059) (lf 16375513121) (lf 8523604059) (lf 8523604059))) (node (node (lf 42334217674763) (lf 3547567) (lf 42334217674763) (lf 42334217674763)) (node (lf 1417357) (lf 6346391615862070296604) (lf 1417357) (lf 1417357)) (node (lf 7969930299079227113608) (lf 9298276037806919712880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 7748515291257270468616) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 3408241) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 6863008537417445982238) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 891801246435426318) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 9224110705267177717774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 837755297094647836) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107757) (lf 9298275998224501112872) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 882796797234806822) (lf 5973385289) (lf 5973385289)) (node (lf 1135045111048782010) (lf 945840589646479386) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 1351813) (lf 3244315) (lf 130855037943876) (lf 1351813)) (node (lf 1035927981531652230) (lf 7526983229984559317008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834058006599) (lf 8855419042361449857082) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1157562559160598638) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3391821) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 6862963500321660567580) (lf 11879702671) (lf 11879702671)) (node (lf 121509793800333) (lf 738678858701897736) (lf 121509793800333) (lf 121509793800333)) (node (lf 16913400012) (lf 9224443968341068857352) (lf 16913400012) (lf 16913400012))) (node (node (lf 14295670931) (lf 3408249) (lf 14295670931) (lf 14295670931)) (node (lf 12349530278) (lf 7600959365160463040542) (lf 12349530278) (lf 12349530278)) (node (lf 1744981) (lf 10804936726) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 9002956941965119864846) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10478164998020239958028) (lf 878301994170105896) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 7896107279136445759534) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 1157562554328760358) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 9224119724561060380708) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 130857453863016) (lf 40134926016521)) (node (lf 128104447402149) (lf 9150512881256066826256) (lf 128104447402149) (lf 128104447402149)) (node (lf 7896134315035445444742) (lf 9298140907827865796680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810641) (lf 78074452492296) (lf 1810641) (lf 1810641))) (node (node (lf 43433863667727) (lf 3424597) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703085) (lf 8855274910680699322396) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 1098966828892192776) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584177088541573166) (lf 9224110704167666089996) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 954862087519273092) (lf 3506557) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622839) (lf 9372062969021915398174) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 1157515274522755098) (lf 14295916741) (lf 14295916741)) (node (lf 8121032761) (lf 409622) (lf 8121032761) (lf 8121032761))) (node (node (lf 105014032031887) (lf 963870381587218467) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 9371765743541136310324) (lf 516153) (lf 516153)) (node (lf 138003676356763) (lf 13153894433) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 127554355527716) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261177481) (lf 3195187) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483674284) (lf 7895918115857467949080) (lf 12483674284) (lf 12483674284)) (node (lf 114912455614661) (lf 9371909876321398472788) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 90169080578056) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394321764486) (lf 3195235) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1378131176279400482) (lf 9372026939125384740892) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448841) (lf 17248124940) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 9002902897670079692812) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 954842291477438480) (lf 14564139161) (lf 14564139161)) (node (lf 12685107355) (lf 8855274917277769089064) (lf 12685107355) (lf 12685107355)) (node (lf 47834326425623) (lf 141298250432548) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630683) (lf 16375513110) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 303139) (lf 963883575726948419) (lf 303139) (lf 303139)) (node (lf 2105533) (lf 9371864823832450269238) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1157555959406379078) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 115459861659686) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483101701) (lf 3490065) (lf 16375513138) (lf 2483101701)) (node (lf 1324087980348203042) (lf 5829855753602429288464) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 11953868501719538221060) (lf 9372080996614564446262) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8523604047) (lf 16778215457) (lf 8523604047) (lf 8523604047))) (node (node (lf 24740957921293) (lf 3293509) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 6862900449926877265948) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443753096) (lf 88520082333708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 108860778528776) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 9150404802561591132190) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846519874) (lf 9530515470) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675407239156768852) (lf 945833992576712718) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 102815008776339) (lf 981891931620196380) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 9372026947921477763116) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 11140382753) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227619388) (lf 115459056353306) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 9002956971651933814852) (lf 11208302727)) (node (lf 22542605918217) (lf 7379454313390888255504) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757849154) (lf 9150666026733141884986) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761937) (lf 6051162634893771505672) (lf 761937) (lf 761937))) (node (node (lf 918828892453732493) (lf 3359055) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 8043564128240474112028) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1157532865501102088) (lf 1695823) (lf 1695823)) (node (lf 16913105068) (lf 9002650696090946486284) (lf 16913105068) (lf 16913105068))) (node (node (lf 12147957893) (lf 3506553) (lf 12147957893) (lf 12147957893)) (node (lf 3825655849) (lf 7896134291938117009438) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158341) (lf 1318934) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523817047) (lf 882795691481792534) (lf 8523817047) (lf 8523817047))) (node (node (lf 14832345229) (lf 1080956277062393896) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 7896134300734210031662) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195859) (lf 409633) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578824415) (lf 1098968476816916516) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740205152083657170948) (lf 3309863) (lf 137454926381166) (lf 9740205152083657170948)) (node (lf 128105521160359) (lf 9372062961325334003728) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 9298276015816687157320) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 882780298318888968) (lf 2105561) (lf 2105561))) (node (node (lf 9961593105864873598986) (lf 3473755) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702701) (lf 8043681221830785957916) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 1157503178955145228) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 9224119711366920847372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 8855220874082240544808) (lf 12416524441) (lf 12416524441)) (node (lf 16443449557) (lf 141297579343898) (lf 16443449557) (lf 16443449557)) (node (lf 136905641238713) (lf 891820483057057814) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999903581619609754) (lf 1144014369366499382) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 499745) (lf 9150666023434607001652) (lf 499745) (lf 499745)) (node (lf 9224371956933029675162) (lf 945863684692525124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 8560235096289913225252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7379454313395251101828) (lf 3375413) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1523886) (lf 7379517368183718068248) (lf 1523886) (lf 1523886)) (node (lf 128107132035271) (lf 9372081013107238862932) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3342691) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 6862945487022662680606) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 1157552656979132428) (lf 5436416017) (lf 5436416017)) (node (lf 16175194345) (lf 134149814779916) (lf 16175194345) (lf 16175194345))) (node (node (lf 32437673631771) (lf 981863889644314640) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 7600959370658021179432) (lf 16845889723) (lf 16845889723)) (node (lf 119311441748167) (lf 11007172644) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 6125057707475405668378) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 29140078370853) (lf 1117009263874179139) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 9371873831031705026614) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 14093533217) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 137450094542886) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548875) (lf 3358987) (lf 945863679390810162) (lf 548875)) (node (lf 10773132750418740527108) (lf 1135026965952036954) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 8855401025763917086774) (lf 565315) (lf 565315)) (node (lf 14832803997) (lf 15570575464) (lf 14832803997) (lf 14832803997))) (node (node (lf 1812045835) (lf 3350935) (lf 1812045835) (lf 1812045835)) (node (lf 11879686285) (lf 9371846792941266337816) (lf 11879686285) (lf 11879686285)) (node (lf 114912455598217) (lf 9372062999808240975958) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 891787497708077064) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44533509398537) (lf 3457387) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136882) (lf 8043555122140730982430) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 738678859104550926) (lf 14027448465) (lf 14027448465)) (node (lf 16175145137) (lf 1071934784021905422) (lf 16175145137) (lf 16175145137))) (node (node (lf 50029859659787) (lf 711652308504789016) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 9150512894450206359592) (lf 4094124077) (lf 4094124077)) (node (lf 118761685926086) (lf 1044925284308811812) (lf 118761685926086) (lf 118761685926086)) (node (lf 139105067032763) (lf 9002749782979330211866) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 1071984262045827122) (lf 9463472261)) (node (lf 127004935774343) (lf 6862891436130552741904) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747289221) (lf 9371846811632964010042) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 1157559258746617938) (lf 17114587355) (lf 17114587355))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 8043492070646436053020) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493409292) (lf 134151224172660) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117024664621220008) (lf 115457848393736) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1728659) (lf 3342709) (lf 1728659) (lf 1728659)) (node (lf 34638307581975) (lf 7822257243650597011486) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410953375891) (lf 1157555955648282638) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 9002902898769591320590) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 981886983952629915) (lf 963877533244899358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 7822239238048180518958) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1157540564095877158) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245789) (lf 8560235090792355086362) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 891803995215036551) (lf 3490079) (lf 137452242026566) (lf 891803995215036551)) (node (lf 57727649128485) (lf 9150404794865009737744) (lf 57727649128485) (lf 57727649128485)) (node (lf 118210990497927) (lf 9372080998813587701818) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194915959185433296928) (lf 76974940848136) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43431850270731) (lf 3195219) (lf 43431850270731) (lf 43431850270731)) (node (lf 131403384938639) (lf 8043600157037493141532) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 9127862280) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574799) (lf 84671790792716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295670941) (lf 3277179) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 8043735266125826129950) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230532) (lf 141301337702422) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 205617131094070) (lf 1125990074983677974) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 52228882915351) (lf 918828887084204067) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 9371873826633658515502) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287955625000986) (lf 141301337702450) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445881521099197104318) (lf 8560172045895129923620) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187370119) (lf 3506473) (lf 9224444021117626990696) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 7895909108658213191704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 9150548944137946316878) (lf 44535120453641) (lf 44535120453641)) (node (lf 876611) (lf 84671522357256) (lf 876611) (lf 876611))) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 9371900838335818137628) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065200782) (lf 747686058225090572) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 131407143362735) (lf 1125976880844259340) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1253401) (lf 711647910458277904) (lf 1253401) (lf 1253401)) (node (lf 67624059232307) (lf 7896026211044618059816) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002018649834406084) (lf 945844442769276954) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 945864778902454294) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 981894683016511560) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 8043618185729653817398) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 1126007669787672644) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 107763280150566) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 945864778902454322) (lf 1597573)) (node (lf 94569275629700) (lf 1144046259834699888) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630403) (lf 8855419040162426601526) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 15973228654) (lf 1826911) (lf 1826911))) (node (node (lf 15944059559947) (lf 3473729) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417381) (lf 9372062965723380514840) (lf 1417381) (lf 1417381)) (node (lf 128107132035209) (lf 9298276025712291807322) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551554600) (lf 1125974681821003784) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187381) (lf 8043564129339985739806) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 88520215904270) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 7305649321597894688782) (lf 16846315731) (lf 16846315731))) (node (node (lf 10404368998033204142090) (lf 981891931351760920) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074909) (lf 9298140890235679752232) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 1125990077601628196) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513306) (lf 8560036932408750424090) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 1155205) (lf 3473689) (lf 9002902928456405270596) (lf 1155205)) (node (lf 1035927981531660455) (lf 6715326490739862650896) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 954873085387358340) (lf 8043744288718243676218) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967038111) (lf 1157559260223012968) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3457353) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567662002190) (lf 9371657643955939688476) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912724033677) (lf 1157503178686709768) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517037) (lf 137448081276936) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295441555) (lf 3277175) (lf 14295441555) (lf 14295441555)) (node (lf 104465954168998) (lf 9150422816960100646942) (lf 104465954168998) (lf 104465954168998)) (node (lf 8929188018558074372242) (lf 90170758299670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 134149948997646) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 774711499381112872) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 9371765740242601426990) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 1157555957258895398) (lf 16711885001) (lf 16711885001)) (node (lf 16980549853) (lf 91270471270436) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 40133852209157) (lf 3260709) (lf 130855977467986) (lf 40133852209157)) (node (lf 97318121824421) (lf 8043681215233716191248) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486173319) (lf 8855401035659521736776) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105567) (lf 9224002615577585745928) (lf 2105567) (lf 2105567))) (node (node (lf 25840603750411) (lf 3342675) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703087) (lf 7600896313666168111132) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720590862) (lf 1044923633363648520) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826438324271) (lf 90169349013516) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519273106) (lf 3416479) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416639157) (lf 9298140884738121613342) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 141303619682326) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121131113) (lf 945847186716147734) (lf 8121131113) (lf 8121131113))) (node (node (lf 52228882882575) (lf 1116988373153112110) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9150666020136072118318) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139035) (lf 137449758998578) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 9002902910864219226148) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261111941) (lf 3457327) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 6862900447727854010392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877828) (lf 9372026966613175435342) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 738665109035188232) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697607) (lf 3514795) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686353) (lf 9150566931048665137180) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 9395511308) (lf 5436465225) (lf 5436465225)) (node (lf 1080995317645164718) (lf 8560172032700990390284) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10330573028833030774792) (lf 819734301515366416) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624193450011) (lf 9371765736944066543656) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470535) (lf 1157562553523453978) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727732002907) (lf 14093533206) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1319069) (lf 1144024269602144328) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 8855337975369133785142) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 945864784204152902) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 7748524314949199642662) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 106662426886276) (lf 3408145) (lf 14093533234) (lf 106662426886276)) (node (lf 10846928735012546469922) (lf 1144052852273938467) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 11953868503918762827842) (lf 9298239977124063477814) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376087583) (lf 16375881844) (lf 6376087583) (lf 6376087583))) (node (node (lf 15944059559941) (lf 3178821) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390243469) (lf 6420178592157042720796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 9372063014101892137072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 8560172030501967134728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316510998665) (lf 3441009) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 7600878300367170224158) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 1157533965415399438) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 91268994875406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 878304192388087836) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107741) (lf 9372062974519473537064) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1157532867514368038) (lf 8120901717) (lf 8120901717)) (node (lf 1144052310303523002) (lf 107762474844186) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 1613957) (lf 3277083) (lf 134153572876356) (lf 1613957)) (node (lf 1384489) (lf 7895918111459421437968) (lf 1384489) (lf 1384489)) (node (lf 12027664488512367419458) (lf 9150566947541339553850) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778333) (lf 1157562559563251828) (lf 778333) (lf 778333))) (node (node (lf 774704907479523460) (lf 3457357) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040468655) (lf 8043555121041219354652) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 747686057956655112) (lf 13758931085) (lf 13758931085)) (node (lf 16913399980) (lf 7305550241306580729868) (lf 16913399980) (lf 16913399980))) (node (node (lf 10537345157) (lf 3424633) (lf 10537345157) (lf 10537345157)) (node (lf 104465954168998) (lf 8043681222930297585694) (lf 104465954168998) (lf 104465954168998)) (node (lf 48933972369477) (lf 17247387670) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004367540) (lf 9003056021156922195982) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10537361549) (lf 918826688061136936) (lf 10537361549) (lf 10537361549)) (node (lf 8523341879) (lf 8855337970971087274030) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978131) (lf 141300398063666) (lf 67626206978131) (lf 67626206978131)) (node (lf 8523833455) (lf 882795691481907236) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 134155988795496) (lf 40134926082057)) (node (lf 97318121824393) (lf 9371873810140984098832) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 9371927884122838220872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105565) (lf 7748272096877392019464) (lf 2105565) (lf 2105565))) (node (node (lf 9961448981879765196810) (lf 3359067) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288670225) (lf 9150422815860589019164) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 1157559253780561928) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503521126143666798638) (lf 7231871351402665394188) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 9372080983420424912926) (lf 12416622761) (lf 12416622761)) (node (lf 16443416787) (lf 747686059164614682) (lf 16443416787) (lf 16443416787)) (node (lf 66528306077753) (lf 115454224252950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 122606218076303) (lf 963877534855512118) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 8043618184630142189620) (lf 516145) (lf 516145)) (node (lf 138003407855771) (lf 13154656324) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 130852890460196) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3277107) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483674284) (lf 8043492068447412797464) (lf 12483674284) (lf 12483674284)) (node (lf 119310502125765) (lf 9371927890719907987540) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 7748371176069194350600) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837190414786694) (lf 3228003) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1378133375302656034) (lf 9372062967922403770396) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965261) (lf 945844441829752844) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 115458116829196) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 972878685320454280) (lf 963849490866135056) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845873339) (lf 9150422822457658785832) (lf 16845873339) (lf 16845873339)) (node (lf 5839151127) (lf 1157532867380150308) (lf 5839151127) (lf 5839151127)) (node (lf 69827243630651) (lf 16778215446) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 319523) (lf 963883583041880142) (lf 319523) (lf 319523)) (node (lf 1515697) (lf 7896134305132256542774) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1098987171535028294) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630585349) (lf 3522833) (lf 16778215474) (lf 4630585349)) (node (lf 100617059377319) (lf 6715299469142098378768) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953868503918561476612) (lf 8043681238323460374586) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6375989279) (lf 16778272890) (lf 6375989279) (lf 6375989279))) (node (node (lf 42333143965709) (lf 3342661) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 7526983236581629083676) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 141300398063649) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 7748524298456525225992) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309043) (lf 9371765731446508404766) (lf 4228309043) (lf 4228309043)) (node (lf 120410953392339) (lf 17248141326) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768820) (lf 107761669537806) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 120409073901723) (lf 819741998096760862) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 9372062976718496792620) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 11141390374) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 127553684439066) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 115462009143366) (lf 13355786375)) (node (lf 57727112241189) (lf 7895963147455695224848) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393167559) (lf 9298239979323086733370) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 6124949611188743929864) (lf 729169) (lf 729169))) (node (node (lf 918828892453707908) (lf 3408207) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226767) (lf 6862999529118679597084) (lf 12819226767) (lf 12819226767)) (node (lf 61028331806791) (lf 891801246032773128) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 891789696731103244) (lf 1957999) (lf 1957999))) (node (node (lf 14295441541) (lf 3539321) (lf 14295441541) (lf 14295441541)) (node (lf 3825655833) (lf 8043708244528061857822) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 1056790) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523817015) (lf 891802890870751254) (lf 8523817015) (lf 8523817015))) (node (node (lf 8117414157133615939724) (lf 1116985074618007587) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 8043708253324154880046) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905947) (lf 1318962) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578824383) (lf 1125990074983792676) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 137455329034356) (lf 84122371432583)) (node (lf 128104447402121) (lf 9372080975723843518480) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 9372062992111659581512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 9126985736) (lf 1777825) (lf 1777825))) (node (node (lf 87420906365063) (lf 3490139) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702697) (lf 9371846795140289593372) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 725164211797442572) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735727) (lf 891789696731332620) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252030385236410391) (lf 3539327) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622825) (lf 9150368779262130241576) (lf 16711622825) (lf 16711622825)) (node (lf 134705007206597) (lf 1157532866709061658) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410180968664) (lf 13153894422) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8191210140627843104910) (lf 1144021519950659638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 9372026952319524274228) (lf 466993) (lf 466993)) (node (lf 1126021967399051418) (lf 1157540566109143108) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3187075) (lf 882796790993535014) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454317793297612932) (lf 3391797) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 7600878297068635340824) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9298140915524447191126) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071984270166769830) (lf 91268592222216) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9346855575561) (lf 3178857) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 7895963155152276619294) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 1098966829160628236) (lf 7583965201) (lf 7583965201)) (node (lf 16175194321) (lf 137448349712396) (lf 16175194321) (lf 16175194321))) (node (node (lf 50029859676187) (lf 1080943082922860560) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 7896107275837910876200) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 11006910500) (lf 122609976631495) (lf 122609976631495)) (node (lf 13946306040904549089338) (lf 7231862351899992031258) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 29139809902597) (lf 1144030862041055299) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105521) (lf 8855392018564662329398) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 14094180434) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 9002956955159259398182) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3178765) (lf 1044942872669356082) (lf 1161964990027087876)) (node (lf 99517413531813) (lf 1144034160575987779) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9150548930943806783542) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 15570313320) (lf 16980353229) (lf 16980353229))) (node (node (lf 1812062219) (lf 3375425) (lf 1812062219) (lf 1812062219)) (node (lf 1450157) (lf 7896134288639582126104) (lf 1450157) (lf 1450157)) (node (lf 128107668906181) (lf 9372081014206750490710) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 9127215112) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3506539) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 6862972508620426952734) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432137) (lf 1157515273717448718) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464106941382832) (lf 1125977980355657742) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 783709902542848024) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 9371873823335123632168) (lf 4094124061) (lf 4094124061)) (node (lf 122060287959238) (lf 1157552658589745188) (lf 122060287959238) (lf 122060287959238)) (node (lf 140204578857147) (lf 9224110711864247484442) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 1122437) (lf 3375385) (lf 108864805060676) (lf 1122437)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965122) (lf 8043699252721969889338) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 1126015366369067090) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 3342663) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61027123585063) (lf 8855148809891132719132) (lf 61027123585063) (lf 61027123585063)) (node (lf 1495245659191222284) (lf 137449759055994) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 8255299691) (lf 127552476479496) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161240211) (lf 3162487) (lf 14161240211) (lf 14161240211)) (node (lf 4228309015) (lf 7896044219945569435678) (lf 4228309015) (lf 4228309015)) (node (lf 133605092909203) (lf 1157559254183215118) (lf 133605092909203) (lf 133605092909203)) (node (lf 134706483601589) (lf 115458251046926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 981886983818403986) (lf 981891931754414110) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 1044926383820439590) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 8781695098869074690074) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3522847) (lf 8560235114981610897478) (lf 1122313)) (node (lf 57727112224777) (lf 9371765723749927010320) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007083520135) (lf 8855365006862502707272) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827037) (lf 7748263089678137262088) (lf 1827037) (lf 1827037))) (node (node (lf 25840603766799) (lf 3227987) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 9371765730346996776988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 17248092168) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 6125057699778824273932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295670917) (lf 3342715) (lf 14295670917) (lf 14295670917)) (node (lf 3825541145) (lf 8043744273325080887326) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 127554154201110) (lf 119311307530437) (lf 119311307530437)) (node (lf 205616728162358) (lf 882796790993436694) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 34636696870927) (lf 981891932693938220) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 8855401021365870575662) (lf 12819292319) (lf 12819292319)) (node (lf 12765696389844770185242) (lf 141302814277682) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1153061708313116862) (lf 9224254832549881741348) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 110512261111943) (lf 3391789) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 8043483061248158040088) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166964745) (lf 9298122896727891165262) (lf 48933166964745) (lf 48933166964745)) (node (lf 194620672196642) (lf 7748326140072920563720) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 113811198713999) (lf 3440993) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686381) (lf 8043744272225569259548) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 88520081686540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 7305793435686459179020) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 31337759301641) (lf 756683906732064784) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624059232283) (lf 8043600163634562908200) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 1157540563290570778) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 1044943972181000214) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270361) (lf 1117002666804314147) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9297996782744185028662) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 1157562556342026308) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 8560172046994641551398) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1044943972181000242) (lf 1204359)) (node (lf 98967322140804) (lf 1135043453861691459) (lf 98967322140804) (lf 98967322140804)) (node (lf 1728707) (lf 9298140897932261146678) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 15972966510) (lf 6376087639) (lf 6376087639))) (node (node (lf 24740152582155) (lf 3506497) (lf 24740152582155) (lf 24740152582155)) (node (lf 12684992653) (lf 9372080980121890029592) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906121) (lf 9372063002007264231514) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361843598065704) (lf 7305793433487435923464) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316511015053) (lf 3309935) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058213) (lf 6862999530218191224862) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 141296774037518) (lf 14027399313) (lf 14027399313)) (node (lf 137455330025682) (lf 90169483231246) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 10404369013426366930954) (lf 878288799225069596) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107765) (lf 9298239969427482083368) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 91270270042150) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663513274) (lf 891797393312727066) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 115461874925636) (lf 11074117765)) (node (lf 1035923583082487942) (lf 6862900443329807499280) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 954875284410613892) (lf 9298122885732774887482) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17114587343) (lf 1157562558757945448) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3490121) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122137102) (lf 6862945485923151052828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 88519813021704) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 8560235080896750436360) (lf 16174915757) (lf 16174915757))) (node (node (lf 12147990675) (lf 3309943) (lf 12147990675) (lf 12147990675)) (node (lf 104465954168998) (lf 9297996769550045495326) (lf 104465954168998) (lf 104465954168998)) (node (lf 8929206032956583854226) (lf 91270269943830) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664330421) (lf 137448483930126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 51129237069837) (lf 783718698635870248) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 8043618181331607306286) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 1157559255793827878) (lf 14564270233) (lf 14564270233)) (node (lf 16980549821) (lf 7748380198661611896868) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 134154512400466) (lf 22541666230281)) (node (lf 101716168335525) (lf 9371846788543219826704) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 9150548940839411433544) (lf 127008023044231) (lf 127008023044231)) (node (lf 1826977) (lf 639585915353808904) (lf 1826977) (lf 1826977))) (node (node (lf 43432789794827) (lf 3375445) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288703017) (lf 7822257242551085383708) (lf 3288703017) (lf 3288703017)) (node (lf 12322920488879407095822) (lf 1157552656710696968) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826438094895) (lf 7748371178268217606156) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087250788484) (lf 3441021) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416639145) (lf 9371927861033094037534) (lf 12416639145) (lf 12416639145)) (node (lf 14832804051) (lf 137449758998550) (lf 14832804051) (lf 14832804051)) (node (lf 8121131097) (lf 107756703334422) (lf 8121131097) (lf 8121131097))) (node (node (lf 86441664369572614550798350) (lf 981891933230809140) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 9372062977818008420398) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 141304022384690) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 9224263839749136498724) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001391241) (lf 3506479) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 7379409281792660979736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 9372062995410194464846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16242229442) (lf 7231862342004387381256) (lf 16242229442) (lf 16242229442))) (node (node (lf 113811198828687) (lf 3539297) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 9298140883638609985564) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 10805673996) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788145326) (lf 108861046964236) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12416393353) (lf 900799095143686160) (lf 12416393353) (lf 12416393353)) (node (lf 67623924949019) (lf 7379535391378320605224) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376054867) (lf 747687708901818404) (lf 6376054867) (lf 6376054867)) (node (lf 68727732002875) (lf 15570108438) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319065) (lf 1117004865827602499) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9150485880549023481910) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 1157540566243360838) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 9002902911963730853926) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1089541) (lf 3440913) (lf 15570108466) (lf 1089541)) (node (lf 1324083581899038754) (lf 1144052852273938499) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 97926090784102505085681668) (lf 9372026953419035902006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 16375619700) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740152582149) (lf 3195205) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879686309) (lf 6641539521041959993372) (lf 11879686309) (lf 11879686309)) (node (lf 8560262138234951729288) (lf 9372081028500401651824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 8781532959386884407304) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697043081) (lf 3457393) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772698647) (lf 7896026205547059920926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1522263958689046594) (lf 9529729038) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528305913909) (lf 891790796242960398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558611) (lf 918820090991108124) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 9372080988917983051816) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 108861986488346) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3293467) (lf 137452107808836) (lf 13221798021)) (node (lf 26940786663461) (lf 8043492064049366286352) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468216364308684866) (lf 9298140900131284402234) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778321) (lf 5239505895649074839560) (lf 778321) (lf 778321))) (node (node (lf 918820095555379332) (lf 3490125) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226791) (lf 9297933718055750565916) (lf 12819226791) (lf 12819226791)) (node (lf 14832738445) (lf 88519813251080) (lf 14832738445) (lf 14832738445)) (node (lf 16107798700) (lf 78074720927756) (lf 16107798700) (lf 16107798700))) (node (node (lf 12147990681) (lf 3449251) (lf 12147990681) (lf 12147990681)) (node (lf 12752183462) (lf 9371846796239801221150) (lf 12752183462) (lf 12752183462)) (node (lf 64327403610195) (lf 107762944606230) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513849524) (lf 747682203089190934) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14832345243) (lf 927833887450095656) (lf 14832345243) (lf 14832345243)) (node (lf 4228243487) (lf 9150485876150976970798) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 108862456250418) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523735135) (lf 891802890870865956) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 9740061028098951421956) (lf 3227943) (lf 137454523727976) (lf 9740061028098951421956)) (node (lf 128104984289447) (lf 9371900831738748370960) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466154191170060422) (lf 9298239987019668127816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810593) (lf 738665108095549448) (lf 1810593) (lf 1810593))) (node (node (lf 9961593097067841052682) (lf 3391835) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7583703081) (lf 9297996768450533867548) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491847) (lf 1125988426656464904) (lf 131406606491847) (lf 131406606491847)) (node (lf 13503584176538449985582) (lf 7305658327697637818380) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 7379481348182792060968) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771141) (lf 1157516374034399258) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 127550328553494) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 855771900802187406) (lf 1116992771199623222) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 499769) (lf 9371846808334429126708) (lf 499769) (lf 499769)) (node (lf 1126021967399051474) (lf 13154394180) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105593) (lf 134151425392676) (lf 2105593) (lf 2105593)))) (node (node (node (lf 6198790635083801870468) (lf 3309875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1425580) (lf 6715371531134182948888) (lf 1425580) (lf 1425580)) (node (lf 128106595147973) (lf 9372026969911710318676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 9002749773083725561864) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837191354318991) (lf 3260771) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1378133375436873762) (lf 9372080982320913285148) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436448785) (lf 1157540562351046668) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 127552744914956) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 963849490866397200) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 9297996775047603634216) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376054807) (lf 891802896977936420) (lf 6376054807) (lf 6376054807)) (node (lf 69827243499579) (lf 1044950569250865174) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 417827) (lf 1117005965339246659) (lf 417827) (lf 417827)) (node (lf 1515681) (lf 8855364996966898057270) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1157559257941311558) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483134469) (lf 3211543) (lf 1044950569250865202) (lf 2483134469)) (node (lf 96218610196615) (lf 7895891089861657165840) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747322053) (lf 8855337977568157040698) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 17249026170) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217707533) (lf 3162439) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 7600770212876601507868) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 141300532297761) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465768) (lf 8781541966586139164680) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7674638256168252850312) (lf 3178869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 30239992635415) (lf 7379535385880762466334) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605092925651) (lf 945844441963970574) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675405039931916340) (lf 7748515294555805351950) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120409073868947) (lf 837756396606275614) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 9372080991117006307372) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 11141128230) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227422780) (lf 130852219371546) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 127556637229126) (lf 11208351879)) (node (lf 26940786663433) (lf 7895990169053459496976) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486189767) (lf 9372026955618059157562) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056857) (lf 630578717978099720) (lf 1056857) (lf 1056857))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 8043591149838238384156) (lf 16040583343) (lf 16040583343)) (node (lf 44535523106831) (lf 1157533965012746248) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574827) (lf 9395421196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295670937) (lf 3187075) (lf 14295670937) (lf 14295670937)) (node (lf 8120639543) (lf 8855364983772758523934) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632900) (lf 2105366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8120885303) (lf 11006148630) (lf 8120885303) (lf 8120885303))) (node (node (lf 1302559) (lf 1116985074618228776) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8855364992568851546158) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 1056818) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578693311) (lf 7305793448880598712356) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 92918464454791) (lf 3408169) (lf 8781695129655400267858) (lf 92918464454791)) (node (lf 101716168319113) (lf 5829873772398985314328) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 9372081006510169096264) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 1071931485487022088) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387271) (lf 3539291) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702673) (lf 8043699236229295472668) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200838) (lf 1157509776025010188) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507191861423) (lf 9395650572) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047977422454807) (lf 684626312694005776) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622809) (lf 9371729708147047514152) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 891801247240732698) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410180837560) (lf 945863679390810134) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 999903581619609742) (lf 981886979388497978) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056825) (lf 9372062981116543303732) (lf 1056825) (lf 1056825)) (node (lf 1126020867820241050) (lf 1157552660737228868) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195139) (lf 11140481062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379454317793767399558) (lf 3359031) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 7896026202248525037592) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906183) (lf 9371927891819419615318) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 7748380183268449107976) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 8043537107742221467678) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 1157559254048997388) (lf 14027448525) (lf 14027448525)) (node (lf 16175194289) (lf 8560235083095773691916) (lf 16175194289) (lf 16175194289))) (node (node (lf 50029725442059) (lf 1116971880478695440) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845856923) (lf 9371846801737359360040) (lf 16845856923) (lf 16845856923)) (node (lf 999917878962176198) (lf 17248321572) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204713140467) (lf 90170288537626) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10773132750418941878306) (lf 1117010363385823299) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105505) (lf 9150539923744552026166) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 14093918290) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 8781695105466144456742) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p42531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ca8b6c3eb0c9a07720cbc197002945ae2f29168a287450c32251698c8a450c2a25167a2c217628b1c41f0925455e205862322c6455a8b2c41f0c0212e28b1c5f90bf610ba444c88907c1455e28091570cc54586295852d0e1a17728afc12303414576132826f0cea08ca8adc40b08594566103826ea2af11d42705155881a110400a5153824605228a8c7f911dd453e10e832ca29b1fcc49a514b8c8a20e44a688e4a28b17948a25149929a219a8a2c60f2289451e0f68609016606f28a2c58b0a2a19142a0914391ca45064a688d091d71fdc4758644916f23b445b495792b2255a40fc941103d44fe4a6887ca27b09b40218498a2770c1c1f0887d129a222289cc5ad0ec144de1de83bf2233010c88c48c78322231c419c92b106544d634d876299c7338c6708400a2670ef413d513183de444c32d8400a25f1c24337512d840e44ae1cf8312a25319d43375127873e0b8c20041d783d6075a892c5a70a0e448e20f849aa24307ac0f78a68a23f010c00a511d8612446e127820ea203102c88051198cf608ca5ffcbff103d445e2d59112a22b07bc2d78174a22707bc0ba485597fe2152888c28d04f1443e33b866ea20f0e54883510d90ae442e4958810a213049400a4451881a1142883c7cd0bee0f840d98889220b253441c510387c2245c48c888ca203154c29750ff929a244a87ec8c71256250a87dc293016943e6205847708a143de14580b49177256445d4c91a172085a479c8f30ccd2dd642c8821921a20825b9c65f07fe0ff4058811c8edf1f543e990f70ede1dd43bc8c9096df1f643eb8b7516de1a045b950f78faa1f4c87b8c390eda311287bc7730ece30da87ac8e111491f8e3f18006a1e700e407950f1880e1cfc3438438a1df427442950eda11a20ca86cc7d90fae43623f5c0070fd31fac3f447ef8fde2172870c85d0876425e3f788a68fc31f842038ddd914210ea5fdc4091bb9203e4a0880e97432e843ec87d50fa62fec84b50a783ea429a5fdcba10fb21f543e990e117f543ae0fa8321214f429c85150e9914a238442d50e78ce21a72872c5751a71438625d8dc104260fac1fc832f17421f543e986550c9a1764207870d0f1e0d8433786770ce241b48708deaa1c700ac00a50e183ea428c19088730fc221544508219087610dc2bc8d4921bf1f643eb86850d0e304a840c409210143663428687190142ee32a864d0bb1425e37486ef0cd243143c750818ae2377621d851b19d322845ffc94111892fee3c8878d0cd243143754ba183ea1f643ea87d3212e1e443c683610cd219b4384870d17fe2fec5d08dcb1b8a356c6da84090a761acc35a90c1093a0a4c6b98ce9004602146c1c41d1aeb22543ee87db8fb6001a5d0c3611b06084c1f583f9065e0d840fa87d90fae1f541f986b30d6a430424e827d04e20a4c1898ba11bc643646c5802310e21f744248201046a1a7c8404ba188122e846ba90a3112a24fc4384ba183ea1f4c1908ba09aeb10246ba90bb19c52e8617f8bd317421b348474d8383ea1f643ea8ddd1c4a428c43887dd10921ad4860827d1b060bfc86ec02304092fee1b081f517f6371471290a310e21f7442487d90faa1acc35a90c1096a09f46c18cf705fe436e00f820497f70d845fd88cb0fd621dc6e090a383ea428a86cc1f52146372a5fdcbfb21ab0c846e04bfb88120d845ff83eb04260fe419781f517f6145c2048dc11c321f643ea82f710e61f8449487490e8e1c4c84786bf18292fee1b087d90faa1f4c86a90bf0e76305c5fd86c9218a2eb286ac5670cbe193426f84e50082115c23b8e1908121f643eb87d321aa304c60c86bf215e370286ac74d1c112ffe10983eb07f20cbc0fa8dc91c4638c419082f710e621dc3f087eb1252232c5ff90d521af15d46a550d59c4610243ec87d70faa196c32687470a2e1d343898e2b18121a7423b857e97ff388c2048e310fae1f4c32d86550aca378429d851717fe1cec60048518fde214228cc4090a31434e83f88c2a1831f643ea90c0a0fb001c83e8204a12f195432690970bb1434636786c717ed42ce0fa90b2a19f0c842b890b6a19b1a0471550cb91c2232a47bc8f70ccd4326333851911ef23dc863c90d1191431613886b4a18700cc10850c1851a1ad285fc7d90fae1f4c60c8c130d8a2fe285ec4770d3942ee29d8021083942e63338855128223ca85bc4090a360bdc85ac8cb11c221da859c2a9043542c611e8218a15f07d4190908f8cce423c17b50ad8062005284bc70d212d42ae3ec87d70cbe196c33984930d4942a60198014a14f086c852d07110e50bce17988730fc2215410c50a386420bda850c8f70ccd42560929094a13f21c484ec93f1091426e84c908f0ccd426617f82f4a12f425c8494807927e201a84bc7d90faa197c32a83ff07f20fcc09290910d6a0a341498313037a12e484ac0350aa60542849c7d90faa1aca848c7d70faa1554398508f91ee21d64868874a11b24ac3f1508b80c2047a844c10d007203d2843c741179d421639f8c6ea107010400a50819b1608f4716507f927e225283ec849127e1f6a83dc039002941e64799077928222823f2c7e520eb23d43335073925623d2838c94110a941be3ec87d305761baa836c4071bd52f6e3ec87d70d0e1a145ed506b83ea086a178c1f705e141a60fb82f2a0cf0ff41fc821d04cd) (q (ReplayFast.packedGroup 6 0x163c4ee446d85461f643ea86b30ade1f4c3eb8c1918361f2432d86550c9a1d3c38887130e2a30045e98565027e0514208841f15022b1c5f881e70bee0e5423687f11072252c0d8879f02ee17646088a478b823802236c7d30fb2305c27c87d718320d2c0f3865b0c9a20a4454816908da15e44eec58318151d3e2b787d30fae30643ec8c170faa306c3e4865f07fe0ff43a78ac703ca17dc1ca86430f420f741a4834b1296254c5b68a810fe21fdc489883f0df206cc27c84fd01162fc4523807502411d3e3ec87d50d661ad42b787d30fae306460b87c90e9e1d5c499893512761fc43f987f71296245441789dd1502079c0b6804713b2291c64ec2d909fa1be24eec7d50fa6306c3e48139026e30045e985ef10c70e3c3d0474f86960d14540813717a5190e1ca85f70eae1e844998415929a252a151c7d30fae30641518b6d0692144c3ec87d50d661ad42b78c1b0f921d3c6008415193a27743ab871517a6190c43189d9148e013c09f8a8093b3197c1ff83fd13b1218e3ec87d7199e154c855869e8c871f4c3ec8c1705ae1f5c60c83490ade1f24023824b10c2218c3f987f5122a20b437c864309f213f40b68bf1148e01c454049dd8f921f543e98c1b0fae30642b7851305462db41a4874f082a30043ec8c1705ae1acc4ee865f0cb618f42c785990df2302c5f889150a3e107c3f9866f10c2110c1258047092532763e987d9182e0b5c3eb8c1906921f5435986b50ade1f2432f83ff07fa24d449c87f30fea245443186f9049613f40238a4713b302c4090474f8e2616542f787570a864504499441585461f643ea86b3093a1ad413e856f0fa627643eb8c191836276c60084150aaa154c7168ddf0e2a008c8c4841c882b1f4c60081f90fae30645b68349093a27643ea8c1b13b61f6432d869f0cea19c433986a50cd2116c20f9163008e105417c87150e6636bc71890971c6a1a9c6c544158fa630044ec87d718321f5460d89db17a610546ca8de1193a424409f8145212e378c5408ac71bce1d3c0b685f7072a1a9c41486670fe223c441c87dd0366212486d4415882a008c8c4c89d10a20812151c2a3175b1c2c8484b1d909e226e470889a85471f4c8c487d90faa1ad41fc91970fa61f5c60c8bf10b321f6460b84f90faa1acc35a856f18361f241fe83eb0e2a0e3c1a28e2d0eae1a7433a8671126624d46d78e310fe21fcc4a589150f421be42fb82a305b22b1c5d68a4701660b1c06f8b1ca3131f643ea86b30d6a1f4c3eb8c19183627741fc9191225a2f4c38a87d90faa1ad41fe83f921820a4c58e8cff00ce462401f8264a32f44b45e951918fae1f5432f865b0e161cc4337841f0d261c9c248456f8fa61f6460b87d718321a0c5b6867f07fa0fe42b78be9a18209ba2b7c7d30fae30643ec8c170d062db42b7868117e2019c0368125232121f649b894e90631fe4418456f8ade1f4c3ec8c170fae30643408bf10d062db43ea8c1b0f920fe435a86b3225a2f4c38a838f10fa104420f8c010b2a17bc3d0894f0fe6234c2a2487d8fa61f5c60c87d9182e1a045f8868316da19fc32f865b0caa159424d806d00ea054c0a780b317e515be3e987d9182e1f5c60c868117e21a0c5b6867f13ba1f5432f865b0d6a1acc24e9197092215bc393c7d70faa0ff41fc866f0e6619ec10382668adf1f4c3eb8c190fb2305c3408bf10d062db432f867f0cb6126c03a8a810b3a0d2c0398a4709fa0b640f480470e221f5460d87c90caa0ffc1f9856f0e4e2f4c1c7816d105220ac3f887f310fa252c40b888b060a1e843cd810b07c217dc2f4808b06d62b1c6088be9033206f22b7c7d30fae30642ce834b0fb2305c27e82d903d21c4434087d51836276c3e48c010bde05b4414882b0fe21fcc468881711ce15142a1810b0c8a008420c856f0e92225449f8926a32f1f643ea86b30d6a1f4c60b87d718321a045f8868316da19fc3e4865b0caa19341fe83f90822107c398873918021c2410385d704de30440398479148e15fc0f484fd228a302a8cac3110e65362e6f18d8b004610648c6c667112a462e49f88f0963b2c748c58df70fa6277432f865b002a009c01a8cd51bc6124c2318bf0a31704948c54bf38caa0ffc1f9918c963b1f4c32a83ff07e62fcc58e8ac7231b048c0de4b1d8fa619341ff83eb231a2fa40918d6b02f6076c58e518d8fa619341ff83eb024635ac8c38d4d03b636bc58e867b038208cc15c8d2697e71f4c4ee8015231a33fc3e9865507e60ffc0de8ac70cbe0ff401380350242291c04e84b917e546360bb87d30faa306c65187c9231a2b1c2fb8395232706c48c7c83f0fee254c3d0518d8fa606d467f918d232204d48c78a80a3231f4c4ee8014a31f33fc3e9865f07fe0ff41fc8027006633540909189148e013c5b68265057245728c6c03d008246228c5cd4d1c4a1f4c32d864d1bee16042b98c0aa313349c3e9865f07fe0ff466a811f01fa291a8c3c3f307d62e841c050978e1a425a8c2c51b1193001c464890d0fcd460e33b916ea303016442987fb927e1fea8bfd0b9043545f60a181a2a12f1f543e9878d0baa2e8242ec85d212e10e28bdc31f214d45e60938014a2ef1f4c3178662a2eb1a5c3b1517385c6081c1324ab7a2e60e241c28ab6a2e72acc1c98ad6a2e31f3c2c7860f0c8945be2068458a2c7141c8b1514ba296) (ReplayFast.packedGroup 6 0xfe48ac412f8d064672059c00f0012038407290930a661f643eb87d30cbe196c1ff83fd07f20fcc1f58039007e124c898814b029e02cc09080ed22e646b435291b3149e2dfc3418ccf009e2a12059c0b301db1f643ea86b481c3039484985ef0a661f643eb87d3192a0f6c09a8a8d0b2e03b4004800f0296053c07088d1011602cc05781b5173a296c169812f0fae1f4c3e4865f0c9a0ffc8b684e116a631bc30e80c914271914083881911d104be3ec87d507f200e401f91af22e61ad2076c7d30fae1f6464a90930cbe193407688d1025e13bc27e8c6f14b6043427048d18cbe195425c413b8c8a04c6415893711cd03b63e987d7151a1f6464a85330faa197c32d83ff07fa124c8d78c5d09f204bc0908a5b00a232ec5b686b5235633545f880ec825f1f5c3e98a13011600b409d8015025e04c45ef871911a104ee3e987d7151a165c1ed85ef0a661f2432a864d15ea052c1ca8123024a03ac8a585d9190a183c64741358fae1f4c50981350e322f7c095813b15d2005240cc7f510312ba61fe83f907e60fac89887d30fae328c5a9865f0c9a00e457484e118dd328e32d864d07fe0fe41f591130072077a574c7d30fae1f6464a805d007201940318a5b18ba2e5435280c90d0a348a43ec64d07fe0fac0ed41358fae1f4c072813515ea0e541ed8a130bde14cc3ea87c90caa19341f983eb0f42254c3fb883f036205dc574812b0276005443e87310e121c2c1c085db188606046474ae98fae1f543e9865f0cb61ce46f18df711a20544013849319aa118c62e48d19bee1f5c3e9812501d638946a68573190904d63eb87d3142604a409a8139026e2f7c38c801510fb37dc6f1865f0cb621f4032849290fb1f643eb87d318ba118c2308cd51c5a018c35243db8fae1f4c0f281e715ea2a3409c8137194603b638c8bde81cb424c29987d70fa6197c1ff83fd081600d425a842d07b603940f381e9151a296c038812081cb1f5c3e983db006a102c299842d0cb60fe4072858b0b2e321454680eb2226019400a40eb8cb61934092858081cb1f5c3e983db0fb2325484984b5006a104420585ef0f92197c32d86550c9a2ba44689145188603ac32284ef09fa03846378a5b09c2039400a8b53024604945f985d90afe2bd46478c8502f614546b340eba126102c208803507b62ba4299842d10fa1f5c3e987d90cbe196c326812301d6323c8eb8b530c3a31bc26f84e1002a03b401c86eb0ce212628ebc1230cb60fe40ca80150296019488940eb8fae1f4c32f864d0c2218546378b5309c203ac00a51458822424c1ed840b006a2ba446884b50bde1f5c3e987c90caa19348a28af523ae191443e8177036220ec41f87f30fee234c4a985410f3e144c3b285bb0bae323a43ec5ef0fae1f4c3e486550c9a476464785d90bba144c3b285410f3e21f446951d98fae1f4c32683ff07d618540ed8b52a3af1f5c3e987d9192a1f5432f86550c9a0fcc1f584ef09fa03846378a5b09be138407386eb002a19a40918125070217643c651458fae1f4c3e4865507fe0fcc0de81990326065c6478b5301c2185432248d18bde1f5c3e987c90cb6195432688e50fe223444a585410f3e144c3b285d7191e14542c08c8495d31f5c3e985ef0f92196c32683f3072a0e241c98af518862e748a381990326065c6478b530c2a0384322914511ca32143f888d10a82144c2c040e18fa61f5c3ec8c950cbe193427784fd18de296c07084e087b700d42058533085a10442f787d70faa1f2432f865b0c9a0fe41f587130b2a151446888d30fe21fcc4148933129e1e841eb83db072a1d5c33f8499008e05b470c87310e1615fc574873f06620a8a574c7d315d204e454451d588162b1a8e9cdf70fa6196c32681251c4a16046a6857318a147460b68e310365473e3a491cd90e624a64a08928a3971f5c3ea866d0e6135ce0f981f71ae54726128820e8fcf1f9c00351c786460a8a8e2c0270029470e1fc83eb06590bce0fa82f2a353102c8d451b1997611ac8d851958cb6197c24987d90fae1f54352869d235619a48ca50ff828e43fa8e0c13b002946fe3438b90a37b1a0c5bf41398fae1f5409c81370e712a1632f865b09361f643eb87d315162a348d98a84a377014c66751b98e7e320a8dbc7d70faa1f4c64c873f190d46d61fe83f907e60fac01d9130a3671a0465d8ddf2363118c6f851af8fb21f5c32d865f09261a943e98c5d151a2e5402a8cbaa35b1f643eb86a50fa632545458b9118b21a1c02a8cce82631f5c3ea8131025e1ce28d5c7d90fae197c32d83fd07f2099424986750d3946a62b18ac6a34f0fe41f58330a34b122c21551a38fb21f5c33a825d0d3d468618f82a2a33f0ae4117481d8ff220728cec04f199d466e1a5874ea0f341e433350ff82660052433d0ff10cd44f632f865b07fa0fe4033913ca1870c4486151998fb21f5c33a82530d3d465e19082a2a32323c433351898246005286dc41921572c741004e31907225344144de18fea245a6c5c7d90fae1a7c03a869c997732fc65d8461199d306648c88ac982f00bc00a4c1187fa0fe4133826d180300a483d4bf18fb21f5c10386a497a704ac00a4b6d8fb21f5c3ea87310cd21a72563c035085d2a06096801493bb042c3a7c8170fe620ac0b6456fa0fe227a236c03d00290a8e3e987d71832196c32682a308da))) (q (ReplayFast.packedGroup 6 0x30fc64585dd0bb21e2c56e8a8b067e424470c47f38faa1f4c3ec8c97072a17dc3eb8c950f92195432683ff07d61c4c2ca8bd702ee076c5a8817d191617742ec87650a261e744a785438fe6150a5ebc7d30fae1f6464a87d5192e1c4c1ca85f703ca1f248c94bd383ca0d2c0d8c16d1c6206c25cec03500292dfe64b83950bee07943e4833f2325150e469854295bb1f4c3ec83eb0c9a20e41ff81db16a2196c0ab8c83148f14742c148398faa1f4c3ec8c97072a17dc0f287d7192a1f2456e87f11072252c84987a10f3e1c4c63b81b102ee1d9452b87d90fa6197c32a864d097217742a98a4719152dce0f281b295bb1f4c3ec81e50fae32544148add151616741a5816895bb0fe419f8d4d07d60cc41518bad15b92db66418b538e7e0a8a59bc74d1ad12bd6016828b04192b960f391d095bb1f4c3eb87d9192a196c326858323712b1e3eb87d50aa21c2c3984a8d87c205ac445882b926e20aa544c02d23112a16016801494b7222c1f04a57852603b2527c7d90fa619dc37549ed851609da4eec7d90fae439a4ecc7d90fa60ff41f5821f0dd20b1a3fac00f00121f643e987d70c9a0ffc1fe83f907d6010402181df04da2d4433987f50d3a320c8aa815718da03246804935801e00243ec87d30c9a0ffc1f59155008231b465681df01922d4243fc1e713b9205e4158937102d051663b814517b91fd63ec87d30cbe0ffc1fe844b007a1114636811f18b2296402880c919590cfe3ea87d30fb2325c3eb8c950e261c5463b813f17b9051e4ac887e81cb24ec070c8ed105d02ce3ec87d70cbe196c19f849301661a94076828d235502ce32d865f067e124c07080b30fb21f5c3e9865507fe0ff407289ed18b231746258565024a1fd46508e2d0e2a2f5c0a2813f028e2b74542834b126a2dfc16b812f149e048408f808b220e005406e80df166e0edc5dc4935867e039432d865f09261f4c3eb8c5d01c21fd4716871517ae1f643ea81350d691fd632a833f01c2196c3e980b30cbe124c0728c4b0aca04943eb8c5d13da1f643ea83fd07f22344137826d00661fd435986b513b204d414e8a4f17ae1c5467f80fd122a349a3fac7d70fa6317446887d90faa295c66a433f8fb21f5c3e9865f0cb60ffc1fe83f9081600d419f8499085610b425a81210fea325462e8a5b13d62e541368a89151a24d465f4a8d8fae1f4c0288a8d025a46d400a4a8987f20ff43eb87d30fb2325432f865b093231741ff812114b627ac5ca826d199e33ec07e80511a462a3401f8a8093d71a148dd47f581c20cfc32f865b093200d4205842d07fa0ffc21584b502420fe43fa826f1c1227ac3ec87d50fa6386452bc71515ea2f5a4f5c7d90fa61a0452c89350fb21f4c6fb8cbf0e2a01445ee813f151524d62348cc68feb197c32d849911a2382219fc7d90fae0ff41fc833f0d3a1a9433a90c104c90cfe05987d70fa6196c19f87f518f1245601f8014867f02cc3e9865b067e424c8b18c730cb619342c34417872a06ca19fc0b301c2105c33f865b067e1fd68b19092867f159c20587d90faa1f4c3e4865f0caa19341ff83fd18ee2b1c25a812114ae07a427e82d90df2244c48b87f10fea20e4474833f18ea22542eb85d90f1e05dc0cc8ae50bee0e540d84895824a14b220bc67f0fb21f5c3ea87d30f92196c334869f0d661ad48b189d918ee295c27e82d90df2244c48a87f10fe6252c49a8895082e31ca44ac65b0c9a15fc3e987c907f2148c63a912d0bd22f64431c71510c5105e3e987c907f2163c8968bd90e2a0d143ab433f8bd245c2070c0b30fb21f5c3ea87d30f92197c32d86550c9a0ffc1fe909301c2102c01a8563096a10b463b8c790e62048424c87090e16295c33f857f0bae07a427e82d90df231cc63a89170bd21fd4474917081c31f5c3e9865f0cb6124c8ca80e501c23172072d1b1197637442348dde81c3465405983fd07f22fa43e9865b0cbe124c625855513d64654849849d11a237c46ef8ccf1c42007420b88950fba230c2b8851681671f5c3ea87d30cbe196c326853301ca038438980b3067e124c54487390e624654076870b026a15fc4688df11bbe333c71084630ae23142544c65b0cbe124c3ec87d307fa0fe466a8de31bee118c62c91d315122d4c5bf91ab04dd2d4e3ec87d7046a1a0c3528e2c95131f4c4f690a8867f02cc07085950e26039484985330fa6197c32d8027067e12445448e2d1bc637dc23089ed23a6005257ac2070d692a2601387d70faa0ff41fc873923961cc418880ed0cd22a241338af500f22dcc15c91a704652bd60138bd29513009c5e9807c867f011c3eb87d50fa61f2432d864d07f20fac33f91a315ea1cc4334870b1b160cbc2bf82a3067e1d5c39f893b15121fde3fb81e7105e05b257ad1a315d102ce070871301ca14cc059803b15ea2d4c574cdaf1a9a0fe41f58ae896a71f643eb87d50e622db433480670d3d2bd601d865f0cb60fe41f5849115ea23441edcd491b520f6c6e34af58076003c00483fd07f20fac0318267029e0c446a68daf15d3372c1edc32d234102ce076865f07fa0ffc059811f01ca196c070853307f2444c1ed48d18fb21f4c4688681237d23463ec87d3237a31621edc65b0cbe124c00780090fb21f5c0a783db0d4a2fc48d543db8cb6197c24987d3150a04d48d691b3149e04bc5bf413587fa) (q (ReplayFast.packedGroup 6 0x1f5c64c834b194202cc3e48ccf02da2bc441788ed12361be209bc83908621f543e987d7193202cc62f84f90d0216645b6846f115a24644168b79194204dc547834b02d904de3e987d508822f8405987d71932317c3408b6d16f2328427c8599107210c423788ab126e239c3e483ff0c9a0fac09f813703be352463d8af716aa07342f8864488832db405987d50fa61f5c64c8c5f0d022de466780271942211c71684f90b3220e4218846f115a2464416844114320d1438b816d18f62a045474b798fae1f6441c86730d392db63ea87d318be0ffc32f865b07fa0fe4023811f14ba01445a9c175151d2d46693874d1a4529663ea87d30fae326442383f907d6321c0ab8d4d0e9a46dc6a48c1b23320cd2457c5650a7631ea1a4c349049520e641c80eb129520e63e987d51072110445748398fa61f5432f83fd07fe296408f8a5d006a00cc32d865f09261f643eb883923561a92579c14f17e6054a31ec0470faa1f4c3eb8c9901660ffc32f83fd0c7a18ec27e84f514ba318408e807300e202c4057808b172e2a3c5cf8af706920e445724af181661f543e982d705b22e5c0398a5c94b31f543e984411432009c4eec7f90029276622087d50fa622be50c80148ff304943fc44418faa1f4c3eb8c990166196c326844118be1a044ee803d115e37c452c8d48915f1f543e9864d07d60ffc4ee81df16aa078c01d803d008e02cc3eb8c990882317c34084f90fb21f2432f83fd15ba1a9452e806305b22a3c45786f70d7a139c16389d8915f1f543e987d719320d2c2cc80b30d0213e432d864d122e246c48c88ed105a22bc0b5846f14b315e454549dd81661f543e987d71932110462f868107fe197c32d864d07fa0fe41f5811f14ba2964021817503be2a3c5aa8051195a333c06389dd058e2f4252cc0b30faa1f4c3eb8c990882317c3408e090fa61f5432f83fd07fe047c52e84410fb21f5c32683eb0d4a277427389d9043e0b1a4ecc7d50fa631c40598bd10d922962220c65f0c9a276422084e094b31f543e98c710fb22f4437780cb1a4927663ea87d318e22bc452c8ae914ba1f641ff865b0c9a0fe41f5817503be2a3c5aa80c9195a349402786ef172e44f434989d895e3296405984ef0fa61f545748a5d05b207a43eb8c990f920ffc32683eb008e019c0ef8b9716aa1a0c06486f70212246c40dc8ed10352ba61ff865f07fa422a52cc7d50fa602cc32d864d07fa0fac35e86c917a20b1c113804314b2306a56ec7d90fae0ffc32f83fd023e018402f86a495b30b6427e8106955b0ffc32f83fd024200e408e4a8b8b0e321a4a5c7d50fa6252a52cc587236d12962f384a494af29740978b96941b38846a489eb8ae6321a478c38104f1211e3eb87d511e2211a4a5d1a7126b46dc60d48f18aaa1fe2423c8470e6121f60918380825704ac8e048478e161fe241fc6930cdd20e605987d50fa6197c32d83fd07f209bc24c8b9713d6317a3fcc7d50fa61f5c64c865b0c9a0fe41f5858306622d4c64347f5857203e220bc5f7231e105a3f9c40d005611e4215433f824642a20a2c145081a197c32a909302460cfc00a40e583ce0d2c2ce816901ca1d5a3eec8ed107d1166206865f0cb61164229876f8ce6126a0a2c3f307d605141c087090fae1f543988733081a43fa0a2c65507e60ffc0de87d30fea1fcc3fc86690e1609e413e9093093a21f40a08d5b03ee0a340a2414182822bc456c8187155905163ec87d719be35b46a98d67003e10240a28d690d3e1a7411a845b08ee436c6ae41458ede02cc3eb87d50fa6199c47887dd1092080411a8683028a32643b88c8e82830504598817d18711fe63eb87d50e62195432f90930ac612e23fac7d50fa61c243c747f38caa19345d685da8fe31f543e987908f171fe442347158d060d240d8d1030df1051605987d70fa6310c3418b78828306040bd8b4e827319dc37441359b520c846e340b38fb21f4c5068a57026a2bcc5f980b3004e11b452b87d30fb204d457980b3004e2fcc50680150fa61f5c3ec8c950166196c32683f907d600ec19a858716d902ce0a28a57016606c467f40b38fa61f6409a8af314ae050409c8bf3141a02cc00a87d30fb22a2c32f83fd07fe295c0908a590fea2e448d6804f126902ce3ec87d30faa02cc64b41418fae1f540a081430e7106c684987d30fb2197c1fe83ff14ae048452c81450caa335407e8d2703620cfe01a84b883631f4c3ec8a57028a04d45798bf3141a005401f8ae8828b1f4c3ec813515e61f5464b87d7192a1c4c38a8144826b424c3e987d70fb232541fe83eb07e60fe43c5913115160d2c2ce865f07fe295c0908a590faa325c1ca85f7026a1c4c63b833f22ca316402881b0826b1fc432f8a570caa12e401a87d30fae1f6464a83fd07d60fcc1fc878b22622a2c1a5859d07fe048452c81ab0faa325c3e48cd50c8633fc028804f0cfe026c62c8b911736459409a81528fe3197c52b865509721f4c3eb87d9192a0ff41f583f307f220e43c59131151616741ff812114b21f5464b83950bee07943e4865b0c9a1c4456387a112961fc44728583190615d42bb8cf71996040c322478b8faa1f4c3ec8c97072a17dc3eb8c95008e1fcc63b833f0f162a2c2ce8bd2836307940d8478b867e1f543e987d916fd0cfe3ec87d30caa19341ff83eb02ee076c5a8817b02fa) (ReplayFast.packedGroup 6 0x1f643e9865b0c9a0fcc35e867105821bbc13d84bb06c20e04836817714b2067c0cd81270b0e2e6c151886f175b2e7c5d6486f974e301458b8c0307720b340f18615039e0ab442288ed10dd29661f583f9065e19ac6088a5917362da46d48dc71a92428c43989411be215e46ee4b098fb21f4c5848bba970734a468583f907d60cbc5c8867103ea2e0c6914bcd86de2efe14f90a6976b2fd439e8c6497631f643eb8c810e7a30125d6d0e51bdd2e7e2b885791a892db63ec8b6c9737435469883231b212e2646887d90fae29743b58b6f18761a1c60f4a5d8fb21f5c3ea8a5c96db2e2486c8c4c91a31f5c3e980b311a22db43428c5c972f1df487e851a96b31f643eb8b58972b1a0c3428bb696b72f345ad868717692e461f583f9065e34946858d0f171f1ed48cb4b5997922d643418bc69717076c07c4b85880e10ec5b5c007114225043ef48f791ee146a5b4c7d90fae2da486f8bed0d062fba5b4c7d90fae2da45b5868116c52e0e68a84070fb21f5c32d864d1a02161c1948579180e3014341868102552dfe85c821896f730145b28683180d2de65c18b850d022dea5b6c7d70fa623445ca4b558f6a1b5a49ac7d70fa624d25a9c7d90fae2f045df868117612d467158d491b8e1ed48e34b0998d21b1c6314935926a2c2439e873b174d2c263e987d7126a0a8c39f8bca9213250448443db87f20fac1ed4af7a1c2086a579c68117152bc61908dc4951f31f43b58c7e91f723ec3334a8b8e821df2540c029002929766498b8f0d0e315a52cc66b0cbe196c248849914af00e48714a198faa0a8c5f2876917cd01c63bb877100e1285e32f864d0cf219ec26f4a158d9e1b240594a0d83ea32424f5c0c901962c32408c7d90fa62d0c59f86c7161102060e080db000e4234408407f8102002403f49dd80a20b4404d887e8e471c8c33749d985ca04724a5c6250f8d24d65d49087179122be36986830e8922b60b7814e82eb018c0ba44978a220bb408f4495892a196424b48ab89fe138242ec5070bf6198a37bc7d10ded211e287811c8e5f1cbc30187b090731f541ac872b0ebd065e06f8196905f0e543cf4153805646920a6c153001605323fcc5a10c52140433147f587ea0f9433d8677058d1d3e019820e836707a404e85f5036513e60f28391013606ca0c5c00721da062a098c70b081e04942aa852e81d70d2c2ce8645026205a2038c07101d6197c32a813d8972424a038c7d50fa6286401689dd00e2196c32680410b0e252a075c0350faa1f4c50c87f901d60052095c85d043103ae3e987d507fe0fe4038865b007205d4547803f01d618f432683eb065a306c0958159151504ae69a83211a6103ae03880bf0faa1f4c3eb8c990166197c32d812b027a31ec2ca80eb0d021a0c62f8b97093201cc03a804715e2297454781e909fa466c08440eb82561f543e98a191be200d427c80eb002913e603887d50fa60ffc32f865b07fa0fe401c803f199e1264136817518be2e5c02a8a8e827b04ac09e8df10faa1f4c32d864d0aa638846a4858113d503ae09280eb141904f60958071017e1f543e987d7193202cc32f865b0d021a0c62f8b970932107c039804715e201d46308a5d151e13d4099c1e9069616743a78108825702cc3ea87d30fae32640958c5f0d0201c40208a1909f20cfc05987d50fa61f5c64c8c5f0d0201c402083f907d604cc8c38da90cf60ae41988232826735a46e380710faa1f4c622836f1c5e2e846d4812f857209ea095c7d50fa61f5c64c80b308f204f40958683172e01c402087d50fa6286419f83f907fa09b403880410faa1f4c1ff865b0c9a0fac0ed817516aa2a3c52c843d0fe904ae038804108f204f43ea87d302562e5c038804107f21f543e98a1907fe196c32683eb067e076c6a48b530faa1f4c5aa807100820fe41f5815514b2306c21e914f01f104ae09e80370faa1f4c3eb8c99143202cc1ff865f07fa08d4107820d02562a3c0978a5d024202c48568133085d04ae3ea87d3143204aa09ec7d50fa61f5c64c80b307fa0fe41378b970d0613e2038c7d50fa61f5c64c80b307fa0fe441c90c100e204f431e8d230d021a0c62f8b9708f209ba31ec7d90fae110633990bc827b01c441c88470faa1f4c3eb8c9907fe197c1fe8b51027a297408f848116f104f622081250c7a276429990c100e2341c68880230faa1f4c50a8a17004e00b409e8143195a336c5478af700a2013c04d90ab083518f642380711a4e43043ea87d30fae32641fc83f318f61c5c1898be0888301c468888471a4e1f543e9865b0caa22bc69041378aca2bca038c83907fe196c1fc813700e212040ba87d50fa62a3c3e987d50cbe0ff41ff8839026e01c4240811f14ba19341fc83eb03be2d5406380c917a231c421e8c8702ae46dc6588c1b009e0cd410e8b9680e304dc86088390faa1f4c3eb8c9901660ffc32683fd07f20fac0388683172e09bc0398a5d03be2d5406380c917a231c4833843d126901c609b87d50fa60ffc32d83f908822a3c038817488831f543e987d71932167422044f9908e38b46c387d50fa60fe41f983131b8e0bfc5f04071826e20e43ea87d307fe19341f5802700e229740ef8d4916aa07040648d6918e2048c8aa444189f2011c31e844089f343043ea87d30fae326405983ff0cbe0ff41fc811f04de295a220c7d50fa6)))) (q (q (ReplayFast.packedGroup 6 0xdfc8b68d57102207046984447887e2e2c424442387d60fe41978677026e067c3358669212e0aa48c38b831c563724093852d06422da4223842300292286450894116a321cc8514a3f880e10ec4a2c747114624b6486892c8e4f07cc86e4459921a2512226c8ab212504de51f8567033e02fc22c867b07d60ff433b82c70ce619ac334865b0caa0fe413b844d16a2099c13687270516081c104803d08a601d423c813696a3067c05f84590cf60fac1fe8677058e09ec33487d50fa62d4422c83eb0cf60fe41978b81089a067c05f83fd0cee0b1c51f85670ce624d443ec7d70fa628541548da91b661ed40598c6f0d062e1a226c19f017e116433d83eb07fa19dc163827b0ce619a43ea87d307f20fcc21f844d16f2099c5bd887d07012de60cf80bf08b219ec1f583fd0cee0b1c51f85670ce60fe45c08b7917170fe41f58da911a21d041978b689703116433b8a3f21ae388a584c3ff0c9a0fac0ef4a3f833e02fc22c867b07d60ff433b82c70ce619ac1ff865f0cb619341fc827704f62c245c0826704da0a2c104803d023a00545c58583097628fa5c5c3ff0c9a0fac0cd81dc9703196c32685831612067c05f84590cf60fac1fe8677058e1f643e98b81142a2f1c3628bca9703116433d83eb0cee19cc1fc8dad1c560cbc6e4832116d92c2622c867b07fa19cc1fc8b9f16112dee335833e9613067c05f84590cf60fac1fe8677058e19cc32d864d1092160c3ec87d71702318c6328b090d0638aa424c19f017e19ec1f583fd0cee0b1c33983f9087e11244248da91c562de6154832f12692d7633c86750fb21f5c3e98c6318d231945848e2b0e7a1a0c5fa82231701116632686690faa1f4c32a84590f1e1e341bf85d896af37c42638e2a88b32eb422c8b5704f608a432d864d0afe19e4326865f033e02fc27387d70fa62d6c5accbb518d12d5e5d687d90faa43141b0865b0c9a11642bf865f033e02fc33c84e716b61f2251fca3f13e3032c0698a348f931f5c3ea87d318d227c46328c67161237247118e330e7a1f22579c7d716ad285e3ec87d716f111660cf80bf07d60ff422c82c70c9a197c273865b0afe1f543e9865516b22ab45bd8b8f142e2bcc26382a9178a2f0c3b485d717792d660cf80bf07d60ff422c82c704f60dfc5ae918716b12dee05f83eb07fa0b1c326865f09ce196c2bf8aad171e131c5844b6d8fb21f5c5bd4af395e637e222cc45907d60fe4197865b0c9a15fc0cf80bf07fe2e6c0ef8bad033e02fc1ff865f07fa2e9c58b86e517ea0324521811d16da2df6149827896db2f745d34b5d8cd21f543e9878d06fe16cc8c38b7d1b312d666cc84c71b5928fe05f87d90fae1f4c1ff865f07fa2eec5e38bcb17922c2c36280c91c5628fc5ac8681023e01cc5d94b5b96da38425abcb5b172a2d743408b5688b319340cf80bf0fb21f4c32f829f08b1285e6cc85711b4921263eb8a1710912df68408da496db131c6f54af38ae238a250bc7d716da436457946ef8c9a067c05f87d90fa6197c33e845989c21bba0cfcd1d033e00fc15c84590fa619a43ea878f06fe0ffc32683eb142e2e2a17bc1f705ed10de203843696a30dfc43ed0bb0f1911661f583f90662067c22c82b904ee19ac43e803f002a19d41fe83f904560824013826e88b3067c33d86790cd21f643eb87d51a5234546878d250d4e101c0fb86b521820a4c13e8d0719b6007c22c82f905fe1ccc693487d833e0fcc1f582b910fa09ea424cb6d189e1a0c5be4459840a199c8c58848833f19a43ea87d317d2067c33986770cd619a45f78b910082304400a8bd3170614b421183eb07f20cbc5a84423887e108c22c4b8387d60fe419786730cee110c5a8cb9b17062da45a84c2d87d60fe41978c1f97360a8a60dc0270935303e17c873288b3009c22c41358f6a0a8c468813497df2fbc0cf4bf18caa19342ee81270bad2e465c88d2897df04945e94a19943201c45f74bd38cee384433983eb07f20cbc5cd82a30c9a196c2c187d717e238bc7148d510aea2ec4603868317a62d925f8c7b505452fbe3ea82a314321dac6074bed8fb21f540598c890ed630ca0cfc19f0fa619a43ea8be98f1e0dfc5d08da097cf00dc1064be1880e43848354a8f8faa1f4c547807118621da46174bdf9256242a5eec27101d92f6615186c518092a3e3ea87d3151e30b23f2c77d0fca250a5ebc1f7211d2f4e1fe8bd187f22e7e860826696b71f643eb8b5a970736cc717871516d12bde20381f522fd274e10d87e9800e1fa442d47159b9e0c7c6a8419f97061f6432d864d07f20fac197819f155a101c38a857f171e2e6c5cf82a3180a274c3da86c50d8e2bdc6d94b8f87d60fe419787d51c6636b46e48e2303ea0c842b882a318121dac3e4c769216d1c5655683eb07f20cbc32d864d0e2a0a7c2c38b9b05461f243da8e1e8f930fac1fc832f17360a8c3ea8e331b5a37243e48c090ed6429a556c3eb07f20cbc6f98df91b322e3c6dc4a598cce001c3f488f890df0dbc853471587d60fe4197866b0cd2197c32d864d07fa0fcc13b827b0702049c2c38b9b0a62137c0ce819901ee03e455680390516099438a886f0f9237ca437c65f0c9a137c151873b217d1f262bc8d4a8e2b0a8c3ec87d70faa1f246048bf5174e301c6028b1715862d9427783b9059a078c1ca8714833f0fac1fc832f1706) (q (ReplayFast.packedGroup 6 0x76e0f581da8e0f1f643834429881610a2217c40b085d14b6207852c8a57103c2954529881e14a2213c40b084d115e206845688a710342294455881a1152297c40f0a5d14c620785308ec71f5c3b147c78fa61f1a3b0c7d70ec11d7e3eb875e8ebb1f5c3ae41d983d607620eec1eb03b91f163e987c48f871f4c3e147c18fa61f023d8c7d50f61125e0f8849682a7102c0a94943949e04da485c3a5228d222e33c906e84930924430c3e1111624dc430489187c219148a8889091eb06d40d34887910e0f82465c3e111262242450c67709b601048b7487d824606a2424c1f52161204e333908f11f223d4470892b1196250c545851a89d3043407844e38cce41cc48543ff89d2192c2714081810e020209bc137081e04d41ff873b8e1a19ba1ffc3f907d60cc41ff44238d4e2d521ffc64d0cbe0ffc21184e70cb6161c424887c8847204c21146c5880e285a2bfc70b0cdd108e1ff84231c210a8e01c91c4833f41dc425413787fe04dc40988490cbe193426f88a0826f196c326857f07fe197c1fc83eb065e04dc6f98db91b320c8415184df10fa42fc362873b176104de09b819f026a1f643eb8da103ea1a7434f845b046a2eb45cd812a942f07d4095491789fa19144748919122e3272211ce1f07d60fe419784231b4128561b089d184fa09e2452c2b9007e03e2440c1f7216d067e0cf83ff0cbe196c32684df1b42204c424858711012286326865b0afe22061fc83eb066221f650b87d70fa62d62424cb5b1a392106137806901e1204e09a83f907d60cc43f2c2b9007e08ca3e4c37f04f51bbe16382768a4b1a9c3da87e4889b1a145b74447802e005210dc40f0cdd067e0cf90971c3e086c10983eb07f20cbc211c7b521aa0a8a10dc3ff1c2108261978b9b1431067e32d864d0afe0ffc10981f50faa0ff41fc83eb08460cbc104817704f60a7c16380bf17362eb4151821b17c6302442d83b10ed60e244708371104622044a68841033e37cc64f8d390f6e073c0b1419f83ea084c5cd821b10b6238445283eb07f20cbc32d864d0afe1f5c5d68c070fb230141518137033e10e436290cc8413084c32d864d0afe0ffc5d08aad1c3e193432a8ba10bb6084c1f583f9065e2a3c1048a188847196c326857f04260ffc3ec83f907d60cbc8c3837f155a2e3c211829f17362eb45ec819e8847084c1ff918706fe196c326857f155a2e3c1f583f9065e0d842118a151269108e1098aad0cb619342bf8b8f08462eb43e4442384260fac1fc832f0cb619342bf87d909762e6c5d6819f05461b1c60243ff826a1f643e9865f0c9a1ba437582c109c1089683b887284470d8485342098ae22bc20cfcb9b175a2f820bac8e1102504f62bc843a826f101c2048dee826b04dc1fc867b026a0ff43398b9e826f197c0ba81350442089433a81370cd619541fe83f904ee09ec0cf8127002a0824137802b004a04f20cfc64d0cbe067c05f81750cf2139c09a8221044a19ac33487d90fae1f543e983ff07e60fac8b6844707021e345ad8223002a22842268b5314962912111c64d0cbe067c05f81750cf2139c09a8223044204dc2928a1716b905d60cf817516b6067c05f83eb07fa05d4163827b0c9a197c273813707fe2944424812706fe41b455681df033e0fac1fc832f017e0ff41638135046a1f643eb87d307fe197c3778a1708762294470885b0846098408f8a53148a1cf44e8887c88470fac1fc832f033e02fc1fe82c70dde04d411a87d90fae1f4c6b982650846294c522873d10fb434410c8dac884704d40cf80bf0cd62b74034801482eb04d409b819f0cd61f5c32d864d07fa0fe41f5867104ce09b4197802908462ba40ba8849024e00545cd858700be0a8c43e873b15e72c5c0648a42909304dc33586690cb6193442485870a6204dc32a864d1b42425c2ee4ae9833e02fc584417587fa04d41fc826704da00a41f5832f0cd61f643eb83ff0cb6193442480151736161c0ba806717f22fdc58a8a7d17ea2fac0ab86811a91295601e8a8094a30ff45e88134949729540638a4b0d02294252acb3f0d022cca529cb43018e2952522cb41018e294a50bc7d70fa6285c84282a2942f1cec3a08bf8889b0ffc32f83fd023e009408e4135826a19d42268e08888f19d433d864d0cbe067c05f867909ce2d5c71583ff22da111a226c1350cf6193432f819f017e19e4273844d026a04dc09288a0889b2d6c22648a18cf619d4335865f0cb6124424c86e58076438a09acda1033e02fc1f583fd026a0b1c3388e0907d60fe419786e521aa2da2372c19f017e0fac1fe8135058e0fe419786770ce21b9433587d707fe197c32d864d092212640158849002a161c5cd81df15d22db4151873b17f221f658d80c914892126092813690231d343a3444d8fb2285c22686870d06311a226c7d90fae31ac3428c48888f35a440881c11a91108e0cf80bf0c9a113209ac1370846111c33991c3126a04d4221909715e636a209ac6730cee24d42218af31c5604d471746ef97461f5c3e98bc50e7a2f02223c42307f20fac19a865b0c9a161c49a442384f6108c6d083eb07f20cbc3eb87d90d4a116c339867106c204dc0cf909705522ab46e484070642111c2b388a10871111e151864d0cbe067c05f84e70fae2d6c5fa873b17f1108e13d819f017e0ffc3778677084636b450a844710fa) (ReplayFast.packedGroup 6 0x23cc6eec8ef0d1d37463f482189b9f1c4c71a4dcb84a2371a6e4c82b02d91fde3fb83e09b8f00ec1174dc58ade10da6dcc6e70f8d36be1a987609b5b06f41d0814e9b5300dc2154da5808608ca0eec3cb03b9366638685d5024e14ba345c74d0d153646019820c9b170b7c0904d87a196146a5b7c29f16dd35d62b8843a9ae708948344d6d869a0cc26a4c253199e08c4107834d078a0cc26a3cd491a8e10026b4c6cf0e91359e20a88889abb15d428b4d5b862a08c234dc69b0e69355e19082189aa70ca410c4d4d8ace2306299852c910723044414d4b8ce219ba6a2c5d5024e31da69cc8751a6b0c8c17b4d31881e45e2694c1db01f1349e1cf82db080134963cb8d1c99ef19dc22a4cf599ee33d42004d238e9a1a3a10ac32104291c8629d87209a430c848344d1d8e9a1c7268ac47904d9344617c820e9a1f0c8467fc219046a33fa685c261041d341e1078735046a1d2c10c87471a0324b442c4cff98e2083a667c675199d33ee5c5906899bf118c7344c598aea316266dc571087133562818454999f094c1174ccb86aa09b2663c2ed01e932fe29985b30a3132ee28b8cb188b6159c22b4cad8ce61152651c025002932862b385530a59312e2458c4a993f21d43f34c9d8e1a14bc296857b0b9d32662698c50992f0d4c3af4b978e1a225219bc52f0a52002c2b38b9686670cdc1f28332992b0d848514c93853e41aa648c2430431322e23b842a991304942a7852e990f1c340928553112a14bc214857b08e6173a642c55322b5320e1ae875e9903098c3af4c7998f214ba2e7c5c90b9e198a63fc031085531f684e8b7898f715442968c79801610ba63bc70d0a61043e08780b498eb096c1174c739aea1062638c2f920d131be1f383f5066131b687a843898d721d417b4c69806a456a633c7b30e9131962d2858298c71d7c34f4c6186462fba62fc04318213166194816298af00ac23c915a98a311cc22a4c4f8ce611dc22a4b7984762de2626c533218e145a625c02b22b530463398c109893006c3f54c47865241aa622c81f02c530fe42283e0924324b44904c3b92b224ba61cc845110530c601a842a985f22fc4714c1188ee115a604d0790871301e350869d06ba30162d1875e97f3102c3374bf7804e01f25f7c2ff20d12fae22d853322b52fa63a3868704312ed622d8bb522b52f8e230843897bb043403d4bd988d210e25e9c315046a08c25e8c46b1cc52f2e3a6871e979325643334bc7885610bc22d8533178b10e45e1cce90a2d2f061888a17029e1cd42d88760972b102c5ca842c977b00743f54bbb90ee41a25dac5330a2d0df61a7833086ef0ddc1be47a78e121e543c987bd0f4e1002185c30b22352ece285811e86fb0df42004bb18b62053a187c30f04212eb63bf866e974f12cc2174ba390f241a25cfc3c703bd2e5e8ad8b9588b610e25c8d069171f14cc5c5c2f90e692e1e23184389707395c00e8f3a970315c42ba8f3c96f7091c5bcc01b04012dbe18a823296db159c25d916e859b0b3452d4b69846a08ba5aec2c5045d2d6e28b8b59a16a41a23d2c7090f4a1e4a5abc0fd00321f8c40580a896ab0bfc5a9d0691687427c1024b41803e080259fc40b225d2cce47989290e8d2c6e29d851695e306d405e49dd806e10ba4acd0cb0a2d253601b8210928341dc21c493f8a2e434c20e48f5824623d249bc479007a01e2495c6f51bc2238a490c7490a361ecc2d98794923f10245cb41e583ca452a48cc4fb13b9243609a866e81d7079c075441783ca105a321c7cd0c85241e2079160920b07d486748ff83ca441a456c027115923f65d880b281cb1f3c072482f8f9a20ba431c7cf10c523b63eb917491c30d5489348dd869e453a449c7d722691076202841c8eaf1f3c3ab47b98f961ee220dc4050835106620284188f371f343cd420183e6080221ac407086910e62038438840b07cc102420383e6080a0ffc1f303fd042e0f4810a820f07a408346f98fa21be20b6c1e702d905a60f3816882d7079c0b5479d8f9a1e723d0c7cd0f411e663e687988f3f1f343cf46f58fa21bd2435c89310d5230647688dc910b23b4460484591da2112003c885000d21e64428878904b22144124803910a200a41bc8e1106d208e4708822901b2384406480191c22002472c91911c922fe48c88be916b246445a486d923221b2469c93711a5235e4a688d691672534459408992b2022246ac95911a923e64868920906b243441a480b9256202a477c94111fd1ff64a087fc91d324fc48f48e7927e23f2354c9070d51239648286a88ccf23e4333464591de1912471c8e90c89223e4738644911b2394322480591c619121f0c88f07c11fb644683e08113201404440078fda001a3efc7df000d2ba63ec81350fa61ba228bc4090a2d146e204851a95bb102c85641cf83c6073a084c1e902112b660fb909885eb07dc17a421983ea086210ac1f50429085e0fa82168877101c21d41d183c60742455c6231155252e3e9894a8e5f1f543974aad8fae44e24ecc1f113b1211e0f88846885b00dc2164a8f83d22b62545c7d11939294e01491c8912b103c44a4a518b4e458a527c35522e5292e2839164948b00bc87b4a1986aa44b250bc033223904860f88120823707c408d411983e2046208fc1f1023d10ae205842a823b07c408e41bd83da06f20efc1eb03bd))) (q (ReplayFast.packedGroup 6 0x101c0954e358c0e1ec2719c5030dbe0b843834e3188c21a3421b8e2fa1ea2402716c67b08a938ae35d8e298d6a389628487069c3f0aec13d4e19824a009c2a991d522b614b429784890c422172708c62d03b138260b1843b1c03209445340a9815201643fe8808833b0f04313819d03b537e6838907708721cfc10c48f7804623da6e8c1f5063e37426fbc12105be09da6f9c5a30ec1291e2cf8a469bdf19c4897489386ba224a6f3d1490501377e16986f49bb318ac6e7c3c90f85370617681208413090c3478209043136d601681489b6738c40b44da58576250a63fc4b518fd368613b83bf04f1365633886fb0dd935fe2fd86010a5d35ae05e80b705ca047a0ddc6510376153c6a8c15102960d5c8894d3f896e349e37d86b696db203c40f80db16da058a038c0711a4d321e0388c868f4f01c43d34c9d80e232722e7c0710b9d0dde038837690bb01c442e47f980e21fe268ac07122ad238603888e08cc701c4331440180e21002688c70705c233ce1438276991f01c413b822f04660a1c1a78400991b07041918b1698d70d8413d4aef95de2d32409c1f710252b5e0be8ad698bb020c3f54c5b8046106c58e8202988712ec21b4c41846a083a61ec3bb0f71309629d893e97e72fcc20e4a65954605545324c239532055c5304c2192ae1ee260fcadf167205ec6134b05824e17540d14b0195262c140c08b009837043403c4c0d86fe09e25fec2350d1d2f4e47789290d1e2f4c3a34bf383e646325bfc1f516fd2fc61218216825707d42bc832902552fb657c8b6502ae29da5edc31f20d12eae44d841a97270d846354aef986e05ec5774b8d810e30325c4c80f01b12dde092910096c342741014b3780461062271c4e308452cce0118b318a76106a1edc043046102ce1ed80b296134284574c87520d126f64de8dde923f04a405b48f788362c7471048d1853e09da3f8c02d036a048c0a847d9837e0a7c07c47d783ea42e485947d580462d5232fc7b5123d19562ba88f68c9b00e4698463d80760052290cb2716260564536444d8ed22cc21fec04308ad0fe61918b3287e7103488f413580521932059c7b50e8501c63ec87d50cbe1954059807108b618f470481351c3e1acc35a829304e212e41fe88d10fe22e243b5844c826f00f42068bfc826b04dc20681350cde37048608d7f0c7a382403887d707f20fcc384870d1c320c4c290874d05fe0ff45ed8b6094bb0c845f049e780461072421c8191085222e11e82168fe3116c3eb87d514ba1a143408b928c9b0944106463d80e2116c09a87d90fae1a72038cdf300e218f409b407180e238221fed0c1026e02cc09a865f0c9a0ff41fc826704de222c15c821f08f21fc2486cdef05e91fc627284548cb743bc10b42098fde240a038c20900e2387c09a865b1c021cee207873a8fa700ec8e2465b8a26148632f86550c9a424c3f884b90bb20fae1bf8b7c841301c470f87d90faa102c35a86b304fa12d44868cf31c3237048608d7f003e2d541918d3e81db08d4688407181da19fc059865f0cb604dc0388209183610848494209881a455400a8ae91755051601e8ca280e302cc3ec87d5218a1d945f8800f218204dc33f80b307fa0fe45be8bf3041205143da807104ce222c70840718fb21f5c3ea83eb00e21da461e8c410d062dda1f5c7d517da0fac3418b8d0ed62dc21f5c7d70faa32343b58c34828b05143e9852084130fe41f58b09057208223e9c7d3034a050459b8d6a8a431f5c3e98c8f00e2310a076c52101da02cc3ec87d70faa1f4c6ec84050e9a43044f38c5b18ba35fc3b587670046308433382711136307c35c4521826e02cc3ec87d50a421ad41388c228a4310343b280b3026a1f643ea86550c9a19bc35a8271184a175c290852322b63156004845681db03b470c4c5384fa0802076c137081a03b2611c0710faa1f4c61140ed8eca02cc09a87d50fa6195432680ed0cde09c438585d7184a01c46114c258faa1f4c60e8c550ed6314a611cc250ed2308a658c1f3004624d2616d07f0835307e24e8418982b2f0c21d4c138e9a1d0a606c1c101b52ff6013910896b3145c17f8b58979f08d47104bb9846a09f47104bab87fa0fac0208043058d2436384890c8fe302cc3ec87d5218a1fc25d4c2a9042d2e9604387ea973710345cd4ba1807a115a5cdc03d23892d7e83d84e4816704dc20680b312192b1e09182a292870a4c13b4935a31a106a47ec41511191c56658868e87b724b485040b3826e04d41ed87d90faa1ad4359865f0caa378c3ec81370c7a1c544a180b30fae0fe41f5832f185a1b1c6e08da11c120c843a68c128e2b386449a91c30e161c240598943183e195432685d70fb21f5432d86c71bf21c5460a8c0d0ed2160c6a8857511f91c563da8714926b04d41ed8136816704dc09a80b307b7469c6d240b38fae1f4c49a8bcf016637dc09b83fd07f22b1c31e83db0d061a045af8d1517712b1e6ca83f907d60cbc8cb8db4926b24d46d087c9174124d61fc83eb065a24d238ac7151b6524d66fb89430fb21f5c3ea865b0c9a2e6c5d48bab0f6a24d46f385830a3e2b1c6e78bfd0d8e2e92711c31f17ad3886011820096af020c5ab4df98f6a38a26fbc4111be71f643ea86b50d66197c32a8de29be31afc3334943928638426f7d0b50a3137ae42590710431378e14984b89bbf) (q (ReplayFast.packedGroup 6 0x3ca61cc3af06e230e40e7515f8ce611dc3504a698cae193c53485130bb2175c0f681eb06fe457a3f0c7e11189478e46288cd20e2478643c91daa3bf07c40f58968a3bb4774041808719b9477666c80851a05476e83582f723b30a7c63551d780fe01e40148266a3a7009c03c51d185f20d8417a506d83e207b413e906ca39719e415d86eca39315d44404a7183d607bc53881591675197e353865ea38f0c4c0a6517b86c245ea8e2c36122bd470e2b9831f1101470622d82350d4543ce0f881eb21e535960918d64a37b19740f8866103de01dc03f802b0921454e877820094d329a40f881eb03da37f468c8083010e33bc6b18a45024e35ec0d083611b7a00b40f881ed03de02d413e8b4305f2454a5a1c00116860bd2534c1f103d629a407980f10c9e19844ba82c1237a137a8dfc31f20d546f614f81eb03da37f46ce8d3b237a33bc0428d63024e06841b091c0a37b0fdc0f881ed07f607bc52291bd004a01dc03c848104cd46f60f881ed148a35ec6ce829f198608ec10b8853213a46f4138906ca37b07c40f68a4504f209f48de4a6983e207b40008009007e00e402091bf14d209e413d827d053e358c6ce8cc3010a33bc5228d7b0476196c1004a6983e207ac0f68d63010a33bc05a8a4504fa29a28dfc00f03da07ac0d08361007e46fc13b829f1b3a34ec8e0d17b1b7946fe0208039007e07c40f5827d051a29a613880f709760fdc1fd82651b3a330c6f48d3b1af646f411d8a69109546f66ce8cc316f235ea8ddc3f707f609bc01d8266a37305a44158a5a9b670f441e98db316e546de30f83bb039d327e13e8204985b327c17b4b63985a227a53dc3f707d20cc2520c1f103de2d8c53d804f148146d601d825900fe46ce1a88230a32b0d541a68230861f11ac3a6841b232a1a3a095c40508c604aa144c289061d46c62e0851aa35f120401e845493b301dc03e850f13b1287e51a8155143d46b62638461086d1bde16c84fd0ded205e20686db0a06137a2c4c34b0b3a05ac40b81088b0b16243248584a357102c20686510ca612428d3c4f70bda223a8d2c40b081a192c3248490a3470d3c16e821d04d9468631981dea33b1014813519b8b8214628ccc5a70b3e115a14dc6470ca6139214ac295053610028cbc51721a7434c20d472f87461cba8cac89b1201464e8738cd50e0d463e1708e3321ce38b25aec03f0cf22d728c5c5a30eb9461e3fd8058a2ff15cc28b51758a1e047a8b9c1b5034145c61288029007619d4667820f026a455611883c5069a01c250bca1722a945b61458278a2cb285c20051638936115a8b0cf1922b34064263900aa2af14cc0a7514f8506453a896c2b104e244b28aac27904f60a241419151856e10028a7c2890cea094c1388ccf045a00241de820f069a1002896c25304ee09e486d820b056e0d34896514b851a1ada881c02904c2435e146820c9b23118420c49c5938a0a3486b89c512c2440c88e8d90a28f0f341e1827aa28b16b42d4842ca27b0f14899513991aa17126e7c62f1b9d44d631783c30f8544c631086630b42167c216509f8c42427a883c28d0d7543ee1458da104ee09e4017828b15ea43ec8838210a25b0e5c200511b801209e413b820d042244041cb911aa20f0e5c88351278cee1bb288ec27904ee446e1df910785ba1002881c9c50066440610883550419097e184802904be083a87fc46b083143ee145802f15ea0d5410850f7801e31dc297859f0b0d435e4e2828921ae0c3a716c0431c5943b607e8058a1cf143438350dd8052094486e50e5807e19e41628232a1c73a2c8078463200d43860dc80bca1bf180433150dd841a0e7c10750db84a619d4106800904614366021916ea1af00cc4e250d58c5e1f12868c2930171433e27f84e49b7318bc6dc50cd8b4a444a860c03b04b208aa85fc74d1c5e1a3a85dc4610835423e15c803f0cf2423c097439984f60e6413b50b785620b9c13b50b1857609da855c25d1b8d427e2d0885ca1330aec3e4509789721ada849c2910f5e1ad243ec37f10f94246148837586ea09e2846c67b00864232847c22f04ee0ef41a78ce2a11b08bc1a7827b077a35666ac827aa11718b40ef5087878e18c40ef50858c4e077a840c2bb0cf241cc70f90798782077a839c6310c661bc26b8c28f04f1356613b8ce385c60e6420049c583e607dc7dc499784a619d43514991a26608aa4b8c28304ed25a601f896892c707c40f7803b005226424b0cd7112c207c40f681ef03ee07d401989710296363c00781231a6635644ba8d0d12c632dc4c8c25100ed25d60f881eb12d125860f881eb03ee07d44b0840b006a154c6b889711b1e25d487f833f041e35646998251196e258c4b48d0c92c707c40f581c101fa258a4bac1f71b8607d46c7865d0c9e07c401f8043007634346998db70b0232dc2b980fd12e925861fb81f103da0fc41fd83e903e625844b88ce3005a43ea4b8c1f103da07dc5228ce692c325841468d7092d30ae407849618116198432b84b903e207b44b089c512d202744c8496183e22584051809b12e125860f881ed132e027c4b0506f919a145a836c02d01692fee2b98bfa98fb08ec10b8c7d10a529a60f581ef20ee41c421d821902b2056c5344d7183ee07cc6b85067806a052a543c1f103d607bc5438a1f019229ca734c1f103de00ec01380769cc7) (ReplayFast.packedGroup 6 0x187c31f872b0e5a2bbc61585f70b2e1e8420b8953013602744758b99183e13f43578c328c7f07bc541834b15da0cf4560865d192d07960f78a830cba1c440f2833d06962b0464b8aec83cb07c452481e517320b4439281ef150606940f0883b0c7e18e42ce84f915da1f7491683e090770fc432b871111fe30dc3d881f1149207945cc809b05a207bc54189e1034a19740f581ed0cc2246460e883b0c7617d42f8887f183e30ac023804f083e2dc424d85650e1a20fa41dc1f1149207bc54181e51732246460e809b05a21c4439281eb1652069432e81e109f22b9441d87dd009e20ac5b881691126070c57687cf07c123fe0f88a4903ca2e6404d82d103de2a0c0f58b29034a17dc4ef8aed0b3a0d2c47f81c31b65277e38881f1149207945cc82d11b1230cc3e6872503de2a0c0d2865d07ee07843b1922d11da1a545b88c1d068e48ac1f041e58e221c940f88a4903de2a0c0f58b29034a19741fb8a1915de1f342fb883d07ba0b5416c8b71186623b43578aed184e167427b809d16e6079441d81c5105605a241eca1915de17dc0f88a491b1230cc3578c2709ee02744ef883ca48b1b7c272483d83e2292450c8aef1b1230cc3578c270e4a20f40d94d898bee1f3439281f1149207bc54181eb165227840d2865d07ee07840f691b909fa2bb43b1922d0cfe2a2c48d891d1bc2206c4659245067a2dc45608893244a30740a0859b0c3e238a50cc72503e2292435686b11866309c04e85f5143220f45b94a1983e2292427e89df916a129a392c1a503d62ca40bc81f1149207bc54183d707b20e440d6838d072a2e645ea8c370d5a30cc4ef804f0e4a2dc43888a1893bf07c452484fd03de2a0c32e810b10fe206c2cb859d123630ac57686f90cfe4812392cb9917aa07c452481ef150627844ef896107ee0fec023804f00a201245b88c1d0fd6081c427826f03fe20fc3928d88a4971e8427b88fc83630b6427e81b0a49307b40f88a2715a2069416882d9156a1ab457552418d562cba548c4f7013a223445984a68f33069454891f90e2207ac0f681ef186a050490e81eb03da2a6c1dd861503e22894531865d07ee07bc56b8b2f0bd21e644a4895112ae37843dc86bd0ec219fc5458ad30d2e1a549208aae952347e438881a50cba0fdc0f881eb03da07bc0c081871442297c61a81410eee184c1d88cd115560e243cd894912a2255c6f087b90d7a1d8433f8a8b154e1a5c34a9241152133460f781ed24392d260f581ed034a47e461a8141154a0ebc53a871103c20d9c908836f0e562afc1a18889227e0c12575c1eb03da2bac0bd8b48949b07ac0f681a50c9e0fa43e181410cba0fdc3b08a7503e207bc37d86970d2a01fc9238cd1009e0154526524783d607b4558817b15fd49160278347021606b446552438cba0fdc3b081f1149207bc54186fb0d2e1a545b8924180fe013c668ccd70f6a334261ac64f07d21f0a576c1a515da30d2577c1a503d607b4577523fa14a08625f2c28d04e92c4e0bd8abe95db07ac0f68aec958306940f581ed17ca2c4c0be8ac097a71d345e9523d8ae22f1a6dccdb90f2148ee3739222a47319c45fc41a583d607b40d28d62a46f1bec33886eaa46b0b6437a492b85b213f44954b4f8f6a1d2252ec57118291dc62b88a5c889b11343b8876b169d11362268b289b9337244475233882a1e7a918c83102d948be0f5843d163e1a047024c3d8c3e30f20e5c1cb09fa0b6444883e1035e206c0708a8f038205a20e5c2d9039546e616c859d06960e5491781cb839607148dc522f872a17dc27e82d90b3a0d2c44881c301d548b64f081eb165207b41dd83b3028248945f2522b81c2166c90f52298cba07ac1a3834315fe2c443968892a44319741fb81eb12aa1d7c38887292441482632e864f07ee0fa43b092090ebd489e0f589a703da0eac1d88b190fef48940a0479d868e1fda37bc1eb03da05ec4d39225028207c451b84fd070e19741fb81e110721d8464b9215169a19fc388879d12a2254c6f088eb0f6e1bda912c65d0c9e0fdc1f487612412325a911c64f07d21f1a910c79d1699487e028816ca43b1cac394814c8fef013c16a87f6a437011c24c52198e5a2b8a90bc1f103d628bc16c8b2a95ab07ac0f68b2d02fa2b5256bc1eb03da2b5a5a5c1f103d628bc27e84f116561b6c5914a6383d607b40f78a6302fa29b2576caed02f62d2a90ac17b0bee2d3253ac1eb03da07bc53a817b14cd484e40c87ec987f055419e8c3f03a148460f581ed0eee1dac5774b2f83d607b43b48ad795ae2cba907d1fd114e10da906c3cd0dc61f1a3d2c5fb0f49458e8fd9162906719ac83d418d90660632604c40708c23022905c5ff037948263e18def0f8d481e31681daa40b0d64396876285cb0b9409052038b561592900c087000d15762ab855d0cc547fe160827aa3fb07d400351fb88ae14048b748c7a362170446351f98e121e8c3c951f788d6091c5bd868d23eb23bc42551f38aa647525d0c479174147c62998150a3df18cc3e151318bf610b42839130a3db0af41598400974f00c45d3476f8c92192c8b7876f08a5065e149894316fa102c25a80310172065c05e51eb840a285417a51e98a8e456a216c40b0859479e012907aa1fb146487e877a97e710145f9494b8e121e8c3c9878f0cde0f34371894aa193102486451e58082))))) (q (q (q (ReplayFast.packedGroup 6 0x2a941d78999034a25841f886570f621c4461a87570282187c3dc8df10d190f4e0f781ed0cba4874449436d839606cc0f680bb15a207ac55283af03e2289c32e83f703c2042440d836d15da1d7c0e8883923f22afc653838307c10db60f681f10176289c0d981eb154a07bc53383f707d216240aa82af86622b120e8c1ef03da02ec533834303622afa0e5c1b303da02ec56881a503d62a940c181f1144e2bbc0e585f30bde307c57181e503a21e4415783d306da04221e9c1ef03da299c0f88a2713322584028804915b631cc1c3c41f1bc90db60f281ed01762b4457783890f9a07ac55283af03de299c32e83f703c2205440d841507c21e6c1a587110ebe2bb2157c1d10f2207ac0f681a503ca02ec55281c11a9d07460f681eb01762a940f88a27055e2b840e880c724762aea0e8c0bb03da0abc5708aef039617bc57181eb034a17cc60f863515a20e243e681b3154a0ebc0f78a6703e2289c4cd81e1187e2b149128aed06961fb41f08819108a04240e8804700a2055c56d8ae7087a2942157c1ed01762bbc0e585ef15c607ac0d285f3183e18d456883890f9a06cc55283af03de299c0f88a27133607840648c3f158a4894576834b0fda206445f8109008e014456d8a51086213320e5caef039607963b2864f07d207ac0f681a515de02ec568876b0f8605020e5c1ed01762b441c487cd036607ac55283af03de299c4cd81a50cba0fdc0f0879f12a62554465833d06960d0c5628aed157e48940a0861f11d6165c90c875e836707b405d8ad103d62a941d781ef14ce07c451381a50cba0784320863b09ee13f42788c1f15d62b8435786ab15de2adc0d9879f12aa232c1a3833d06962ac45628aed0d2e36ba0d9c1a50c9e07ac0f683e90eca1dac0d7c1410db61f1205dc1a503d6072c53a817b036602ec0d783d306da489c576859d03ca2bbc90a882f129e20ac0b681a5039605ec0f581f1146e29d40d980bb035e0f4c1b681e5242a2bbc417895324562cd44a88de1075a2c341d58b19008e013c57f91a30cfe1a645458aea83cb06940e58a7502f606cc05d81af03d607b41d88141075a2c341d58b1903e228dc1c381e515d613f41578b010d622ce404e85f507be246c45b84a687bf07c40f58a3709fa193c1f49235065f1af43e342af89fa026c14088692292206c489810b0df2011c027867f23462bfa0f2c64f07d21caa05dc1f103d606940e5817b146e07b43e887cd15d62d3435586ad167202ec04e8c9a836707c40f581a5039605ec51b864f07d20b2c16c8b0d15d61cac0f881eb034a072c0bd8a3705b22bac0f682d116021abc59c86ad242a2bbc1c3844d105e254c3ee81b2835f07ac0d281cb02f6269c1c38a7503c207b41f88657035e18e42cb859d0b362d145768b35241248a40a088cb24421d9490887290f6106be0f581a5039605ec4d38a7503da06bc19e834b06862c645768b11244a05040d887912422293437b8aea8363197441c41af83e207ac0d281cb02f628dc1c38a750cba07840f686610fda232c44483e11bc2255488280e124562cd40f2879d035e0abc44892150bea17c460f816d168a1aac023841f15d6126c33f81b0855f06940e5817b03d62bfc59a81f1146e0e1c33083fb0c6a0abc37a8aeb0d321c1c1978aef0f3e113436d86dd13d62cf2197c1f103d606940e5817b146e07b435684f916010abe05f81eb034a072c0bd864f03da19841f486bd09922cf4273843d168e18643e38140835f07840e583871112079446589550fda378440c81f103d606940bd8a370c9e07b41f481af020e18d404d809d1602307c35886af15de2bac3cf92350eca113435e87c483cb07c40f581a5039605ec51b838703da13dc27e8c1f15d61abc580809b1bcd072e0d283f703e207ac0f081ed0cc20fec1f481ef16522a0c524872503ca0f7c20b8aed0f9e167432191f9186a05041dd861f039630cc31f867f0e0e1af441d8c291c662ebc16580c70fda30fc4368ac1055e084c197483b83c206940f58b2903e229240f78a83082e2bb43e7859d07be1c940f6864323f230d40a083bb039630cc30f81e509e203240d782d117321ab457785f711d6254c3d041af8fda224440c81af020d190e0f78a83082e2bb42ce87cf07be1c940f88a4903d62ca44f081a503c207b41f886570c8630cc8dc82d909fa072c61b83bb038e070c1db83b30f6205042c48baf15821dfc023804f00a22dc460e883f2345190e0f58b29034a193c0f683e90c860eec1db8141175e1cae36e87c68c8707bc541841715da16743e783df03ca1c940f88a4903c207b433083fb0c7e19fc3838643119620f44aa8b99013633f405d86ab15de17dc3d0464383de2a0c20b8aed0b3a1f3c0f2872503e229240f58b29034a07840f682d105962e645d78a190d5e1b745778c27028217dc3d084f70c3e23f231fc7cf0c861d5c61b893d0d5a232c1688b98882f0f7c0f2872503e229240f78a83034a19741fb81e1245a105c65287630cfe06c461988ed0d2a2dc403f804f19a5105e0d2922d07be079439281f1149207bc54181eb165207840f691f9186a05043e5841718660b640e588cb0c72165c4aa8c2b0f421ca461b441783d607b40d291f9186a490c0a043df83ca1c940f88a4903de2a0c0f58b2913c206940f081ed07be0cf41a5834315822bb45ea92250282) (q (ReplayFast.packedGroup 6 0x28940808a6306961f3c0f584f709e213ec5658acd15921abc34c8ab303920b440a083bb055e06c20d7c1a5017605f41b681f103da289430a810114c60d2c2ce87cf0c9e07ac0f083e906ce13dc2788acb159a1aac56b82d50eca1da40d742d582fa07b40f88a2503c2298c30a836d06ce13dc56586ab15ae1abc55b804f05aa06c43cf81c3129e20ac0b5436d83da17a42f38ad70d562b2a1b3c04f05aa06ce09d8645103a04220d8c1f103da28940f0863b09ee2b2c35786ab156e2b5c46589550f3d03ae08081a50176298c1a5859d03e207ac0f68a2f153617ac0d88afb009e06cc07584f709fa2c8459582c58d5e2c041c8809b15c906ce0f581b115f6040405d81a50c9e0fa40d98b4b0f8d06ce53181eb03e228bc02781ed153617ac1a5859d0f9e193c0f083e9246224743228611164606cc59586db0f8d06ce3418a8a836307ac0f88a2f034a07b433083fb0362485c16882cb16022c1c3578b2109ee03ac0d986dd0e0d06c605d81eb03da2a6c2f581f1145e04040d28a63069616743e781e10362050430981d1163e079415780eb09ee13f42788b2116562c8c35786ab1c662c0456b8b0707221e7c1dc8d6681d7069405d81eb03da05041578613153617ac0808a630b3a1f3c32e864f07ee07841f8865707d207bc4758953105e2b5c3d887950e1a03ac19885830a410abe1f886570eca1ec459741e583d607c451781e10cfe1a640f241d180a213ec6e441b1817607ac0f68a9b0bd607c45178101034a298c1a5859d0f9e07840d881d10cfe06cc0f2c917165506ce32783e9036507460f581f1145e19740f0866107f60744595870703921af45a586dd164620143228b07117620c491880cb09a2487c023843109322c7a0e8c64f03c20fa40e5c32f125506c60f581a50176298c080864f07d218dc308860f16462c9c0d881c916561f1c0f581f1145e0d2c2ce865d0cc21af4917923512362474915923124362c7a0e4c66107f61b6c38341b183d618dc32783e90cfe06c437c8b2b03671bec3e341b183d616fc0f68a9b0bd626840f88a2f14c60d2c1f886571236244c9158415163e20bc3498ad7175a1ec2080c0bb034a19741fb81f103d607840f681ef020205f42f58181145e29b44d08b2d03660724449876311da2c7c33f81b11656166c3e88a8b123648ac475833d0c261fdc56041c9836602ec0d2810102fa07ac0c08b2d0bd607b433083fb0e2247e461a8cd102822b5c3098b2f072a1e844a4895703920f5490b87b90d2e1af438341c98e2204040d280bb030205f40f58b2d19a22b5c1ca85eb0f4225446f081b303e228bc32e83f70ec219fc34b81b10df22caa0d9c0bb034a04040be81eb03022cb40f78a6d03e228bc2f583f703c207b41f48afb068e0b5402781b30e2247e461a8cd102822b5c3e58b2f072a1e8466b895511960ed45608e69065906ce0d280bb020206040f5817d165a19741fb875e836313f427d8b2b0d2a2c7a080c0bb034a04040f581ed15aa061c5544101817619741fb87990ebd02ee0d2865d07ee07c40f680bb15a2289c0d882d505b22ac4575810115da1a5c3b04101817606c40d281ed15a207c451382d915d6040416a8ab105962aec1ee81eb154a07bc53383e90b3a06cc0b5815511ba2b120d9c0bb0362492457781ed03e2289c1688ab5034a2b4416c8aeb0d5e2b7c2f983d9105210540f2879e827707040e4813b02d504060f681f1144e0b5455882cb15760b4455a81ef14ce0fdc33083fb008e014408080ff15b61a64137826d0e0e0a741628cd8836307ac0f680bb154a07bc5338ad1034a072c15781c103a20f5c1c18abf03622bb42ce816903da02ec0e582af017e07ac55281f1144e031c55d80c915c20f7c56881d107062afc0d88aed034a0e1455a86ad15d605041b381c903660ebc413882d12ae37841b686f90d06491a0e8c1eb03da069405d81cb055e02fc55281f1144e031c55d80c915c20f7c0a087cb03822b441d781ef14ce19741fb81e107a6113457681d114b620ac0b585970ebe1ca4571444d8b3a0d2c54643df8c9e198437384e487a70d9c0f680bb03d62a940f88a27055e031c55d81a5039202fc0e58ad103060ebc0f78a671332266c4b0864f03c2013c028804915622b6c3f583d315da1f3c1a5888714b6255c8a683df06da05043bf920d0cdd0db60f683fb07d21ee439e86bd158a0874163436783da07c405d8a2703d62a9415781a50382072c5688183075e07bc533899912c207841f886570eca0d9c3d88c3502821f2c3ba8b4915da16741a58a5b10560db40b542af839606cc0f680bb15a206940f58aa503060ebc0f78a6703e2289c4cc896103c20fc432b82af0eca0d9c3d88c3502821f2c3ba8b4915da0d2c3f6881902120db60248a58855f07b405d8ad1034a07ac552818303de299c0f88a27133225841b68047009e012455887eb109e0abc1c28383156a080455f8a4f040e04bc68242af83de07b405d8a67039607c4513836d009e2ac40288adb07a62bb41a587cf15a206940f58aa512c2060c4cc80490fd6011c1d7899b0cba0fdc0f0866107f6221c52d8957229a0f7c157877f107e126413684178cf619ba157c1ed01762b440f58aa5075e07bc53381a507ee07841f481410c3e30fc15743df83de07b405d8a6715622b6c1e98aed069616744808ad103d6) (ReplayFast.packedGroup 6 0x129a085c5e10c8e177a082c579087104065ef885681d717f43d840bb873a1e0c3d840978c9e07ac0f683e9034a02ec04b8181030e04140a0810101d618d431b8611153e042c55583890f3e25446f087c703da07c40f58a210d7a1b6c91a8aa6821707ac0f681a5020a050405d8097030e060408080eb0c222a7c085898f175a30d2085c64f07d21b843e341018eca30d2075c1eb03da06940828141020202ec04b818103de061c52f859d03e228843e7864f03c20fa408583d1075a2a5409980eb15561e7c4a988eb09fa13c45538a9f0dba36e43e240eb82021f3c0d280bb012e06040c381eb03de07b452f859d02160f440828141075a2a5409980eb10d60f540f88a210c9e07841f48147153a05ac09d8b0082d7027c14041478d6209e2099c1eb03da263c1f886570bd217945558aa124461b8c5d687230f61042e0f581ed034a04140a081010176025c0c081ef030e297c2ce81f114421f3c32783e9021624740998b01070a0b44075863b0bd2179c5558a9d0d562a9c19786f481d725540f581e103da19143cf80eb155504ce0f681f103d628840f081330c8a13dc27e8a9d0d5e2a9a099c1eb03da051a085c101034a02ec04b818103d607bc0f6818714be0d2c0f88a210f9e07840998b010216051e2f485e715561ac454e410b834a07b40f580bb012e061c0f081010f9e06040f88a2103de297c1a58133160204140a0859d0c9e0fa40858aab02771ab40e58aa682670e1416888ca821704040d280bb012e06040f581ef03da061c52f834b0b3a07c451087cf03c20e243cf88cb12a60b6416888eb154e2c0427b86af153904160d280bb012e06040c3810103d607b41fb83e90e7a0cc454c40eb83da07c40f58a2109ee13f454e86ab154d025e08087cf017606940f881eb03c207b4531859d0696025c8fc80eb02fa17ac5178c350282184c0e880bb03d607b40d2809723f203ac0be8c350282184c0f88a2f0bd60404531859d0f9e078454880bb034a03ac0be81eb03da025c8fc8c350282184c0f88a2f02fe17ac388810114c60d2c2ce87cf1642041416281eb03e228bc0f08b2b09fa3722084c16d0a8a4504414410583d62c8458f899f03e228bc2ce87cf12c219743308047009e012457d87eb18e60794084849b1266107c8a08545164903ae04b91f9034a02ec531896103e207ac0f68a2513262a6c0c280eb00a2012456481050bce17942dc8acb18e60e1c5674105817606940f581ed153625840f88a2514c603ac024818513261fac028804f012e47e461a8141077618543888101069616743e781e1020a042449d893d11d6232c27b84fd15962b4c35786ab156d0426480834b0b3a1f3c4b081e10eae1a346f8892a820b07b40f88a25034a02ec53180eb00a22b240278aaf03d62a6c04b91f9186a05041dd8615020216743e781e105b20b44165810515a62acc55c880511d61a64356814712a62b5c43181c881d707ac0f681a5012e47e461a814101762a6c30a81f1144a1c440808a63069616743e781e101d60424569810b07b20b4455986af0d5a2b2c9258ad6821707b40f08a6303e228940f58a9b0c2a042456983bb036613dc0d892411595042616c84fd036503ae0d2809723f202ec2dc85b70262389a04bc101034a02ec531834b0b3a1f3c0f881e103da03ac30a817d144a06bc56982d909fa025c5598109036617a42f38ad70d622b2a084c1ed01760694075817d012e2acc0f88a25035e2b4c27e86150202298c2ce87cf0cba0784330804700a22b240848ad70d622b2c2f3891711c619fc45a849b0822128a084c0bb034a03ac0be81ed14c607c4512804f155e011c04b8ab3035e2b4c27e82d90c2a04041a5859d0f9e0fdc0f083fb0bd2245c32281c70cfe232c137838f040e2af204bc1f103da02ec0d280eb02fa28940c28a6307e2195c08485e90bce17942db8ad7159e1ec404b804f02762aba04bc1a5017603ac0be81ed03e228940d78ad309fa0b644c981850202298c1a5859d12c207ac09980bf0382031c064816b15722b3441683df103237840a0810b0dea1afc04b8a58827707b45658995132607c4512896100a2012409d8ac918e620fc20f870d1bb504ce0f881ed144a13f416c8132827707c40f68a250cba1984023805122462b22084c1f103da02ec0d280eb02fa28940d78ad309fa0b644c98615030a0404531834b0b3a1f3c4b081e106ce24ac48b88050c8a23ac557867f028e20740e383e10716042402481c915721b0c52c4109827604220e4c1ed017606940be899303e228940c2810114c60d2c4b083f707f6011c024826d23461fac1098ac110ee055417a832a838f04040d280bb14c616740f881ed01d605f451281af15a613f43e7861503c2191440e89170cfe0d2c1b38aaf05b2071c1db83b302122ae45608047234506be0f881ed01760694075817d144a18540808a63069616743e7864f03d607841f4836d035e2abc0e4864511c623ac40e8831116a254c1ca8ab305a20b5456586ab055e2b5c55b87650ed222440a083b70f8a1b7455c439586da07c40f68a2514c60d2c2ce83f707f61ab456b8863157a081c0b6804700a209bc34c8ac885ab07c40f68a250cba1984168809f021612a4023805108222b2434c849a855f0db40f686af0d562adc3cf8ad6839302ec0d280eb02fa07b40d78aaf03e2))) (q (ReplayFast.packedGroup 6 0x6425eac29f16d9066e00791ff0582136c0cd80f8979309dc5dfc361177d2f0e2ba8323187620425d9d0cb125d2ebe3a6857507f12eb6466889d17312e9644d90cb173332ec20d4639880a18e25b9c5750b7d2dc60918f9696d70c7c8594b69830a146a5a6c00f09b647fc45082c101f20f049034b4b847a0c7c524885310b2427443a8e211693285417b4b4786462d3a5a2c10d001e4224078827b0c620f040ed4b3d824a3d5259cc57318492cd6007800b1dbe3a1c5ee8f18965f049480a4b2d82463e42595c37b04f52ca60918f7e964f04947af4b25897603e2591d0a505ed29d653a82f6964304940918f8a963f048c7ce4b1982c6061c17b4b13824a3dda576c12315d92c4629d85be8d0f1a1c4384b0f824a3db2574c12315d12c360918f38961311844ca4b078582250a580c40716d62652554c40715512bfe01180211d992bee0928fd095e315cc0fb840715df0c7c5718acd119a208c3f5851b030a058a576c1251f492bae87a899495d304947cd4ae7913605fa571c7ef23c12ace0e08ab2928b25140824ae18c62076a56fc23d22a6222a56dc53b22fd2b5e0428006919307dc20388c895ab2654674917e95a715cc29d8bc313292b4603b884700f92b3e18f8acd90b621dc8ed4acb8106001a564c53b21752b1604287ea958308d43d34abf91aa171a55ec693214a292255dc1231f0120de0c8883710ed2ae643b82f4956f15e41918e08956b101c26382a901012ace2bc81629563216c8354aaf91ba47b2555c8e70d1d18de31b88fa92330bfc48c4aa9a31a3642553c31f154b08ec550cdeb04052a7e0438a58953715e46464a998e961a3a54bc40717492a5611e884f10b62a4610086e311152a368a38380949308f45244a8384660d3c1174a75988a21ca536cb7518b1299e203920094c7043405a4a5f8976268252dc29f22f5293611a8d5694930c7c10c4a4786421b1250cc5731432265251bc85110f247aa517c22f04660d3c1374643848e190a513c2b904ed28964628881103e27ae0c18162923f0c8c8e741178016045c48f89ea943333a428d49eb801e002c08b850100f1278643a8692928f21e44a3456f88c614ec2b749df88c610da4e8c4611b8a05fa4dec2df080126862b9843a933f0b0413b47e18ae61f848bf49998796076a464c8c922fd15be20d856f132b15cc21c4993857608ca25bc4b70cc526462b38394931f116c2b3832e92e306d40a546538ca618046b5496185ce0bb405c495785be255605a8bb301792546007800b090201f21d0c3130742052a3b1c3590ec5253e1ab90cc929311ac1238c5a927b07b40f880b490d30e841cf886907de0e841cf811f016924ee400884e926b42741b089d104091a1e011868692674654189492ba2fe007423190d2923b067c21b4919a0d22d4c439827d20e2324c13b4917a16a145a489c46318b523fe63091cd102123b6453843891bb00b40dc828f0169224e792853b1e4521a605e850b0169218e1de840090ab08cc1be822e909b09f45a94181909a215454b8181162121560c38b12909b2af45ea817d161d2116428829f16d2080a3c2c785073a1ec241fc03b046120f61e581de907707bc0f6814890730b7c08f482f8af611fc197482985ee08d418a822c903b080c574884c8f1746dc3c5893c90370aec1cc481990a221e43ee48178576105240ac2ff0fb920161b08b7c8d0f427483f88e90406106c343871e9007213c43b87dd8fba080a3fbc205142a2b623eec2351ab641a23e2c25d00f91e9e15d822e8f4307cc47d885104762de43718a0c8f3b07d431c479b8ae216fa3ccc5650b5605223c8c23d0ed51dfe0b7807c8ed70ca410c8d0110211cf617f8d208e5700b40a747299006240a392cdc508351c8e13b829f042d1be623186f7883615bc21c46f584762de410b86e384fa23420e5c46103951b8684e887115b11b6e42a82168d87215428b4697807a120422b4695903e0582349c2ff17b51a0e0928a848c8b0a7c4a146438406190638b868e8c7f129447d463b88c224d231cc8fb063e18de3f78bd723b241aa31acda10701186624e89e686eb0a3c1ba461386de170444045f58bb6025a2f7c1231e11169688991150b4a11422f5c149222e05422f4c285056a09da2f0c9bf13790c3e00e830e8bbf07dc58440a9803202a21fcc1f707f116fe2048bc881671a9c05941098b2e04222dcc1f7230916260f9909a8a8b010487b416b85a205aa290c1f7240113ee0f491a689f3008c5f944f7881644c20ddc02d0375139e01a8c8689a307cc62444a9812e1e9a0d2c6710349051e3858146894b101c8fe444d856e264220bc2e51bed1056846911887fb0ac44b843df804a306a1eec4eb094904f6203813c87b313f491a43d7807e467a135c0350ac6456a134c26b07ea09a21eac48723d10f4e146911a87a300b457843bba11e43921dcc621148d0ed61e288dc87670f1c90343ad8b5248121cac67b21b10e263178816870f19cc8d7436d879e47ba1b3c3cf23410cbe33d83fc8657101c8ce42d592c645c2162c5ad11250abe205914483cb168c64b41e18a2237020e8cdf90d1d072e29d81c999b615c45e141c7803a11ac20d41b3846208cc127824d22a106c6282811c835f103420b41a58df61a7a0bfc461166d051e2a8852d0283002c8ad413b898e0aa45f041338bda) (q (ReplayFast.packedGroup 6 0x3dba371c0230dc6428c1b0827904f609f414f8e2121de0852371c87310e241c484e86e304292da64288c5304f12b2e2ba8aca92b70f3c3e348839852008c2f7840512b615d44418c73159e2b2e41190cb16d1220e2f78c2912b615d41908023080a220c56790cb0a362b2c3b987790e9247348514acb8bde30a44ad919f00262b2c6e2495b8642008c0fb8405161a309c4ad8db3190e31247b84db380264682614c5ef228a101484d86690cee3cfc18f8acf1046432c2ba8c590a36145c61481872146429c439886d20e224a40e2c1c51b231b343a44c298aea07dc2028d91185222047138db29333266407a509b8bde451479f831f0aea2ca43098acd2196145c29d91848bdf17bc8bd909b0cd2434c19185751d86184c7fd919f11023fe28cfc5750a76245c63048818aea0c8c3d1919d06c234d444088730b6624a4633878ca33b004c8c6c94b04f5426e8bd85ef228a003c7d683230aea426c8c68ec30c263fea8bdc5ef1e952496011853b05fe2f2c51b8924984f008c007853b05fe28dc5d645ef8cf646740fb84050bde008c8bd8c2719a20c8c2ba86131f163cbc20281f7064615d47c58cd10cf6004c6c6c66f0e123cb2639c575064607dc3f385b9104221d458c4c278cf629ec0fb8405184e0c8c2ba8e271b71309e6e2867b0bde45ec0098acb8cde1c246e045efa28a17bc5658c25864615d43094acba28a17bc33d81f7080a003c5658d8d064615d466884151e260a7c04381c11f162db401088731da6201469a4acba28a17bc33d81f708221014009800f0cde1c246398415053e0c8c2ba8acb010e07047c58b6d004221cc4628d350a2e0d8429d8c26959745146688f0e8bdf19ec53d8d91064615d466885ef159623344988517169e30a46c48db2959707dc20288791a6a0d845be8c2500422b2a8ced19f161a07dc202919d190e3dd28ced19d1ee1467e33d919f22f6004c3b291a19f0a19ba8cfd1451e7d467633d8a7aa3370c8c2ba8b5aa31b36247fc51859fb236247eb509b804614ec84d8c609c4f1a9c713517b8046003c29d8f0917591fa63f490b299fb1e8c67e91f8a2e31e8c39b46ef8822003c005908d0dde193c32e8d831a9245c2377d08d051a0fa41fd86eea2cb0a248b251718b06458a8aac321216521ee55f887a92bb0d2c4ae51518a760c3a8a2d1450bb7004c33784110016423414681230bb5451e0e08b6ca28b19dc33990969cd315d428b831f1cd1176e32b86610c9e24f413c84b90bb645063c186baa12f423484b86611a2142d61b7919b216a428a898c28d2185425e208800b211a0a3484b4d49801e002c6a4512384a60832478c3e907e223c284bc6570cc224f484b511d851a42c269fc2931a7d445e353904ca1b3021c79345dba11a436432b85da977b10145de510586de414287bcfd921b342341f4800b211a0a246e550d39b3a42347d650bb8042008c00e90b99c8a39cc66190faa13721e45d64b4d83ee2d32847c6a71f453c2617f8f0895330be454c8734973314ec5cc508d80160a24146820d220244722fac3e90cae0fc41c085f4a113226c0e34fa79eea1a9c7b84deb9bd608027d2c27d053e2b7a548c23d15211b8e37182009f1b2d2c5764b6996d231627c5c087038239843f34f878cee19ec7fb4f859ee61c247ba48838aea0c840f990af11f6199c85085df14b220943f790cb125a0bf462c8c470a361d2430a80cd0eee30e21b8c5c711060dc253dc00f102e29ec4c94f8385fa30e27c0c47f0eb21a727bdd06b05de08127bbc5c106de064604381c103221f9a784c87910a2003c3ee4ed182463e32761c1231f1130fe0918fa68d87311c2ba86c292b707dc0438c3e90db15d419181f721422f5c41090c718b2061c28d42ad9dbe36f487d41c58aea3164623832923621d240e181c1038a08643dc82c912b621b4156495d82da20c6418895c9cd32314466907110f233fa562c0211589341e33483111a0d399e8f1851697171d2c5c54e619042058a643c5c1190d389e8508df7925a2d3a614c53b185137ce29d8bc29be332d487d8e3c9bcf048c7304de58aea245c69a4ddba03236f440b4dcb8702025a6c1c9631b05372614590c29b8b048c7d14dc182463e826dcc1231f3d25662ba89589b67048c7c34d9182463e0a31bc1f50c6d18e60fa86389b13004c8974d83a1ba372c12881350462083c16d83c5232a1002293c5270cdd333e6678253041e45541064c41988208626b3d19500e1356e6ce90fb1db134160918e66994b42e46524cfd8f1a33a61e187c699af43ec145893c99a3003c65dc975194f0ae420a4ca5863e177c076821899371cdc39883591be52a7e0fa8a9e991b19bc3868fa2990f0dbc29249d3863e274a61ac1f3047a30d2373c3cd0dce4352639c1ef0cae0fc40f683f70cba15948e34c5b86c20bda624c19b1e0531163f58ace987f1fac56640db8552036a5dfc943177e2df261dc0211d9d30b62b38162969b0c7c616419b83362d325eec02317b912de25784b6986f127459b4c358fd22ea2619c4d909aa198a615c1231ef530a60918f8494b72df452d8942984f2df47684837906e0bda5eec1f317b9145617c81ab0a2a05340b2815e984b048c76144e38d4e138a60fc80515b130760118fc89837021475b4bf390b6086208bc4ff022d2f762028a5897b710146c14191906a) (ReplayFast.packedGroup 6 0x176c6854d078652341a685cbbf19d642347654cff9f9a37d487d8ef299a307d42ed84051d9e402a622c1f5188931266db8d48852b079c28b88c5119a41c443c82951a41310636587489857118448bc23d0d891b8e3a586a28c7318e43718dc485df0c7c67f429585f20bbc62041e78ae2245c85141e3841e0844127829482bb078c0f3815c979f002c6158ed11a16379a5d5c96304a243741fe830b089a100231cc6390dc62cb231cc6e3161a18e45e78baa97732b6c78488cc97572eac37189c5080a15cc6dc83231c4d18e65d58573189218e41918bb90ae61b8c4e2840518123b4433886fb07f2199c3a590f50d3a321e22d89948c73321c31c4bb997722314466892910f21d243ba82f6990f0c7c57188cd177131263718ec30dc618e43538db8979f048c6434bb98aea146c3bc8773239e0bda5d5c6e316e3176c5b84b458ae2145a478c3111a163a8a409c5710642399a371c6e3168a204c01080231891204e5a288f110262eac0bb8c871f4d2eae3718177138a003c202866711f62a5c4288f07057204bc5d5839907020f04624844d114a03c40458505082e09447a24bab801e2f3a5a2cb4500462ee25a2c8f117562d145dcc1770a261b8c08590f697571b8c80e4b4583f21b8c0bb8bab010e021477e8f2f001e0ae4097839904ee2d141c083bd050a0f948ae844c975710146394a8d88c22eac54a48f190261b8c54688f1004231246328bb9159e3ecc577cdb115dd2ee66e68bb91f79319687a90cb132a104c8bf49058ae6101433385bf21ea3342478ca8d10262414371817711e23d12624cf451a9e43ec7604bb9a1f63b92577d0fb1db52a364098023120a1b8c7ba49058dc6407437189c5080a3fec2b98aee90271b8c2ed90448dc71b8c409817711e23ee2371c9050dc6204c7a946e38dc615cc8d889c50046233453381770b822864230881318ca405c5468f18920b1b8c4e284052142431c2b891b09027204c3538c25177224140bb8c871db9197e2b8865e9773241440981770d4e312401186e30b8227140078c870ae2146c30988c3119a0c5484e8a671e0a0ae41158bb904ed312640986a70046241437185c102ee10142b98a190b7211842318087190e3122409c4050b820dbc4094905920a30947a549058dc617041b7890495af10140108ad69dbb23c47a14aaf821a2abc5a24ccf8cea333a6a4cedd21f63eda643c00f10360aec33c827b1e2208ca5eac6751a91209e11a822a8dc705dc2ed88f10dc63edc84d8f3c8dc7176c80586e317aa17040bb836f190e19e44134c87801e209c4c9881b05763c4413d48278bb63ebc4138f488dc72f5433f8177138a176c2028c8720221b8c3538edd1106199a643c9c50bb6101464346e396fa250c14990d3077e12bc1c08d110dc53d9e15c83991f192f3e09782b9073209dc1c0827d179e11321bec7e507ae44f41be4bd582ee23c42ed8fc90b82176c5ea900f06de3ebc7b34bd580462f540bb89c50bb6101454690e11e2e3d449008575119a46c2870c36f0b82176c7d78f62951b0b048ff8399151a48da869c00b16fa250c14983bf21c20e0284dcb810646184a5eac4050bb617044e28bd5190f17041b78faf190e3da27d7c32323912f568088bd51ea13e3609787e51e230ef41c04ecf928e2b3a6d9c7af0701360619185751f1523c6846828d11e13596702908d1fa534166cb908d1f553346209899495231fbc5484c658d4e4062624cea920a63cac61fc675185309741eb4c278b8241122edc5130bb52f263d186b296db41c484e8a90964315d43b54acb8432216c4a3cacb0fd5176e2f785db0cee19cc4a38b2096973f643538fd496432cb484b8f531f72008c5e449478bb619dc339867b0bde2c8484b8b4b128e1e8c7dc901b202e2db47ef4947938a176c33b86730cf617bc84b84051f72405c7ef8575004608f41948f8b1bd63c6413e894696db15d43c845db8bde2db401185db1f712ffe0418ede96db17bc5908b4b16da2f225eac6a70ca92f264e28405203a15d48d888cd24023c64668819b1fbe40641948e2696db004c8978b4b164227142f78405203615d429d8517118a2334838892924023c64668819b1fbe40641948c471b2216fa5a5c5ef1ea52c862f78b2c95db0a441b98278958b0ba408f47c18c561f0255fcbff0a2d29ee3cb874d0e35251e13b82b31c551e7613e877d979209e2350c6fb0d411bbe4a3877c8dc70e7435a45ef8bde1e74371867b064619cc0fb86ef14f62b344418abe94f71b8c2f7867b1fe5220e2028ac48ddf2c847c688828dc71e742f781f7080a1bbc53d80230dc62b3c3f58085157f3bd455dcb7d12860d8414f90ea8dc729ec37785ef0f3a2d2c3718aed046a08ec68283870d2e25443148c6494f717bc2ed8afa910735948468aba8ddf17bc7f986ef00461e7444185ef03ee10141918cd1001e37f479390d9082a07045ea87de8ddf17bc3778da3211a3eba377c79d0bde220c53d832303ee10140078cd10dde3c446c080870382105414f8b6d10e61f7c69a802106c22df47674a7b8bde29ec2ed8fae910717bc57442f385f208d41794827847a1b8a3cecb0f0bdf17bc0fb84051852008c44186770ce60c84371823b047208f46138575159e1e7441190cb0fd631640b0851b0a2e2b2c30a859702da14e461f88270d4e2afa613c6e3047a)))) (q (q (ReplayFast.packedGroup 6 0x23c61298b7090db07140fb84050aea0c8c7c58613208a3c841a4c03f0cea25d20f1c1e30a76467c6f28361025e394416a8f0c83c719d46148f24838b10141a48acb002e008c00e81e30ce6103400e80230042061489785750646184c6298aef030a008c010801d081a19cc89785750646184c629801703ee101465281c51a0a0d848b68e4c83c7144c2c283330aea0c8c4ea861303c623c443681c515af0d848c641c5864615d469a90a710e621dc40f90711252432c0e24acb86922b2c339840d080a44bc2ba83230c2621847fd4acb869210142ba83230c2621840f1c3230aea1c447f8870903c61e8c299889290c30c8c0fb894710b621dc633906a86932b2c56b80170042008c00e853b0cfe15d41918de50a2e0da41b188c5119a207c838892910f205840ae906906860be41a48fad0422083c14582611c790d263a48747188e08643e582c910c20d2256bcacb0a7607dc2028575233e379428b88c5119a207c61f8fad15ae356a61fcc59030631ca565c185187e2b2c65e8017004200746684d05881a11b2668c40d002a00f473b8e4b19a60a2c88d4cbd9596101463980851fae3bec70a90fa9597008c20681f7030a10141918cbd1ff208ec5654cbd83ee15d41918f8b18e6021477d8f2d23ce3aaa633d1d91a6930fe1998513080a16147f78575064627546338fcd197a008400e8c3e997b31cc0428cfe98cf0c8c2ba81f7030a10140118c73128e3e2c042885b1e4a3bcc10c91e704763a82629c40d1cf205147694c49997a333c73848f191e23f3a61fcef31d42098457a48198086008c29d82ff10322eb25eac00d0022333a5e7c0271ce12ee6130874e975707044d34b7185f21d3a5b1ca851df92cd67e782d51d452ca602190a8963f1e8c35d4ae38df61a7253ac5710f150ab63d18a74830b0ab40c28f5294eb0a4c35d492599ae3bba409c7a31c5518e67e98f0f187e39ca156c813055a24940c2863900263d2c5ea8f6f039214ec7b9912f0cf2425a492c813055a15c40c286391e963cfc57186690cea3dbc49281c91ee614cc3d18a7495c7008c0c286390eca004c3378f850a763c24837481386420ab42b881f7030a18e4009840510262b8c29d88a71262336c21d874908c23dcc47d8f6f1bde1b2c7b841c988c20722557c8a3114e21d43f78d0e852b15c414a48e18a762f122edc737112623842ed497592ea0ae409783d704ee0dec12d8ce294eb1cdc39883590ec219746a4478b8046465a2edc31504550ab62ed8f63030b061459682ad0f1606140118c6510ee00740108acf14ea1184569800f00163b0c6e090b917562ca253ac32320d20be45e78b1f17aa2ca24f5c16d0d291e2e3c5818516591e2e1568573030a18e41918a75030a0ab45578ec30ae61f8456a917f119224144f5845f118a23345ea8675103e24a443c8b2917721e2a557c2ad0ae6061431c831f144a29d6299853b14e90bbe43a87ef05dd29d66e087090f46224a512c31f23c645fa4f5c2ad030a241458f478b86461d243a3906902c60d14067878b0ead0ab60c28b7083c73fbc2ba83231bca1c243d1851706c223143c7892918cd06160f182ad0a7628944f581850a6618e40058fb9202e406c188846116121c241078735113e08d43a58aaa944b27ac0c282ad0a7614cc0f18639144a004c33a912f17aa3eea512c5730026002c7dc8fdf2036341c89749eb855a078c209c573080a0c8c3dc841318ca28644ca8877114634d4461c821030e058a0c2c2ad0a76078c2b98639001e07cc01188c313d6289480b846116122c0450c889f1146021c0c2909d10423c640b182b9062a08ac13b823518a528960098675225e406a4f5c1e3118615cc4f58fdf202e0ca461549eb83c6230c156840503e6008c29d85730c72004c7ef89470652216c49786670e9241ac36690191bde406a461c40503c6008c3dcc573064631cc0c4c7b90312061453a47b98ae6289428d42ad93d6008446187b9055927ae0f1917f119a312446182ad12bb271456b42ad855a3ee2482c46116c62c223dcc1e322fe233420281f713d600740f181f70c721d9430dcad5120a117c3f0917f118a24a440f85731bca0c8c1b487490e8e0584365861b12ba1ee2461cd0503e6078c011817722fe231446188cd20ee41fc5338ad71612106c22d846319a2405c33a8dbd1e322cd47438edf0fca0d3c55749eb800e45fc462881f0ae627aa682ccd103e6078c011917f118a230c466907120fe299c56b841b08b6118c7ef8329043208d459a4cd1804631260f185730a2e2324462881f13d7379419189ea83c7176c0f1900a91271cdc39882f90e9641a4440d1cd0e8d078e62486390bb6002c4498021004633440f1853b110233fa0f1c3230aea379428b8361118a233413d812f103e21e415b816320d2070417c8d131e1a078c75a4cd19f56365c87d8ed6912731240fb851319a218e42ed800b080a36c429d8d050aea0c8c7c588811f9a37d444983fd1a9e04ba6d8c1f7001634142ba83231bca3e2c1b0827b025e0ac415b8d1322ca3c326a7c37b22c93526384919d21221e8c1bd8737061a1004685c2b119e5334631c8cd111031c244404cd18bb6334429d904299a331242ed8405233e3342614cc291d4133460fb8fef0aea0c8c6f28f8b06c204bc7924c4999a2008c01085db18920c7c66880230042) (q (ReplayFast.packedGroup 6 0x16fa271c9c509c502ce4e280b28a4b271429247df938a1f7a3edc9c50fb51f8e4e287e28fcf27143f348fb938a23ea750c9c5214139de4e291909cd7271483a4667938a199a479c9c511e51fae4e287ea800f27140034081938a02025c2c9c517092ef64e28bbc832327140c84e678822378e33086571bc536061908b549a1327146848d2f1aaa363c6c08da29ca30c4c41d4d6f848e090c6b74b57938a2d5a5edc9c517b515662ac855f0cc51d8e1ae82e304d90abe15782c508ee1d8c6c14e4d8c52160a71ec2af0ec138be234868f1c5e10e2718c4610ded37d62d981309a1f08c416e8232984f0ba409043a387461ec246bc7810f8522367cb8c272079171e44688d70b8d26f61e289bc8a2314446874df386f209ea612cc5d17e5274633d8c1c91730d44866486b847a008c23089d11c6210dc392889f0bda4274101838b184a024c27a82d3094e22e4435828090c70d344314df188121faa6f3c7a323f21e3c31285f90bb12fa6494907120ee15c41908be919b50716400889b00b6071420d4bb18aaa33fc385852d0c422ec42c34dcd8292053c30281bc9b8f066c00a4a478ae2291a6e0c6730cdd196e00d823b0cb6080a577c2bf15dd36e67ca902f0b8240da6d8c679216e1baa6c6cf7f1fb217047e841dd87fe421c31881dd2231360e01b820e9a9f3fcc7fd85c11f1135262fd85dc95c316142c185a108a9221e0788ae101e90d061c18340845700fc115460b8c1606f21a0c341110d343e176811c9a0f1c2c007852d0012329a67fc70b0a5d335e834887320ee041266ac5ad0eb918ee38487370e6216b41ac876083e7008c0f984050c75334637d86038d6e1acc1d386030f6132f638585510a5909161228202997717e42cf86210cc5329e653915a97632ec439a4ca7885e427c2974ca58a761e2a63dc235103931c68ad842b0b3e437a3f4c47b19aa1a720fac1f501061fa2633d07119213196188820e98a706d44aa4c49863e30fe146877c8e9f08d43a7437182c6146c1d7861506e130de231823b0d892ad60fa8ab49853101c3f545b9881216e2612c407241d15163868544983b00ec6c14ad38ce63e023e2c03b0f8913de27b89dc837704940dd428980660a224c9c67913250f7e01c83de926f00ac49b46978e1631ea1ddc6730d2d09068ef83ba847f090411f913a909b06fc0d047b986ae0c4a209c5b30351078e0b081e320d10c1e17c884c838b05948ab40e1860e104c3dc801d0042005c0708bcf038a0614569801d007633341e94ad3802a19ac6c18cd71c9107de01f8015031319ac1be40e1979e0c1c2b98189004203842308b0915a6286463288a310ee208458c831f1db237247fc4189979e0c1c0e281f7080a06247fa8461160202146ad4bcf860e2f3c209c46108262b525e7c1c50f72008c7e947b9860e10143dc40e1860e03840e28ff4966b00ec5424925881a420a183c925081a0c1c00b8185223e2cd25a4c40d030a11b2179c21105e6083259ac925081a0c1c00e8021002e061400a8b3519ae00f465483d2966b103400b8015007a007401180211cd6296c71d4925924a0c1c00e8021002e2cd45a4866b0022360c66b8e4296e30aec33c822e966b30741834925860e008400b892516692d260c28eef0516005449e83d2966b0c1c01180211f56296c7654aef856a100250bc31f0ef90c1e50b830680d301a45174ad78e1206ba50bc40515ae285c2028aef12ea071459a867b081a37cc6c64b3583ee38142ba83231f16329c7944aef82ee2cd456b8aee966b19ec7b34aef984a3cba50bc405142e2b5e0438c72942f10340e28a171e2a3fd40208575064637cc3098ff91ff62b5c20681f7030a34d443b8a8511063b6250bc40510c1176e5cd8ea6860f285c0e281f7080a40fc1838575064637cc7c590431e4200fc38485751bd20ae4097827706c20dec6f285330f46176a50bc40510c23faa4f5c7a30f19274e0fb89d28c370c7c30d48c388b630da436c18521512196235824721d9217e0198bce8c7308f46f5418b83ee021c3f38875104214cc0e0818a8c37292411e88591bd621d45a4402f805e335a183cc27208a0b261b78fae8497120435141c58592092c00b8021004600741838513038a10c42c2824b003a008c00b82c90cea15cc0c282d504ba00ec6e3883f078a19d433f817707ae075c00a89a5038218e2183ce7304a62bd41068ca9229e285a164c67f038a038412582c9003a008400b8df104c23194191820f10ee31c2164c01d004610c40fb909b0826186a125c4050f720712070c405031200740118573063e319442d887720d6086417b906905920d8c1a0824b10ca217c070913f060e2b6c56988c508be27aa2d1c50d0b42124a139c27d06c209ca0c4c573063e062418f857303ee1f9c2dc88c31699078e17c8165029d07160c281c50b46005c1f985a3003a008c0108017038a078c2ba83230c262cd433a912f0022312416a8fc883c715d419181e30382058c40f88c50a2e14ec67f45a38aea0c8c309840503ee3e2c0e2886d081a19d44ba85a3225e3cba2d1c1c510da25d433a840503ee15d41918f8b008610340c2801518e602142d1853b1bca2eb40c1882502c5168e0168eba8a2b19d41c386970902097431486a30b46160a0c5c1910316145417a4acb83ee3dda4bac043197520fe33a825d107d) (ReplayFast.packedGroup 6 0x35dc1f483f707e20fec19a8cf519f234ec00b807908b6265445387ef0ae607ac32e864f0b02019c8de826712d2026c69d8017081633640e0918919b9019e0f88067007600e46728cd9047a222c0638a3c947314cc8bf4a3183e207ac0f68a35012a2a8a03cc1f103de01fc8dd8078945b0ca45f94a2983e207bc005800f00f124f605d86b48137195c330809b127a12e2511c123173524f604d802d1bc624f204dcdd50136005c0118021003a088c6708ca919ce0a3469d896319ca10fe18f82f2844707c40f680b6814702147b3409d8ae62e1204dc22303d607b404d8123160a3b4204dcd63044610fc5118053010a34ec2028e151a32070404d809d051a35ec75d82ff1b79026e0f881eb03da028c54e809b1465028e0f881eb03da028c04f8a2094472c7c042828d04fa34ec20281ed03de35ec75d82f9029a15546fe8bcf1b7910fe21f8cee943715d47b3409d83e207ac0f68b031526027451449b18af22e120c6c1c1031a1f8a111c1eb03da26c48e28dd5080a26c469d8a1b14d2288c6de8a2d1b3a2d3400b8021044633ba516cd3b1f7a29a43e98cc3177a21dc69a4a23824626c250dc1eb03da068c09381851bf926c632783f10cae0fa41c085dd012d1ede00b91088dbf09f48584545976a336a21fc02d044707c40f68222866b04947924223816e399c49e417b88b610b2028c0510ce61034897865d07ee1d7c028867302f6115c007800908a20eec197805307ee07b41fd83e90d3a1a8c2f58a4f04ee1b7c163417b80a219cc0bc405180a20cbc33d8178809b07c40f581ef1462013450d41798cba193c19a405180a60fdc0f881eb07d207bc0bc807f04460cb40288cb7195e32d46558ccd19660c7c11e8abd15f226c451c8cd3018209ac6e88023197101461fb83e9065a088c0bc8d6f02f6288c028417b82f235bc1fb83e9065a05ec028c1f103de290451c805114ed088e01990d702f30fdc0f883fb03de09b4133803d005201e2029c3f703e207ac1fd81ef12d2014c01c90f302f2088c2a2843f23ad088e39d81f100a607bc6de8545126e34ec11185ef1ba9088e0f881eb12d207bc49b87b7081a00e4078829f002a0c7c1118b3a8f6f34bc6c98da30bde03847688d548a8b014c01c8da682f3014c01c81791b4d0e0e0f881ef0056122c03c417983e2014c01c81ef0902474a046c2ff1039014e0f881eb12d2330c029804101e20a7c0468d3b1b3a05e46de43358e76160a0bcc31f03da07bc853906b06c2216c42c809710ea29a48348bbd05f237540a683b9182102360f881eb12d236740f881eb12d2330c0298041162a03c4079808d1ade0fdc1fd826d053e05e419a8dbd07ee07c40f583e903de0c7c1968a7715f228e40ab805116ca10f4520433587ee0fc41fd83e91a8e34b400d906d15bd05e669d8e0519de0a7c00c8d7b15be09f450b8dbc811b19841fd870707ee09b40f881ed148a198432b828d0d6e083401b84b880a7330c6f481f103d625a432e864f0b0e014c42d8877125e02340bc817b86520c8c6c74179811a1d940f881eb12d20fdc1f48335017e07b40bc836104f647fc14f906b1b1e36ac2bc874920d22c5c56187b7070605ec61c417987ee0fa419a81f103de15e469a8a4314fe363c0278218811b07c40f589691a5e0234835829f04f63254699408d83e207ac4b48a2280a707c40f58969198643d42a28a2d087610e425d80f3001e288c20383f703e207ac0f683fb03de287c532804b00a2014c5398a7904ca1fac5228a69011a05e47a18cdc945b15e4511cd2f064234ca2a2d0f503e207ac4b483f707d20cd42a281f103de290c53f80510871151687a81f103d625a41fb83e9066a101c32781ed14c22c145168a23086e12ec079800f0a8a29a43f5801d0af23c9469b4a618ae215e46a04a2d8af234aa511c40703e207ac0f681ef144628745308a6b009605e43f54a23880e07c40f581ed009a01443f58a2302f228b24a3c409128d3ef6009840f1da23ef2558c7eb1561369e32781f103d619840798da701e13ef63278657081e17620ffc23d03fd3eee3fd87da9f6f08ec8c082189f67021c6f84d7799d6007c6bb4f8d8012456a7c5d06b21d210e26d3c2c109bd361683887de9adf36146b78da69f0b228c49688109b0b08ec1218d849ecf10247b34f81a0ee23ca7bbc02304053d9e779851a91db101c4764a3b848e28ea5ddc7eb17753d16386840f225125064a088729e8707ac0f681a29e4b07b40f7855320cd1096212852e9e2319d45fc4f0d81b2443410b4f09803608ec612cc250405244e29d89129e0f08ec10b4f0588ee456a779c00711992fd64c885b88beb193c2fa48ed800e23b259dc00b0c9e07ac0f68657012e06842ec4a878c9e198427081eb1c1a2a1c5fa815516753b963a682089dbb204476dc92d1d4138366f484c71c193b5e21b8007114d2c560f881eb09b64792538c1eb14e22c52768c64f03d607b432b81a303420dfc2eb4ecf880e37a2612c7eb109d27164e28c2498bb271462e4df1938a37c23cdc9c50f352c464e28b109c4f27147134947938a251a441c9c5110518fe4e2863e96e727145b94655938a1952761c9c51f153b064e29200955327145544ebb938a41f254bc9c5152d299e4e28a66960327145804c29938a30a2604c9c5181129664e28a589d47271486445bf938a))) (q (ReplayFast.packedGroup 6 0x16c41af875e859b1f44166477b8786235a38cc397077e07ba22cc875218e116417a85190e321dea1f8c2bb04f619e44c983bd07e11cb601b80430cf608bc1ed8d83041a0f161e2872c949f1bec3744a45801e0024101841b05f2455a521c0231519151e2a381f09483101c7c08cda947b0ca42bc81608cc315443304a358a0a309a519c01d004238ea48fc91f1a691a8633886a094633ffc1238fb094533dcc79f82ff1ea528867a485711e99287e7c08436943b134c0f849f18046081458e841a899f13ac26745438a86223a024c125006a154c02449bd8c461dba4b1c67b072a47ec31181f0926f0c7c43fd06b16ea058a3ebc6a70fad15162b8800b10e621dc83b90cb0a89095612a825903dd218e27f8483085521763858551009120ee1f683551b99205e0a4814b05f214cc5ad4049809214b23fcc00d0cdd1f661cb81ee8f8b090c18740498092329a396c0491acd1b6e02489bc8d7f01245774663809231c22acc0490ab119860248d068cbb012465d46578092218a327c04917a917d60249164896f012425b45cf8092333a2cec049102d15be024908c8abb012461944f7809215720d9c04903650f4e02483d289cf01248f6443f809213da212c049225910560248e18880301246ac43fb8092338a1fbc04908290fc60248c8e80e3012403843e98092139a1c1c04919390dde02485ce866b01241bb42d98092217214bc0490ff1088e0248d14840f01248bb41f18092198a0f7c049080107ae00e856e831719ec49789010e9a062c35f868b0d1208d422d83db065e0c542b3881083171d34021867b125e240460987450ace0c5422b83db08b62ff2058c2e721cd028662c87d9188d026e09687c4812f0084718407981620b92033c037041a360c6d4915b0d5e1a942d4872d06b21d7a029c29705d60832028c405083a012e83f8e768093012c024404d8ce643e2024c64f0cae01242ee83e907e2372a024c09b009200c4026404981360cd405080530a6601446f48d3b0af2014476780490fce431c28b8dfc80a70144767865d0c9e161c0248d3b07ee19841f48079012e0d840bc80670cd21e1c198805309c247740c5857904461fac543885b0de20aec14f8c471a11019e69d865d0c9e01442c3807902f2025c1b08ecf0092026c20583f703e207ac1f480530cde0cc48ee818b0af22e141118af300ce0ca433c8d9c831734ec02880491b6e37b46af8d13031637920bcc70d0a51014604d803501360fc41f48079012e0e040bc847700a105e61f883e900f2025c1c081ef013607c449b83f706620fec10390d704da19ec0219119035e05e48b782711c661e0c35a4223809234ec6868d031a3e1024639420787d20fdc19881ef013607c449b865d0c9e0fec13782230cf6081a111c1ef013607c449b83f707f609bc1f483310cba193c1ed820787060b64103822280f301e404d4207840e34ea1c1cd6f199a32cc11e8cb4844734ec0f581ef17d9081e103815b02b24482103cd3b03d607bc53c815515f907b63398bf88143014c8ee40999f02268204ac40b173901fe005842480cf3834327866109ca34ec0f78a71150e056c03340798c9e195c19a85d880cf055c53e40498136012400b804d896a088a025c09b066a0282024c049002e026c1fb83f10096013400f801919660e0c625800f0ac63942026c04b013634ec32e864f07ee07c40f583f107f60fa40f78ce1003632a419a89370706312c01d848b19ea35dc2c080390a66339403f857319b208d43f0917f13e21b6a025c09b002e0fdc1f883fb07d20cd40268ce719ea012c135809b085a14cc69d865d07ee1d7c734899719c9012e04d8335009a34ec23b8079009633742fa81c100a63362025c3e907ee026c19a83f107f6013467a8d3b08ee33ac22d801703da07bc091804b02950136026809b066a00646648cb71a76197432783f707d20cc42c185750646019a026c09b03e207bc245826100fd01260248cef013634ec32e864f07ee07c40f581ed07d207bc19a83310b06013403381571846025450e406783e207b456180951485013669d81f103d607b40f7815b14ca025450f404b8a662b52024c0670132012404d842d0a6634ec025804d199a0cd42b18cc9196e2f0c669404d81360cd40f7809b03e224dc32e864f0b0228c40f7809b03e224dc03f8a2912c6005c103883a8097026c0f881ef19520cd449b8078809307ac0f7804d0092012c537407987d20fdc1f883fb19ea34ec32e864f0b0233ac2b980788133026c0338d3b07ee0fc41fd83e90b3a026419a857519e902860918ed08133026c32e86610032026420f80a109320cd44b1801703da07bc0a5814d001e46f4103c207002e34ec43f85731b4610fc6e1487f802e34ec6cb843f1b6d028604d8d3b03e207bc49b83350aea332204cc1f103d607b40508a2101322a72050c1f103d6028404a8a328b3b21fc2ce8a3090ff019c03c859d8136197432782d9866a160a03ccd3b07ee07c40f583e903de28d453980491952258c673832d19ca0c7c58b4067802e026c69d865d0c9e0fdc0f881eb07e20fec1f481ef1af6007c00d8cf919520cd449b807919ea16046bb845b0ae6265444f88a311ce20840338a3502c629cc19e82d9046a08f403b803b19c90b66346868f09fa0b642ce887e80cf07bc04d81f11af6007c00d8ca9126e) (q (ReplayFast.packedGroup 6 0x99e2fd862103e102be69d87090f461cc41ac8b1f0d6a36dc133840f081a14243d187090a2202bc3c786dd0c4636b426f86ff06691b7600880f901e60b7c38c40af8a12102c2fd84b9081e004400983890c4a1e2407985d9015e0682288c01113d647e41c48397078603e407982df03dd099e58f87a30d6a142438487310ec2099c37d875919fa17ec0f842679b6e00443358b1f0f461ad428487090e6234ec1ac851105d6099c3838d2b04661b743c745118e121e8c3988b1f0d6a14246db840d08161f64008800d0a221efa133c00d0f461ad464782668fb316b4248451180f601f428885b1096d1efe6db840f0816003458f87a30d6a142424b87bf0bf612e453e85d88f7f2c7c3d186b50a121c243988d3b06b227ac8fc8397078607bc37f8d108ec31e8c38487311a760d643df86490ec11efe3d186b50e121cc469d83590e0a1efc312878f0e3209da3dfc9eb23f21efc3ec4db78f461ad438487311b6e1a443374655881219526dbd12f163e1e8c35a85091a221b6413b4db583e216c40a54dad8bf6188c2ec4dab9ab23a5411e8e7a9b4f131c3538f81087531b66368d2e9b4714bc6cec5d103e1365e2e5854f0a55364e2028ed695fb2bf4296464d804e19325cec89d17391bbe3778d349b1f021c8a34d7b9136432c5cc4d77a3aa30c428085589ae71afc13d8cf314e135be0208cf69acf00e408688869677435c34c914a95eb103402185ef00292b4e021867b045d2a3e57a84b518fe0a7434c86b680cf0984245806694fb06d405a469d8ce611dc34e8ad30b5229f2522cdef0c7526662bc832902750c9600e87fb213a41fc02d816514890c5e00d824308d215cc4ca86c5113e0c9418b87fb213a239c02c8b7b04061a341688a8f0716484a331c4770cc502c63d1842b163e02c435948078f461ad220ec99901e503a62078b3b06fe1f2400a81a901d2358a055c80720fe02ac20e81ab23e1358e1e5908a9abf174c3ca426785d6099a6acce6f1f8a090c7d44c21820a43d46974a31984228c47404c21847608f4758471d91d21c723e5cf6d157a40521d8c7cb076230841a04d55806e173a2c0c64b0cb216026a3c4b1095607c226ac4d5008211cc2294d4199aa47a43ae4d3b8e1245c269bc4091ced27ae38489ea9a67131c3f040998812026267fc55119fd34be2038666949f19c452747638622430c63287630e6934b623088ec9a57343c11991950e3134561cb80430cf644dc6878d149a3f06d46da452f8a6214bc68cc57d0a9607c268ad19503dd344e38580489a1b127458f4d098cd21cd2683c461173a2f8a331c45708aa218c3314d0388ae393422a40ef8c6203bc41e4cf9808632aa67ac70d009101fe2a8870b084e01fc8ad4cef8c5a41e2675c01b1f6d287626b8a1c957f15d455f8c5899cf00f45d08ca908a933961298c6481cf14140734a3f8ae228fc21d8c150e2e35ca671c40d1d35338619181c119bf20440b18cdd904a24c2113c6690462083c1178227041921a6434831299b318842ee4cd3877a0f1c0d04b29881a2ca250fc461143d333e1918cd6928b1d342bc8323128933362308cda9993125c08f850b0d6d330e194887e99771c342078d4a908714c4296916f23f6188c2fc919903e1073e3538666820f041c42181ce867b0cf40ac81688caf0e5c32b4cb98c4613fc0f84ca58b5a1d7a200c2dd07ea0f9c20046638c52198a47cc02b0776312c3f983870b3e1804314886303e1226629d8023194a0bfc20d8bad113221e447c90690e7e1c7a0f1c82110ea078a65bc8950cd245ba65ac40d1b8132ce77985168137102c245802b1896026c31e4caf896a054a0bdc53302f532ae6088c4f08ee32a63148c32918f04f41128d34878b021c0e08573118d039e073883884531d346ee88f28197032c10b4227844e08a41e24ca78cf60f6a632c03318c9327614690d7191f09e413b821122020b7438c4c7986423242639c6bf0f912476234891d16f524ee49d805898e330347d287c8986700d4215915b09fe1562611c14f069a0e82609c40b21512f465e8846119bd2f465e88f9897fb213c7bb4bf380fa01dc287849087430e840a74bed834641e40d346fd805a06d447a892520f2068a09cc6fd09a6449c543813897ab11ac1238f7723ea1a3a5e7c27d10592ed61908ee4973b159c460841a967736642ea837f0286069a416c27904ee0de41b98b3a87df0fbc1fa83128b1f08f47bb434b848e11a4101884b20ee1ff44778439086e016c02c868d0d1e163c1a581690d820f646f0882c96cb15240f84b3b856207ba58ec5531b312c562aa8d98960736b40a54afd929e052a57cc09f16f5032e065805892af255c05a4af384fa2b7c7f94aef8812021400c87e694d304f42bc88a3125a2d1a1e7c2df22e90e8e1e78a6881d703ac1d183a902a12b0e2878061023d2a8e38b8344953b0d6c132411d85be0472549c62309c92a363858c78950f0f343e14a7f8a96475253ecf05217a457c004835d180a30421fdc3bd07f529e61ce81ee8f33103c009840b001a1e640a84a778c4a175a539c35d03dd29c61bd81ee94df0e041df894294d71c2c2aa88948d330bac34c90e68eaf121c8ad4345868a1d5a1d7ca6b0925073e1d781ce94d713643b7435f86be16c48894a698c66076a532c06522292986300850703e101e6285807891af) (ReplayFast.packedGroup 6 0x1014203902719ba12ac8ea8407080a154c8134cdd99ba05942028407204e0cac2b38553006a012467a91d522b6402c385904509620a5c82181f10c563d8c19181610b3e208c3a6892f207e2d1c527904099bb10142039027065633742a98d4723a941ce2558485005610aa66ec405080e409c2b386210c5218ac7b18553080e402c191840720161014813803519ea04940989045029e410c17c906910e624a45a788112082293c81f459f82c233743a3432b8b42167c634840508120cac2bd902ea0cf17942e34fff806e32727f3c5bf17d629027b0c28d1299258e33d852d12c614c272bc67323f63ffc22b4dab88f209aa31ac023003a395a0dcc1b90c6935666d58d5920ce091c7f34f47846a354a2d2cf471cb6090c7b0415182a216940a5506f8a66078a61dc02318753b260d580a69a030ca46a98d010e91012e202804b08313906720801f003239ba720cec900363902836c023003a39d2833c23b1ab116961ab85a49fff11fc0f8424f849a093c0f74edd83ca0d4c6528456931f08a44c78edc94e70b8c539471986aa0d6c0a646b9932a2fac8bf41bd837a0ea414886b885671024817407185660af4038871904f13fc603584169fdf18bc3e1411383de139c01c8113110d258e02189629fdb0ca42bc86439f0a2f8a187c8e7213a11ac1238643061d3f366de819f833e2f6253ac53b14e938be1238e2e9f8b33cc0f74fbd853e33ca7ddc6bf19e53ede18f84611f162f8c14f88a317272e4c13d4fb196362ecc4084fa58f3a18e27ccc0290c79380608283291c022aca7aac23104660adc12a4f4d8ace29aa470c46311c13d262b88d2f219646c27a1cdd91b9e45ba3e7c1c119851e7e1548b6b221a2e3238fc1c10ae6058a29ec53d08be106a1c7c71f0e360e3c3cf47cd8f9a1f3c38d4d9388c6364a31fc0230c7d314e427885b0de91fd60168c52843f087c22880410ce600f43fa826c94f30efc53c4f378b3605a2792c35700e13bce1a891129db7142c08d47378e6e1aec29986189c13021c2684ab18dc2371a252c407094a21fc0b18e09104203443f344a5880e1294453843b01a6033c55844a58fde1294066906a9daf1d3476d87449da319ec6734ca9808619ec22a8ca908ad3b3e01a856323aa05340a78739024612d43054a7786da06840d485ff14ed3ac61908acc9d03070455f4c4388b6310a73dc32123b539a62618c389ccf0d844634b738d4e2dca728c4750af6115a0ecd07303b139367dd805a9c7f006c00f8e3e9c77023c1688a129c2338440ec863122dd38ce20490149c630d6c8d94e19a02a38562e0901c945f208c702488184662a0c51783e7066112ce3a68575064622046304429896610a2468d07111a2222a706c2ff06422d4c00185de98f70c5463d4ddd86423772702c5750646058a6fec87320d137b643a8c1e9bd3006c72d4de79b7a13444274a9190a22a426f1c321047a377691f8bee9bab0c845524d67801e04346b383c101e1373608688dc8613053c0a68123121504fe01b813f061244548ad4afd95fa05426e5cd57064208d43a2874b0d49371e17f8dbc9b8719dc206912e8e2b1d3438a881083a311a412188ef03a12a9600d8aa494a309ec1ba84e6875f298420f8a5100820eba4b1c5f92332258a1edc25307b5321601a8c849ad700d409181b50dfa068c32586311ad6114402691249b830c344564dbd848e006c10140eb8bfa03aa37ec1230df90ebe32583ae9b6f101c76b418d810e06326dacde700192ec60928bb0975f10245d743cd86460f32074c5d501d128c60fc8a309b4f101c6d34db18082371a430c40910c12b2e2048aca991f323c4a64ce788f2339a1f8c81b07e1258e02189629b2f048c6cb4d1f8246347a53ec02d14f92a362a88a8c983b00ac60e4a33804628ca63ac67518e9274601489d080a700dc0294dad8046106a6b6c3bd1ad9326633b8c9885630ac46d84ae38ce22b8a6a4c6231a9135be0148c1c87f719e41fd4d3b89b635ba65cc5fb197129862d38a608f0b17f43c2495b8cea42aa319c63312b534ae1209080847f08ec11f46438036190a31fc4070c7d17d61fe85f499fb19d412d875b0d3d2b1628780731589331e8c78ad299670f4c2b78014991f00dc217872f0d7530be2b98c08967700dc59d8da89443102465948fd801e002c331c6730cc5224e1fd8fe48b03160432e47d9a0ee1efc21c43fb801e264c15d90b1045e2a0c1fd827a8f7f41c440f816100aa08623d2c2df1b420b1a3c4c26f04d20d3c88c47618c5218ac378471d8c5218ac37446ff95b20bfc38e8870899f184426746dd8ab600322f9c7a30e6517ae1f785ea899f133c2f38c2e8b2317cc3e8851191fa1e7a284ca210aea15e47f6449386423d521e6c3211e6d0cf62c8833c8793174c0f843a3879a0efc3c7439f8c5633a21c4c7930c4a1e3a19ac4ff1972081c4f542e18646224a057cf1d030a3c9a006cd3b001a1c243d1873106b202ba0cec2e70e0d02be1cf828703de0dec3c780af04f50656205840d0a0e124a057c3cd00e1003605787a30e1200343c7819d13d500360578db700221e8c35a87090e6234ec1ac838907460d9c006833505c2331a006c0af0e121e8c3988b1f0d6a14246db87a5001a0e8c3c98195002618cc6da40af8e121e8c3988d3b06b202bc288878f07920cc2288c3bd0661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410a081c5e3080e40fc1d784210a0e116c80584030c0612d4081812520f5040e24c86491a62040a301c407007200fc74d8bb51fd5178e02783af0082178c20f8cb68bfb17ec300852a875f013c2028407204e010420185e322de19a409285071afe14b425c85a723ce0eba2f1c04108a503264c280c91311178628588388b5700f422942dd8f6a1bba10fc2dd043d056e0ab815b12be25b42d58ef28b9325dc4f980c91345167e7c684528a9b154c24845298aa21c2c294454b890e30ca2a0c7b50996280439f89da8a1f001407e82431e1913be4be896f0d0225fa266c0091821132e50889ff0e82275a251ca11139a1b1c5044491824a14aa242c5070921113e12382431fa21cb47f944498cd20122222c0fd12d910f63048bec8853154c62b42d785ae25ca20ec70b1936181c2fe8a8c87c300c42a5842887bb152c5d343b5880a0acc018802b1a8d0e7e0e0899c868f101448f900286571e4c1cf878c85af25fc389898084cf11cc8ad84270012099a157c3591809099e27f8c5083c3010c04a41cd890a07c20ddcf511e2e07047c7407f88ee01fa0d6c02d1249040e20e81211b160f9c69440c78ce644ba027c10319ba10142b38f5d018e06b481a81bb039a013c81841cd8ace040c2028f5d018e06b481a874d0b86167a0ddc40505660474818874d0996167a08ec6730e75031e081840505663d742b380c7023a1c2c2a687ad05c2400a08ec103080a337415981bb206219cc39d804f996a040c2029037206a013c66e82b31eba15f48018323039a079460283e506ba1f0c350811c839b101408182b31eba400c191851f206e013c2b38ae320661f043da8b47142227f44988717174506ee2028103206a031c2f1804f19ba0acc7ae832b0812159c33f874d0eba27a42cd81e1037634ec78e82670a3e148c80189fb14060c8c66f85410382073489c88ce84cf3374201910e83c3031c0818405056604e638685c91911031e0b2804f0206101466e82b31eba15f4195856703e206b481a81c320621d743a689e902721c340f08fe51c5a157428185050b863c74504897f19be275c34280c7137e0ed44e641e1809e040c2028cdd1eba100c2b387910ed63f0411a82430cde3a44227802900f904e6081840519ba0acc02781c3206215f409c81bb8206101481b9035065640cc3e087b50375070e3398703180d06ee33f874d0eba28420d6c40502060acc2aa800d02061014159870b19ba100c0dd81ad089e19ba0ddc40502060acc3858cdd0806112433741ad880a040c66e8f5d20060c8c81b804f1c5a33dc19987c1023b40cc07dc7b513b5013e2028103009e337422184030afe0aca027ccdd020610141598f5d088a170c21e845b0afa0cac2b39035009e3a441c3847d206233540f8874d19be20442f189f70b3e06fc497892702ca2034473868f0d1208d41a384ef05ae06ec07d897f01920f7207dc4051dd203ec03581ad017e034c08e89cc835b18742028dd31bae0acc00284070006133469888bd110a3e5445981c309460f840d680a68377101415980251a6201dc7ca810d03823c72027c405020633741598f5d0b8615f41958567008e013c0f881bb03c1013e202903508b611ec287903119aa1d34408859f12fe249c0278aaa83c310140818ee9008e33741598f5d0886170c21e832b0ace126c39d81e104ce0aba2e1c40509970c8c80142af820610141598cdd08861cec21e8445055e03f41eec0f31e390abe0818405206e25b46ec8a4f13061ed481941e18242309c0f083f518c5099e2029037037e0db40b18a4f104640cc4978b4e820733741958409080e159c157849d096212d4255826703e21834314862b0c5a15f477a8f6d07ba413c2f0844308ee11e4525904b19aa3a943a689f7140628444d484cb13f61b3c2f289cd0b86362c46d897f117e040c06484cc8bc3102477a8005000638b47f983290bc2003c01e80411d4a046c7938d4712ca07044b78f9b0f7e068c4048ec88bc310247168ff3065232b4825874d0f221dac2cf8fd1046a090c0b2803700fa3a921eec26b0812337419582af095612c40f8857d1eda12d4222844308ee11e4525904b1d4a0f742f0873905f24054191906910e242746de83111fa1178666e832b055e12ac25881f10afa102423b904b04ce18a431589eb20a2110c7b6844508f23a941ee84cb0ea212d452587111bfe37ec30684050d561c7482687b513f2281c4fe8a0b0bca13bc8a1853e899710245018a110ed21ed4507904d0d561ba21eec4092096116c3a58aad1b5e0d741188ff306520822157d1d519ba0cac01a842b08e634642b182af19ba00d421584730cba11dc83a8409209e2be48c5840908ee412c3f98ea50116116c20284070cca280c4fb89ef0bce184427583dd116222ec46a84cb0b861af43b28a8f1fa2091c2f086990c052be666e8035085611dc204874d20950abe66e8035085611cc32e8477088641d43f98af9055e156466e84050812101c306862b0afa3bd4752904b209e1d345018a1113ee27bc2f384eb0d9e128c4e688b11b1622ec4bf80fd09992be666e8035085611cc23b845b0fe60cac20486650ab215f43ae8ef51fa23a94825904f048e1d3434789ef0bc2240c613885115f225fa367c409053e1bc4367904ca0eb18a46bb4d4788123bd475280fd1e4d33762038409207a) (q (ReplayFast.packedGroup 6 0x3dc47ea8abd2031040e224916f23f62a4c2a640d781ae19dc7288c99000a036426b8a7f03e10366027918281af00140048553085d02a614f804d0812413405380d7001200f424b827705ce1024825829f080602a4659878881af19dc002804f22de032626b8d7681531024752829f089e259c4a18d46814f013c450404d800a11dc21580090921001620484070206056c064903d1e4e013c0ab80a708ee30440268c5f00123fcc7828601000a0aa482684d703e216a457140058812101c064903d014e056c0278477009a001482684d7186500160648409080e40f40ad804f014e317c7f9804d09761994002910b02ea215c48782170daa08d4379915e800b102420380c9207a029c0ad804f182200247828157009a040c35e8a930ce63db425d83bb1e4e001406c8b8d1a8e35ac7cd40a7809e102408180c91e4e101c81e815b014e2e8433b867b209a3fcc15480a9188e3db2054c409080e032481e804f014e056c23c85ab02ae2e8433b810309ca18bc324867b1fe63c9c82682a9152612ec015915b0a660a6c334904b10a6215c4748bdf0846414419a878d14f6413a053c15b096a10240648ea52096013c203903d02b6040c76d8d47015208d405386f305d61abc06b845b065e0b7413440d780061a3439480588153102420380c9207a046c0ad40a782063b6c02780c91a8e25dc0ad8179083e25cc2c5842108b625f42048ef51d4a412c7938dff1bf6101c81e849d080a0014001823500b202a43ff880105a6202c8858901014e1a3c2f8839104220e5425d822301ae03644bd8615076e05f42e288df11b2232c46987550a7d084611a80c90812116c75281031a8e000c02c880110b6001424e8ef5015209f43918ff282f3040c76d80c91a8e25f4204904b009e101c81e815b065e25bc277868512ce09a41ae8037085a09b41d682e30421055e255815a8237113c4b340c98192046c0ad804f02ae05e2104c157024e14b48ad866918a9055e09385fd0a0e107c23a8d9d0a550326027815b0a9a013c08d85d502b603241b68c850236101c0ad8127197a410c2e8810308420b641ea85ad207e1d345cf84ca8193101c0ad811b024e32f482185d1020622ac790820902f2108416c83d50b5a12242d7903f01921d340ab4209880e3d8a08dc15b0206101c08d8f211f2e013c805854d19ea16cc822836f1ec600140e08323106d05e6642815a8237013c201815b023615342a981250bf6188c8b3415782ae27fa08dc15b0236154c2cf40c9820626244c280c901a6257c2f089868237056c026839508b6141c20f842108ea11e40bc812502b6040c65e85fd0a5a14ac48386690c4a0ccc6a084b50236082437886e9053e1aac08184cb073e1d3416b8f291d4e03f477b439fa0363dcc82e8ff91f420c8c4374209899608242a0905d0e9a415a104d0531d52406482c8bb51fed056e2028f5d080a056c27f8407204e100c1048043073e12e4544815b09fe08241cf84b9080a101c813804308062a1420281031e3a3e540e08407204e082433d80431c22056c27f8409205e0ebc27290330c5e26ac39d87b5206d0ebe2028407204e19ec1098892873f10140ad804f0206102481785fd07f60a6a104c4052006056c27f804f02063c74204902f080e409c7f2831f14b612e42fe829b001e049c33b8f951c220ccc1cf415b82b61014204902f009e082400785fd0972101c8138f5d072a3f9452d9002841310147ae8209009e101c81383951fca040c78e8409205e0ca41d7812706660e7c7ca43af880a013c203902722de19cc334845302b6102481784030bfa14b425c8ca3224908262028f5d02b6013c2028407204e040c1b382092066460c33b803d08a2293c378849b0c9220f2104c40502063c740278407204e0e547f282a902b60ca4104864709722efc801415b880a013c2039027072a3f940818f1d0c96141c22886771eba0ca481982a902b608265cf883d1391056e2028407204e013c283845108a63d74204902f0cd2003c29685ab1d22142c0818f1d0b9212bc77480fd02b62592081c04f0206101420383af204e1364020820909fe100c22b8a61024a17f44838a890971115e2028407075e409c020820908ae19a444a8103080a101c1d7902709b2082427f860116c90ebe0278103090e13741d7854b09bd12460278c10875f082408184ff080e013c2a3903f09b6136424883ae8a8f040c27f804f0412101c24388a109ba124426f86510a8e32f448390431866101c104900b08b610843018d308a8f049410444df8412040c65c854c892318042a343af89be0eba243c103009e0824243849109bf136423a82d90a99124608184ff009e0824243841f09be188c24844878206013c1048553075f13fc0a0852b0a5a188c65c866909be010472842dd999625320abc157135108262048209080e40f420282b30206136461942098812040c203903d080a0acc23a84b10ab9040e0818e3302061024203903d0082102420282b3080e40f4627904b1eda0b7422d841f08f2013c752839522de3fcc334831f192208245da88590e96413c43a8cfa85bb1024203903d009e114a081c3af0aa60ebc63484070bc63d8c805804f075e141c081848702f2411425881f10a9a101c33285b30c4a17445278f9720820dbc16e417986ee05e2081c4070bc6013c081860d94d6) (ReplayFast.packedGroup 6 0x138c42288fa84233e6c0e6ca6b1f41070e7c48f3900460ca41dd83870c521204013803d0ce63e8420681c3036208d41318aa1180a0bfc5718b2d16bd06c65fb819b91ae1a8a0becb9b1cc905e62b381e2828f12240e6411f88b6159c0a340e79646086206cc329094903260018a0c813f16c41d04053800632c2027c6790afd01366dc8ed1111900162ba800f20ee207c838843b09760282001c00304fa027c20280052006013c02690330192224a026c405013e013400281271f2a400c027811f206e0dbc7ae8407204e014c2e187b51a6a429c1a388731fca159c48483950976108a027c405013e400c7ae800304fa101c813867b142e3f92002c00304fa1014203809f204e013402980050cca039c33486770cf619cc8198fe520620364835885310ae23a45ef81790da61ed481b804f0a5a14cc58f86bb14f640d20bcc00304fa001408cc6f30d6d039e0278405013e400c073811f206e04647f28407204e01341ca832f12c612ec3858179062a264c653911920660b14373854082f3000c13e8405080e027c81380530b3a09e4819836108460bdc43c8910823f1cec026411981b2101404f90030f3a000a073c00304fa1014203809f204e010c7f280c981b21df2001c405013e400c0278405013e03247e0804d000629ac81a8b550b863d72064c405080e027c81380c91fca010c201811f182e1014203809f204e03247f2867b1ade013c202809f1d223ba40648fe507fa101c813867b008647ec090837d1e3a03f4146896a8193101404f80c91f82013c02980d9080e409c20180e71392270c16d828b1dd2047c0bc8e912152010478e8119088905e62028407013e409c2018a548233046442381b10b55047e092804c8193013c0298405013e03648358853213a101c813800301922b7c5bc903109023a42073c21306650366202809f1eba0c7c80140c9880a101c04f902700a6000c1978fe515be2de481883bb1d21029e1468c8e813f029c026c179009a032404f8699158a036204fc0050812101c81e84050566013c07387f31b52027a06cc409000a101c81e840505661fcc0bc80d9076a43446a340d988120014203903d080a0acc064804f01ce412c3f98ea5046a01340018b3b0d6e3f4404f827d08b624ec5bd40c9809a05e420282b30812101c81e8053000a0324752804f1676039c7e8904b048e26bc06c86b705b60a4c6a3811912cd036620480c91d4a0014203903d080a0acc02780e72096013459d8fd1048e05e424b8cc712ce047c7f940c9880a0acc2048407207a00143f9404d880a0acc2048407207a00143f980d9097610240bc8f27080a0acc203903d00a60014752804d009e039c064817d1fe609a4287802f1de905f620484070b3a40f2073c4cd191501362048ea5080e40f420282b301ce113c02680c881cf1024203903d01b2134c26b8179080a0acc02989af248a039c15d915f12ce3fcc064811f876a05f46a340d98812101c81e84050566001406c8009023e11cc215411f8812101c81e8005080a0acc06c8009191603243f98ea500863fcc121867700a6047c13b86ed135e1ab48838268823f014c2048407207a001420282b30fe63a940bc80d90012322c06480431fe62fc442d88010486000c15a811f02fa351c02c896708b6013c10f417d80a600142048003017209f41458adf1fa10366204840701b240f20bcc40505661024203903d080601040bc819b1b62136c1608d3b19322b747f880f482f31024203903d008210141598491081210141598407207a013c26a8d110812101c81e8053000a000c825914b12ea1adc5798fd082eb42740adc7ef0de9055e1d4860a823739fc757823d1ce9040e2a88697052e109a07dc031017902a61b782f480a7046c029408d8a02081a029c0530812101c81e40538206046c002808d0fe602a407d915f053e2b4c02986bd0812412c7f98ea5048626ec36486c704f626dc4e083c30f024352081c0a9000a1aca07dc29f07ee014c20480fb0082040c08dc0a70119040e7f982a91e4d03ee0468005009e1fcc6088269000a014c35e8b3b011902a60468035011a0014215808d00a61af405484771f7a439a054c005011a10bc20380a9011b013c2028053053e101c813808d15a63f941548f1d00821af407d863301f213640ab40fb880a400c2028407204e10248178053053e02345698fe50642040c339873b066603ec81b4103880a0a7c2039027011a2b4c7f28321000640c413b827d0c72040a046c405011a3f9414f811b2005055e674827a8237101408d831f1eb9046e11a821917262162046c405081240bc2039027065e400c046812512c5023602986bd0d3210142039027053e446418a80430cf62a0c11a8409205e000c386870b1e8640d465284a30e9a40c4129808d1f81014e202805320660a7c2028407204e19dc201866f080a10248178407204e400c13b827d0b3a3f94332870b206a3834081c28d1f81035e005842a80a700148ea8053080e02a620485532079014e053829f00a6035c00284090152413206bc4090cee4132064c409209502a606486ec814f154c00291d4813f013c197826880a70a7c05480a7009a001402784d5033a1c1c17582ed00a61fcc5698fd5146226b44da8967013e3be40188960815302a4026800501ae013c34b810320b2010c59d90531fee))) (q (ReplayFast.packedGroup 6 0xacc11382af056607340148f91014e3e5c0f28f9b1f120c8479c857905e6019c7ce83af1f421c2c2a886970d620b82159c1cd1f220abc0538f971f2a3ce41598f8905aa3e742308ccf05f2294a159cf391f2a07340538f97055e07947cd8a6b1f423fb48818f9c839b3e4415780a71f2e3e6c0e680371e7215e419181250aa632140f1845b114604120e6ce651f2207940538f971f363e5423182b305de3e7479c894503990bbe73280a71f2e118c7c882af1e7223c466742b39f223e2473280a71f2e3e5423182af1e72333c09582f90e9d0abe7bf80a71f2e0acc7c882ef1f2a0abc7d0830b01363e7479c83230af223fa185cf7f1f220abc7d080a71f2e3994178cf3900ab006c17f83230af23184667881d10e6015434a42ef95d20bbc1598f9b081e1f4a177cf91014e3e5c7bf8e6508c60abc7d082ff199e3ce2159cf7f1f363e247c88321055e3e841778f95076e0acc7ce42ef9efe3e447c4802306420abc48c8fa0855f3e6c0f28a6a8437118c6d641e583ca10141778567014e3e5c7cd82f11f42086c7ca8037055e3e74408892f21ea2f64732822784a200ec1138048855f079410d8f9505e2101417780a71f2e094c6c18f3905f20abc4cb845b19ae3e4210dc2f11f42079420282ef0ace029c7cb821b05aa190c7ce421b85e23e8420881e5080a0bbc2b380a71f2e399485d8463170e1bdc4518533125a2ba44088033073e086c7ce42f183ca101417780a71f2e3e6c38582f11f2a00dc3308551061635542168f911c7a116c39a8f3905f2335a178c1e505de0bc4014825121ad0bc620881e51f361c2c0538f97080a0bbc2b38e65170e227c451907f10ea24b47c887470e96086c7ce8b91038d086e33a82530d3e168c4cb41e59efe07947ce84050ace086c7d08811126221e45f78f908437086c1e642ed9c5e2e2c7e6421b8ace3dfc0f28f9d043639941778f9b081e0ed210dc0a71f2e3e6c717874d1f421c2c1c841e59efe0bb41778675080a3e6c2078f91043609741088fa103ca0bfc169866f0e1a423c0d28f9e85a7000c2ef421b9efe0bb417786751f36399445c82d306da086c7ca80490a3e00d4611421b85a63e847c882ff014e3e5c10d82ee85db000c1778675080a159c0538f97107e3e44732801b05a63e8417f8f3917762074834823510e608c483b881f007e058c0b08f0b019e015421a421b8cea10142b38f9b04362e1c176870d11463e8c43a892d05e21dd43a44405868e3e42201c40f024a1f4a1e6cf951a263e6a1dacae90fa50e4623080231c5e3f3437b874b171d0d1e1918f3885a70bbc33a82d285db000c17642ef8ace3e241a38f9d07223e441da8f95079a3dfc1778fa1075f029c7cb8f9b102224bc87a855317290bbe1da8f950ace3e241a38f9d07223e441e68f7f014e3e5c1d78f9b0e16154421f83371146229c1778f38879b029c7cb823d10921b1442c845b10ea09ac5f78fa0876b3e441c883471f3a029c7cb8f890ace11845f18c2b1f16228c7bf829f075e2ba479c81e30a66025c4f68ec4875f00a401b8e651f2a11ac12186c487230ed47c443479f123e6c1c88f951f2211247cd83471f420ed41db8f7f1ec2029c7cb8347076a159c17c82af075e37f21dbc2ff154a39942a98c4a876b0ed47c843919f12029c7cb85671f36103c1c88f91076a0edc3388f9f079a39940148cb2879b000c2318b871f16228c83b892d1b2223ca1dbcf91076a0d1c2b380a71f2e0edc7cf83cd1cca2ee413082af03490f3623186c5046a00cc86b43b780063e6c2078e2719190ed618f8f38875f41dc8388439238208621d6c40f05450ea683d8f0a8437086c7cd43919f120d1c1c8439f91ae0abc0a743919f423dfc7c88321004624621b6c40f0a4d0d1e16986710ace3e6c2aa80031f3e3e441908e27001a3e8a176cf81170d0b4e7cd82118e16086a0e1c6e30e8d029e0018f9b03863e741088f9505a619ec176832f072a2e8416e845b1f223e841a38f7f0e5a08d4114867b008639440d7870d211e3e7c50e84b1014d0d1e7328dc7048e212c4778d2285db0b4c021867b04223e540e18f9d1f36159c1338f391f423e44191881112522ba44398c6118263dfa169c2111f2a3e6c2248f9b038608447ca8f8905a63e745d08e6505ba3e847c88bb505cf116c64242dd8cc214a434b8e51197245ba169c4491e72159c7ce840f04ce3e843b582431cca19bc28f8c5684cf15f42bd8551083a099c0f8421185a608445748b2885b3000c6c290b285af0a3417942d39f120844162cf39065230fc7c8421183863e747bf8f91058a19ec10842c59f223dfc0e18f9d1f3635841088043058a0cbc22d8a6b1f423ce400182ff00460c8c3a68c6116a6177c439887710e223bc4948bd3113623a434487450ad615dc20c8d1d09ea1d9c1c98590858b3e747bf82110ace3ce419182c511fe3e82162c70b035d0ace55e8f3884233e2401183cd1f49070e7c881c31efe08447c48297808600cc2e7421183863dfc6248f3883873e6c10881c31f2a09b623b8c848387000c79c83230ace19cc01181c31f12010c0d7870b0e1a3e847d182ff1c4e20745608f9e8387084c65a870b1f42070c17f8dd51cc9087e00d8aa684233e6c10883bb1cca0bfc6ea8f8900860e5425d801b0ce632d43868fa3043e3e7c79c83230dbe2d5210fc0030d4e) (q (ReplayFast.packedGroup 6 0x32192c0670ae2008c03186750616399401d825d12b60ed407280670a26423c384800d1b6a14cc1388d0d127d0c2e033857101ca0d1445190c7125a146c3a485b30f661dcc4f58fa284af018c1db80e500c62b5c847417d9f2a3dfc031806704ae08d40be8fa106163e5c53a81cd08c2399412e8f9c8617018c033867b075d05f60338f95030a3dfc1858f9d02fa3e5c2b88f91039214cc1928e65004e3ce45f183230723078c451432580ce03941858f9d0ae2118412b823500c60e445ec8709113e423c192816682fb3e54033818500c619ec021817d00c6343c7bf830b1f3a095c0338185008e11ac13791951c620d7479c85750f1614cc38c872b02ae1ce2185c257046a008c033818500c620fc732830b1f2e15c423183450f16227c47685330ff6427483f805900b63ddc20c809102ca0be43958ec486170394031840d0086031c847816684af018c0338ca71f2e095c7d08a75039a1184732883f1f39095e0338063030a095c732803b004e08c4335863c84af019c0318ca71f2e15c412b8f9d08c20d141c88247113e19a4192823084af018c6538f9701ca019c33a883f046239940088463068a44bc79c8a1911463e8c7c887791a71039612b840b01ca00dc65942579f2a000c033830b1f4214ec75090c704ae2d147cb430b80ce039412b8f970ae20c2c6048f9c861733940314257861603920b3c9931f3d039600180671efe095c7d084051f3a39dc473874d01ca101c7cb81671cca00ac161440780c63b4473282470d1e116c654440580ce03941e68f970ae200d47f342578006019c07284051f2e15c412b8f9d0cce43d45ec8e6500563f9a161c5711fcd095e2028f9701ca018c04d8e651efe006c03385711f22102476284071f3e1bec67e843504ae424c0f782c3246e0f0c70f443580c62d743508f0b08b6020c476440781ca0d1c2034409806212d45e3440780ce15c4135856308b6003466d8fa31bee228a202c0e5079a3e740018f7f01ca018c7688e650036091c47d885104060be473b88e7008619ec654856308b61a3c3a587390f5e3b3c7189114879b33e403140e581ca3e521dbc59d1f3d0ed63d38f9e875f010c179c2f31f210bbe00188fb1cee014c42888e70a662a647bb40e581ca3e84177806685e714ec01182ff174a2ff2072c0031efe0ed401183af1f46039473282f31f3e0edc7ce88fb1cee21444738e2104fa10247cb8aa908c210121dbc06304ba0eda179c00300ce073c1e688fb21ea3e744288f7705f2101c01380630076019c0c285130cf610ac1798533029e05c403a8d028857000c5698ca7053e0c542718e2709762642072cf7f076a019c0728f9f084210247cb44219a5e107e87a83448813167403140e580060ebc7d180670046073c47d8e7721ea226c42888e71c4209f41a28f9701ca11ac87f84058d1a046624e8118868b15c45c340e58006018c0218f9d0cea019c47d88511eee39ac5ef8ea1125a0ebc7d181cf10021ed4388802301ca0c5471387450ace15a41a2916f065e24e425d845b1bc21b44545805881cb000c750892d039e2004388802300c6446414f8f9109c612ec716839508b6159c02d80b3168e03921dac067076a3e84177c53b05dd0ed611a8063075e3e8c1da8e65007610145b88f9e880b000c03380630f6a073c7508e6b21ea24b45ef83cd1f3a1014203cf9716123ce2202c23515a6329c14f8315115d0f36001806300ce20fc18a8e270ace15c41dd8f96876b0ebc7d18235048e3e741da8f9f076f1a8422d80630cea019c5208f9700861e9a1dac06705c2000c0e790f500c6389c5c38315194e3e5a1d7c06700c62b5c0068f970a661e6a0bdc311218609ac03a817a875308d486b439f8ae60c7c36242d78ae60c7c5ad4107891609aa060c2ff043d018e0318f8900ce030416b8f91020e3e5c62b85331e7235748cd88c505f241c47a38d8286db14cc4ac42d78182018c7c480671efe3e4479c82d71f3a12cc5248fa110b636ac13590f51f2e116c66d42d780ce122c625853323360bfc1358fa085a342fc66d40c19f12018c06080371f220c8416b4107806e2abc08342958ae211a485f8bd882f700dc2b1830913b9041e01b829502f6336a060c0031cca3dfc00d8f890476019c03180351f220c846ab885b10a62164400882321961fac47388751a42428c17c82ff1f42158c135845b148e33ac02d8f9702ca11dc0a78f9d161a18e434685751c0a0b4404784fd0a361854060810682cf15c4717406382ce3e547c480671f220db4014839f1f2e018c7d0853b0529018e0338f891f2a059c1b6839f1f2e15c40148f910642061428982950a660c44632814f00c642a4199858513a90e7e0148b4900cd083e001832117761fac17c885b149a083a1b6cf7f06da3e540118f891f220c840338167030a144c7cb8571004e3ce41998585094a27541d4436d9f2a019c0b38185173507ae0f58f3886170f4c206886d00cd0b160018b7e82cf3e547328f8902ce0b147bf4305864230fa179c06705df16fc170c5751e710ace35a860709710abe2b888e082cf007411d8167044f0c840f2c79d1bd5059e001823b00ce007479c85750652354c6808aa51bd6216c838838b1046432c4798c5902c2357458d851b0c3e059c29c83050ee621ea0e6c46314e9029e8528c9080cf0abc7cd81cd0052) (ReplayFast.packedGroup 6 0x137e19084de8e5b42440f784e719e51c8e87a90cb0e251c761ee88770c6f0bfc31b8ad88e2f23943f64713968a2fac66d47078a66312a381c0230476277c23180ca8df314ec5a246f78af21a5227ac23d09e91a46348912e83cf0c840f346918cd2008c00687a30a661b1c24e8b1f0d6609f43488c0f095d1bbe3d28276844f08ec11346e7810a138a296c0870a591b8e17f82d48dc31b8410246df863e137a36ac2ff0a762522369cf171d0a021c34e41138226139c59542d9810e0b62367c3dd1d611b1e0438bda8d570c840fa469f810a1a1234ec01b047614b62968ba88d2f08f424d469586521332344c0870d0b0f7454a4681807e0252333c3611b69199633490c71241108e15484228cbb155400643bd8b12277a116c3bd04de08b2327ca8322660cc2321c479174238b431490cf0fe50ac602182b1132518f615d8d95246e44d470f4637942a12ba319c32305a518ae02182f318be313c28186290b3a1392311c32307a518562b88f668c2300fc56e460b9b0e34ba303c6fb0d69180e3a682470d1d17f617f82d2833f067c5bd45f1803e0ed22f1c2ff0036121c40145df913a2e622e4c2ff05d1071601681c48b8b0f7443b42e9887e111443a88510fb901a64b482b907ae0ba403480148b8731ec4c9424b84ba092a2d8c70b196916b619184fc8b572e9420345a3896a47522cfc40b08d916466e388510889162683b84048aef010404a456b80722b722b4c3dd1571157602086628a8f0c7c033454185fe14ec486453fa0fe10d2296c3dd10b514a66d680071139149e2028b6d0869079618f81e48007000c4c745258006287a290c0031c99147e0018e088a1f000c612450780063b5a280c0031bcd073e00181ce8453000c11444ff80061f5a27ec00317750636001818c89eb000c4e244ef800631720c8c0030321138e0018c4489c3000c4e944df800618da26cc0031c4507d600181f489ab000c71344d380062d32268c003186913360018ec28997000c54f44b980063b02257c0031d75128e00185208937000c6e843f980060fe2248c00309c502ce00180b28913000c29244878006134223ac0030fbd11ce00187da88af000c3f1444f80061f9a222c00311f510fe0018ea0886b000c73b4419800639aa203c0030ccd101600188f287bb000c3f540078006001a1edc00316ad0206001808087a7000c5eb43cd800642ba1dbc26300ed0ed60018a58872316cc2a6434788b609aa0bac89f02ea229a0adc85102b50c2e0b2880100b501fe23b86610aa201fc6278d49084d0bce8af90bd0d3a320a170c551197a33fc20e8cd885bb12d41ee829316fa02ec35d42d580063c22168c6a119022b8a14bc0030f41099e17f8dd484a71c345fc425184ce0b72126c27d0d42230c693421d9926250a0f5c0030b11079e8358219053e08d491b81a50f661d2c3a241b38a261c240068db50a660d840f3417d86520b120b3c23d058904fe37d87870f06431491b40e5852645045be406784760b12031c06700c603940be813f0cea19ec33c8f9d1f2e3e7c2b8908f07fa00bc1468ec5026a38ac73287a308d22f6400c8fa105a2227c11a907f17ce2b247ca413f827e05f40728063211e44747cf413f82ce0c540be806300ce06cc60e8b3f1cca3e8409f8f9d03d63e5c2b88f8517b107ae0be816700c61cb4031821d02fa09347b0865717c904fe7c8817d006e0c54031806704a63554891872d1b06003c79c813f1f2e15d440b890b178d06ce7ca81b303d63e840b38067062a3e741708f9483d73e540d9817d00c6019c2898709225e35bc0d78f9717a212542b8858513c506ce0be806300ce0b54327912f1cca42ec7d0853b03663e5c2b886f88367018c14b817c82cf09440be806303d63e5460e8b3f1cca3e847c881671f2e06cc7ce8469128a3ce20d9c25103d63e540b38f9702fa00dc03385711f22018c60e8bc704a6355486d8d83068e003c485813f102d059e0be80630e5a010c126816700c605f41ed804304a21af48c9828d03661eac35a425182fa0394031908f1f3e0f4c4c941eb80ce06140be806303d63e741288f97039214cc29d8fa10e1200cc5e0425183d63e740be806300ce1034653912f046a09447d091511cc907ae0be806300ce0b5432783db225e39947cb81eb1f410bc622d915a82fb0bcc7d0817d1f3a3dfc0338f9109663ce20becf7f02fa018c04d8e6505e63e841e68f9705e23e42179c17d1efe0394031806707223e8c8478f9f1b4a0aec1208ec51e163e4400f808305e60c5418582b11f2e15c461485b910ee1de417b42b1857619e40218ed11e862b4c1588788861748dc6e78d9485e70e447bf82f306163e721c8c17d064b158c006430b81ca018c033908f1f3e43946d282bb13263c2c76291190076007c0418f971cca3ce42348b0085e7018c072817d081619d41e6912f211e3e7c87286fb0576264c37686eb0012218c31784e084af14cc1c8417d80ce3e547bf806302fa0c5412b8fa10a760bcc7cb857114ea07345a28fb108b639944628f9d04ba24a433a81c285e73e8418a806300ce19ec0218edd05e63e74170c2e11f610bce03180430cf6019c185823505e50c2e03180430cf6019c351845b11323e4212bc17d1efe3e5412b8f9700ce15c418a83251f3a0c2c7328027030a3e440e485331e720e445f143af8a66)))) (q (q (ReplayFast.packedGroup 6 0x36c00b802308da1c34024900081b72e6c06d8689201d036e08d811d0236021c386840f02ee06ec23a880f1a96456406d90108237046c00b8023003e006c09d81531e3e3ae472a840b0449054e09d811b05e2054c00d801f1c6e296c727415385e204ec08d815308e23c0c2b9831f0f9a3ca411e87eb957a1b141a38f2c8f9b122c625826b0a662d64796447180463c720a9c13b02a50bc609d8f1882a72e6c790413b8236006c09d8ea505e204ec08d847102a61f343efd04b1eda0c7c3ef47cd891609ac82782ff064241a47b68873103e2aca0a9c01f02a62e6c8238f65157a167e192904882a723e40a984b51de111c6011902e85e304ec80a4225950a02e614984b518fe018405c413b8236167c23887cd02760bc400d81fd044a3a9c11e8a471bba1f8e22d826b1d550896205801b002e37bc38982250f1512a617f82d685e3046c2cf84710f9a04ec00b857103fa146c28b85b30a66312c3f183750bd212a43f382f11c011f9e7b78de31ee51f8e00f8ebf0f660d1c70047df94921f6e5ba8ab28cfb07042b9831f126e058c14f881f04f621cc62d413b8862006c1098571064207f409d85171d5214cc62590530cfa3dc455e8b3f20b11f3608d859f08e2005c7a98e8117d63802238c7c1004611c43e647d78ae63d72238c023003e3ba42f4837500363a446e98dd70ae20c840fe8b450a3614cc2d985bd0b6e12a481a873d147e14dc43984bf20ee24a447184390e8e30643a684708953370453884a88f9b40cc263879f1eb91f0601190028f7f006c00f8e491c722af472547a794b6396a3c1c6bf165607ba0fec8cd10f223148388d5703fa34822cfc59f0236006c00f8023002e1c143c187a70cee2cfc3d983031d0e3a9c3deceab157a39723d9cedf1dee1eb677d8abd1d7d1e9e81f900b1ec607043d0ca490f3b28bc42d47838df223e478285331d02397237cce9b189614cc7408f628b3f046c011801f00361c1437c80170f06167c7438abb1c891e0e109903f0cfa402c11e8b3f1bba410a37cc01b003e008c00b86f90e0b409c5cd8e908df31be464588f9096a391237cceef195e3a6a126c47918fd046e08d824c8dc71a84571840106ba42440f786bf0f7a48da126d0d90d9e40520cec2350499046e08d819d0d550f3e1e780b88d573c640f3caf11e05067608d81e7152e1d94348808708ea2fa4701819c8d232a5480b41f58e3a0c020f3c11b03ea079a156c71d20b1079e53388cd114e2a5c43b82ad0f3a1a44497885b03cd1a4616a84d1806a1c4a16ad01b0df2400a156ca670543229c13fc4c71ae907d60068a67119a14cc5a2419d952e24bc43b885b010e15c430a85bd05a9046e08d819d21b207d4791827f0d0a3cc213fc40d21b2031c1818f331e361b8c72a41f5833a436408d81f50d0a412a0fac2130542436480684a30e3a227482482ad001a127425a853313ce40a20cec19d023605dc0fa8b7d12860d8414f8f211e523c641818e5315622fc4796885910ea09fa0fac21303ea32d47904303881a05120cec11b033a021c6f8887716fa1a241b090a3202d06760ce8213054332d40fac29316fa250c6d0813f0f060b1c38286b4833b021c6f88877201632545be411b85423c9c150819d0f0e05dc81e811b1dc20c8427e83dd05b20bfc43b86911e01046e3c3830309a20f740fa885b0d561e8433b8ce71aae084c11d811a8f430a9482f46ab952a407a268c67305e61bec80a86ab20990c0e20581770e1236d46e180c706c20f740fa8877214640820fac4d103ea0c8480f42a1833a1e1c1508eb706063bba348c7091b6a370c1b090a31dc50c0e6f8887710b605dc76f87a10e7a1e9c77d42a185423c644308f02854306743c3869109de21dc42d81770eca1e843d387a509de21dc42d82a10e7a0c0682a82a5847a355a150c4ef10b6001c6df8dbb2036405c11e888b088a143c15282a111ca0c0418187ec8f4f1c246da8dc306c21e9485190188f4b13448aa90168f43102c47c8673018e0bcc37d878b0d3a1e7680c873d20b11e2e743873d1d551e2622d80588d2313bc34846c79aae402a348c87702ee402c39e90a320860d842b0c7091b69128620680c6833b0674774819d1e3a06743c384ef10ee05dc801827f0e3a40d2237c6a114e62b8a0cec19d1dea3b7c0708ebe833b1e243c3819d1e4e13bc43b901508de127e82786931ed911be20686911b86412c268904c833b1e243c3819d1e320e3e0708f0284ff1c2464a8db4833b113c863847320fe0f7449187650f421b1c6d6849d093e12840ce879d0f9a2c6c13f85190c1e163417f8dbb11c623ac60c8953071e1d2c23784d111ca0ed2237c45b202e11bc571869d2031067620681770d2200343c587a31b86158458f86b3033a17623d0c5330a7600343ced01b076303847b942d5864245546ab90a31a421d2411b83b084ff113c8638b1b0b1a0f74491884f095e0b54390827f246622a23c5c40d0d22370c4f591f90f462c7c35983c30f8e0676325819c8f131e243c5903c85ab0b542c7846e8f171e1c22790c70a3214cc29d800d20851e262d9878707ba21dc80587890e7a410a3c4cc9523f11e1e0438c1a8f03103477b80c71df51dae18f84cc8ed30084696475d80420ed23aad18708e51d4617f865a8e9f08ec6f54741863e15cc5f0473f9446390239ac31f03e9) (q (ReplayFast.packedGroup 6 0xb1c2f3812d01b6018c33280e91e4d199606d806308160dfc3e48c0d053e09f4190857120d62d5442c8f2d0c1f19948974215825a183c16385e70816036c031832106fe1f24606829f04fa2d5410a894b1e69085611e91530429183e09685e7058e102c79088f9018e394c1338f2c860333d481e41bb87ba21dc1908bef07ba216c6ab81bb060208f411d8dab1d4d179e163812d01b6018c78e8c711e521d940748f27181a09f43e4829f0bce3c84781831f0ae621fc3a08b53214e18747c145e79a36345c3b2840d1736031c7298f2d16f214ec2c6c2f1109d104e0da8412858f0b1c06d84f387d6018a209c5d51a8a2c1467788f4879700b447a9173074616cc1e585191e4a14cc4b842f19136432c4f38dad0a2e0bc428c43a38fe232fc47a4389837e104a1c3cc7120610bc630785e70b1a13cc2e342c7825a036c03182c701d231c477a82db1dde04ec75f42db8f022e6c17f8e45043e3afa163c12d09de3ac209dc31f027504b606d8063025a007c76f82a586fe1f2447a91730ba620f2096c12d01b6018c78c901707d62a542778ede849b00343d18a4b0d6507d63d1870906fe1f241c4878f0f8e1c243d183a2825b036c031812d01d303a46a2412d9e3204b406d8063202a1f240fa82bf181a0fac5768edf08de020c22d857111d907d63e48c0d05b60dfc2188213058e45841e581a1036a079e76f8083013a3d4a09dc573094904b606d806320161f24606829f04fa2e6c08bcc7d1d0d036e06d8125022e04b406d40e5896a250c14980e517f21b6435b412d827604b40f38f27015e3ca478c823d1e060c7c2b987ea83cf07d43ef81f500461b1c33e800b1ede08f40fe8d5721d21c4a096c13b025a0a940f38f26827704ec00d82f1049a3c840578f291ca636ac7818abd1e590936011801b070e093434481c10d561bdc33b87a11d4e339c81846f7a0a640cc7548abd1b564162355c79d03751a267b88f631ede19dc11e8d890ded0e1e825903d205e3a946d58f6d157a413a126c2a90036007c011824d063e07042ba887e849b3d8c7ae8ebf049a3972178cf1903eb405c5978f53047a07040ecca6d1aa504ee09681d902763c0c52d878683b3021c1ee885b03b20bc40dd86771b1207d2178c68920a5076604383dd10b61e92096cf190d12405a08bc0db024a036c0968116836314cc0a0412d825a02bc79386ab00363c647298c4b1e0614cc512412d8362006c011800f0016076480a902f1d4a122c6258f6d04d604b418f904f00fa1a4c11a923e83b306c400d80230862004c0bb8213070e1b1c1788def0ce21be40e08573063e16141998937162e0a7c0ec46f99ee6151439e42f18df2008c363801b1ee20bc475446f9898e0aa43b846c78cfa3d721c3d0031d0e3d4c178cc4b038214cc55f41b1810e0f7443b885b036239ec80a41b1810e001c00982f1030a2334453800b0e26400a08bc0db001e002c36981171e3a198c79041178da6003c0058087022e08ec243885b0362198c36341b19aae400a08bc6d3001e002c3e6801f022e198c37c903c822f1b4c009800f1d22409c8018ee909020e1c1dd8673022e18a42728def206a06c411a8ddc8f9b021c007800b07ba21dc3e686631d36402c2458f6304d61a4c82147cd9d22409c80183bb0ace1dac7ae46d3830a40f42f790148d2f1d3471744ad8e1a08e6231801b000e23b444e811b8ace230410d40db8472008c06d811b0e1a012478e423981b612b408d416d9aa60ca42bc8a3d04721d240b1816d106230f2256cf031e320c7c32e89191e5911c62bc879082773c0c79486971e31036e08d870d0092046c06d813b004611c4218840f042639040228a8488e304ec06d811b0e1a11c4024801b00463a547418e5b03820c7c5248abd10b63a644118c2d14d511c6011801b0e1a012408e8e8e882b3a6c7488e4507d3154c1f484ad070504ee06d8087023604ec20a847108ea41c4369823b09361ff400388a70e061c343e64471810e11d483887fd000e229c386804908e208ec381849b1eb911c6043847520e2103c2388def0e3a3aaa238d1551d51105609d80db082a1f6c04384708fb7021c369c47520e23a9c5248e5c882b04ec04380db02361054238c47520e208ec6ab4415810e047423a90710e1a103c6a591551d3d04ee06d811b082a11c4043847520e21ff400388a70e1a103c0248e870d3a1c0c09d4415810e11d4838811b01b61054369823b0d12354c7ab46d38236036c20a808708ea41c4745823d04320ca472c44158e1a04742078d4b08291a4608e900a88e3021c23a8e8703a2405a0f6c70d03d91056369901082a71fbc43c8e7a81b7036c08d870d02a6008c34884710e1a1f3418f84150fb6212220ac70d082a40c23e6c0491eb91bde6ee8f728d23011c024870488e3011c38680490e0a3d7418f840f13322acc819881f1bde21cc5f7903482a7036c043815308e20a96043847520e21bdc1528f6e88e311d48388b9b0375054e06d811b081e054c178c087089e21d417886f71ee20c846f78bef1ee50bc6043847520e245520a9c087089e21d40a98f630b6228a469042259ee2292482941bb854a40fa0a9c08708ea41c45b5876b0ace0eec65d904081b7046c38680db0046012480140db8236036c04383dd0d221c342078f53156a352c80c413b9a96402206dc11b081e) (ReplayFast.packedGroup 6 0x66e82182ff1baa3a6c625853323363d8a002c185206a0bfc39e8ddd1baa21cc11a8e910336409c0028f5c833719cc4a88481033505b603880db018e2cbc3b283a511fa402c80d800b058615c47a98329000a23143898b451146229c87a8537104224b43f78c530e92311c366816c82eb04941d3410791ae0692063c0c700e20f240ba870900160c8456690f5075e041c113855107aa050419b848306ed089e752801b044d0ebe0ba807106421df413e83c9075e04948178ea500461d3a1d7c17500e20c8456683c901b60494817802307ba2ba40428177075d031e0388013018e0f24092903c879305d403880131bde0f2419281850e22375c6e990330ae20c8456690f52196336c21d8b450a3613b42c984c322d50f260c28013018e0c94813417580e205d459743a78da640ba0bac07107920e9c0ba8e8700161c8c629448d80363a1a1e4c107074f01c41d2c185200505d6038817505b723f4805417580e2061481386731b1101c628880db02ea045c0388c0d04fa1f2414f80e902ee1d941d282db006a0c84835885b10b243d486588750e26127a16dcc7d1d563a447528cc5198214ec17f802305b50e9628880db02ea045c03887c9053e0e9401a86c703661d4482143a581b605d408b807101d20e942a0903c874b144406d8175022e303413e87c9053e31f475581b31d223a6c29d8017001219cc5d288770f15045e3e482bd06fe0f24396407181b605d42888071181a09f43e4829f022d01c660687c906fe0a8c33683c909ce01c41d383a50f2617343cc43c9804e00e4131816f0a7a01dc247848d01c606840d481b7079114f601382630efd14460ba80db06fe47fc0fa44f19472078a1d6c3251ee50c1e8658b4485b7163410241b399c6420c74d417581b606cc0ba82db0e1a012406d8175002e06cc16d840f20f6006c0118e410f4e3a0a16dc01b003e008c16d83931c8e2aec74442db9dd61b64749417582ea33d406d8175072606cc113d015044e3a920bac0db09e205d4207900305463a4411d865d1bba40d20bac4f105b6018c06d870d023610c41d68e870d9e0214722802d1cba0c7c1db877d060e2ec208dcc5302ea226c08d44f1836640bc06d82db0366018c05f8dff1bf61444752823b08c6314c0ba90f51002226c1ee888313be016c02c821b166e13c430b85970bda38ec50982cb18f9144680a86cf010a0ebe36c8ef4833b001c44e84af033a143a16dc1b305b60ebc288902f023a409a288c0630a7a103406385108a8310340638ea504ce413a29ece9b18a62aec4418eee875f036c0d98b9b075a40f216dc1b30d22405212bc017124a3a3a0d9c1b3075e036c16d840b0046005c00d801f0df241ec72e81fd064215c45a282570e250b6e011801b003e3ba436c8e90838b48e409f91fe836707141d7806301b60b6c0d983930a230c841dbc77d04fa2d546f5823b1d550e4e2058a5685b7036c16d80850d8e1e7216dc0db0d8e102c52b8780838b0b6c1d7806301b60edc0e28e910d560214774894303660a7c3a89034838b1d9433380850c321dc440280850ee20714439887710e241c444d909d11d21bd46608cc51d560bfc2a08b310a7a1c845a185bd0b6e11741c98510838b0bd456c82f9038a3aaa3b8ce451df60bfc11d8912838b08ec23181c518a5199e2898df1109e216c43b87a118a60bd456c82f90ee23aaa1dbc3af00c60b6c06d878f010a00e41db8af11d7d186628987090cce144c00687710a660be417a8b4310ee09f444d8619163d1e3e5788df1109e216c43b87a10e3a1e3c7b947a186c209e413d827d053e3dea3c7c51305ea0be43b8c7090f4636d4399837b0eb61cb2370c2ff0dc10b6e1d7806301b61dc43c782db0f3b2aec77742db835a0b6a3c7c0850f1e1c743558eaa8f1f021425087818d563a6a3b8c7711736409a16dc67f05b63bba3b8c3af17361cfe03180e11ec51be64928e9b204e15ac77743af81b60ebc37bc023003e006c2efd0031dbe15ac74343af80c6036c7a983af2006102c1518e870476251c51643af9ea6177c8058573075e021476f81751d0e1b6601c83b786ea00b4086811302de0eda1d7cf53000e233456d83af2035177e02085de8d8f010465546ab9be2314a0bac175170d0ebe2b883af1441177e04a9003081a19cc0638b9b150a406c7438edf15de257486385de825b0dd45388a5081b7036c031812302591a260418eee8cfb008c00f8eea8bcf020c77442c7847a0c7c162412d81b6018c152812d042a07b600f8eb6825b036c03182150bce04b416381ed042a036c031867d054a007c00b8ef70f9208f414f82171d7e1ecc42c831f0ae6158c0f1467d842a036c03182a50036007c28cceef173639120f6c215025a036c03181ed0a32179a332ccf51de9179e00f82a501d23bd228cc3eb003e1d946788ced0f920a7c0fe83210ae21dc45a2851b1f160f2e25f84c50b26419a163c215003e008c06d806307d63ba20f6c3cb058e085400d801f01b6018c28c85e703da0a9472345e781d23a7228cc215003e036c03188f9054a33d477843cb858e04b410a801b003e005c06d806303fa179c1e586731e0a14cc28b85191aba159c2d98d6b1c710f2e721837f0f920f2c60645e7989623e42998d5d054a3af2163c215003e008c06d8063058e0fac77342c780460a9439f4215842a))) (q (ReplayFast.packedGroup 6 0x443a14cd089080d040e14c8ac281eb0eec6cb81031cae002407a86a115c611441ae826506be28741f78549029d040e2e884d70a5611440818a4b19a1046e64c811a870f12ac2134377a3e62ddc65c8c5085df091c23582ee86db2ef4203435b853e020219bc32309990c5e32484e48603170c5b842f385fe1402172c03319390af62b384cc854b13ac26741178246045a12bc1230549092e2a8841c844f0d6c41d421d8042219205cc025017107fe33982f283fb048c4b841c78c4226f20bdc17b18c9013e207804e837f28cc72041b7824645ca0d9c01d21fd06c628e858083371654551400583f20012055c021015505fe0928afc8237049c08d4175886a24d40f540f38a4603ca07ac47b08fe03d2079c1270ce615ec2be8bed036e28740f8870101e505b61ee81ce822719cc207866f021320bc02186730e16044c3f4824b081e049c00a81090afa17443b7863122fa14aa08dcda30b9614ba06dc0430cf6036a084c12703e2172c08441138ebe325c12d8ca6821306dc5f64103836a068c1b38a4e81eb07c409385cb0a5618145f640f38dda2a1c37440db98be313c2be829b219e1394281810305e502b60218c99024e11dc62f8c4f0afa346450e84270b9610f2035c677081a36c426d8d3b0582010437680f504ee143403580ad05c9031e0028fd1018e3cfc19081850aea048c0318acf02a6208c865893102c2357428d88110e8e179458c875310e6319c0844071800a06147e08acf21ea432c4ca807122fd031e0028fb880f3103c09282a2800b05b408d801b003e008c03c80c7000a036c079840f02ea33d40894175824a03ce00d801f004603cc77f8b13063e05d4830869310e641c410e417580460c9481c416d81b6031c03c811b0046007c00d816d02ea103c1518cf51d2105d6011801f003604940b6d02f03362c3c55e8325209d05761868a648237036c0ae8005018e412c386840f00f204940b682a31d4e046c67a903082db103c81f8041002a0c843be827d1bd608ec0138ea681d3048c074415d81b605740b6817f02ea1c342078a910546229c72e811b17b232847ae417582fe05b40ae80db1ec606b407481751d7d05fe0ae80c71ed905b60ae80c7161d057630d807980f204940b6407981b61bdc0ae816d00f20af40bf870d20062a5487a8ca117b105fe0ae817f0bbe036a0aec17f02da01e40ae80da8227044c776419ba05e3bd42b58ea481e73bfc81c856b1d5d01e60b680db01e6005c0118cf500f103ce06d900b01e605fe0b682bd01d205d634f806282db031c80a415d8e1a103c76f811b23ce3a1a089d1e71d29031e0638185000a036c0b68113063e05d42b98acd21ea208c86589a1132a05740b1816122fe146c30e845b0b3613b429985e5028240c46eb8abd22d105d60b680db000a031c089831f017e1d940ba823d14922b3c3be885310b2432c13e909d10ea07fc17b82fd0aea34040ec851b0c3e061c61c417581b60014063816d02260614818903f0246018c2ba886103fa145c00d853318ae3a9a089c185001e3dbc5868f5d02ee05d400f801b1cba3afc1ba810d02260f94443829f111621646f683ac82eb0c847d2416d818e003c06d82bd047a05b400f848d1ea62cb40bb81751dbe0dd4086811307ca05bc44383df053e116c44590e9132905d60c290031ea6354c805885b06da315a0b6c2bd1ea62a54638894700c5031e06d80c7072605b40bf819b047a06c400d8174836305b40bf80db033608f4063839318e2018c5788e5d08d2291a0cdc17f01b6031c1c9816d000a3a9c00d8c5321ea3dbc18f8995068e0eda0bfc0db018e0e4c0bf8017003606ca0bfc0db000a05b4063817f012a010430d8f6282ff15dc81f41759cba0c7c2b98abd0fc61b12063c17f018e008c00b816d000a05d4818417f81b6031c00d801f004605b412b8b9b1dce296c7ad41759eba0c7c2b98a4910b6216486584f0818f05b40028175018e409c1c3806315e23d72063c00502ea40c406d81ad17363ba40638e9082eb1d940cd81b1047a290c2308a95152205d429c90f51136240c222843702fe1a3427586c1094e22dc35441b1833605b40028f6f01b6001405f8765063e03842b9877d00c609f41bf87c916a647fc14f82fd20a61d0443f8e69214d066e06d81b1035a05b40cd8c710e7d06c60cd81b10a3211ac629889b038e2cc4299800d1df506c60cd8175952a31c40ba419b800a036c81f81b1000a176c0028e031c0e1d94629888305e214cc29d800d20a905b606d819b07263d4c002816d082202fc6dd8dbf044e405a0b6c08b02d9066e3e080db057a1a146388063010a066c0df42bd800a405a113cedf0bbe00c418b8925201506fe76f81ad201506c60d68ef68337400c52185330a76003480d41838ae2182a0bac88300c505b671f8005202e3b7c0638e8681e706b476f40c798e2018c04286aa80f32494800407188b606c2002c07101b6031c0b68005001e002c190817511fa0c04566877d21ea208c0c18579027a041451e81630976116c0b281bf01ae03e40798079057a01f4131872c83070c843be827d1ee62d5400f8bbf0cc905d61908005001e05d4566877d21ea208c574827d033615e409e8163097606fc07c829f188e429c42c818310ea30a463080232069066e59387d51ee500160058321000a23f40cd87231599) (q (ReplayFast.packedGroup 6 0x1df4794827d0b622d54796410982123cfc040810902be049c0bc81391e96049c1908b9b028505e62ce808082bf04240318087046e057c1b781791e9606461ee8877214505e6040806302be0dbc08482370086264c15d8b71062a0d3c11a82f710e24274100827d04ea44dc198415f821202040a88f748227213c43b820104e60bda084c0810212005c0bc859d002e0c8c08980270285044e7f28017005a009c76c8e7d010611d438e87fd1ff208742d88ff48213042409380810226057c0bcc59d1f5a0c7c2718083177e3b320afcfc108fe00740af41138212049c040840d02260c7c09c9179007a050e33b840d0afe0eda089c109024e020409c8127081a16741918015007a044c0418ed90bd20e947fc8b5504fa1fd2089c323089e1c747fc855502f229aa084c0810a26018c0848fc102263eb40a18fd906d611fc00e8afb02bf0c0c739414382a20202089c1511fb211b40218fc10a26103423f90bb15f6328a084c08100c610c4089810906d6008c00d81250e090426002808702120f743b588770ace1a4c535905c822704940318143024a044a0a1c36f010e112c09cc43108f5044e0408113008605447fd411382120c8c04383dd10ee19dc2668bef0ace210c39d870b20b904260118151206d02060848f19010204247a9408985521a9c06440818212406408480890016005c7dc80811fbe0854280901c8103022400b81091f72400c0408063022640740e7840d07ba002c0048a8517fd044e0058d450baa36642be8142810319ec6dd8dbf0016002400b8087038212e423a847307ba2274407881f213a073c80e870d12c6159c266808102be0c541938319097613242608ca7046638b411a829f08b601b4287820101aa2cdc20d8e87071603fc2f685971121042608981091e55044e0848fd502123dc408480890016005c0898ff7042a416c27884d68227022408480170272416c236806306460fdc089918f20a606bc385905905fe31845aa887104fa23a469286b482730c8c15e410982123c3c0848f0302120224191813908aa3c5479786a700ce009c72941398272147479741398cf61cea084c08903223cfc00b832302123eb416c806301d204e2084c3230016005c15e8fd90d4e11b426a842b00c6159c11a8963065e1c2c084845b1fae08a47e942bd8016005c38680e912c60af403141918112002c00b8191042a133c1a0c3411ee9133e0c88089002e002c10a82130a32127c267450d86de12220c8c1911e9619ec04480170a1a1a9c2158435046a4274101840d0afe28a2286c0891eea03a40318087002e1c74269cad71ee50646044800b002e064419184db1ff603a4031808702ad0646044850d0322018c269851d8d4e005c311842b088a0d8411a8b6889a7005c81b811320ae06bc385905d05fe1c743a6808317aa3bf40128eac8323022400b84d30ace06441ca450d80161c344b185670afa134c0318d990baa050e0a18bec89a7005c19b446d810e0dbc225436b810e0dbc269435b946e11120c8c3f709760d6a044c125011104e624f8fd881130644044847f02723f547dc8ecd1e1e3eb404182a909c23cfa09cc191027214342368f0308da064409c836a88db02240c88139081a146478a8f2f1e560c7c353806708da394a28cc47f09af146428e8ef90106135a28ec6a7088a0ed43f7808316d63b6228ccffb20b61cd477e4089832204e40448fd51f723c3c7d68fd90a23127c79f4089832204e4044850d9fbe407480c8f191ea6140619484fe8113064409c80891e060dae7ba8f4b1ee20d0619084fe846f008c7ae40898116064409c843108f6140478a8d1b1a2e3cbc795831f0d4e0b4c1e983b5058a0dbc1b58089046e0d02280c1390322133c278c32309b62efc7fb44db8d4e135427f82d30ace0bfc5358ff889af0ed435384e31fed133e52d8ffa894f3fec82d869d1d59127e18f84fe88f7008c00d87048897171469a43f3897211121dccf751f4e0dbc2e484891bea3dca0c8c12507e504e6092819108fe04e423d80e900c61e1c23f815788aa0f7442d83b90896159c0ab43b99f723eb45b58fd482af0f7443b82151fbe29ac6308ff882730644074870d12c615ec33d80430272127c58183b90aaa0cac0ab87ab1266052224fc0430cf638c45cd911288ff2bfc774801f1f810646092819088ab3c540028f0e88273cfc0028f4a832311541f9847f0826064223fcf15042a3c3a0c8c06308aa0fcc23d844b0ace31dc2d98805032111ee79f82151e9508967fb9019044a3f52225c4cd08960c8c7ef4081899a2dbc0404455881a0fcc22880051f8200740a28e7288a33eb40118fe4889700147ea8f3f05521f3a21ecf1d00463c3a18bd1fb062e458a213c70d024a04e458e855316ee2e5c0bf8b030af6482c1f6911287d304941f44383808619ec1918d8f1bf90dde33d80431ca21c34092855306ee0e0a20ecfa9003e3b521f7c36107a50f866f48b8281db0b1407682d287ab0f54011801d1cd90f567da801b1d0508262a991f30fe207f44a782088793339c3df43af8cee00f423c8e5108aa0f8450e40038646000a1d6c02919390bae01b828d1676435c35a82eb1c490e9e29f841a80ff1c2c33b807f04a1054633b873a80ff19cc03f411b8afa00b469886fd036a00f422583b902a101fe03f86611ca2046a1d2c40d0e16) (ReplayFast.packedGroup 6 0x3f9433d817700061034218912f009a40dc1b790371fca1224125c59d206507767a589d11e7d06f67f289d11f8106be7ea806b1e1d06061518f0e81db0a8c79440bb8006405405d8ed119ce3fcc33b8321209a03b43539051000a30fc7e840ed80063b447f98321005606040768fd08303001488283cc8177000c80a803d081a40bc2f780bb0302000c2ce8ff300460014828806b21b204220c0ca811fa1044e4c98b7105760c5411a83dd022502ee001902f202a413405d847d090206047f981af20a200147e8802921ae0a34017869905661ada0d7c6a704d906060019015081a19ec4e88fd1004606043539051225e0df482790d905fe16b47b6418193a2000c7e880230bde05dc222806909723c9a05dc003209a405481785ef007a103413986a720a2328c77a802101763fcc0028fd10052435c12582350a5a3c9a05dc003202a05dc33d89d1065e38b40d78ad706fa3f44314904f0536077427290cf05fe176428185050d6e1acc0de91b5225602ec0c0427380064054136c0030bde00f420684071946220c77a406d8ade3412034c40d20f600f433d83d70fca01a403683b3065d0946206824b8ade300211bc0030a2908a62ba8ce0841308d408941c39d52058e3538eac82af3f4c7dc8c791ce504de01180211d8d0476730844e8007000c020840d02ae04747dc8163000a04dc001811d00d6019e80c8f53203a3a1c19486a700cd058e08e800312ea3f7a08ec2090386058c08e800300d608da104c1c30006058c339804104963d2a0e1c16304123124191811d0ce6000c0358041081a15fc0a9877d0f6e24c4222827d169637ac11a83b7077612042b381c2841308240b18229000601ac4ba811d0429092e15c864f0fc908de7d384de82c708dc190800300d6058c020840d02a61df413e828d088a2d2c3db86391bd608ec09b8ea6846f000c4ba8f4b0006058c035832312ea085411483ef222108a60018975088a21e41148ff918c23eb2114c70b14d615542b3822586460b4c5c583f8842b3fdc3538ffa84131034001804102ad06ee092809482c7000c020840d12ea058c0dd8157082506ee002832101d21df40dd8063177e0a347668aff0dcd06ee190877d000a0a340c8ccf51f81058e001897502c63d2c00189750082103419181371cfa06447d6856f2151064600e8ff5048e207417f865d1ff1058e00189751fca10a401a83e9084d055e09290a8828b02141da41438f6a247a08dc02107e504261b7819081b7021c03140a7881a39740a28ebe80070b9400140818eea1d1203fc0430cf60c5c1ca4003810209b40538f0f01023ca400184551e2a036c03f8f031e5a2af478c40db814e000c22a8f2f1e1e3ca478a823d1e561a9c22287ef1aa63c0a001c0a7010219ec1288f2d1e52000c056c59d1e55000e0538f0302ae3cbc21586a7046a000c78c40a7810209b406d8fd3015a02047dc832102123f6408d8fd70e9a13fc7ea867702a624c422287470e8a159c3ba8ba12146029c739411b8a262bec10a410999ea020206dc08104da02b4002808101b601fc08487e71ea50426002807f0cee0ca408d8ba10212405c80d8e8705ce3b92084c10900c6001403f83290cee050c00b82090791046e002807f0ace046c80b87912035046e002807f0212018c19486770862046c0dd808302860ebc3d9411b824e046c1e44109800a01fc07983290cee04242b38ba102c6123409c41638382021c1b78391106d04260e08329000a01fc34a81630036007c41087b310b20ebc4248ea681b702b4040800501b6018c093821502123d4c1a08f70842b09442a88cbd049615ec2be8443070e07c2084c0f30a0240648298abd20b103ce0029057203a2af482e40db800a084c06d8f531ee23dd419084da81b7070406d85670892021c00282131742129c079850100363aa206dc3290426330c0b182a91042216411240ad821202047dc8fad0cf6010c72881571e7e085406d8c110cc602b42b38017066e018a10acfd30cf609447eb8fd91f723cfc191859d1faa1ed4353850682af0ddc0404109810209b408480e90102055c10a8fdf1fee3fec7fa807f1e963fe419182ff0e9a3184169887310e224a447487450ece347210ac127010219ec021859d1da2094456e90191d52416477c80830bc5055e08480e902ae3f7c7fd8f4b0646136a0abc12703c202020a8c0831df90426040826d024a055c03180870102042417081510b3a3f7c7fd8ff51e963fe41b781c106461d340f588370eda1bfa0a8c087010240647fb90590cf6010c76885e31d5104260a8810882af020413681250d7a018c040810905c2055c7ef8ffb1ff2057e353815e82af021c040867b00863b44440829f02ae40740bcce87090e073a0abc0430cf61af40ab83b9003639720abc0430cf6021c19183831b1e0bfc23a801b1d550426043808102120ddc0ab415f86de07aa0abc1570825042620884310036007c214841481eb40cc26a903681e7021c1ee885b039e3fdc194884920a50206084808102f23f7c7a98fb9000a400c011815f024e19dc2068215202e16c46a580f301e908561948023081a08f45488849120624c4429857f20360c3c38a803d1d0d057e7a98fb91fbe3c640318139810e0f7442d86950652354c2b388490476405c1dd8e868213042421e8f0f02f23c54781831f1f4a))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c8d84387835621321c1cbb3169d0b8632581da8323020c0b641818aa60b8484a41459faa01c40a28191081e0e0c0c0800f0f6d060600e801701d2103c1c58fb900c63eb4739907b070e06021c1c071024a0e0a1c8c6cb123d0e0e0a2819107063ee21c3c3a50f3e3cfa1c1c07101d20e1c7d68abb0706138c79f438781d2018c1c38f0f074a021c6db84611e8a3f4a1c3c0e90e1a0d2415c8fd304ee118403182931d9a0e0c4ae8b9d0ed1051603881251f7201c42078191070e0e2c0a284111fb21144288843c871742ec01d8ca315fd0e1e0388125070d0e0e1c18062870f3ee40a2838712860a7c7ec83a509210e1e0a283871fb23c3c0808fac870f05140c88071070e1a9c1d285251fa610142489077053e277c4ad8e72870f103c7898ed3098e0e1c3e98e78870f020c6c941459f7205147ec420f8af22d1a0c8c0710322083a1b5c40721ea0b9c21b42e3825e0de415c827707ea0b8c198822a841f3ee47ec820f074a29a479f420f9f72051679f83350af20d845a3812f1262054c7d6407180e23f5208bce67072101c60388117030a3f4208bcfd1022e083c1d28071028a1f8479f420f822e2d2c10741179fa23ee40388f3f0ae60384031836b0f920a7c1bf812f1f5a0c7c7db8f8b1fa6118c08b8e7286d701c479f80e100c62d2c6178573071600fc15c83a9097622947ec8fd303a60e1c63a8330828b14cc29d800d1fad01c67ea8fb91f8205147e8836b1e7e0c8c2a282f706c246747eb8a3f074a04bc0388fac875f031c6b2436b9fa2048c0318d8d06d63f621c9c32315650d0600c8ecc85b300c425a8c7f05260f3c4a142bd8ca219242eb418781060b620a2cf3f06823f447e085730eca0c8c1d484c3097a0e946be8d79072605147398fad02a61f6445388cd126221cc4ca82bd22fe146c3a38d350b3224dc0c3906687532fec55b88c7030e0d841c88062874b131c787439197f60e2455b414585720e4c30881f70f92005c0a2806286833f4421885850ae60c8c1a08333071636340858c0287170ccc2b98fd9070f0c8c21885850f6a0cd4605836114ed0d061a08f0f025e0d8419a8fd88683131c5348fd8828b15c41a083491ce63b347e9808502890d061c383411e1d0e1e18b8f0e8707021476643778b820dae1b7865e8683020c76643358af2050a195c46106310c9e00e84630633101483b84391a9a0e9a080d15502020aca18bc4c717090c1629d83a6836306c42c3862d03450bae53e80dd036d0b860fe835710d10b6600c80fd171211d20a2c01902890af62b88d6908750ace2638422852b090c14a4273919a1c4a136c6bf1f89094676591e71ce108de14f8f8a841f3c3c79f84c70131077626380871b6d074600c83b4837b0744202416b850a09da0a2c46911d904e61a385630036091c34785210e96059439c87af1d9d046e02680628213344435b40f3993e303206bc01b048e11ac5bd81b300b21a340b5886707b102ee3398349094218aa053c71d1ff901b6091806280d3427469b404d8246025201ec3230aea113c8378a20805300a45118062805300f40348fb90052094478c4029807a00a40348fb9017611e42168533009a3f7c7408f5280d300f40268fdf005200ac23c80bb0006001480e8e1900d219dc8ad90190a661a9c751406999ce00a2026ced1005100f60268003017600a447c803d04a200ac206907b08f205042998069216a09ac07987e680d33f4c85a80c71fb100f60268029005623e423c80bb007a339c8ad86770a6601a40368b4b1ec21cbc175406d817600a423c88f9009a00ac8ad853300d201b429982131e1e3a04209406998fe001419090b50212007c77e403d8052013401584790176339c8ad86770a6601a405d8029009a00ac23c915b0a66339c33b86690fe600f42df8ea30ace16cc22990cf0c5e1e541b083cc80d3111475187ef0b823cbc8aa905a809b00a401588f908f202ec01e840d009a0944035907b01ae05047688ce71f5a19a4139907300d2029c7fc404d805200ac47c8479017600f40268ff519ce456c3f986690cee09cc299907300d23fe45e18f4a814f3fd42598f4a80d318042ab83350f4613dc22986210655013633d859d0c8500a605d804d2006061401e840d19463b7c01080691f7200a41288f19014e3f7c4ae88cd113a046c80c8677173244c480d411b875214b2053c04d00d227447dc4069809a00f405d9003030a10346518edf004201a47ef8005203a029c353901900d63c6409c8f52814f061426582a31e3101a60268069014e406c56b901d0d4e376a053c069009a02ec8018185046e405c33d803d081a328c76f80211af6062c6ed4069809a05dc0fc80bb2006061411b80691e3200f42068ca302363b7a026c04d014e0512084c0051e5e3bf427a9056814f02ec07080030bde084c02380a70042021408484130052083a084c1091ee9051602680bb028a0c147e041458642001481b836f0c26428c2b38873077641c44249030809b013405d81bd01c20772026c145009a09b405d829b81c23d2a136c40d0cf602ec136912f01c216747d3426d817609d41d8404d809a3f920a2c0bb04da03840a281dc84eb19ec40c427382ee000c33d8f871a9e14347fd414584da008c05d80e1000617bc0238145014d09b67f281bd009b013481a80bb046e40c42598f5c809b) (q (ReplayFast.packedGroup 6 0x38412ac06304ae3bba052c22f014a2e6c1708353066a2e6c00f87650106095423a80070ffa23342ce83f7053e0d74250807f0ace358c15c80e10a36018c2d9837f03510ae6752821d05710d760418007008619ec70b8e13209e3aac82c80e1175a061c26084c90a7214d425d85c717e90b861708353808619ec78e8e910106178c56b903485c30b8419acf2704ea2b5c79642e18106095426942b9a09e1284825426f8b3a3aa212ac0430cf609d42f18ea4814b3d8c813801f04aa3c8400f808308ae202c8858083207a3a6c07080fd00c61f24606837f053e09f406a8387014909560138f21207a020c01e422f8e1a012412a80031e42409c0438023045d09560748062845f3d8c00185ad066e0bfc2b3860c825f1bac6e786ec816700fc289812f165e02cc097803f1e8a3ee480b800320161c3420782410572406413b827d00920a8c8018e87064e247436091f6825f00fc059870d025e03a415c827b12860954031827706c209f40928003081e245400b86e11df6410c0428049054640d411c8eaa825f00fc0018241012d02ce01f8125048200fc001812f20163ee480e840f20321a9c15c837d122a09dc33a801704fa405c7a981cf086a15e487a909d09aa02cc8788200825f090401f8003081e025c15c837d122a04bc13b867507620d8413e822f1f4e09bc353904120a615e40cf864d1d5109be822905b118e15e41c8422f881e245400b826e831319e439d4097828a3f2201fc975007d01ce00f801b1c8900fe039824106920ae43e4809700e200fc4a1818904aa19f419a8f93203e40348028ee1010a2cf42bc876883130ae44a18241012e01c413b827d025e0d841a99015209e1b8400f8ef4812b008c1ae403f8482025c03880730572062413b827d025e0dec1a4803f122a005c3968255045e025419a901f201a4084802902308c21d34013849505c23a245db86c923ed0cd615c827704fa04bc1b086e1209d0b8680f8e89123a403204bc073012e0b8419a83b3830a409a19ac2b9031209dc13e812f06c2245400b82551f92402c370904285c301cc15c8097128609dc13e812f06c20c947e4904320161b8400f8eee8243007c00d8e42812f0ae4039812f06f61cb4117837d0cd20d841a48571066a0614090900305c2430418a83b905ee21cc494809685c30ae41208145128609dc13e812f06c20d240df83b704ab0ae4097837b0e5a08bc1be86690771048603982b90f920cd40318241028a04bc1bd872d12860e6401f83b302420954860835117ee116c170801f1dbd0b8676f8f53010a2c02090c2b90f92250c097837b007e221c09082e1082d0ece03982b9025e0dec39683610776430418a83b287770ae42b88241028a250c13b827d025e0d841a48325076e007c00d854515b2392a19ac0730ae21a0415c83bb04820514097837b0e5a08bc1be866907720cd21ddc189122a0a8c15c801704820514097837b0e5a08bc1be866904ee09f41b08349076e0ee618685f2876f1b8482a819f1d550ece2a282f686ef1d244948404828315cc20385bf21ea05021aec01b1d250d4e1928072866b400c80d8a75039a1184743895b202d025e81a80972061074e00d8df0829b008c00d8e90812f15c4408407392ea074c80a81d3048201c40398097029a41441b7824101e209bc222802310f234d4593426f857200fc097827706c209f41ae407383a640541a9814d06de05dc0e9824101e201c415c803f06ee0df433a812f073207ac1c083e507ce11341e0826f12d201cc1359049066a418a1bbc1d3161e025a1a9c1d320a10b8e2f7902e845712d48d441d392ea074c04b81850456409c1208097030a40cc35384071eba432c09185731b72146a115c1d3012e061481b41d383a64114120809720821a9c7b18123111a19520e9c14d03a6407412090190d4e3d220e9c14d03a60dbc2e08faf04820ddc7b841d3812e3dd409783610a8a34d20a6c06d012d05062998c870281025e04b8189122a0ec41be41438aea135204bc2b907ee0624151803f1512013422382b90482025c03880f106fa19d409782e304ee0e64090836106f2064c13e81ef087e10d40a68875213a14cc100823504560c5417b900d06a64012078d11720a101c60388fca812f25d404b81890545025e01f818915120ae41208143009a03c4090867503a604bc1718399032607bc0a68533012e40448098b731ea1025e0a283b31dc640248128571012d0ece80183530d4e3d644958e8c86a7014c0f990e282870624151803f15120ae412081430242074c09782e307320d840c981ef029a14cc1a98de51ed10d4e120879b1bca3e9a0a1c189054607dc0168017057200fc02680f10cea04bc171827707320d841bc827d03de050c0908193029a14cc1a9835d0d4e41121aec43507a6427418a88270401053638c822b1ada0d440a643538d7a1e6c3538fa720ae241481b4121857222944b485050241050e35e80711f9e3cf45c0814284b307542eb4233804e38c48ca825917ee22b42d38bf281e300fc1198855078e03c2117c35d06a608aa07cc57506463982078c03f01f203c451a822e87630ae401f8675025e0e641c083e507ce11341e088408753385430a43a5821a009403b438b88c604121c4c46108c63a9a090c03f01e228d40908c6f045504762ba811d0712286a1c1c3290aea) (ReplayFast.packedGroup 6 0x40da0e3c63720b9015e0218057038d08a6384826b0ac63c443d1863a838f0fc438e81c70cba41620e3c71d07e2071c104d04d206603847b841c787e2299c453905904d6116c66d904c80af015c021419b813a3dca02bc3170ace299c44e871d00ae06ec5cb8a6b0a663aac0c8c21b2069015e38e81dd08b6299c45380570322118c13f8ea4832340bc263809d1eb901b613f904e80af00d4135915b1ee6413c29988c88087015c7e480571f7200a403681b3005216740cd80570086071c02681bf1faa3c3c0c88ecc838f066c00180571fa23c3c13a806315963cfa0cdc05700da3f62077c02d0335015e02b80ef2015066e0fe87b90fe103be02b80ef1e410576016856304d61fc40ae81fc8303049c372417f8e1615540bf4113836a00b4330818081df01b402b819b208a00ec07783f120822df41b08f630d4e188a077c03b1dde007c041811320821a9c0778eee8373213c43b81a8833701b402b9045033606ce0168d0b05262df43fa81b912a9066e74d801b0336213c43b81a91d363bbc041801b02da41020d4c679057642c413d827d06c220a4100419b8d120f720c3c35f0e71050e191814282f30fd42f54139857642c413d827d06c21b8207ec6a706b502b62d7849880af02b402b8f18815b015c001901500ae02b407e8043081a04e40c28a848273015c01482d9200504860148e8681fb00a46ed8bff02f102b6036901d00af01b402b80ad1e5e03543538405125206a478140d580063c9a05dc46b1002226c02c80910365015e05d80570242000c0e38043000617bc206859d150a3be402180030bde008c041848701863dc407083230896047403140c380460aec4c98b71062a082202bc06d00ae02ec06180d50d4e008c2158445046a096c42884a31c422f3c03140d58006414402180030bde008c33f867b081a386c70e8a851dfa020c07e8487000e115c4278877125e2eb488587dd0a7214d41da83f7053e03540c3861d097613043658395111e159c8a6819b0e85030e0148138817702ec12580bb005201b406141a98aea2d1a02bc0290176000c036805705c6412c8178ea520a206a40e3c59d209906a60218003081a1a9c2038801150a087477a4057805202ec03680570496048400185ef008610342ce802320a611ac1238a85014a3be20b1c24701490486014826e80af010c001840d018617bc09c81630242000c2f78043081a2a140118ced00ad058e5b18023010611cc3fd821d20ad04e600185ef0086008c2068163150a101c066c4ef1c89030e021840d1d22006c81b86a7076a021c2f38a8900c5015e35380430cf61ed40e7842b08320ed41748801104608d45ef82fb05fa015c25d80c50f1238b202bc6d70da2033406182ab059a381402b805910563cda08ec36102390486353808317b9029604180a481df020c2f840bb808632ac014800300da03bc75280bb05624132077c06d005203bc05d802901de0484041859d05b23be2090c0430036121c427867b10ee1f7417c85e30b3a121c48090530272416205dc043017604820c5c6a705b23bf2090c01b008619ec2f18487109e21dc3ee82f9076a121c48086a720ae04e482e411b85b201ca077c26f00863ab4026806306de170424440bb810e046a058c03110b9029607e875480ff14ec178406d814a402c03f80a500da000c8018185202902be74481851d0501b60528f19014a3ee403f88fd014a19ec009912f07f63b44036848d015d01fe052900b014a02c478c8003202a167403f84a1005202ec031837f0f92010c33d8121072a47ec0778a9310f902ee043802907aa02ec0038567113a0cbc22d8fb920362ccc801407f95ae01fa05dc087000e233428b901b0a76400a03fc029008619ec05d80630f920dfc2ce807f0243000c6b181a9038e2b842c18659152502ee7dc802907aa167405740b1814a3ee478c859d081a010c01480b1017619ec59f80af023502c65428e3e815f021c014901720363a1c80c848703160ed2052c0a5015e3f24005800315ea3f04787867b002644bc0018fd111fa003c02680631fae3f4c1148f3e815f02940588125015e0ecc81e40b1814a02c467a80af013640f481f8121064a410a090c4b31ec502c605280af1e420b64090801305c2020c0588675225e0ae2170c2d91ddd02c61fd8d0b05c2002c0588813093a09f41ed8e9a85c3020c15cc71d208507862ba8336815f004c00580030cf62bd489781e1005202bc0a68353206a1c74774808709e50786009867b225e000c47e8ed103c23c9c15c808305b23bd20f0c01311fa19ec89781e11e523cb42598f0283c319ec76888fd002644bc007804d00c6078400d80870e3a11d47b9881f038238120f0ceab1d4e12cc72e40a5814a3f2478781e100063f44014840d00862a140df8ecd0106001c466889d008619ec7e08b9915ae3f5a13ac3411ce5095659f867903e908be33a8210814b02940f08275014a08bc179837d05e609541ae82e084ab021c12a42e185e60b8416c8ef086fb0b6475a435d85b2048219ac679167d0bce2058b351ddd09d605281e104e90ae6825904f05e63a9213ac0a5045e09d400f82b905c300d401e8f628573020c79042759e46020c00f871d0b3d029611780a5057210340218a8505c23ba42068043150a09d456b8efa85c310340218a851de90ae6813903d1ec6))) (q (ReplayFast.packedGroup 6 0x472c24b8a2a8317103c21890331d523be4231822f1a1615fc4a18293092a414c6648221147505d6385818f0472013c819405780ae06e487a8f4d0875015e058817503163aa4117805720a5062e6db822f031e0e24234903082eb3d346d340f9962a1c2c20780f9098e416c33c866e81f31c2c0588b1501f23ab4117805720ad03e6093903704723ab2058c70b024e103c65e85510cc202c42b38d9901f2369c08b808308ea41dc21c822f0cde063c33c846920a5045e1f88ef881f33bf404183f1062e416a07ac27f1ee101fe0218055001201fc07a81b921ea30a404180f91b4a3bd207cc2bb1a5610c42c285711aea03440678b0a81eb03d407c8ea5209a131c20390f5018610dc1a3902e81f303d407f80f8822740cc3eb8da681ff290420383b508c643d4041827f1df240cc01882c281f33aa426380991cb903d638880f1038615c407f80831f4e0c8c07a8185068a045c45180cf01f103d608982d901e904e63538ef882273ba40c58ef881ff15c447685b9062e2e14510846708c611942f28e0b1c1e13148b440fd8ef234d202bc083048e11a402b843704fa227c451882d04f21fec84e88e710ea0ce41b080591b7a1a3417b81e901fe0bf43e8828122920c74444407f80aa00243e482bb03e9015e48e8b7b048e11a4062893a80ab015c02a80091e5a03a479782ff02723cac353817480af015c03f871d0106002402a80e9027206cc77c40f3824e103c08990ac80ff015c38e80830086015400480e900fe03cc0f5840706c22df410240f38d4e06cc77e407f80aa00240748043098e062c1b5405780aa00240218eab01d2417402b905905760fc40dc90b104f6226c243827d06c2020c5a18efb05f21fc408985330321015e7558043098e1a9c2029077018610dc173903480ab010c02a80fd008600240cd805700fe40bc7528139209a03c42c480c280ff01fc15881cd02723aa203fc2ff00fe213c43b87f680ff43d413f405782ee1d94079824905620ae444d805700fd092687a84c7049240bc0618ea48493226c87a876502ee268403f80571eb901fe7488cc5198201fa0cdc19b07d60aaa0cdc21303360bfc1378c29000e12bc28784fd10ee03cc44e82cf06762b641d5838504960ac412482b982724132124c1cd04910ac609c903284933a446628cc115920922125c47520ee131c21b83b50d4e092a137c0830bce39140e68ef481e70bfc42780f2840b131c87a83dd086e020c2f384631c8903f616c826f0086002410282ff02721c740418efd01fa3be2102c2ff0f92303438e82bb04fa020c77c82051dea131c42590771ae909be16c826e8557413c82e8f730ae6369c82c81b91036432c8bf853301dd09be021819ba09e3bec0418c290372066c12dc4c720b1047e041871c8013002408f8e3f05b20f52129d01b202a015c801416382c63b7a104d0150e3e3d4a08fc0630012047c78c41c78cf2094a08fc0090086071c08f825b010e299c453870b1d0e400c104901907f608e212dca67114e405474383452005047e12d866107e2047c80c425b810e10c480a825b22b20cd41d4425ba02a299c4538d74838f010c00481c704b609bc04384731d0e406c80c900305560c3c156c63d202d0aae1fd84ac84df299c453820984123a1a12dc1c70012010c53389031d0e096c80d901904de405c0c4863c84df11a4301425b831a010a0e3c0090086071c80a8a67119a0b5210ec5731ea508260619002838f002480a804314ce229c46684d08357091c10e87291a45058e2348162831f013c754411f810e077408f8316831b0b9c0ee40c3898e277a02bc53b043500260618063031a015c021818f00120154535813102fe18842ff865d0bb901567968e5300aa3c0a0d4cd131e59063e0c68057031e3cac15d90b1103609ec13e83610dc23cb40d481c7045106a6007800904d6158c19a91d50702242c1f28a650295063e0c680431e06063c78e80e11e4d063e781818f1e5a09ac22d86bd05b20c943c383b5160203c20c7c71d05b21e1a0c6c06304b6015c0048043010e113c41a81a904de29ac098817f0ace16cc0d5818d031e0d8413d8279045e0aec13e8e5f033e3de20d4c04304b606a454b81b9041106a6031825b008606a4689826e8353010c12d826f04d6116c54b8877109e06a482684a3114e336a137ca9710ee213c04381a90559096e02b804304b6018c04384a3062e159c38e826f14d6111400786a720ba40d42568eaa84df128c45384c704fe40bc4ef8ea484b7018c0ee845b04d6321404383170e3a15c4827422987ba06e20e3c1c721b1015e02b80c38236053202bc06300ae1e1c06181cf881e1a0a061c057010e1e1c86c82d9038d015e0218057018605b40e741d3809e3caa0e7c36f089e21d417b831513263caa061c36f1852299c43b88a705ee2b6418a89930186416475481cf209a29ac6898567170e40ca0e7cacb1ee1030e61481ce80af015c79780570086030c09281bb0e1a394c11c8f1c8187030c79381c7871e3c72061c2291ca63c9c79681d305fe213c43b87dd1b7a19d479440578086015c0e380c304b6013c82d425ba0b6417475686790bc5030e614825b20b6030c81b425b94ce229c12d826b08b6336c828425b985221dc427905d05fe1f7418086751d66371c83241c783ba116c6148877038e09ac125cead08c6) (q (ReplayFast.packedGroup 6 0x43d406dd0cb0d71034601884b516fa0a4c21780fb0d7618141cd87b0818b15643ab81f0812b025400480c51f723eb401a855322b6116c0a988a7020a3cfa062c09501363ee479f8321018a033e5df847e818b0c842bc84a481531bec5be82931a7e24f204dc0091f5901562518054812b000c7e4407f8986171a034c03b2089010e3c38062807b01a4101403b8d4e4102004c0091f72002478780430012051415d803d07e200ec13d8e7306c2118c79f806d8af2250469a4055913a229c683403d801200f47e0404f9fa23f5c7e98f3f17862fac4a2403d808600240a28055009e00f40218009028a01b433c807f23e501b602780430012051433c82bb0c7a342c40d827b07020f94116404f807a010c00481c7028900f616c803d001209d201ec0091d9a020c23a844f20ee431c0048fd109a2010a004c04f007a10f4004840b007601b4341804f03da00f2036c04f007a005c02181ed1e4e12d491e404f809e00f40119003019e0024027803d003e010c76f9015081602a480c8f531a6614cc2d1404f8012100c01e8009008601b40278023205e008c01d903707e2008c089406d807a013c23f8da5008600f4027847f004640bc81980f3098e15c44518c1510ea14cc0068c1f2069013e004809b0816013c0548108809f002401d804d008600f400f801700c63bd407c882507263afa01ec0cf007a3c64004803b07e20314036803d009e002402180d11e4e02c404a867504ba20fc01383150076113421f82e907a6431c17c836104f20e8c4ec8e31066102560c280b1007610c42228851012a19ac119882d04fa080411a8231089a0cc2068c03d1e4e01b40218009007a0314606827d03ea3cb417f853b16aa27c418a8461107e3ca2062c03d1e3201b401e8063071e3c9a058cf2f0d4e3caa036c04f1e3a00f6067800900760fc401e8043086245840369015018a02c40b140c581323d4a058c1f5181a0fac13e8bff095e0274514406d807a010c027800900c6021c2189161200601b441f8315010e11d440f820880db36dc2309016807b033c004805501620024021806d0cd619d40978007114e00f482691ad209501b6013843107fe00ec036808700c62bb4091809501b60c542c281170ae227d426380c501a203fc4bc89cb036a1b6c0b78816822f10c42c2904d1eda131c2bc89f480db00ec614884f10ee200c40a82f900da001c44e88a717ba00f482680f1235a07d438487a30ac2412c39b827112b500f60138185022e00f47b84117800e0a82036c25b000e229c0368d7520c502c6021804f0162045a097c087012a018a08bc007114e40bc079c27f206502c604385e700c640bc81980b11eb9036e01d8f54819f100c004409582461f4a027c095009e3c62054c3fb1669013e00480cf009d015e00380f8809f0254004803b0086015c0548679009e06244c98b71057608d409786f30136018c80d80871852240434590168153015c04a804300c610c48b0808705ce36da02bc057012a010c06d90152032087418b409580ae002404a80f3015202547958063035233d40af8f2e8153002401d83f1012a0024079804301b6026c6898063076a2a5c43b884f022e41647078e0b20a60bfc56c8bef048a02a4101836906c60cec38b4117831a018a079c40b030102560798009012a369404d8109a0e612d40844095812a3c9c04a80090056010c03187871e0623245f58b0082130a4c08440ff8106045a04ac09501e70024067c03b00990256004803b07e2010c004809b01b630a4491802b012a018c825904d03ba116c135915b209e14cc17f8bca812b010c00480db000e00ac07c40578012015601d83f08013015400d8e5300aa006c7438055002e002402b8127012a06fc0da817f02f2030e14987f4812b002402b805501e601ca02bc05500ae06fc6d2804300ae0154011801b001202540df8e9707c202c62638d3317f6268429985b311461fc447a887523a1015e08d805580aa3c6402b804300aa02c40618e872006013c80d84630312369476f81ab0559030e00480b100ae010c02a84311d0e400c23191592032030c39290f50a6636640b184068163015c021805501623a1c801901508c636945ff8b011ea502c602b805500863a1c058900308424052058c0432006118c0588163086200348ac85330e4902c6218915913be227c83f825280af015c689804300aa015c07f80cf1d0e0b6431e80b0819f03fc0b180cf1d0d058e80c86a7203903fe2188335001a456480a853314b903e64538272819f03fc80a407fa1620aec357827b0dd6472c1bc8fee80af002402b804300aa2c74743901d05b22ffc03f90b104fa18f47a990170af2067a02bc0550012010c02b901d05b22ffc03f86790e1e2fe2058c163202d01fe0b6901880af405484c843107d645640f3405580aa01fc3858009024e015c0218e531a263c742318b1506323cbc35381d280ff02c403f80570086394c7938f2b1e3a107c0dc407f8162033c02b804300fe394c7938f1d08c6101c87a89951e05033e02a80090d7a07d2058c00900ae015405891a9006a158c0918f2b057642c4114827b04fa1ac41b08b4305f2061c0a740b180ae010c058800904aa0152058c07f006a0b0c793407f8d4e3cba02bc05500fe002402180f90162049c02b84bb098e05d404180d1018a033c0c58d2b0576) (ReplayFast.packedGroup 6 0xec0028031006a15747e4403d8076001401e8fff1f7100f601d80050816084c01e856304d601140a287a3148900f601e803b000a00d47ff8145038a013a022c709008a158c0bd8762808b158c1358c6506221a6a01ec03b000a3ffc018403b9ffe00ec2a98125000600d42058065007a00c483d809523e612ac8ad84990c9216842d7854d120e052c0cc91ff012d00f601d800300ca344c2a98125006a102c022907b012a47cc255915b007a019c24c86a70c9216842d780a50a9a241c0a5819923fd011601a803b0aa6456c8f984ab012a000c6898065024a084c1998073018202240a381f1008a1684026890681130c84044808f02ce3ca482b810120a5030680d901708e23d4a047c0350076154c8ad845b1a2602240588fa71332414c4a2905881130c8401a803b0aa6456c22d80490cd2023c2a685d10c4e02240318f2f15363dd2047c567046e1d82044c2230ba218943788bcd00c501ce0d9903e80cb00ec0328003031a00ec2a98c4b1a2600f403386a703160292033c43f088a21d40ad878a80cb00ec00185531896084c02281ba807b3ab480e826720b900ee7ff803d0ac60194079803b01e2405414b8ea518963db4163904a807709ac22d8563006a022403380731896023c01d80c1047a0e7c7d384450b463afc00f8a9081833dbc82b86a7030d023e7a98163030e402a039c067011209ac22d8072807741147b1803b058e40fa039c0730d4e290480581431ec501ce0d5904480cf0224135845b0ac600d46d58f05018208f4033808f0d4e11143f78a4900e5023e7ba8ead063e006c2d18ceb1bd6126c0478efc8183415c80b8ea71ede1a9c2a3408984d6116c2b19019018241040668c4b1ee2022482940cda0824064135845b02ea3aa2060d0190ac600d46d58f051d52414c00d861b1ee102262b9831f122d00f603280f3006a102c01e80f1209a413c8288f6d087e21d43498b2f052e3a9483d85011e4d00f601a840b007a00a40608089019a41ec091806301aa1a9c2e080db2036410c1b791c281b7050421f89e120150356014905d203a411455e81910e0e415a066c0cd0d4e10fc43a80d50d26127c79640d5a016458404c40cd9c3a386c80e818f1e5e411418f80ff10ed0226060840b1f4e3dd47a98f73011241ec0f5836f1619030601490591ee2406482082ff157a0b5c383905281133e9c7ba8f030112101411e90771ede23e407a8f62807b029401e80c10d4e10fc43a82971d0e1a4c75540c1a0ba40740608eac807b3e9c5148e5d0476006c01e40a5a0b23dc475480c1203101ce14b8e5c80cb03cc03980db0ac609ac22d8065209608f47b68e63207a01ac33b8ce701aa3a942d180a51de9019606d826b08b601cc0798065047a03342b8811b0d89033601a80f301b6158c135845b00e6019408f823d019a36ac8058f63149215d4680817d10b61dcc6c340cd806a03cc06d856304d6116c0398065023e084c199823d235209a40d4811b019a042c03185c116cd046e19083291ea50336035823d04d6116c2b18035009a057408d819f152a0594400805b0199047e11e901d1eea0c845238a490aea0764822885900d6078c79781c11b8901962b1803520ae405c1908f6f0aea184c031812303c62164032821904763a9a06dc07301e6036c82587cb209d036e07980db037e06e408f801f01a21eb476f411f806a102c08f8a95058247fc83d90f52196048c6b386850d72018c0428ebe837306e400d8469152a2a4487a8445132a28a41a540cd819a394a0dfc1bf005206ca0dfc1b300d606e400d811e83731ef4743411f81a2047a0d9d04320162af47b1411f823e1a1430d81af97fe3c6208fcf531ee63c0c08f8ebe81b703cc039803520aa405c0d7903f1ede1a4c439887720ee036a0d7d01705fe00a4753821f1edd01961358563006a0134032819f82462bb40a7830d033709b435f8df2818b0de468f816f03dd01ce07980350336158c1358f051896116c039903d1d4a08ec7318f6c80e7066c0798563189609ac22d803523523c140d48483012a062c37d82d9018a01cc0ce829f057e067c7298e450106015a0cfcc7d033e09f409186b51b6609e20d5d01d02ea3ab20d4ce9b201608ec00d83211aae216c42c880110ea016c69081650efa0be4184419f8476006c32d821705f2216c185814e833b3654317923683371c3c91c4191a03a3dd4254905c81a72afc06986c2831f417480e86931ee905d611d8a46818b00d406240f39fa200d40ba8fc901e63ee20c6c09703170b040c541759fb200c405f8041009a018c0ba81af07063cfa0c5c095006a365491b84dd10c6152c1034189808246220c3c405087e431c83b86b8830309ec141817986f207ba07dc40b01f5029600c80a480e701cc13a417580063f420b6c63507c104de09b841c82bf1c2c16e413b80720e92097c02d03f9045e0598008807f00fc004411380460672084c1e91c7504160f48a128207002422a403180623c3a04dc5e9018500c6018809a81f72a2463f84b5036a02dc08183d0812b12c42af91d480633ee40188fc900523cfc18f8acd177e03ea018c0951fa200247d68fb900622aec23f813b1e7d03e61b98d7080633ee41908153159a03e400b803109de3b3207fc57321ea208c86589a1132a1c7c28b83cb0a3503ee766827509dd03ce79f831f159a)))) (q (q (ReplayFast.packedGroup 6 0x2940548057014e009c01480ab0072267c8ff909104fa0a1c149836106f61e0c09b816f01a603b40c280e5a0f6089c5fb8bf30b4e46ac58140ab814a02a4053806300523fac7fa81031fca04342308087004614a2053c0a51f5a0c9467a80a900c603940528ed9010a03d405580a71fc102ae07280a501ea009c08c80a900c602ac76c4119814a041e0148fea81db3f743708fe881d33f7c3708ff881530fac05287c9058203a4606827d00ae2bb40548c7281a705bc01387090f4644bc19286dd061a1ccc0088a7317e502a601880291fd63f7c76c8103003e020c614871d109e3fe45a08709225e0c9436e87f9046a05bc0088bf2814b0904004408d811a090473e408d801239f203ac075011a39f40028e7280eb01d40148097000a046a046c349001101d600680ed00e9003637d800d1792201c3718293149501d604686710e761bec054809f091e01d406980a480eb01d408340a5804e0e840a78263014902a6013800f002642446a5813f015209ec15a86bf04c605bc568408d8ce21bec4cf82c123fe33cc84882930dda48dc0ce837b027e1dec0f7846f1a961fe43598263091e093404680130c12292c0d288d70295034e2b2860101a50436299853b0239027e01386a115c60b4413082630b52027a076cc4b09162b8c2d482d081a71ea435940cf95ce2a52063c6071c6a349a051c19d0f8648da04ac36505fa0bd203dcbe916a1015e03d803b019e015c33c8fac80af034c02b80cf018e01ec33886790cd2043401a80950ae23fd47fc80ed0e9a41cc08c84b501ea3b6409485b3028e456c2ac85d30146018a0a3c5b308b628642094129806a04a48ad81470f761e343ca879706c21bfc7ef41298a6615643dd878d0f2e1c6c1838922823301ec33c80c701a6015c06791d5186214cc22d8ad50825043603d832500ad03d600f8ed880af19dc33c8feb00f600d406780c700f619c433c866b0cd23eb47fa80ed00ae3b6425a91a901a1015e2b8801f00ae018c6a780a280af007c02b8083158e3c52076c5711cfa1a5c5ec8ff91146313417640cf9ffe01ea063c119007601ee063807b02520b947e090030642033c7d240c780f619c4818407b8ce203b482580f5025219ac338867701da01ec063903d08c208f45218a910a66240c347815d1bf2212a07ac2e501da3f4203dc2e5004630ec8368fcb00623f6c086803923ce11847a0807b046a398a076c67702520b940768fc90cee0614172866b01ea19c40ad83211f4a40fa0adc677201503d601180f481db04a4063857101da11846668bc5113e14cc84e88e702b605762c7823d05f21a3c3a58d0882b703b466688a702520b940a98fb881db19c41728fd30ce204a40118571030a19ac80b8321177e30dc5668ef71d4e13bc07641298cee19e47f581290232031c338867902ba056c0c28ff500c615c40e485330ce219e47fa866915da44c47d682ed1cfa37040cd415d8cf2046414d8fe4825319e47ef41198cf23fca063c679018e3fcc06381190252056e33c8fe4825319c433c812903963fd2094c6791ff1046633c80c70cee3faa069c6770cf23faa063c6770ce20b940698119018e3efc815902d047a2c847ad40c781a640d40698671206219ac338867701a604641728129006215c414a8e6f004e00e48c48f7d0546031c79d8fb51f8e0ca4309412988e2034c7ae411985ca40a47e19039207611c47af40d381a6413c0698677208619c482a82e5023208f47eb4119999a227c473907f213a11841728a471f72008c1008b370d1a09f408c40d381a604a429d815b004608f40ae8461159223dc44b827d11a1057611e8ddd164219dc7a8415b8a76061417286770062072c3e28e7110be20ca094c0d302520b947e884711ed904a633b903c81a7034c338904a81a719dc338903f0ce20abc7538185025214ec2b88c151ede034c79441298cd60a8a03dc02500f601dc0b88129090a02da0a1cb7d05261bbc46e8a7d14dd00ae01581871e9504f617f8d131ff1047e14983d0823707e408b8fdf03f2045c08d8215023e000c0148ff31cfa006c7a58323027a018c0f080e11e2a3f9436383251fea12cc7fc413d981a07d413e8b551ff1047e0fc8117023608547f58ff71e960c8c08f887317de34d47fc836103ea19742b0411f8af241dc4948c41027904760068ff8823707e408b811b1fee000c7f9840d088a10fc43c8f4b0c460c8c63081430aea0d847fc860f1ff5046e0fc811702363fdc0fc8117023a3faa088cf4b1fe63fe41918110823b07e408b844510f210fc4968f4b041e31847fc8ffb0cba3fca08dc1f9022e3fdc0fc81170a26101c865844510f2209428485bf0a3617947a581430c66188c19182fd16320dc2088c1250aaa15e40f141018106121a07fc323023a112a07ac031003a008412840f38c82163a073c1b5005a19340bf40dd81ba04446ce81a281b700ec7da40d58736298a066c16517ed030680381bd1d0502ee77780291c89017e698805f016902ae0428056814b0d640d2408f848602ea033c28900cd02261e88a7d0bc209da039c31f01cd019e12f84e7030209da032cdf303dd013e2318994809b10340c44045888a1fbc10980c9237e169201ec021015611ca01dc03b19ea00ec0028fff006200d42058045007a01041d78014807b00ec0028fff007a3f22022cfff007a) (q (ReplayFast.packedGroup 6 0x1c747fc406987ba21dc02783251a263fec02bcff301fa286a027c03b00ae01a401e804f0476006c03981e5200501ce01e804f047604aa02bc05700d200f4027823b000a006c0f2901c80af01a401e804f0476314c02b836100e61a9c027803d008e4064805806b1e32121c28f8bff0136018a034c04f000a00f400d80471f4e3d740348f6300063db40358c5300ae3c0c7d9806315da0de413683f509de030c75f4069807a118c027823b003634f462990f51002226c4ef8b8700b2016c10d8b370c2e165c27d882b02d20cf41a18aa480af013c13d8279053e09f402b404f85ca3ee41728031007a00ec7e0801d1e7e0c7c2718bbf159a3b3487a889b2196023c7e980691fa2013c7e4804100d619cc65a8b9916961c247eb406985ca00f401d8fc11e7e0c7c56690f500060e2c7e4405798fa00f202ac1391df900f604e80691e96027403480811db22df41b08055042a17a44a1829300ae0eb401e8f15006200a47f58ffb00f63fcc2b983c50812018c7f28aed07a2008c35f80c5093a0c3459c8ff880f7027402b8069075a00f40188fdf01023b645be836100aa08542f48943052601ec78a8125039e02e47f280230896021c0318aed036a29f435f80c500be017403082f9061a1a840a582f51ff23fd42998686810301ec034809d00ae0eb401e8f15006200a47f58fdf003e020c38e844f02220204034809d00ae0eb401e8f15006200a47f5801f01063f7c02a8ffb089e431c23a90770e3a3fe403d821515961ae44648b0100c63f94299846115da048c6e080a51fe90206034809d1e9501ee013805680d301ec04082e500d21af401e803100ae029c13b829f005236fc6dd8f192016405c445885b10a643d484e88e7011a08f40118a4308c2388443580cf17c6162c2f6868d098a12fc475891b1bbd029e1728293014e01ec040803d0062405c0d78684811b00ec801407b85ca01a402a807b011a0294148839d0c0d029635f80aa811b09e413d82910d7d01ee02a82e500d2015c13186a1034a1d6c1f680c70526029c13e8481010200f40188f19201606bc17284af00f628a2040c2e500d2015c02a80a500c62bb4040808d01561afc13181a50eb6031c14980a70d9d02361728069014a018c576803d0062015c04680a716fa0a4c4a185e906c2285c14f8f6f1116216443a80bd05e902360468081810202cc18f80a9128602ea054c0b3063e015402b82e500d200f401880a500c62bb40008081010602a414f82b501763dbc5be806315da08f44458853213a080c05ec2f9018902ee0418ebe8167015402b82e500d200f401880a500c62bb40008081010602a45df8fa51ded02a605586bf04c606943ad80c704fa0a4c6c08efa81030b94034803d00aa02a479480810157028c13d408185ca00f40548f2900aa3cbc03480a500c62bb402b829f0d7e098c0d2832102a643ac3a58931010102a6172803d000200c411e81e51e050296172803d014a1e1c0438293142e3c0a052c6cf02ee0b9401e803100aa005c01180a716fa0a4c5378a17073602f425a8f5c811b0b9401e803109c61a147b74057814a0b9401e80311ca63a1c02b80870151015e74380a505ca00f40188e5300c6015c04180a880af0b9401e8057011a391415a80c281531b3c01d814c814f00ec23f40a59cfa027608b828d026a447402b407f851a38a4883407b8af20362034c05502c6045c02a8215007a01a40a1803b08fe01542718fa680d301a4353811700aa00f4058808302863be2034c11700aa085401e80b120b60aa40a1803b08fe05442708fa6807b045c02a803d00ae08545a58163005201a403d8055013a432c87a80551c36387482d8057007601e481b80f100463e9c4ca917f15e215cc4d0845d08be14e403f851a80f701540b180a521ea01ea052c055013b2b3c7d3407b80aa058c02b802900d201ec11a882300723e9c18f807901e226542b9845b019a058203dc6a700aa00ec819802303ca3e9a01ec2c100aa00f44a1899f04fa47fc08b8fb91dbe3f7c7a9801f0146405c1948638807b0b048ff836100d600f403d8fc91e7e2b3c03990f5046a02747e98d9518861a8204ec07b1e7e01ac01e8acf21ea3f24739803b00f23f045848fd080f70154035803d23fe0d84160809d1ec6397403c8f6d014601ec7b740a3a46e0f0c051409d813a007c01e803b00aa01ac4cf827d05820e648ff8361063e01cc2718fa516aa2d4c11a808505f2018c1bc812304da028c75390550072009c0b788ad0ab62fca04ec03d23fe0d84160808d00f20274567807321ea08f44a182c1013a02ec77b8ef514be365204ec9431d7d00f608b8fad1e9647fc1b0899f04fa0b0402a8ffb12863b6400f86e11cfa00e46cd806b1fd6367c1cc86bd017e009c03c8ff3007a02145a1806305f20de4091826d02de22b40a4853303262c943f0403d8ae62c0446485690b7202742c982f91a9e16d42dd82a509da048c01e9168812f05147e7408d9286391202bc1c300ab0b9402a805700ea02cc08d8fac80eb046c018405780aa001404b80291ce5015603a8055000a39cc002803100f200ec16087c900d6267c0558293075e05bc013803901c901560528075011a02a405380571fca103c092802720f600c438680630052008c7ef8feb1fea015408140aba12235ca02bc057014a3eb202bc0a51fe6) (ReplayFast.packedGroup 6 0x1c746598fac8033006c00c8d5b1f59019e03680671ff101b603185130e123fec6a782c880cf018c02380331fd61c44033836106de3fec0458ff508ee07fc13c86af1861019e003871100c6011c0198feb005239f428980671ff6353c22c8aef01a23b62033c04700663fac0458ff500da3792023cfe5002e00cc7f580291cfa007403380471ff2020c38e404781c2018c0198feb005239f400e8185008e01e407f406780663fac0c281ad00f202aa019c43100ce07e4019406788623eb402bcfeb0ae60c8c02b8ff90e123fec003818307a61ddc1bb4057800e17f2019c0071fd63d2c2b98fad0066015c7fc8b1100cd015e7a58fad00660c8c7f585730e123fec30980630246015a045c0070e122ebc7fc40858cd2339c03c802f1f5a046c03582d8810701e40018ff3030a0c0c01681ad1e2a021c03181b512860a4c4ab4079881a3b6404180851e2a018c0208079067e3eb203cced901063c54035811a801b00a47f5811b001a01ba03ac003006e3faa006c075001a3fca03ac075006e008c207870b00f23c5425c8063024e00f46a58ff4801b00348ff8fdf06c221e469a8f4a801b10c4006407785fe008c03240759ff2008c7ef82ff00cb001c1ad404b800e14fa01bc0071cfa118c21880371fe601d4029853b00ca3fe201bc0071cfa118c00e8d9f1b3600dc0298445080e0ef4025885121ea17b427584390c2e162c4718fdf116a022c7fc82ff0e4e04cc04980768117001c73e8463080e43d47a6843880fb352c08d4077812a39f203ac0751f5900de7d691311ff200dc7f98075800e39f423191311ff20074182406f800e111201bc06f000e1c4473e8463003a3eb401b803318da0e9c02585670a66127429580eb220d01be00380370e1a0c9c73e4047808e39f400e8f15023617a41498f4b0fea0784031406580ca3faa033c2c31fc901960038e7d00ca10847f24065800e09ac22d8a40809b3fcc7f580070055003678a8feb001a020c0438ed900c603e402685330a763fe46e487f11f5a0c34032811a809b001c3cd40479b923eb2006c0471db20034011802f1f59011e003875c806f04940c28ff2804b00448f340019db2021403180831e2a00047f9802500ce39f2000c0071db2020c78a808500c63ffc7f2840f024e300473e80031fd6000401e829918122aa438585330ace127429591110f0a441a012c0071db2021403180831e2a00040128fe5006e3d2c0c3804d1fd50096003846b074e14ec14690c31ff1005601280110029004e0d390850341004601780b9081e029420680b3008e05bc009806f008e0044012807500fa103c2058d1f025e0c342d385f90ac901d603780bd008d004e583806f008e103c009840b02de347c09781b5061a2fb432386490ac901be02383ed07ca01dc05c840f014a018c0858d4f070247fc78a8f4b03ae2eaa023c0b9081e029420680b30bd2103420780a5017201d405980771a9e042c03180250116011c054828f0732373413c8a7900620e6c1cb8a05016a266c4e780b10bee2b1403789e5131a166c1a1809c8167046c06440a980221afc06289a709d2103c0528f1503823d2a03ac0f900ea01962f486bf00c901d607c8075014f07bc08a828514f901d605c837904f602cc03a4077814e00c41ba80b900ee046c2f4816f0f0501de05c80a700620dd405480770f06046a03bc011004a04542008076815302e420780a51e96029c78a840d07ca02a4066806303821614207840d0a122692066c0a704ad02a633681d706ce077c1bf8d5e814f02e420780a5081a03341f280a701523d2c2c2850913aa05bc09d83df1316098c0aa91a5134a347c0ed40cd816605ac09640c9828a3eaa063c0070c7d03161cc827b078207ba061c00718d902fe00382c4817b0d5468f40bb800e032205cc40f014a10342c283330172103c0528333081a02ec7b284930c8a02b205dc007081e10342c280bb1ea23cf4190800507a60b4c7b5843f06c20dbc17c90c70746018a05dc57113aa0c847a940b9800e103c206832913aa15e42ba84df201902ce01284e7051e035413c40b1939e26e40fd89c6815b001c57b40ab800e2f72054c351069e04ea053c35706aa04ea052c66b1ade00fa04ec38d15c9026e00385aa812b001c1b64081806617d203fc007009501ee003840480e7001c21a406d8a6600d47824069800e101a02bc00706461e6c837843e80ab3e64004404f800e0a5a021c0070dbd00f6003832a801b0ed4003c007001a013c00bc2e51f5900360068117051a289c0178043223a3034058808300a9003608b828d144e0ff488e8c9d04ee09e400b82b706c2109403f839d049e082c17c86571a2a15a47a9900b22c226c2003c04f03f2045c7a581f9022e00f400d804f008e001c08d8fdf001a267c03591ff04fa0a4c14883611db20214031837904da015c074830d1fca46a42b1826b006a062c25580ad0611015e8ff836103f2045c027806b1fd600f4231806c801b013c01e80471e2a021c041806301363b62003c069007a07e408b801b009e3f7c7f2811b07ba11d44279077000e00347fc82ff1b8e044c7fa400d809e19740068dc31fe63fd45848fea800f00f400d8007113a11d43fe83dd120221dc42786bd03f2045c0278ffb012a035c7fa867102260bfc7fc821100ad01a601e81f9022e006c0278fdf00d2))) (q (ReplayFast.packedGroup 6 0x13400082e51fa2001e231801d00a60034003823b0a7214d42998463003a030c034806f00fe005c009856d10020f7442887ef09d6032c17c805b00b238840b28091021200846784007801a118c1728fb91e7e2bac567400380024054743900b0ae200e40378069104a1fbc87a843b097602847a94001801a003c0028043081e001c689870b00064074801802300f600040158909202e3a1c6a590190566009478c4003800e000c0218f4d0185000e22d8007002a29ac2aa81310c420034003870b0086000c1908587017e02b43ac8235053e1cc435286ad04ed0056003870b1a260034007804300f641c400a8a6b0aaa159c0288f6e802b11845248f5c800f003c01a801500ee010c01a802708c6116c007800d000a008c00a800720ba4154755803300324162013c043001e00d4011801500f641dc289804d00fe030c21b858b0bda185c27580771c2e384c2a14015801a003c01a806f10a201ec47780432036005411e846101e600da00ac043001e00340028035203a01ec484840f202e00540328f52802b003422d84631d0e009c019801520320acc78c4035801a0234006800f0076003481a806f10f21a4c7ae4007800e0032007c043001a0b940a2803123fe0b04207803500f641c4012800e8087000c00fd00b003701d4006401988b601ec838801f125a006c5ef87b50642372c26a86f30866006201fc04f001b0b9408b800c807b018c0438f18806b19c439d80a28003000401e40338002027a017c001124900ae0008056804b0004151402180021caa00ac00120f50046010808e801f0b940ab400b8ce6026a000c0250a260054006800b0002004418f906b053e31ac0158000801741c403d4001804a061480180250022019c16d800b000200940c28fe30076401a005c0250002003c0058513007e173c80b4001805e19fc01285130016327401f8000805f00940c29003002200940338025030a00bc1728025030a036c01480250a2600ec02780ae805f00ec8004025824a0092015c0350021009680a802500860042012c00d002b15bc01f401396c201ca008c0111eba061458740118016327408b803b1e9500260088009005a03ea008c19700130fac009812f0012180408f4009802604bc008802b06f20dcc68f8009036a00b4091829314fa043c0f78943061a038c2b282bd0345004614980090026347c01681b5002204bc329812301161594188803f061a020c0a140118026347c0978009036a048c0088025194603e402e8379002a022c2b2830d014d005632385f917d9004e0048123002600440128ca3002a05bc12b80f901020172009c293002500ae00488f5036e17e412c401386be00bc009807d001206d4016812314fa0f44606849d00aa250c5be8aed053e0efc2f082df06c207bc0d680df01c6267c54e835702e62a140d187f101260654335866d0b6614cc35187330f2e0114019802b1ab2011c4d9403380e200cc04b404786463f7403c9000808b05b47a58047008a3d3a02ac6510c023542009c009036a00b4091803f03ee0ff4145801512a9002601681b5024634c4009854f0a92002406e80b700aa075425b4055805a06d40918d310026153c2a4800901ba02dc05a81b7034632e413880f680130a4c044803100aa002400985550a92153c2a98533005a34c400181b5024629f41e88015010a017c030849d1a3e07c42e888f503620e5c29883130cd20d644a186a3053e003405d802b047a40c2044c055036a00b4145805f04190206142817880ab0a4c0444009881e048c004805501020a741f387f4810b29f428583d0802700b40178085002606d4097817f05260052049c7f12406347a045c6510c92175c5f6405d836a00b409188f5036e189c2eb86510bf217ec09780b700ba3542042c7f1025e0d5c2078a8901ce03bc895839705d500560918a7d00ba0052041c27704f20dcc35f401381de048c0da87f107c60e5c009407d836a048c669832d06a20d3468f4007800e149a03cc007018101d600384de808b001c022406d800e0a62033c007028101960038c2080af001c1934053800e0e9a028c0070449013600380528093001c04c4047800e014201bc00703e500d600384d88067001c87e402b800e13e200fc007087d006e00384188033001c3684017800e0ef2006c019000e3fcc006870b1fbe3fe41728fad088a21e46308f4a801b00647f9801b002e00647f9800d00e9006e0248fe48033006400082e51f5a00d47f2840b00f900667ef80190036007c031401b806a3f9400082e51f5a046c00d9238803f00d47f2800105ca3eb408d9239003e3f7c01580571e9500ae57686fb0882457c3ad8fbb04c900060038ff5006a3f94222840710a200ac7fc822b003e000476c8e7d1f5a04045bd8f1504fa267c08d402b800e00d47f28ff51fbe00cc7d685911cfa00a40158fea806700cc01acfdf008e0b947d6800d006e3fac2068411023600d46a54047809a14ec0238ff8809b001c7fa82991cfa041c0038ff5185e3d2a023c04722623eb2023c0071fea10447ef800d1cfa1b547fc82ef006b011c7a540339ffe3f92000c22b1fea0004003801f1cfa08ac0e88ed8803f007c0bd8fac803f3f7c00680291fca0134024813d02be3b6400f8064803705dc7ef80671e9500667fc8f4b008e00cc7f580291cfa19b404280350032) (q (ReplayFast.packedGroup 3 0x8c0378a91001247fc160800d000a028c80b40099e32002c01e800917fd002e0068121018e007a003c00f0016001c00f800d05ca00fc018806b005e00b429d840d1f723f547eb8ecd00d201bc04a87ef10f2004400a8fd3002619cc8978fd906ca428a00ac2a7063641aa009c00d05ca3ee46be8d7900de21e4009823f1a41004e03787ef1aad002e01f82e5001e01b4003801f0062010400e800b1fa5003e01f800105ca3f42003c00105ca001c7e8801700f6118c0068007001e012c59b85ed09d608ec00e90770ffa41c421c870300b6016478382190b16185c0ac82cb0026041404880aa802700046a1400f88c6) (ReplayFast.packedGroup 1 0x36003401d9003000e006c7438001202a0014014801f000645840248f52800700340148002800b006c1728fb9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42531 : (runProg 6 (evenMask 217) (s42531,get4 s42531 0) p42531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h59 h69 h74 h75 h85 h89 h101 h114 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s42531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7688 u89 89),(R u1 Z4 1)⟩,⟨(R Z906 u50 50),Z4691,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1658 96),Z5692,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R (R Z6604 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z193,Z3591,Z193,Z193⟩,⟨(R (R Z1119 u21 21) u54 54),Z5001,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1854,Z5857,Z1854,Z1854⟩,⟨Z2645,Z6814,Z2645,Z2645⟩⟩,⟨⟨Z365,Z3799,Z365,Z365⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨(R u112 Z2061 112),(R Z6108 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2872,Z7019,Z2872,Z2872⟩⟩,⟨⟨Z628,Z4043,Z628,Z628⟩,⟨(R Z1515 u89 89),Z5391,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2237 u75 75),Z6374,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3135,Z7404,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R Z7714 u89 89),(R u1 Z42 1)⟩,⟨Z969,Z4751,Z969,Z969⟩,⟨Z1751,Z5714,Z1751,Z1751⟩,⟨(R u112 Z2428 112),Z6632,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z265,Z3644,Z265,Z265⟩,⟨Z1154,Z5066,Z1154,Z1154⟩,⟨Z1942,Z5930,Z1942,Z1942⟩,⟨(R Z2677 u114 114),Z6853,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z405,Z3847,Z405,Z405⟩,⟨(R u59 Z1375 59),Z5259,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨Z2115,Z6144,Z2115,Z2115⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7137 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4212,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),Z5509,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R (R Z6420 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3184 u54 54),(R (R Z7465 u37 37) u101 101),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R (R Z7772 u37 37) u101 101),(R u65 Z127 65)⟩,⟨Z997,Z4839,Z997,Z997⟩,⟨Z1798,Z5750,Z1798,Z1798⟩,⟨(R u48 Z2468 48),Z6721,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z302,Z3686,Z302,Z302⟩,⟨(R u85 Z1190 85),Z5127,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1987,(R (R Z5997 u37 37) u101 101),Z1987,Z1987⟩,⟨Z2790,(R Z6931 u75 75),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z502 74),Z3868,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1424 32),Z5289,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2158 u10 10),(R Z6266 u75 75),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u59 Z3018 59),(R Z7313 u75 75),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨Z735,Z4311,Z735,Z735⟩,⟨(R u96 Z1601 96),Z5563,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2314,Z2314⟩,⟨(R Z3258 u123 123),(R (R Z7523 u37 37) u101 101),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨Z174,Z3510,Z7820,Z174⟩,⟨Z1031,Z4909,Z1031,Z1031⟩,⟨Z1821,Z5816,Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z6780,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z333,Z3756,Z333,Z333⟩,⟨(R u96 Z1236 96),Z5167,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u101 101),Z6046,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2830,(R Z6985 u89 89),Z2830,Z2830⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3977,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5349,Z1466,Z1466⟩,⟨(R u74 Z2181 74),(R (R Z6317 u37 37) u101 101),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3103 u123 123),(R Z7356 u75 75),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z777,Z4536,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2347 u101 101),Z6556,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3320,(R Z7581 u89 89),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z7693 u89 89),(R u65 Z19 65)⟩,⟨Z921,Z4711,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5696,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2389 112),(R (R Z6608 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R Z218 u21 21) u37 37),Z3615,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u85 Z1126 85),Z5046,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1859,Z5864,Z1859,Z1859⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6832 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3820,Z378,Z378⟩,⟨(R u74 Z1347 74),Z5227,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2070 112),Z6118,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z7068,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z638,Z4091,Z638,Z638⟩,⟨(R u32 Z1523 32),Z5404,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2241 u75 75) u123 123),Z6390,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3147,(R (R Z7415 u37 37) u101 101),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,Z7734,(R u65 Z64 65)⟩,⟨Z980,Z4769,Z980,Z980⟩,⟨Z1760,Z5727,Z1760,Z1760⟩,⟨(R u112 Z2432 112),Z6652,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z270,Z3653,Z270,Z270⟩,⟨Z1167,Z5070,Z1167,Z1167⟩,⟨(R Z1950 u54 54),Z5954,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R Z6859 u37 37) u101 101),(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R (R Z2705 u21 21) u37 37) u54 54)⟩⟩,⟨⟨(R u74 Z486 74),Z3852,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u59 Z1380 59),Z5263,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨Z2130,Z6168,Z2130,Z2130⟩,⟨Z2984,(R (R Z7146 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨(R Z670 u69 69),Z4243,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1561 96),Z5529,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6428,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u118 Z3192 118),Z7491,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z152,Z3488,Z7779,Z152⟩,⟨Z1014,Z4854,Z1014,Z1014⟩,⟨Z1808,Z5765,Z1808,Z1808⟩,⟨(R u112 Z2473 112),Z6725,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z309,Z3703,Z309,Z309⟩,⟨(R u32 Z1206 32),Z5138,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1997,Z6002,Z1997,Z1997⟩,⟨Z2797,Z6949,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z506 74),Z3873,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1431 32),Z5303,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2166 74),(R Z6272 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),(R Z7323 u75 75),(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z739,Z4375,Z739,Z739⟩,⟨(R u96 Z1605 96),Z5574,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,(R Z6520 u89 89),Z2327,Z2327⟩,⟨Z3264,(R (R Z7531 u37 37) u101 101),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z179,Z3533,Z179,Z179⟩,⟨Z1038,Z4921,Z1038,Z1038⟩,⟨Z1828,Z5827,Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z343,Z3761,Z343,Z343⟩,⟨(R u96 Z1244 96),Z5182,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2029 u101 101),(R Z6060 u89 89),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2834 u117 117),(R (R Z6993 u37 37) u101 101),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z3989,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1478,Z5359,Z1478,Z1478⟩,⟨(R u59 Z2192 59),Z6328,(R u59 Z2192 59),(R u59 Z2192 59)⟩,⟨Z3108,(R Z7366 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4579,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5662,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,Z7594,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R Z7701 u89 89),(R u65 Z27 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4727,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R (R Z6616 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z251,Z3619,Z251,Z251⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5057,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1865,Z5868,Z1865,Z1865⟩,⟨Z2659,(R (R Z6840 u37 37) u101 101),Z2659,Z2659⟩⟩,⟨⟨Z383,Z3825,Z383,Z383⟩,⟨(R u74 Z1353 74),Z5242,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2076 112),Z6132,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨(R Z644 u9 9),Z4129,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1533 32),Z5414,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R Z6408 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3155 u117 117),(R (R (R Z7436 u37 37) u89 89) u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R (R Z7742 u37 37) u101 101),(R u65 Z68 65)⟩,⟨(R Z986 u81 81),Z4774,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6692,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z289,Z3671,Z289,Z289⟩,⟨(R u85 Z1175 85),Z5083,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u118 Z1967 118),(R Z5968 u75 75),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2780 118),Z6870,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z492 74),Z3857,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z5267,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨Z2135,(R Z6244 u75 75),Z2135,Z2135⟩,⟨(R Z2993 u114 114),Z7152,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z694 u10 10),Z4267,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1576 32),Z5543,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6446,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,Z7497,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z159,Z3496,(R (R Z7802 u37 37) u101 101),Z159⟩,⟨Z1018,Z4879,Z1018,Z1018⟩,⟨Z1812,Z5778,Z1812,Z1812⟩,⟨(R u112 Z2477 112),Z6739,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z316,Z3708,Z316,Z316⟩,⟨(R u32 Z1215 32),Z5143,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,Z6014,Z2002,Z2002⟩,⟨(R Z2808 u51 51),Z6956,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u74 Z510 74),Z3877,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1445 96),Z5309,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,(R Z6292 u75 75),Z2170,Z2170⟩,⟨(R u59 Z3060 59),(R (R Z7344 u75 75) u89 89),(R u59 Z3060 59),(R u59 Z3060 59)⟩⟩,⟨⟨Z749,Z4481,Z749,Z749⟩,⟨(R u32 Z1627 32),Z5586,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2334,Z6536,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7539 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3553,Z185,Z185⟩,⟨(R u85 Z1070 85),Z4929,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1844,Z5837,Z1844,Z1844⟩,⟨(R u113 Z2602 113),Z6797,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3765,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1275 u9 9),Z5186,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2039 48),(R (R Z6071 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2839 u117 117),Z7002,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R u74 Z606 74),Z4013,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1490 u21 21),Z5368,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u59 Z2203 59),(R Z6358 u89 89),(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨Z3115,(R (R (R Z7373 u37 37) u75 75) u101 101),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4625,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5671,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6580,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7604,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3395,(R (R (R Z7708 u37 37) u89 89) u101 101),(R u1 Z36 1)⟩,⟨(R (R Z960 u3 3) u51 51),Z4732,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1735 u50 50),Z5706,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z260,Z3637,Z260,Z260⟩,⟨(R u118 Z1137 118),Z5061,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1869,Z5872,Z1869,Z1869⟩,⟨Z2673,Z6845,Z2673,Z2673⟩⟩,⟨⟨Z400,Z3830,Z400,Z400⟩,⟨(R u59 Z1370 59),Z5253,(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6138 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2965,(R (R (R Z7120 u37 37) u89 89) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z654,Z4171,Z654,Z654⟩,⟨(R u96 Z1547 96),Z5459,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6416,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3179 u54 54),Z7455,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z7748,(R u65 Z115 65)⟩,⟨Z991,Z4787,Z991,Z991⟩,⟨(R (R Z1789 u3 3) u51 51),Z5746,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),(R Z6715 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3679,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1186 85),Z5104,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1972 u101 101),Z5990,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6894,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3862,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1413,Z5280,Z1413,Z1413⟩,⟨Z2141,(R Z6260 u75 75),Z2141,Z2141⟩,⟨(R Z2998 u114 114),(R (R (R Z7299 u37 37) u75 75) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z714 74),Z4296,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1581 32),Z5550,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2305,(R Z6500 u89 89),Z2305,Z2305⟩,⟨Z3235,(R (R (R Z7514 u37 37) u89 89) u101 101),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3503,(R (R Z7812 u37 37) u101 101),(R Z164 u3 3)⟩,⟨Z1023,Z4900,Z1023,Z1023⟩,⟨Z1817,Z5785,Z1817,Z1817⟩,⟨(R u112 Z2481 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3737,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1221 32),Z5147,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6030,Z2021,Z2021⟩,⟨Z2820,(R (R Z6963 u37 37) u101 101),Z2820,Z2820⟩⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,⟨(R u96 Z1452 96),Z5334,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2177 74),(R Z6306 u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3092,(R (R Z7352 u75 75) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R Z772 u75 75),Z4509,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1633 32),Z5637,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2343 u101 101),(R (R Z6540 u37 37) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7545 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z189,Z3561,Z189,Z189⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4946,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1848,Z5851,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6805,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3773,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6078,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2866 u54 54),(R (R Z7012 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z620,Z4028,Z620,Z620⟩,⟨(R u85 Z1506 85),Z5372,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u59 Z2209 59),(R (R Z6369 u37 37) u101 101),(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨Z3125,(R Z7384 u75 75),Z3125,Z3125⟩⟩,⟨⟨Z883,Z4647,Z883,Z883⟩,⟨(R u96 Z1654 96),Z5684,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6600,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R (R Z7609 u37 37) u101 101),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R (R (R Z7689 u37 37) u89 89) u101 101),(R u1 Z7 1)⟩,⟨(R Z907 u50 50),Z4699,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨(R u112 Z2386 112),(R (R Z6605 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1122 85),Z5007,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1856,Z5859,Z1856,Z1856⟩,⟨Z2646,(R Z6829 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z366,Z3800,Z366,Z366⟩,⟨Z1325,Z5213,Z1325,Z1325⟩,⟨(R u112 Z2064 112),Z6110,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2878 118),(R (R (R Z7060 u37 37) u75 75) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z632,Z4047,Z632,Z632⟩,⟨(R u32 Z1520 32),Z5393,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6376,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3138,Z7407,Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,(R Z7715 u89 89),(R u1 Z45 1)⟩,⟨Z971,Z4756,Z971,Z971⟩,⟨Z1753,Z5715,Z1753,Z1753⟩,⟨(R u112 Z2429 112),Z6640,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z267,Z3647,Z267,Z267⟩,⟨Z1155,Z5067,Z1155,Z1155⟩,⟨(R (R Z1945 u37 37) u54 54),Z5942,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R Z2678 u114 114),Z6855,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3848,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u59 Z1376 59),Z5260,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨Z2978,Z7138,Z2978,Z2978⟩⟩,⟨⟨(R Z666 u69 69),Z4231,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),Z5524,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6422,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3189 118),(R (R Z7467 u37 37) u101 101),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R (R Z7773 u37 37) u101 101),(R u65 Z130 65)⟩,⟨Z999,Z4843,Z999,Z999⟩,⟨Z1799,Z5751,Z1799,Z1799⟩,⟨(R u48 Z2469 48),Z6722,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z303,Z3697,Z303,Z303⟩,⟨Z1192,Z5132,Z1192,Z1192⟩,⟨Z1994,(R (R Z5998 u37 37) u101 101),Z1994,Z1994⟩,⟨Z2791,Z6932,Z2791,Z2791⟩⟩,⟨⟨(R u74 Z503 74),Z3869,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1425 32),Z5291,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u10 10),(R Z6267 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R Z7316 u75 75),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨Z736,Z4323,Z736,Z736⟩,⟨(R u96 Z1602 96),Z5564,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2316 u37 37),(R Z6506 u89 89),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3260 u123 123),Z7524,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z175,Z3512,Z7827,Z175⟩,⟨Z1035,Z4910,Z1035,Z1035⟩,⟨Z1822,Z5824,Z1822,Z1822⟩,⟨(R u112 Z2487 112),Z6784,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,⟨(R u96 Z1238 96),Z5173,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2026 u101 101),Z6048,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2831,(R Z6988 u89 89),Z2831,Z2831⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3981,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1472,Z5353,Z1472,Z1472⟩,⟨(R u74 Z2182 74),(R (R Z6318 u37 37) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3104,(R (R (R Z7362 u37 37) u75 75) u101 101),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4568,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5657,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,Z6560,Z2348,Z2348⟩,⟨Z3321,(R Z7582 u89 89),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R (R Z7697 u37 37) u89 89) u101 101),(R u65 Z21 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4719,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5697,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨(R u85 Z1127 85),Z5053,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1860,Z5865,Z1860,Z1860⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6833 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3821,Z379,Z379⟩,⟨Z1348,Z5229,Z1348,Z1348⟩,⟨(R u112 Z2071 112),Z6120,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R (R Z7074 u37 37) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z639 u9 9),Z4100,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1530 32),Z5405,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z6392,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3150,Z7416,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,Z7735,(R u65 Z65 65)⟩,⟨(R Z983 u81 81),Z4770,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1761 u114 114),Z5733,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2433 112),Z6660,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z272,Z3654,Z272,Z272⟩,⟨Z1168,Z5071,Z1168,Z1168⟩,⟨(R u118 Z1962 118),Z5958,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2774 118),(R (R Z6860 u37 37) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z488 74),Z3854,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1381,Z5264,Z1381,Z1381⟩,⟨Z2131,(R Z6234 u75 75),Z2131,Z2131⟩,⟨Z2985,(R (R Z7148 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z671,Z4251,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5530,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6434,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3193 118),Z7492,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z154,Z3489,(R (R Z7797 u37 37) u101 101),Z154⟩,⟨Z1015,Z4860,Z1015,Z1015⟩,⟨Z1809,Z5773,Z1809,Z1809⟩,⟨(R u112 Z2474 112),Z6728,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z310,Z3704,Z310,Z310⟩,⟨(R u32 Z1209 32),Z5139,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1998 u37 37),Z6004,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2801,Z6950,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z507 74),Z3874,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1432 32),Z5304,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,(R Z6280 u75 75),Z2167,Z2167⟩,⟨Z3052,(R (R (R Z7324 u37 37) u75 75) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z740,Z4400,Z740,Z740⟩,⟨(R u96 Z1606 96),Z5576,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,(R Z6524 u89 89),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7532,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3534,Z180,Z180⟩,⟨Z1039,Z4925,Z1039,Z1039⟩,⟨Z1834,Z5832,Z1834,Z1834⟩,⟨(R u113 Z2513 113),Z6793,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,⟨(R u96 Z1245 96),Z5183,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z6066,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2835 u117 117),Z6994,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z590,Z3991,Z590,Z590⟩,⟨Z1479,Z5360,Z1479,Z1479⟩,⟨(R u59 Z2199 59),Z6340,(R u59 Z2199 59),(R u59 Z2199 59)⟩,⟨Z3109,(R Z7369 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4587,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5664,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R (R Z7597 u37 37) u101 101),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R Z7704 u89 89),(R u65 Z32 65)⟩,⟨Z936,Z4728,Z936,Z936⟩,⟨Z1727,Z5702,Z1727,Z1727⟩,⟨(R u48 Z2404 48),(R (R Z6617 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z257,Z3620,Z257,Z257⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5058,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1866,Z5869,Z1866,Z1866⟩,⟨Z2664,Z6841,Z2664,Z2664⟩⟩,⟨⟨Z385,Z3827,Z385,Z385⟩,⟨(R Z1355 u89 89),Z5247,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z2958,Z7094,Z2958,Z2958⟩⟩,⟨⟨Z647,Z4147,Z647,Z647⟩,⟨(R u32 Z1534 32),Z5415,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6410,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3156 u117 117),(R Z7437 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3445,(R (R Z7744 u37 37) u101 101),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z988 u81 81),Z4775,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6700,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z293,Z3672,Z293,Z293⟩,⟨(R u85 Z1177 85),Z5091,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6880,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 Z495 74),Z3859,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),Z5269,(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨Z2136,(R (R Z6250 u75 75) u89 89),Z2136,Z2136⟩,⟨(R Z2994 u114 114),Z7155,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z697 u10 10),Z4268,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1578 32),Z5545,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨Z3211,Z7500,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z160,Z3498,(R (R Z7804 u37 37) u101 101),Z160⟩,⟨Z1019,Z4880,Z1019,Z1019⟩,⟨Z1813,Z5781,Z1813,Z1813⟩,⟨(R u112 Z2478 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z320,Z3710,Z320,Z320⟩,⟨(R u32 Z1216 32),Z5144,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2009,Z6018,Z2009,Z2009⟩,⟨(R Z2809 u51 51),Z6958,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u74 Z511 74),Z3878,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1446 96),Z5311,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2171 74),Z6296,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u59 Z3061 59),(R (R (R (R Z7345 u37 37) u75 75) u89 89) u101 101),(R u59 Z3061 59),(R u59 Z3061 59)⟩⟩,⟨⟨Z764,Z4489,Z764,Z764⟩,⟨(R u32 Z1628 32),Z5597,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2337,(R (R Z6537 u37 37) u101 101),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7540 u37 37) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3555,Z186,Z186⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4931,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1845,Z5842,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R (R Z6798 u37 37) u101 101),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3767,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5189,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2041 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z7006,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z607 74),Z4023,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u85 Z1500 85),Z5369,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2204,(R Z6360 u89 89),Z2204,Z2204⟩,⟨Z3119,(R (R (R Z7374 u37 37) u75 75) u101 101),Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4627,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1651 96),Z5679,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6588,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,(R (R Z7605 u37 37) u101 101),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3397,(R (R (R Z7709 u37 37) u89 89) u101 101),(R u1 Z38 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z4734,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1736 u50 50),Z5707,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6625 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z261,Z3639,Z261,Z261⟩,⟨Z1138,Z5062,Z1138,Z1138⟩,⟨Z1870,Z5879,Z1870,Z1870⟩,⟨Z2674,(R (R Z6848 u37 37) u101 101),Z2674,Z2674⟩⟩,⟨⟨Z401,Z3831,Z401,Z401⟩,⟨Z1371,Z5255,Z1371,Z1371⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6139 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7121 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z656,Z4172,Z656,Z656⟩,⟨(R u96 Z1548 96),Z5505,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),(R (R Z6417 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3180 u54 54),(R (R Z7461 u37 37) u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,Z7751,(R u65 Z117 65)⟩,⟨Z992,Z4789,Z992,Z992⟩,⟨(R (R Z1791 u3 3) u51 51),Z5747,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),Z6717,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3680,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1187 85),Z5110,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6898,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3863,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1418 32),Z5286,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2144,(R (R (R Z6262 u37 37) u75 75) u101 101),Z2144,Z2144⟩,⟨(R u59 Z3005 59),(R Z7310 u75 75),(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R u74 Z715 74),Z4299,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1582 32),Z5560,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2307,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2307,Z2307⟩,⟨Z3251,(R Z7519 u89 89),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3505,(R (R Z7814 u37 37) u101 101),(R Z165 u3 3)⟩,⟨Z1024,Z4902,Z1024,Z1024⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z6769 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3738,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1229 96),Z5152,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2022,Z6032,Z2022,Z2022⟩,⟨Z2821,Z6970,Z2821,Z2821⟩⟩,⟨⟨Z531,Z3884,Z531,Z531⟩,⟨(R u96 Z1456 96),Z5336,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2178 74),(R Z6308 u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3093,(R Z7353 u75 75),Z3093,Z3093⟩⟩,⟨⟨(R Z773 u75 75),Z4511,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1634 32),Z5647,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2344,Z6542,Z2344,Z2344⟩,⟨Z3317,Z7546,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z190,Z3563,Z190,Z190⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4992,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1850,Z5852,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6808,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3774,Z353,Z353⟩,⟨Z1309,Z5197,Z1309,Z1309⟩,⟨(R u48 Z2048 48),Z6080,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2867 118),(R (R Z7013 u37 37) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z621,Z4031,Z621,Z621⟩,⟨(R u85 Z1507 85),Z5374,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2217,(R (R Z6370 u37 37) u101 101),Z2217,Z2217⟩,⟨(R Z3130 u57 57),Z7398,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z894,Z4663,Z894,Z894⟩,⟨(R u96 Z1655 96),Z5686,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),(R (R Z6601 u37 37) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R (R Z7611 u37 37) u101 101),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3361,(R Z7690 u89 89),(R u1 Z14 1)⟩,⟨(R Z908 u50 50),Z4704,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2387 112),(R (R Z6606 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3613,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1124 85),Z5020,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1857,Z5861,Z1857,Z1857⟩,⟨Z2647,(R Z6830 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z372,Z3806,Z372,Z372⟩,⟨(R Z1330 u10 10),Z5217,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2065 112),Z6114,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2879 118),(R Z7064 u75 75),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z633,Z4055,Z633,Z633⟩,⟨(R u32 Z1521 32),Z5394,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2239 u75 75) u123 123),Z6378,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3141,Z7408,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,(R Z7719 u89 89),(R u65 Z62 65)⟩,⟨Z972,Z4757,Z972,Z972⟩,⟨Z1756,Z5716,Z1756,Z1756⟩,⟨(R u112 Z2430 112),Z6644,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z268,Z3649,Z268,Z268⟩,⟨Z1165,Z5068,Z1165,Z1165⟩,⟨(R Z1946 u37 37),Z5943,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2680 u114 114),(R (R Z6856 u37 37) u101 101),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3849,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1377,Z5261,Z1377,Z1377⟩,⟨Z2122,Z6156,Z2122,Z2122⟩,⟨Z2979,Z7142,Z2979,Z2979⟩⟩,⟨⟨(R Z668 u69 69),Z4232,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5525,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6424,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3190,Z7468,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3465,(R (R Z7775 u37 37) u101 101),(R Z139 u75 75)⟩,⟨Z1002,Z4846,Z1002,Z1002⟩,⟨Z1800,Z5752,Z1800,Z1800⟩,⟨(R u48 Z2471 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z304,Z3699,Z304,Z304⟩,⟨Z1193,Z5133,Z1193,Z1193⟩,⟨Z1995,(R (R Z5999 u37 37) u101 101),Z1995,Z1995⟩,⟨Z2795,(R (R Z6938 u37 37) u101 101),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z504 74),Z3870,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z5293,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u10 10),(R Z6268 u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z7319 u75 75),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨Z737,Z4333,Z737,Z737⟩,⟨(R u96 Z1603 96),Z5565,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2317 u37 37),(R Z6508 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3261,Z7525,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z176,Z3514,Z7839,Z176⟩,⟨Z1036,Z4915,Z1036,Z1036⟩,⟨Z1825,Z5825,Z1825,Z1825⟩,⟨(R u49 Z2500 49),(R (R Z6785 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,⟨(R u96 Z1241 96),Z5177,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u101 101),Z6050,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2832,(R Z6991 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z565,Z3983,Z565,Z565⟩,⟨Z1473,Z5357,Z1473,Z1473⟩,⟨Z2183,Z6322,Z2183,Z2183⟩,⟨Z3105,(R Z7363 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4572,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5658,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6566,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R (R Z7589 u37 37) u101 101),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R Z7698 u89 89),(R u65 Z23 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4720,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5698,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,(R (R Z6614 u37 37) u101 101),Z2401,Z2401⟩⟩,⟨⟨Z249,Z3617,Z249,Z249⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5055,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1863,Z5866,Z1863,Z1863⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6838 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨(R u74 Z1349 74),Z5230,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2073 112),(R Z6126 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),Z7086,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z640 u9 9),Z4104,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1531 32),Z5410,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z6398,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3152 u117 117),Z7417,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3436,Z7738,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z984 u81 81),Z4772,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1762 u114 114),Z5738,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2434 112),Z6664,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z285,Z3656,Z285,Z285⟩,⟨(R Z1172 u21 21),Z5072,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1963,Z5960,Z1963,Z1963⟩,⟨(R u118 Z2775 118),(R (R Z6862 u37 37) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z489 74),Z3855,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5265,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2133,(R Z6238 u75 75),Z2133,Z2133⟩,⟨Z2988,(R (R Z7149 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z679,Z4255,Z679,Z679⟩,⟨(R u32 Z1574 32),Z5531,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z6436,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3201 118),(R (R Z7493 u37 37) u101 101),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z156,Z3493,(R (R Z7799 u37 37) u101 101),Z156⟩,⟨Z1016,Z4863,Z1016,Z1016⟩,⟨Z1810,Z5775,Z1810,Z1810⟩,⟨(R u112 Z2475 112),Z6730,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z314,Z3706,Z314,Z314⟩,⟨(R u32 Z1210 32),Z5140,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1999 u37 37),Z6006,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2802,(R (R Z6951 u37 37) u101 101),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z508 74),Z3875,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1440 96),Z5305,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,(R Z6284 u75 75),Z2168,Z2168⟩,⟨(R u59 Z3054 59),(R Z7325 u75 75),(R u59 Z3054 59),(R u59 Z3054 59)⟩⟩,⟨⟨Z742,Z4411,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5581,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2331,(R Z6530 u89 89),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7536,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3540,Z183,Z183⟩,⟨Z1040,Z4926,Z1040,Z1040⟩,⟨Z1839,Z5834,Z1839,Z1839⟩,⟨(R u113 Z2518 113),(R Z6795 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z345,Z3763,Z345,Z345⟩,⟨(R u96 Z1247 96),Z5184,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),(R (R Z6069 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2836 u117 117),Z6995,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R Z591 u10 10),Z4003,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1482,Z5362,Z1482,Z1482⟩,⟨Z2200,Z6348,Z2200,Z2200⟩,⟨Z3113,(R (R (R Z7370 u37 37) u75 75) u101 101),Z3113,Z3113⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4588,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5668,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6574,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,Z7598,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3393,(R (R (R Z7705 u37 37) u89 89) u101 101),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z958 u51 51),Z4729,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1733 u50 50),Z5703,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2405 48),(R (R Z6618 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z258,Z3632,Z258,Z258⟩,⟨Z1133,Z5059,Z1133,Z1133⟩,⟨Z1867,Z5870,Z1867,Z1867⟩,⟨Z2671,Z6842,Z2671,Z2671⟩⟩,⟨⟨Z391,Z3828,Z391,Z391⟩,⟨Z1360,Z5250,Z1360,Z1360⟩,⟨Z2084,Z6136,Z2084,Z2084⟩,⟨Z2959,(R (R Z7099 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,⟨(R u32 Z1535 32),Z5416,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6412,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3157 u117 117),(R (R Z7445 u37 37) u101 101),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3446,(R (R Z7745 u37 37) u101 101),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,Z4778,Z989,Z989⟩,⟨(R Z1787 u3 3),Z5744,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2456 48),Z6708,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3675,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1178 85),Z5097,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u118 Z1969 118),Z5978,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6892,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3860,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R (R Z1411 u75 75) u123 123),Z5272,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨Z2138,(R (R Z6252 u75 75) u89 89),Z2138,Z2138⟩,⟨(R Z2996 u114 114),Z7160,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z702 74),Z4279,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1579 32),Z5547,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2301,(R Z6496 u89 89),Z2301,Z2301⟩,⟨(R u59 Z3222 59),(R Z7512 u89 89),(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩⟩,⟨⟨⟨Z161,Z3500,(R (R Z7805 u37 37) u101 101),Z161⟩,⟨Z1021,Z4882,Z1021,Z1021⟩,⟨Z1814,Z5782,Z1814,Z1814⟩,⟨(R u112 Z2479 112),Z6741,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3733,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1218 32),Z5145,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,Z6020,Z2010,Z2010⟩,⟨(R Z2810 u51 51),Z6961,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z518,Z3879,Z518,Z518⟩,⟨(R u96 Z1450 96),Z5312,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2172 74),Z6298,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3067,(R (R Z7346 u75 75) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z765,Z4492,Z765,Z765⟩,⟨(R u32 Z1629 32),Z5603,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2340,(R (R Z6538 u37 37) u101 101),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7542 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3559,Z187,Z187⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4932,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1846,Z5846,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6799,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3769,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5191,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2044 48),Z6074,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u54 54),(R (R Z7009 u37 37) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z616 u75 75),Z4025,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u85 Z1501 85),Z5370,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u59 Z2205 59),Z6364,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3120,(R (R (R Z7376 u37 37) u75 75) u101 101),Z3120,Z3120⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1652 96),Z5681,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6590,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R (R Z7606 u37 37) u101 101),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3399,(R (R (R Z7711 u37 37) u89 89) u101 101),(R u1 Z39 1)⟩,⟨Z967,Z4739,Z967,Z967⟩,⟨(R Z1737 u50 50),Z5712,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6627 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z262,Z3641,Z262,Z262⟩,⟨(R u118 Z1140 118),Z5064,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1924,Z5914,Z1924,Z1924⟩,⟨(R Z2675 u114 114),Z6849,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z403,Z3832,Z403,Z403⟩,⟨(R u59 Z1373 59),Z5257,(R u59 Z1373 59),(R u59 Z1373 59)⟩,⟨Z2110,(R (R Z6140 u37 37) u101 101),Z2110,Z2110⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7129 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z4207,Z660,Z660⟩,⟨(R u96 Z1549 96),Z5507,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),(R (R Z6418 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R (R Z7462 u37 37) u101 101),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,(R (R Z7769 u37 37) u101 101),(R u65 Z118 65)⟩,⟨Z993,Z4793,Z993,Z993⟩,⟨Z1796,Z5748,Z1796,Z1796⟩,⟨(R u48 Z2465 48),Z6718,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3682,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1188 85),Z5116,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨Z2787,(R Z6923 u75 75),Z2787,Z2787⟩⟩,⟨⟨(R u74 Z500 74),Z3864,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1419 32),Z5287,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2150,(R (R (R Z6263 u37 37) u75 75) u101 101),Z2150,Z2150⟩,⟨(R u59 Z3006 59),(R Z7311 u75 75),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨Z721,Z4301,Z721,Z721⟩,⟨(R u96 Z1599 96),Z5561,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2308,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2308,Z2308⟩,⟨Z3252,(R Z7521 u89 89),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z172,Z3506,(R (R Z7816 u37 37) u101 101),Z172⟩,⟨Z1025,Z4903,Z1025,Z1025⟩,⟨Z1819,Z5787,Z1819,Z1819⟩,⟨(R u112 Z2483 112),(R (R (R Z6771 u37 37) u75 75) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z331,Z3739,Z331,Z331⟩,⟨(R u96 Z1232 96),Z5156,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2023,Z6042,Z2023,Z2023⟩,⟨Z2822,(R Z6983 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3886,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5337,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2179,Z6312,Z2179,Z2179⟩,⟨(R Z3099 u123 123),(R (R (R Z7354 u37 37) u75 75) u101 101),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z774,Z4512,Z774,Z774⟩,⟨(R u32 Z1636 32),Z5649,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2345 u101 101),Z6544,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3318,(R Z7578 u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z191,Z3564,Z191,Z191⟩,⟨Z1095,Z4994,Z1095,Z1095⟩,⟨Z1851,Z5855,Z1851,Z1851⟩,⟨(R Z2626 u123 123),(R (R Z6810 u37 37) u101 101),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z354,Z3793,Z354,Z354⟩,⟨Z1312,Z5202,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z6090,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2869 118),(R (R Z7015 u37 37) u101 101),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,⟨Z1508,Z5376,Z1508,Z1508⟩,⟨Z2226,(R (R Z6371 u37 37) u101 101),Z2226,Z2226⟩,⟨(R Z3131 u57 57),Z7401,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z897,Z4671,Z897,Z897⟩,⟨(R u96 Z1656 96),Z5689,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),(R (R Z6602 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7615,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3372,(R Z7691 u89 89),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z920,Z4707,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5695,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2388 112),(R (R Z6607 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3614,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5030,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1858,Z5862,Z1858,Z1858⟩,⟨Z2648,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2648,Z2648⟩⟩,⟨⟨Z377,Z3808,Z377,Z377⟩,⟨(R Z1333 u10 10),Z5224,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2067 112),Z6116,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2891,(R Z7067 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z634,Z4067,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5396,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2240 u75 75) u123 123),Z6380,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3144,Z7410,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3432,(R (R Z7733 u37 37) u101 101),(R u74 (R u65 Z63 65) 74)⟩,⟨Z979,Z4763,Z979,Z979⟩,⟨(R Z1759 u114 114),Z5720,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2431 112),Z6650,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z269,Z3651,Z269,Z269⟩,⟨Z1166,Z5069,Z1166,Z1166⟩,⟨(R (R Z1948 u37 37) u54 54),Z5951,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u49 Z2692 49),(R (R Z6857 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3850,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u59 Z1379 59),Z5262,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨Z2125,Z6160,Z2125,Z2125⟩,⟨Z2982,(R (R Z7145 u37 37) u101 101),Z2982,Z2982⟩⟩,⟨⟨(R Z669 u69 69),Z4236,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),Z5526,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6426,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,Z7475,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z7776,Z141⟩,⟨Z1005,Z4848,Z1005,Z1005⟩,⟨Z1801,Z5764,Z1801,Z1801⟩,⟨(R u112 Z2472 112),Z6724,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z308,Z3701,Z308,Z308⟩,⟨Z1199,Z5137,Z1199,Z1199⟩,⟨Z1996,(R (R Z6000 u37 37) u101 101),Z1996,Z1996⟩,⟨Z2796,Z6946,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z505 74),Z3872,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1430 32),Z5298,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,(R Z6270 u75 75),Z2164,Z2164⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),(R Z7322 u75 75),(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z738,Z4352,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5573,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2319 u37 37),(R Z6512 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3262 u123 123),Z7530,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z177,Z3528,Z177,Z177⟩,⟨Z1037,Z4916,Z1037,Z1037⟩,⟨Z1827,Z5826,Z1827,Z1827⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6786,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z336,Z3760,Z336,Z336⟩,⟨(R u96 Z1242 96),Z5178,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,(R Z6058 u89 89),Z2028,Z2028⟩,⟨Z2833,Z6992,Z2833,Z2833⟩⟩,⟨⟨Z573,Z3987,Z573,Z573⟩,⟨Z1476,Z5358,Z1476,Z1476⟩,⟨Z2189,Z6324,Z2189,Z2189⟩,⟨Z3107,(R Z7364 u75 75),Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4577,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5661,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z6568,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,Z7591,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7699 u89 89),(R u65 Z25 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4723,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),(R (R Z6615 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z250,Z3618,Z250,Z250⟩,⟨(R u85 Z1129 85),Z5056,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1864,Z5867,Z1864,Z1864⟩,⟨(R (R Z2652 u50 50) u51 51),Z6839,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3824,Z382,Z382⟩,⟨(R u74 Z1350 74),Z5236,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2074 112),(R Z6128 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R Z7087 u37 37) u101 101),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨(R Z643 u9 9),Z4124,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1532 32),Z5413,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R Z6406 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3153 u117 117),(R Z7435 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R (R Z7741 u37 37) u101 101),(R u65 Z67 65)⟩,⟨(R Z985 u81 81),Z4773,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1763 u114 114),Z5741,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2435 112),Z6672,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z288,Z3658,Z288,Z288⟩,⟨Z1173,Z5077,Z1173,Z1173⟩,⟨(R u118 Z1966 118),(R Z5966 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),Z6863,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z491 74),Z3856,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5266,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2134,(R Z6242 u75 75),Z2134,Z2134⟩,⟨Z2991,(R (R Z7151 u37 37) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z680,Z4259,Z680,Z680⟩,⟨(R u32 Z1575 32),Z5537,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6440,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3202 118),Z7494,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z158,Z3495,(R (R Z7800 u37 37) u101 101),Z158⟩,⟨Z1017,Z4867,Z1017,Z1017⟩,⟨Z1811,Z5776,Z1811,Z1811⟩,⟨(R u112 Z2476 112),(R Z6732 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z315,Z3707,Z315,Z315⟩,⟨(R u32 Z1212 32),Z5141,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2001 u37 37),Z6008,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2807,Z6952,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z509 74),Z3876,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1444 96),Z5306,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2169 74),(R Z6290 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u59 Z3055 59),(R (R Z7343 u75 75) u89 89),(R u59 Z3055 59),(R u59 Z3055 59)⟩⟩,⟨⟨Z748,Z4452,Z748,Z748⟩,⟨(R u96 Z1608 96),Z5585,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,(R Z6532 u89 89),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7538,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3542,Z184,Z184⟩,⟨Z1041,Z4927,Z1041,Z1041⟩,⟨Z1843,Z5836,Z1843,Z1843⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6796,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z346,Z3764,Z346,Z346⟩,⟨Z1255,Z5185,Z1255,Z1255⟩,⟨(R u48 Z2038 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2837 u117 117),(R (R Z7001 u37 37) u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z605 74),Z4011,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨(R u59 Z2201 59),Z6350,(R u59 Z2201 59),(R u59 Z2201 59)⟩,⟨Z3114,(R (R (R Z7371 u37 37) u75 75) u101 101),Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4611,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5669,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6576,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,Z7602,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3394,(R (R (R Z7706 u37 37) u89 89) u101 101),Z35⟩,⟨(R (R Z959 u3 3) u51 51),Z4731,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1734,Z5704,Z1734,Z1734⟩,⟨(R u48 Z2406 48),(R (R Z6619 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z259,Z3633,Z259,Z259⟩,⟨(R u118 Z1134 118),Z5060,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1868,Z5871,Z1868,Z1868⟩,⟨Z2672,Z6844,Z2672,Z2672⟩⟩,⟨⟨Z392,Z3829,Z392,Z392⟩,⟨Z1368,Z5252,Z1368,Z1368⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6137 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2962,(R Z7119 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z650,Z4153,Z650,Z650⟩,⟨(R u96 Z1546 96),Z5417,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R (R Z7453 u37 37) u101 101),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3447,(R (R Z7747 u37 37) u101 101),(R u65 Z71 65)⟩,⟨Z990,Z4779,Z990,Z990⟩,⟨(R (R Z1788 u3 3) u51 51),Z5745,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z6713,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3677,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1185 85),Z5100,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1970 118),(R Z5986 u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6893 u37 37) u101 101),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3861,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z5276,(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨Z2139,(R Z6254 u75 75),Z2139,Z2139⟩,⟨(R Z2997 u114 114),(R Z7294 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z704 74),Z4283,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1580 32),Z5548,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R Z6498 u89 89),Z2302,Z2302⟩,⟨(R u59 Z3228 59),(R Z7513 u89 89),(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3501,(R (R Z7807 u37 37) u101 101),(R Z162 u3 3)⟩,⟨Z1022,Z4888,Z1022,Z1022⟩,⟨Z1815,Z5784,Z1815,Z1815⟩,⟨(R u112 Z2480 112),(R Z6765 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3735,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1219 32),Z5146,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2020,Z6026,Z2020,Z2020⟩,⟨(R Z2813 u51 51),Z6962,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,⟨(R u96 Z1451 96),Z5330,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2176,Z6300,Z2176,Z2176⟩,⟨Z3078,(R (R Z7347 u75 75) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z771 u75 75),Z4503,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1632 32),Z5616,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2342 u101 101),(R (R Z6539 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7543 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z188,Z3560,Z188,Z188⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4940,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1847,Z5849,Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6803,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3771,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5192,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z6076,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,(R (R Z7010 u37 37) u101 101),Z2865,Z2865⟩⟩,⟨⟨Z618,Z4027,Z618,Z618⟩,⟨Z1502,Z5371,Z1502,Z1502⟩,⟨(R u59 Z2208 59),Z6366,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨Z3121,(R Z7377 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4639,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1653 96),Z5683,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6592,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R (R Z7608 u37 37) u101 101),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3424,(R Z7712 u89 89),(R u1 Z41 1)⟩,⟨Z968,Z4745,Z968,Z968⟩,⟨Z1749,Z5713,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z263,Z3642,Z263,Z263⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨Z1937,Z5918,Z1937,Z1937⟩,⟨(R Z2676 u114 114),Z6852,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z404,Z3842,Z404,Z404⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,⟨Z2112,Z6142,Z2112,Z2112⟩,⟨(R (R Z2970 u50 50) u57 57),Z7130,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z663,Z4211,Z663,Z663⟩,⟨(R u96 Z1556 96),Z5508,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R (R Z6419 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3182 u54 54),(R (R Z7464 u37 37) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R (R Z7770 u37 37) u101 101),(R u65 Z126 65)⟩,⟨Z995,Z4820,Z995,Z995⟩,⟨Z1797,Z5749,Z1797,Z1797⟩,⟨(R u48 Z2466 48),(R Z6720 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨(R u85 Z1189 85),Z5122,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨Z2789,(R (R (R Z6924 u37 37) u75 75) u101 101),Z2789,Z2789⟩⟩,⟨⟨(R u74 Z501 74),Z3866,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1420 32),Z5288,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2157,(R (R (R Z6264 u37 37) u75 75) u101 101),Z2157,Z2157⟩,⟨(R u59 Z3009 59),(R (R (R Z7312 u37 37) u75 75) u101 101),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z724,Z4303,Z724,Z724⟩,⟨(R u96 Z1600 96),Z5562,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2311,Z2311⟩,⟨Z3253,Z7522,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z173,Z3509,Z7819,Z173⟩,⟨Z1029,Z4904,Z1029,Z1029⟩,⟨Z1820,Z5788,Z1820,Z1820⟩,⟨(R u112 Z2484 112),(R Z6775 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z332,Z3741,Z332,Z332⟩,⟨(R u96 Z1235 96),Z5160,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u101 101),Z6044,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2823,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3975,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5339,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2180 74),Z6314,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3101 u123 123),(R Z7355 u75 75),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z775 u75 75),Z4535,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1638 32),Z5651,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2346 u101 101),Z6548,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3319,(R (R (R Z7580 u37 37) u89 89) u101 101),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z192,Z3572,Z192,Z192⟩,⟨Z1112,Z4996,Z1112,Z1112⟩,⟨Z1852,Z5856,Z1852,Z1852⟩,⟨Z2628,Z6811,Z2628,Z2628⟩⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨Z1316,Z5203,Z1316,Z1316⟩,⟨(R u112 Z2058 112),Z6092,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2870 118),Z7016,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z627,Z4039,Z627,Z627⟩,⟨(R u85 Z1512 85),Z5381,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2236 u123 123),(R (R Z6372 u37 37) u101 101),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3132,(R (R Z7403 u37 37) u101 101),Z3132,Z3132⟩⟩,⟨⟨(R Z905 u50 50),Z4683,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1657 96),Z5690,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),(R (R Z6603 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3353,Z7619,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42531 ok42531)
