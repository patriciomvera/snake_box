import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24570 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 9372026936926361485336) (lf 2113542) (lf 2113542)) (node (lf 130304812884133) (lf 88520215904270) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 108861718052886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14093889002893308837950)) (node (node (lf 112711552868493) (lf 9371927859933582409756) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 1157554857613033508) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 13556596786) (lf 50033349713947) (lf 50033349713947)) (lf 3309861)) (node (node (lf 10256777044238889312262) (lf 9372080991117006307372) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 2105505) (lf 115459526410322) (lf 2105505) (lf 2105505)) (lf 16712081609) (lf 3408225)) (node (node (lf 103364831715468) (lf 9372081014206750490710) (lf 103364831715468) (lf 103364831715468)) (node (lf 1679437) (lf 107761669537806) (lf 1679437) (lf 1679437)) (lf 136905641320629) (lf 9371648630159615164432))) (node (node (node (lf 1543577607) (lf 9150296715071022415900) (lf 1543577607) (lf 1543577607)) (node (lf 7583703085) (lf 10804936724) (lf 7583703085) (lf 7583703085)) (node (lf 1098997070630109380) (lf 891795197510860822) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293443)) (node (node (lf 9961593105863934074886) (lf 7822230222052832739358) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094074925) (lf 17248632906) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 134153707094086) (lf 6241869901) (lf 6241869901)) (lf 3326259)) (node (node (lf 963870386419851410) (lf 9298113875234985246772) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111747289221) (lf 84671522357256) (lf 117111747289221) (lf 117111747289221)) (lf 68727060930637) (lf 3252619)) (node (node (lf 270367) (lf 141296371138568) (lf 270367) (lf 270367)) (node (lf 1062963875027697860) (lf 1125977980356444174) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147479) (lf 7896107262643771342864))) (node (node (node (lf 92919001325701) (lf 9371729701549977747484) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140480991253) (lf 1157509776696098838) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 10335731738) (lf 118211661586583) (lf 118211661586583)) (lf 3375377)) (node (node (lf 9346855575561) (lf 8043681222930297585694) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341883) (lf 129753177489458) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 108859570569266) (lf 6375989279) (lf 6375989279)) (lf 3178821)) (node (node (lf 1270046982769180699) (lf 8043708259921224646714) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 44535120453701) (lf 8707754990291166740488) (lf 44535120453701) (lf 44535120453701)) (lf 1135039063399170220) (lf 3473789)) (node (node (lf 99517413499013) (lf 141296371941384) (lf 99517413499013) (lf 99517413499013)) (node (lf 14966972615) (lf 13153894420) (lf 14966972615) (lf 14966972615)) (lf 69827243499579) (lf 7895909108658213191704))) (node (node (node (lf 13624369291) (lf 8043618171436002656284) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544570728470) (lf 882794047985975322) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564384969) (lf 111061680865316) (lf 14564384969) (lf 14564384969)) (lf 3490073)) (node (node (lf 115459056910483) (lf 8043618178033072422952) (lf 115459056910483) (lf 115459056910483)) (node (lf 499761) (lf 1157540566243360838) (lf 499761) (lf 499761)) (lf 761945) (lf 3490125)) (node (node (lf 8043492070650799079562) (lf 9298140910026889052236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 181424653697099) (lf 129751768203276) (lf 181424653697099) (lf 181424653697099)) (lf 1657395039200477232) (lf 1144046259834699888)) (node (node (lf 11342749833) (lf 891801246301208588) (lf 11342749833) (lf 11342749833)) (node (lf 1728595) (lf 1098989367538040852) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 7379517368183718068248)))) (node (node (node (node (lf 1204363) (lf 6198817663272125448220) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025420) (lf 945844441963970574) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327135158341) (lf 137449020801046) (lf 64327135158341) (lf 64327135158341)) (lf 1056893)) (node (node (lf 112711552966797) (lf 6862945487022662680606) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949019) (lf 141298250989604) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584816600607743361050) (lf 966706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506473)) (node (node (lf 118207768879251) (lf 9371783754641110941742) (lf 118207768879251) (lf 118207768879251)) (node (lf 1663171) (lf 141303082827884) (lf 1663171) (lf 1663171)) (lf 16644964552) (lf 3514795)) (node (node (lf 34636696870927) (lf 9372081028500401651824) (lf 34636696870927) (lf 34636696870927)) (node (lf 59929625469003) (lf 129751902421006) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028053) (lf 7526983229984559317008))) (node (node (node (lf 4764917767) (lf 7379454319987958022172) (lf 4764917767) (lf 4764917767)) (node (lf 91882494582086001678942224) (lf 108862456250388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134154915848388) (lf 7453223280784909303834) (lf 134154915848388) (lf 134154915848388)) (lf 3416479)) (node (node (lf 113810124972175) (lf 8043600158137004769310) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107757) (lf 17248911468) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 13556957258) (lf 8389369941) (lf 8389369941)) (lf 3473719)) (node (node (lf 84628054252200188107210772) (lf 8043618185729653817398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 954875284410613892) (lf 738665113598590984) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507057873101) (lf 3449251)) (node (node (lf 1319071) (lf 738678858701897736) (lf 1319071) (lf 1319071)) (node (lf 1695823) (lf 82471291109396) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 9371846788543219826704))) (node (node (node (lf 110512261177481) (lf 8043591149838238384156) (lf 110512261177481) (lf 110512261177481)) (node (lf 93091568025198314593337364) (lf 88520752775190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917878962176150) (lf 1062934181702942746) (lf 999917878962176150) (lf 999917878962176150)) (lf 3490065)) (node (node (lf 82208726765350394861289480) (lf 9150503881753393463326) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228243487) (lf 17247944754) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 9002902928456405270596) (lf 17114587355) (lf 17114587355)) (lf 3293509)) (node (node (lf 87421711769747) (lf 9150566947541339553850) (lf 87421711769747) (lf 87421711769747)) (node (lf 119310502125765) (lf 945830696458010632) (lf 119310502125765) (lf 119310502125765)) (lf 17114734767) (lf 3383707)) (node (node (lf 98967590576260) (lf 88520081440780) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436465169) (lf 15838576660) (lf 5436465169) (lf 5436465169)) (lf 140204713140467) (lf 6862900447727854010392))) (node (node (node (lf 42333143965709) (lf 9371783744745506291740) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 1157540563290570778) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 11006820388) (lf 14564368537) (lf 14564368537)) (lf 3293467)) (node (node (lf 46732801187861) (lf 8043618180232095678508) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 108862456643654) (lf 1564861) (lf 1564861)) (lf 1056849) (lf 3195219)) (node (node (lf 8043618172539877081226) (lf 9372081008709192351820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 129206509478091) (lf 1098956382188765198) (lf 129206509478091) (lf 129206509478091)) (lf 16443662547) (lf 7379382255796850196496)) (node (node (lf 1515689) (lf 1062938032141598732) (lf 1515689) (lf 1515689)) (node (lf 185823505580115) (lf 6051225692985136201750) (lf 185823505580115) (lf 185823505580115)) (lf 114852675792889672658419772) (lf 7822257240352062128152)))) (node (node (node (node (lf 9463472261) (lf 6862900449926877265948) (lf 9463472261) (lf 9463472261)) (node (lf 166030416928782) (lf 88520216461326) (lf 166030416928782) (lf 166030416928782)) (node (lf 51132995510293) (lf 1098960780235522070) (lf 51132995510293) (lf 51132995510293)) (lf 2105597)) (node (node (lf 7527046286980775231620) (lf 7527046288075924013086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1126004373065261210) (lf 2105394) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 115461874925636) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 100615985488019) (lf 7896026217641687826484) (lf 100615985488019) (lf 100615985488019)) (node (lf 1459212463857270853) (lf 141304022384758) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 136355549610152) (lf 3441009)) (node (node (lf 86441664369572614550798350) (lf 1319041) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 100344827939109294114947084) (lf 909805195020877838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135043461982863572) (lf 7895981161854204739600))) (node (node (node (lf 22541666164743) (lf 7600833263271384809500) (lf 22541666164743) (lf 22541666164743)) (node (lf 32439284441139) (lf 141303082745876) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 9224110711864247484442) (lf 47834326425623) (lf 47834326425623)) (lf 3547567)) (node (node (lf 113811198697611) (lf 7600896314765679738910) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107357) (lf 1319030) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 14093828178) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 972878685320454294) (lf 7896161326730020814902) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 5839052807) (lf 111059801817096) (lf 5839052807) (lf 5839052807)) (lf 139104396091597) (lf 3187075)) (node (node (lf 1351717) (lf 1157532865501102088) (lf 1351717) (lf 1351717)) (node (lf 100948774286038799349235726) (lf 891797393312530452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13872528070710125068344) (lf 9372062961325334003728))) (node (node (node (lf 900812294115631236) (lf 7896026204447548293148) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1098981675520925860) (lf 1157554856673509398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 7453376403172240179226) (lf 5973401625) (lf 5973401625)) (lf 3293461)) (node (node (lf 82209907429036952849055752) (lf 8855419026968287068190) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292335) (lf 1157540566109143108) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1126034055449460852) (lf 14967038111) (lf 14967038111)) (lf 3539273)) (node (node (lf 120407060603027) (lf 9372080998813587701818) (lf 120407060603027) (lf 120407060603027)) (node (lf 14564270279) (lf 1062926485121302540) (lf 14564270279) (lf 14564270279)) (lf 139654084772046) (lf 3539327)) (node (node (lf 1491112) (lf 725164211797442572) (lf 1491112) (lf 1491112)) (node (lf 7583965257) (lf 108856349179924) (lf 7583965257) (lf 7583965257)) (lf 138004481663163) (lf 7379454317788934766616))) (node (node (node (lf 1207006484530069517) (lf 8043708243428550230044) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825541145) (lf 1125988427864424474) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278171) (lf 9002902910864219226148) (lf 51133398278171) (lf 51133398278171)) (lf 3473693)) (node (node (lf 17044108140551) (lf 8043699245025388494892) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548473) (lf 1098989370558283850) (lf 1548473) (lf 1548473)) (lf 2105561) (lf 3342675)) (node (node (lf 51129237069845) (lf 9298140914424935563348) (lf 51129237069845) (lf 51129237069845)) (node (lf 129206375243915) (lf 7305604285601620901902) (lf 129206375243915) (lf 129206375243915)) (lf 68727597867093) (lf 5829873768000938803216)) (node (node (lf 59927477723173) (lf 141296640376844) (lf 59927477723173) (lf 59927477723173)) (node (lf 118211795902611) (lf 738672805616582678) (lf 118211795902611) (lf 118211795902611)) (lf 139105067245805) (lf 7896107267041817853976)))) (node (node (node (node (lf 13221601413) (lf 7822131141761518780444) (lf 13221601413) (lf 13221601413)) (node (lf 1433743) (lf 88521021014036) (lf 1433743) (lf 1433743)) (node (lf 102762974726248130400518164) (lf 882787998256103446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3187075)) (node (node (lf 25840603766799) (lf 8043564129339985739806) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 13288874054) (lf 4094124085) (lf 4094124085)) (node (lf 999919527894007962) (lf 137452107808836) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162419)) (node (node (lf 819742003801809042) (lf 7822338320538517733428) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 178126521466949) (lf 7305550239107557474312) (lf 178126521466949) (lf 178126521466949)) (lf 2056427) (lf 3539313)) (node (node (lf 8191210140627843104918) (lf 725156514947497992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130305886871749) (lf 9002902898769591320590) (lf 130305886871749) (lf 130305886871749)) (lf 1135043461982617780) (lf 9371765723749927010320))) (node (node (node (lf 9740205152083657170950) (lf 9371720694350722990108) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 168229171806259) (lf 17247944724) (lf 168229171806259) (lf 168229171806259)) (node (lf 103367511432038939215052822) (lf 111061009776666) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178765)) (node (node (lf 927837190414786698) (lf 8855274911780210950174) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091037) (lf 107762944606258) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 16778215542) (lf 6376087583) (lf 6376087583)) (lf 3473729)) (node (node (lf 32437673631771) (lf 9372062982216054931510) (lf 32437673631771) (lf 32437673631771)) (node (lf 113263121064130) (lf 9127772168) (lf 113263121064130) (lf 113263121064130)) (lf 1135039063399416012) (lf 3375485)) (node (node (lf 160532187676709) (lf 1157540562082611208) (lf 160532187676709) (lf 160532187676709)) (node (lf 13893198023) (lf 891802890870751252) (lf 13893198023) (lf 13893198023)) (lf 2056315) (lf 6641530511643681980440))) (node (node (node (lf 10403029131) (lf 7527109337371195686940) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675520925860) (lf 1157562553255018518) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901705) (lf 9224263834251578359834) (lf 8120901705) (lf 8120901705)) (lf 3375385)) (node (node (lf 7674638256168252833928) (lf 9372026940224896368670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516157) (lf 1126007669787672644) (lf 516157) (lf 516157)) (lf 778333) (lf 3293515)) (node (node (lf 102815008776331) (lf 9150539935839179931724) (lf 102815008776331) (lf 102815008776331)) (node (lf 7969930299079227113608) (lf 107761535320076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139653681889454) (lf 878304192522305566)) (node (node (lf 1333096279248805896) (lf 10805673996) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 14027448521) (lf 1062958370958917652) (lf 14027448521) (lf 14027448521)) (lf 9372081034554964132026) (lf 7379508360984463310872))) (node (node (node (lf 112710479093899) (lf 9371909845535072895004) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639129) (lf 882795697723179044) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 909817292601770020) (lf 52232909905947) (lf 52232909905947)) (lf 3490079)) (node (node (lf 47830433718279) (lf 9371909854331165917228) (lf 47830433718279) (lf 47830433718279)) (node (lf 1515681) (lf 1062964971585765458) (lf 1515681) (lf 1515681)) (lf 1153043564894748832) (lf 3490135)) (node (node (lf 85837127663781805736280076) (lf 9150666042126304673878) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8043708269824413548682) (lf 7453223274187839537166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1675407239156768852) (lf 7600761199080276983824)) (node (node (lf 90673421238059478307602444) (lf 725164211931660302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410953375891) (lf 8707601875600417259542) (lf 120410953375891) (lf 120410953375891)) (lf 1153060609204256956) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 1138821) (lf 9298275989428408090648) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 882794047180668942) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206032956583854226) (lf 111060741341206) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1153061709118423230)) (node (node (lf 95118293049477) (lf 9372026939125384740892) (lf 95118293049477) (lf 95118293049477)) (node (lf 33539064487963) (lf 1098968479837356068) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694811) (lf 14093533234) (lf 67626072694811) (lf 67626072694811)) (lf 3326245)) (node (node (lf 10256777044239291965446) (lf 7379508373079091216430) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9445588753034933305504) (lf 141301337997394) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16712081577) (lf 3440993)) (node (node (lf 17044242358287) (lf 9372026973210245202010) (lf 17044242358287) (lf 17044242358287)) (node (lf 59928820162635) (lf 108861181181966) (lf 59928820162635) (lf 59928820162635)) (lf 139104664576213) (lf 6346391609265000529936))) (node (node (node (lf 4764803079) (lf 9297870667660967264284) (lf 4764803079) (lf 4764803079)) (node (lf 3288670225) (lf 17247387668) (lf 3288670225) (lf 3288670225)) (node (lf 118761551708356) (lf 9224263832052555104278) (lf 118761551708356) (lf 118761551708356)) (lf 3318163)) (node (node (lf 9961593105864873598982) (lf 7896017198347805163550) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094074909) (lf 14094180434) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 13288521798) (lf 8389369947) (lf 8389369947)) (lf 3391797)) (node (node (lf 1253401) (lf 9372026952319524274228) (lf 1253401) (lf 1253401)) (node (lf 954875284611965122) (lf 9224065665972369047560) (lf 954875284611965122) (lf 954875284611965122)) (lf 68727060930605) (lf 3375481)) (node (node (lf 270365) (lf 725162012505718792) (lf 270365) (lf 270365)) (node (lf 936861435992506508) (lf 738672804676943892) (lf 936861435992506508) (lf 936861435992506508)) (lf 66528440148023) (lf 8043681215233716191248))) (node (node (node (lf 110511187370117) (lf 6862999529118679597084) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412517) (lf 738678859641421846) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 137449289236506) (lf 122609976533143) (lf 122609976533143)) (lf 3408145)) (node (node (lf 26939175854093) (lf 7822338308443889827870) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228309039) (lf 141303082745906) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 1126008766681628722) (lf 8523603999) (lf 8523603999)) (lf 3195205)) (node (node (lf 1270064574955225115) (lf 9371873833230728282170) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 40136939708425) (lf 9002902895471056437256) (lf 40136939708425) (lf 40136939708425)) (lf 17114734827) (lf 3506557)) (node (node (lf 98967590600869) (lf 1125988426656464904) (lf 98967590600869) (lf 98967590600869)) (node (lf 13893165199) (lf 13288128532) (lf 13893165199) (lf 13893165199)) (lf 1702429936701104218) (lf 8043483061248158040088))) (node (node (node (lf 909811796654784651) (lf 8855274910680699322396) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12416639127) (lf 891801247240732698) (lf 12416639127) (lf 12416639127)) (node (lf 16711885015) (lf 115459727441956) (lf 16711885015) (lf 16711885015)) (lf 3522841)) (node (node (lf 29139004497941) (lf 9372026945722454507560) (lf 29139004497941) (lf 29139004497941)) (node (lf 466993) (lf 1157554859894734918) (lf 466993) (lf 466993)) (lf 761937) (lf 3359055)) (node (node (lf 8043618172539944263826) (lf 9150666036628746534988) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 181425459003467) (lf 9396207628) (lf 181425459003467) (lf 181425459003467)) (lf 13577380161132188794928) (lf 1144052856904466556)) (node (node (lf 1384613) (lf 909815644810723340) (lf 1384613) (lf 1384613)) (node (lf 50033618231379) (lf 111058593857556) (lf 50033618231379) (lf 50033618231379)) (lf 68727329366109) (lf 7896026202248525037592)))) (node (node (node (node (lf 1597579) (lf 6346391615862070296604) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1062938032275816462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 891795194289471510) (lf 46734814781461) (lf 46734814781461)) (lf 1056889)) (node (node (lf 6346382602072256233604) (lf 7379454321087469649950) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11585104751533025091610) (lf 1125990077601628196) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066907) (lf 16778215474) (lf 122610245066907) (lf 122610245066907)) (lf 3391789)) (node (node (lf 100615985504407) (lf 9371927869829187059758) (lf 100615985504407) (lf 100615985504407)) (node (lf 1728707) (lf 1126029660020228204) (lf 1728707) (lf 1728707)) (lf 16644964520) (lf 3539297)) (node (node (lf 52228882915343) (lf 9372081032898448162936) (lf 52228882915343) (lf 52228882915343)) (node (lf 59928551710733) (lf 9530425358) (lf 59928551710733) (lf 59928551710733)) (lf 139104933028021) (lf 7895918111459421437968))) (node (node (node (lf 1122313) (lf 8043537106642709839900) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 111061479538708) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 7748371185964799000602) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 113811198713999) (lf 9371765731446508404766) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107741) (lf 16375881844) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 137452510462026) (lf 6241820701) (lf 6241820701)) (lf 3506487)) (node (node (lf 84628054252200188107210760) (lf 9371846809433940754486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 9127215112) (lf 1630279) (lf 1630279)) (lf 139104127639757) (lf 3473785)) (node (node (lf 1319069) (lf 10805641224) (lf 1319069) (lf 1319069)) (node (lf 44535523139599) (lf 1125982378402168852) (lf 44535523139599) (lf 44535523139599)) (lf 66528440393817) (lf 7600977371862391160848))) (node (node (node (lf 110512261243017) (lf 9371756723147742019612) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025317) (lf 882794047717539862) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962077846) (lf 1098962979258777626) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522833)) (node (node (lf 82209907356971112272592904) (lf 8043708244528061857822) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8523341871) (lf 891820489163980868) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 909835984299442246) (lf 14967070879) (lf 14967070879)) (lf 3342661)) (node (node (lf 102815008792731) (lf 9298140900131284402234) (lf 102815008792731) (lf 102815008792731)) (node (lf 13490512069) (lf 1098953083788886024) (lf 13490512069) (lf 13490512069)) (lf 16174932143) (lf 3441023)) (node (node (lf 12282355881) (lf 141296639574028) (lf 12282355881) (lf 12282355881)) (node (lf 5436448841) (lf 16375513108) (lf 5436448841) (lf 5436448841)) (lf 140204713140459) (lf 7379409281792660979736))) (node (node (node (lf 42334217707533) (lf 8043681221830785957916) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 1098966830100152346) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 137449960325156) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 1243039680132481045) (lf 9371783753541599313964) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564849) (lf 1126008769299300422) (lf 1564849) (lf 1564849)) (lf 106390194915959185433296928) (lf 3227987)) (node (node (lf 1286173) (lf 9372026966613175435342) (lf 1286173) (lf 1286173)) (node (lf 113813212455051) (lf 1125977980355641358) (lf 113813212455051) (lf 113813212455051)) (lf 16846315731) (lf 7526956208386795044880)) (node (node (lf 1384585) (lf 1157554856002420748) (lf 1384585) (lf 1384585)) (node (lf 185823505596499) (lf 84672461881366) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792889672658288700) (lf 8043618169236979400728)))) (node (node (node (node (lf 11074084997) (lf 7379409283991684235292) (lf 11074084997) (lf 11074084997)) (node (lf 1450159) (lf 141296774594574) (lf 1450159) (lf 1450159)) (node (lf 64327135043605) (lf 82471291338774) (lf 64327135043605) (lf 64327135043605)) (lf 2105593)) (node (node (lf 7527046286980976582788) (lf 8043555122140730982430) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1126004373065261210) (lf 13154656324) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 129755526299716) (lf 138003407855771) (lf 138003407855771)) (lf 3359023)) (node (node (lf 118208171532435) (lf 9371765743541136310324) (lf 118208171532435) (lf 118208171532435)) (node (lf 1459212463857270853) (lf 76974940848136) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1941739) (lf 3457393)) (node (node (lf 86441664369572614550765582) (lf 134151224172660) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 100344827939109294114897932) (lf 78073244827662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135043461982863540) (lf 9371720687753653223440))) (node (node (node (lf 22541666230281) (lf 7822194192156302082076) (lf 22541666230281) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 134151224066068) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65426781003799) (lf 10335174682) (lf 65426781003799) (lf 65426781003799)) (lf 3383707)) (node (node (lf 113811198828687) (lf 7822257243650597011486) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 2105462) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 15838658668) (lf 6376087639) (lf 6376087639)) (lf 3375425)) (node (node (lf 7969822190145161576584) (lf 9371900852629469298742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12027664488512367419398) (lf 115457848393736) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 139104396091565) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 891801246032773128) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912858300615) (lf 84670314397716) (lf 114912858300615) (lf 114912858300615)) (lf 16712114393) (lf 9372080975723843518480))) (node (node (node (lf 900812294652502148) (lf 8043600157037493141532) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134153036562613) (lf 1157559254720086038) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385289) (lf 8707755000186771390490) (lf 5973385289) (lf 5973385289)) (lf 3326229)) (node (node (lf 79724190736521) (lf 9150566932148176764958) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292319) (lf 1157554859760517188) (lf 12819292319) (lf 12819292319)) (lf 17114587343) (lf 3162443)) (node (node (lf 102814874558603) (lf 9372026963314640552008) (lf 102814874558603) (lf 102814874558603)) (node (lf 13490512009) (lf 1098955282677137420) (lf 13490512009) (lf 13490512009)) (lf 139654084772014) (lf 878288799225069596)) (node (node (lf 1491118) (lf 1157509776025010188) (lf 1491118) (lf 1491118)) (node (lf 5436416017) (lf 129749620244500) (lf 5436416017) (lf 5436416017)) (lf 9372081034555501134042) (lf 7527046284777389129752))) (node (node (node (lf 95117487743115) (lf 8043735265026314502172) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639529) (lf 1157562553523453978) (lf 8120639529) (lf 8120639529)) (node (lf 51133398212635) (lf 891802894092255268) (lf 51133398212635) (lf 51133398212635)) (lf 3490077)) (node (node (lf 30238650343447) (lf 9150503889449974857772) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548449) (lf 111061479899210) (lf 1548449) (lf 1548449)) (lf 1777825) (lf 3391829)) (node (node (lf 33537051025421) (lf 9372026969911710318676) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416439435) (lf 693632415859687438) (lf 120410416439435) (lf 120410416439435)) (lf 68727597867061) (lf 6641530507245635469328)) (node (node (lf 59926403915789) (lf 1157562552583929868) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361361107) (lf 7305649325995941199894) (lf 133605361361107) (lf 133605361361107)) (lf 139104664527037) (lf 8043681219631762702360)))) (node (node (node (node (lf 13221798021) (lf 7895918118056491204636) (lf 13221798021) (lf 13221798021)) (node (lf 3288719377) (lf 90170758299668) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771155) (lf 7453376400973216923670) (lf 134704738771155) (lf 134704738771155)) (lf 3195139)) (node (node (lf 43432789811215) (lf 6715425577628246376478) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 13288611910) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868826) (lf 111063962566726) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195187)) (node (node (lf 963857191877664914) (lf 9371864822732938641460) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 117111747322053) (lf 639585921796259848) (lf 117111747322053) (lf 117111747322053)) (lf 1925323) (lf 3178869)) (node (node (lf 8191210140627843104910) (lf 1157502079175065608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713566560397) (lf 9002920913168100835342) (lf 112713566560397) (lf 112713566560397)) (lf 8523817079) (lf 8043618164838932889616))) (node (node (node (lf 84122371432581) (lf 6862972507520915324956) (lf 84122371432581) (lf 84122371432581)) (node (lf 1482805) (lf 137449758998548) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 115459056353306) (lf 119311441748167) (lf 119311441748167)) (lf 3244301)) (node (node (lf 927837191354318991) (lf 9150422816960100646942) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341815) (lf 141300398063666) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 945863679390810162) (lf 8523604055) (lf 8523604055)) (lf 3506497)) (node (node (lf 50029859676187) (lf 9372080996614564446262) (lf 50029859676187) (lf 50029859676187)) (node (lf 117661167575234) (lf 137448081276936) (lf 117661167575234) (lf 117661167575234)) (lf 1135039063399415980) (lf 3391869)) (node (node (lf 99517413531813) (lf 1157554855733985288) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813078204559) (lf 909817289648668692) (lf 113813078204559) (lf 113813078204559)) (lf 69827377979483) (lf 6862891440528599253016))) (node (node (node (lf 13624254603) (lf 7600896313666168111132) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 738678859909857306) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 11006263332) (lf 5973286937) (lf 5973286937)) (lf 3408153)) (node (node (lf 10403111059) (lf 9372080983420424912926) (lf 10403111059) (lf 10403111059)) (node (lf 516153) (lf 1157562556342026308) (lf 516153) (lf 516153)) (lf 778329) (lf 3342667)) (node (node (lf 120407194820747) (lf 9298113888429124780108) (lf 120407194820747) (lf 120407194820747)) (node (lf 1663051) (lf 108861046964236) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 981891931754414110)) (node (node (lf 10920724719606218129416) (lf 17248124940) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027432137) (lf 1098987168514752532) (lf 14027432137) (lf 14027432137)) (lf 9298289549712696230074) (lf 7822230218754297856024))) (node (node (node (lf 112711552835723) (lf 8855419025868775440412) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622839) (lf 909817295487451172) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 8707809048879858073636) (lf 52232909840411) (lf 52232909840411)) (lf 3522847)) (node (node (lf 47832447000599) (lf 9371927868729675431980) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105529) (lf 1157554860700041298) (lf 2105529) (lf 2105529)) (lf 1990891) (lf 3359067)) (node (node (lf 85837127663781805736230924) (lf 9372026971011221946454) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634004080183119200394) (lf 7748371179367729233934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1675405039931916340) (lf 7822122127965194256400)) (node (node (lf 97318390243469) (lf 1157509776159227918) (lf 97318390243469) (lf 97318390243469)) (node (lf 133605092909203) (lf 738672810179985430) (lf 133605092909203) (lf 133605092909203)) (lf 14093889002893577470046) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 1204357) (lf 9372062965723380514840) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 891801246435426318) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8929206034056095482002) (lf 115458787917846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105473)) (node (node (lf 112710479093893) (lf 9372062967922403770396) (lf 112710479093893) (lf 112710479093893)) (node (lf 67624059232283) (lf 1157559255659610148) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072629275) (lf 15838576690) (lf 67626072629275) (lf 67626072629275)) (lf 3424553)) (node (node (lf 87421443301523) (lf 8043618181331607306286) (lf 87421443301523) (lf 87421443301523)) (node (lf 1614019) (lf 1157562557281550418) (lf 1614019) (lf 1614019)) (lf 16174882985) (lf 3473761)) (node (node (lf 34636696870935) (lf 9372081016405773746266) (lf 34636696870935) (lf 34636696870935)) (node (lf 59928551710789) (lf 111060204470286) (lf 59928551710789) (lf 59928551710789)) (lf 139104664576181) (lf 6862900443329807499280))) (node (node (node (lf 1543626759) (lf 9371657643955939688476) (lf 1543626759) (lf 1543626759)) (node (lf 7583703081) (lf 107762944606228) (lf 7583703081) (lf 7583703081)) (node (lf 134154915848402) (lf 90170288537626) (lf 134154915848402) (lf 134154915848402)) (lf 3326211)) (node (node (lf 96216999387275) (lf 8043591150937750011934) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107765) (lf 17248698450) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 137452242026566) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 13745439023113) (lf 9372062981116543303732) (lf 13745439023113) (lf 13745439023113)) (node (lf 918844288368394372) (lf 90169080578056) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129722466349) (lf 3408249)) (node (node (lf 270361) (lf 725164211529007112) (lf 270361) (lf 270361)) (node (lf 1062963875027697804) (lf 10066509844) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523800663) (lf 9150485859658302554128))) (node (node (node (lf 92919001391241) (lf 7379508363183486566428) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412501) (lf 10805755926) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917878962176198) (lf 891797393312727066) (lf 999917878962176198) (lf 999917878962176198)) (lf 3440913)) (node (node (lf 26939175854089) (lf 7896125284738862252062) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309023) (lf 141303619682354) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 1062960569982206002) (lf 14967070935) (lf 14967070935)) (lf 3227973)) (node (node (lf 1270064576834273307) (lf 8043735281518988918842) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12101460473106039078920) (lf 8707809033486695284744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16175161519) (lf 3539325)) (node (node (lf 94569275629700) (lf 1157562552315494408) (lf 94569275629700) (lf 94569275629700)) (node (lf 8191291231262545068174) (lf 13556596756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1702428837122097210) (lf 9371648634557661675544))) (node (node (node (lf 1155085) (lf 9150422815860589019164) (lf 1155085) (lf 1155085)) (node (lf 12819292311) (lf 1157536165243994138) (lf 12819292311) (lf 12819292311)) (node (lf 14564384921) (lf 129753378816036) (lf 14564384921) (lf 14564384921)) (lf 3244315)) (node (node (lf 46731190542357) (lf 9372080988917983051816) (lf 46731190542357) (lf 46731190542357)) (node (lf 1056825) (lf 1098987171535028294) (lf 1056825) (lf 1056825)) (lf 729169) (lf 3457359)) (node (node (lf 8043618172539944263818) (lf 9372026965513663807564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 181425459019851) (lf 9529622542) (lf 181425459019851) (lf 181425459019851)) (lf 1974509) (lf 5756068777307456864272)) (node (node (lf 1450153) (lf 945844441829752844) (lf 1450153) (lf 1450153)) (node (lf 1522266157846528083) (lf 134148338384916) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727329366077) (lf 9371765728147973521432)))) (node (node (node (node (lf 1597587) (lf 6420178592157042720796) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1157554856136638478) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 909809593067388950) (lf 64327135158293) (lf 64327135158293)) (lf 1056881)) (node (node (lf 7526974222789667537028) (lf 8043537107742221467678) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104466222637210) (lf 1157562554194542628) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245001371) (lf 108864805060676) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 118208171548823) (lf 9372026949020989390894) (lf 118208171548823) (lf 118208171548823)) (node (lf 1613893) (lf 1157562559026380908) (lf 1613893) (lf 1613893)) (lf 16107765928) (lf 3285391)) (node (node (lf 52231030431771) (lf 88520082333708) (lf 52231030431771) (lf 52231030431771)) (node (lf 59928551661581) (lf 137448483930126) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 8043492064049366286352))) (node (node (node (lf 13745036271623) (lf 6862963500321660567580) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879702673) (lf 115459526115348) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 8707601877799440515098) (lf 48934106587159) (lf 48934106587159)) (lf 3482023)) (node (node (lf 96217938911371) (lf 7379535385880762466334) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685107381) (lf 17248977012) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 129756465823826) (lf 8389369933) (lf 8389369933)) (lf 3522871)) (node (node (lf 84628054252200188107194376) (lf 7896125297933001785398) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5839069255) (lf 107761266884616) (lf 5839069255) (lf 5839069255)) (lf 139104127639725) (lf 3506553)) (node (node (lf 1319065) (lf 88519813251080) (lf 1319065) (lf 1319065)) (node (lf 43435743043599) (lf 738675003700232212) (lf 43435743043599) (lf 43435743043599)) (lf 66528440393785) (lf 7896125277042280857616))) (node (node (node (lf 756688309946753156) (lf 6863008536317934354460) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134702859460773) (lf 909815645481811990) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401685) (lf 84670314594330) (lf 5973401685) (lf 5973401685)) (lf 3178773)) (node (node (lf 82209907429036952849072140) (lf 8043735266125826129950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341855) (lf 909834887673495620) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 9002956972751445442630) (lf 14967038159) (lf 14967038159)) (lf 3342663)) (node (node (lf 120407194837147) (lf 9371927876426256826426) (lf 120407194837147) (lf 120407194837147)) (node (lf 110514274869385) (lf 1125974681821560840) (lf 110514274869385) (lf 110514274869385)) (lf 15772278959) (lf 3473791)) (node (node (lf 12215238824) (lf 725162012774154252) (lf 12215238824) (lf 12215238824)) (node (lf 7583965261) (lf 966676) (lf 7583965261) (lf 7583965261)) (lf 139105067229403) (lf 7822131139562495524888))) (node (node (node (lf 42334217805837) (lf 7600977378459460927516) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 88521021767706) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 909817289648783396) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 1243039680132513813) (lf 7600977387255553949740) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564833) (lf 945866983227408458) (lf 1564833) (lf 1564833)) (lf 2105567) (lf 3277139)) (node (node (lf 15944730714125) (lf 9372081009808703979598) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314784459) (lf 7305586271203111387150) (lf 129207314784459) (lf 129207314784459)) (lf 137455330025682) (lf 7895891089861657165840)) (node (node (lf 11342749833) (lf 1098966829160628236) (lf 11342749833) (lf 11342749833)) (node (lf 120410953392339) (lf 9224065673668950442006) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672121417788) (lf 9371783742546483036184)))) (node (node (node (node (lf 13221568645) (lf 7526983236581629083676) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 1125988427059118094) (lf 12819226767) (lf 12819226767)) (node (lf 102762089264516544363790356) (lf 1125982378402398230) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2105585)) (node (node (lf 1171471) (lf 9371720695450234617886) (lf 1171471) (lf 1171471)) (node (lf 137451571470490) (lf 17248583748) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407790235) (lf 134153572876356) (lf 138003407790235) (lf 138003407790235)) (lf 3457327)) (node (node (lf 118209782145171) (lf 7822257255745224917044) (lf 118209782145171) (lf 118209782145171)) (node (lf 178125984563269) (lf 5534662808028219293704) (lf 178125984563269) (lf 178125984563269)) (lf 16846266603) (lf 3482023)) (node (node (lf 87421577519247) (lf 17247944737) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912724082885) (lf 9002893891570336563214) (lf 114912724082885) (lf 114912724082885)) (lf 1117027414004367540) (lf 7379508356586416799760))) (node (node (node (lf 40133852274697) (lf 8043555121041219354652) (lf 40133852274697) (lf 40133852274697)) (node (lf 168228903354419) (lf 141303619682324) (lf 168228903354419) (lf 168228903354419)) (node (lf 65427317907479) (lf 107762474844186) (lf 65427317907479) (lf 65427317907479)) (lf 3178761)) (node (node (lf 783713206245908618) (lf 7896044219945569435678) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091061) (lf 16778535034) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 137454792163436) (lf 6376087631) (lf 6376087631)) (lf 3408193)) (node (node (lf 972878685320454280) (lf 9371909859828724056118) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 118211393167559) (lf 129751499767816) (lf 118211393167559) (lf 118211393167559)) (lf 132507057627309) (lf 3244411)) (node (node (lf 160531650773029) (lf 909815644542287880) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448519) (lf 1125984577425457172) (lf 14027448519) (lf 14027448519)) (lf 16712114361) (lf 5829873772398985314328))) (node (node (node (lf 900812294652559497) (lf 9371765730346996776988) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134152768102564) (lf 141297311465494) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120901717) (lf 9002902905366661087258) (lf 8120901717) (lf 8120901717)) (lf 3211543)) (node (node (lf 7674638256168252850316) (lf 9298140884738121613342) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325175) (lf 1098986072023400516) (lf 17114325175) (lf 17114325175)) (lf 14966972575) (lf 3244363)) (node (node (lf 102815008776339) (lf 9372081006510169096264) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564270277) (lf 1125976880844013580) (lf 14564270277) (lf 14564270277)) (lf 131957100495022) (lf 878304192388087836)) (node (node (lf 1384489) (lf 738678858970333196) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 7919255572) (lf 7583965201) (lf 7583965201)) (lf 9372081034555501134010) (lf 9371720692151699734552))) (node (node (node (lf 112709673787531) (lf 9371900838335818137628) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639513) (lf 11007172644) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 9224263839749136498724) (lf 67626206978075) (lf 67626206978075)) (lf 3359007)) (node (node (lf 47830836387863) (lf 9371864818334892130348) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105533) (lf 1126010968322555978) (lf 2105533) (lf 2105533)) (lf 2105553) (lf 3424597)) (node (node (lf 51129237069837) (lf 9372062998708729348180) (lf 51129237069837) (lf 51129237069837)) (node (lf 129207314768011) (lf 90169483231246) (lf 129207314768011) (lf 129207314768011)) (lf 66528305913909) (lf 6862891436130552741904)) (node (node (lf 59927477723149) (lf 88520215658510) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410819158163) (lf 7453223278585886048278) (lf 120410819158163) (lf 120410819158163)) (lf 1153060609606975676) (lf 7822338305145354944536)))) (node (node (node (node (lf 882795696314450053) (lf 8043492070646436053020) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7583703087) (lf 1318932) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 8707754997987748134934) (lf 134704470319301) (lf 134704470319301)) (lf 3227907)) (node (node (lf 43433863553039) (lf 6862999530218191224862) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 17248600134) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967331803290) (lf 115462009143366) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277107)) (node (node (lf 963870386017198226) (lf 7896161325630509187124) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 112713432342661) (lf 9126969352) (lf 112713432342661) (lf 112713432342661)) (lf 16846250187) (lf 3309941)) (node (node (lf 8191210140627843072142) (lf 725157614459142152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130305886871693) (lf 9002956941965119864846) (lf 130305886871693) (lf 130305886871693)) (lf 69827109511255) (lf 9371783738148436525072))) (node (node (node (lf 92918464454789) (lf 7379481341585722294300) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638579221) (lf 141304022384660) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 129752707727386) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 927837191354310794) (lf 9297996769550045495326) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341807) (lf 108862456250418) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 909835981346619442) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 50031738724379) (lf 8043681238323460374586) (lf 50031738724379) (lf 50031738724379)) (node (lf 117661570228418) (lf 909801896485994504) (lf 117661570228418) (lf 117661570228418)) (lf 1080994218401956012) (lf 3416479)) (node (node (lf 95119098552453) (lf 1098966828892192776) (lf 95119098552453) (lf 95119098552453)) (node (lf 14966972619) (lf 90167872618516) (lf 14966972619) (lf 14966972619)) (lf 69827377979451) (lf 7379400274593406222360))) (node (node (node (lf 10403045515) (lf 7822257242551085383708) (lf 10403045515) (lf 10403045515)) (node (lf 65425170161715) (lf 10805788698) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901657) (lf 107763145932836) (lf 8120901657) (lf 8120901657)) (lf 3424537)) (node (node (lf 14161207443) (lf 7379508369780556333096) (lf 14161207443) (lf 14161207443)) (node (lf 516145) (lf 909835987185123398) (lf 516145) (lf 516145)) (lf 778321) (lf 3391821)) (node (node (lf 120409073868947) (lf 9150548943038434689100) (lf 120409073868947) (lf 120409073868947)) (node (lf 50033081294923) (lf 111060070252556) (lf 50033081294923) (lf 50033081294923)) (lf 1657395039200706608) (lf 1144021519950659638)) (node (node (lf 11879653541) (lf 88520081686540) (lf 11879653541) (lf 11879653541)) (node (lf 14027432081) (lf 108859570569236) (lf 14027432081) (lf 14027432081)) (lf 9372076526007534436538) (lf 7896017195049270280216))) (node (node (node (lf 112709673787525) (lf 9150566931048665137180) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622761) (lf 945846092506480676) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195803) (lf 13153894450) (lf 67626341195803) (lf 67626341195803)) (lf 3178789)) (node (node (lf 30238650327047) (lf 9372026947921477763116) (lf 30238650327047) (lf 30238650327047)) (node (lf 1450145) (lf 1098993768604794962) (lf 1450145) (lf 1450145)) (lf 16242262210) (lf 3318163)) (node (node (lf 103364831715482) (lf 9298276023513268551766) (lf 103364831715482) (lf 103364831715482)) (node (lf 8634058123378647646346) (lf 738668412133474318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1675407238955171892) (lf 7895909104260166680592)) (node (node (lf 130304007577765) (lf 738678859104550926) (lf 130304007577765) (lf 130304007577765)) (node (lf 133605361344659) (lf 9224110709665224228886) (lf 133605361344659) (lf 133605361344659)) (lf 115457138711704186634616894) (lf 9371909843336049639448))))) (node (node (node (node (node (lf 1597573) (lf 9372080980121890029592) (lf 1597573) (lf 1597573)) (node (lf 1062952877965025444) (lf 909815644944941070) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 129752439291926) (lf 1744981) (lf 1744981)) (lf 1056895)) (node (node (lf 112711552835717) (lf 9372080982320913285148) (lf 112711552835717) (lf 112711552835717)) (node (lf 67624193450011) (lf 90170758971428) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357895706) (lf 16375513138) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457321)) (node (node (lf 100615582834835) (lf 9297996778346138517550) (lf 100615582834835) (lf 100615582834835)) (node (lf 1630403) (lf 1157559260491448428) (lf 1630403) (lf 1630403)) (lf 16711753897) (lf 3490145)) (node (node (lf 52228882915351) (lf 9372063014101892137072) (lf 52228882915351) (lf 52228882915351)) (node (lf 42336231399437) (lf 115458251046926) (lf 42336231399437) (lf 42336231399437)) (lf 134706483601589) (lf 7379409277394614468624))) (node (node (node (lf 4764852231) (lf 6862945485923151052828) (lf 4764852231) (lf 4764852231)) (node (lf 7583703057) (lf 141300398063636) (lf 7583703057) (lf 7583703057)) (node (lf 134154714497220) (lf 7305649328194964455450) (lf 134154714497220) (lf 134154714497220)) (lf 3350935)) (node (node (lf 113809185431691) (lf 6863008537417445982238) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094009373) (lf 15839010924) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 115462277578826) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 31337759301653) (lf 9372080995515052818484) (lf 31337759301653) (lf 31337759301653)) (node (lf 954873085387358340) (lf 7748371176069194350600) (lf 954873085387358340) (lf 954873085387358340)) (lf 68726792233005) (lf 3424633)) (node (node (lf 270353) (lf 1157509775756574728) (lf 270353) (lf 270353)) (node (lf 1062963875027648652) (lf 891795194289242132) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7986667575) (lf 9298059812248247402512))) (node (node (node (lf 110511187435657) (lf 7822230220953321111580) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987297813) (lf 17248206870) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 909811792090644506) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297)) (node (node (lf 44531361882121) (lf 8043699237328807100446) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341879) (lf 10805493810) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 1126029657402867762) (lf 14967070927) (lf 14967070927)) (lf 3260741)) (node (node (lf 1270064576834289691) (lf 8855419042361449857082) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 114912455614661) (lf 9002956938666584981512) (lf 114912455614661) (lf 114912455614661)) (lf 17114734799) (lf 3359103)) (node (node (lf 98967322140804) (lf 725157614727577612) (lf 98967322140804) (lf 98967322140804)) (node (lf 7583965263) (lf 14093533204) (lf 7583965263) (lf 7583965263)) (lf 1702429936633724986) (lf 6641539518842936737816))) (node (node (node (lf 24740957921293) (lf 9297996768450533867548) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465954168982) (lf 945844442769276954) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564368585) (lf 134151425392676) (lf 14564368585) (lf 14564368585)) (lf 3277083)) (node (node (lf 46732801155093) (lf 9371765739143089799212) (lf 46732801155093) (lf 46732801155093)) (node (lf 96718788214909369626001440) (lf 1157559257941311558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1056857) (lf 3162451)) (node (node (lf 8043618171440365453450) (lf 9298276018015710412876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416455883) (lf 909805195020632078) (lf 120410416455883) (lf 120410416455883)) (lf 16846332147) (lf 6346364587667236257808)) (node (node (lf 12416524425) (lf 1157540562351046668) (lf 12416524425) (lf 12416524425)) (node (lf 185823237144659) (lf 137447141720084) (lf 185823237144659) (lf 185823237144659)) (lf 114852675792889672658419804) (lf 7379535382582227583000)))) (node (node (node (node (lf 106662426919044) (lf 6641539521041959993372) (lf 106662426919044) (lf 106662426919044)) (node (lf 1360121175547961358) (lf 1098966829294845966) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 48933972254741) (lf 1062931982679687190) (lf 48933972254741) (lf 48933972254741)) (lf 2105599)) (node (node (lf 7527046286980976582794) (lf 6862963501421172195358) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 137451705696443) (lf 1318962) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407855819) (lf 111063828348996) (lf 138003407855819) (lf 138003407855819)) (lf 3506477)) (node (node (lf 118209782161559) (lf 9372080992216517935150) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412161093) (lf 134151224082548) (lf 46734412161093) (lf 46734412161093)) (lf 16644636840) (lf 3408241)) (node (node (lf 86441664369572614550798358) (lf 88520216551438) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 100344237589254090412032012) (lf 891790796242960398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664330421) (lf 7600833256674315042832))) (node (node (node (lf 22541129293831) (lf 7527046286976412385308) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879686313) (lf 141301337702420) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 738675009203240986) (lf 65426781003847) (lf 65426781003847)) (lf 3514795)) (node (node (lf 113810124955787) (lf 7527109338470707314718) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107373) (lf 966689) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 134154512400466) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 972865490711134344) (lf 9371864823832450269238) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4899528711) (lf 108860778528776) (lf 4899528711) (lf 4899528711)) (lf 130307900154029) (lf 3539321)) (node (node (lf 1319057) (lf 882794046778015752) (lf 1319057) (lf 1319057)) (node (lf 52232104534031) (lf 10334978068) (lf 52232104534031) (lf 52232104534031)) (lf 113643749955258445950812216) (lf 9372026932528314974224))) (node (node (node (lf 900803498022609028) (lf 7379517370382741323804) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103366442524836) (lf 945844442500841494) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901719) (lf 1125984577425653786) (lf 8120901719) (lf 8120901719)) (lf 3277077)) (node (node (lf 82209907429036952849072136) (lf 8043744273325080887326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325087) (lf 945863684692525124) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 1098987168649347142) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 102814874558611) (lf 9372026955618059157562) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027399367) (lf 9002650696090946486284) (lf 14027399367) (lf 14027399367)) (lf 17114456239) (lf 3506559)) (node (node (lf 1425576) (lf 1157507577001721868) (lf 1425576) (lf 1425576)) (node (lf 5436448785) (lf 16778215444) (lf 5436448785) (lf 5436448785)) (lf 138005018534075) (lf 8043492068447412797464))) (node (node (node (lf 1207006483456327693) (lf 8043699236229295472668) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639541) (lf 141297579900954) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 945846087204618276) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 2105535) (lf 1157554860163170378) (lf 2105535) (lf 2105535)) (lf 1826977) (lf 3293523)) (node (node (lf 33537051025429) (lf 9150566961834990714964) (lf 33537051025429) (lf 33537051025429)) (node (lf 120410282221707) (lf 84671925010446) (lf 120410282221707) (lf 120410282221707)) (lf 2007157) (lf 9371630615761105649680)) (node (node (lf 1417261) (lf 88520082243596) (lf 1417261) (lf 1417261)) (node (lf 133605092925651) (lf 90170020102166) (lf 133605092925651) (lf 133605092925651)) (lf 114852675792886373586534460) (lf 7822320290746845429784)))) (node (node (node (node (lf 11074117765) (lf 7600770212876601507868) (lf 11074117765) (lf 11074117765)) (node (lf 1564847) (lf 141297310679060) (lf 1564847) (lf 1564847)) (node (lf 102762974726248130400632852) (lf 7305793441184017317910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 17043571204103) (lf 6862972508620426952734) (lf 17043571204103) (lf 17043571204103)) (node (lf 137451705688218) (lf 13288128545) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126021967331868874) (lf 13154304068) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211569)) (node (node (lf 118209782210711) (lf 8043618184630142189620) (lf 118209782210711) (lf 118209782210711)) (node (lf 178126521434181) (lf 78074452492296) (lf 178126521434181) (lf 178126521434181)) (lf 15906726091) (lf 3506545)) (node (node (lf 8191075032088930599054) (lf 137449759055994) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 130306155323595) (lf 882783600209592334) (lf 130306155323595) (lf 130306155323595)) (lf 1135041812513849524) (lf 7822230214356251344912))) (node (node (node (lf 40134926082057) (lf 9297933718055750565916) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171789875) (lf 10805493780) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426780905495) (lf 108861986488346) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 927828394321764490) (lf 8043618172535514284062) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16980091053) (lf 17249026170) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 16375529588) (lf 8523604059) (lf 8523604059)) (lf 3440961)) (node (node (lf 1269787) (lf 9372026953419035902006) (lf 1269787) (lf 1269787)) (node (lf 963883583378350274) (lf 134149546344456) (lf 963883583378350274) (lf 963883583378350274)) (lf 139104127393965) (lf 3309947)) (node (node (lf 160532187643941) (lf 945844441561317384) (lf 160532187643941) (lf 160532187643941)) (node (lf 122609439695047) (lf 11006148628) (lf 122609439695047) (lf 122609439695047)) (lf 1153058410180837560) (lf 6346382606463792283672))) (node (node (node (lf 9597722763) (lf 7379535384781250838556) (lf 9597722763) (lf 9597722763)) (node (lf 134153036538020) (lf 1125988427595989014) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973385241) (lf 891797396534116378) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 7674638256168252850312) (lf 9371927861033094037534) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325167) (lf 1157559257807093828) (lf 17114325167) (lf 17114325167)) (lf 17114587295) (lf 3260747)) (node (node (lf 120407194820755) (lf 8855392030659290234956) (lf 120407194820755) (lf 120407194820755)) (node (lf 13490495625) (lf 90169349013516) (lf 13490495625) (lf 13490495625)) (lf 139654084542638) (lf 981891931620196380)) (node (node (lf 1333096278779002888) (lf 1157515273583230988) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 14027448525) (lf 137447141163028) (lf 14027448525) (lf 14027448525)) (lf 9372081034555501002938) (lf 6715425574329711493144))) (node (node (node (lf 95118293049483) (lf 8043744272225569259548) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639157) (lf 17248321572) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 7748542328248197529636) (lf 52232909905995) (lf 52232909905995)) (lf 3408159)) (node (node (lf 30238247673863) (lf 9371900847131911159852) (lf 30238247673863) (lf 30238247673863)) (node (lf 1515697) (lf 1157562556744679498) (lf 1515697) (lf 1515697)) (lf 1712289) (lf 3539285)) (node (node (lf 85837127663781805736280084) (lf 9372081013107238862932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478226456770) (lf 738668407570071566) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 68727329169461) (lf 7379400270195359711248)) (node (node (lf 11068532865974057410572) (lf 141296773791758) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 133605361377491) (lf 7748371183765775745046) (lf 133605361377491) (lf 133605361377491)) (lf 1153060609606910140) (lf 7896125281440327368728)))) (node (node (node (node (lf 1006706695) (lf 8855148809891132719132) (lf 1006706695) (lf 1006706695)) (node (lf 3288702993) (lf 2105364) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771141) (lf 9002902903167637831702) (lf 134704738771141) (lf 134704738771141)) (lf 3260675)) (node (node (lf 43432789794823) (lf 7379508364282998194206) (lf 43432789794823) (lf 43432789794823)) (node (lf 8389107771) (lf 13557309514) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 129755660517446) (lf 6241869909) (lf 6241869909)) (lf 3309875)) (node (node (lf 963870386419859607) (lf 8855392017465150701620) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 117111478853765) (lf 7305586267904576503816) (lf 117111478853765) (lf 117111478853765)) (lf 1941613) (lf 3342709)) (node (node (lf 1318945) (lf 88519813005320) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 1098956382323769358) (lf 130305886822541) (lf 130305886822541)) (lf 69827109511223) (lf 7822320286348798918672))) (node (node (node (lf 110510650499205) (lf 8043564128240474112028) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834773) (lf 725164212468531222) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631495) (lf 134150754304026) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 1187857) (lf 9371783745845017919518) (lf 1187857) (lf 1187857)) (node (lf 4228341791) (lf 115459526115378) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 1062958370958917682) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 50031738740763) (lf 8043699252721969889338) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646665) (lf 7748515291257270468616) (lf 1646665) (lf 1646665)) (lf 1135037413930401964) (lf 3441021)) (node (node (lf 99517145063557) (lf 1157559253780561928) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893197967) (lf 409620) (lf 13893197967) (lf 13893197967)) (lf 68727731871803) (lf 7526974227183351070744))) (node (node (node (lf 13624270987) (lf 7896044218846057807900) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258007) (lf 17248239642) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 108862657576996) (lf 14564384981) (lf 14564384981)) (lf 3473689)) (node (node (lf 14161240211) (lf 9371765736944066543656) (lf 14161240211) (lf 14161240211)) (node (lf 499769) (lf 945864784204152902) (lf 499769) (lf 499769)) (lf 778273) (lf 3457357)) (node (node (lf 6862900449933387776138) (lf 8855419052257054507084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1486237360290627659) (lf 115458116829196) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13577380161132188794928) (lf 981891933633462330)) (node (node (lf 12416524453) (lf 882794047046451212) (lf 12416524453) (lf 12416524453)) (node (lf 16174948553) (lf 1126008766681628692) (lf 16174948553) (lf 16174948553)) (lf 2072701) (lf 8043591147639215128600))) (node (node (node (lf 112710479126669) (lf 9298140883638609985564) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 1062939682818326564) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 13288128562) (lf 67626072694859) (lf 67626072694859)) (lf 3260709)) (node (node (lf 47832447049751) (lf 9372062976718496792620) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105521) (lf 1157559258746617938) (lf 2105521) (lf 2105521)) (lf 974919) (lf 3375457)) (node (node (lf 846764701413228684) (lf 9372062999808240975958) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634058124478159274122) (lf 9529868302) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028083) (lf 8043483056850111528976)) (node (node (lf 103915460010125) (lf 10805690382) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 10066739222) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14093889002893577273406) (lf 9150666008041444212760))))))
set_option maxRecDepth 524288 in
private def p24570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2c5718445085e24d21b4c92b011222ac583855d0056183c3ae84f509e20c0417d831b1aa20e84518813508461f942b4812509fa29441b48d5e9157183c30989390c2224ec278856f0ae224cc18d842890ab016c00740898aba00ac495860f0c2a24dc308893b09ea13c42918d9111ce35d43cc8d6f074e019404488551b0224cc6c28d8d115536162ae802b0c1e184c49c84f106020bec22e8d8a91571844307893b055612c430a893707aa089c0d386131272181418088aa9b031844307893b055612c430a893707aa089c0d3861312721814180857108aa22ae2d887250e4e18a4315866d0c8a1c0c0bc80cd09d604dc0c5809502a622aa6b7c60f0c2a24dc308893b0a46239c6c8855d0056184c49c860509e20c0417d82f5061a0c6c499857108aa12a42d887250c521bcc20c81350fca03946c04d0b8c1e185449b86111276148449589eb00d2359c42a49bb80c2003a2aec92b0c1e184c49c8615126e184449d875d09ea13c42ae85230a42239c4978d911ade361c1d083a700b6019404080890f3221540d3822709620aac4dd86430c5219b40bc817b1b0a108c227845d126a1f941f88d0b1b1136463078613127213c418082fb04ea364c6c5c1350fc935be3078613127224cc22a8611127615c430a89370aba1484497852311ce24ac30282ff05ea16c4393862b0c8a35bc6ba89bf0f32089c2cc89bb041606ec2854d6f8c1e184c49c893308aa184449d85710c0a16c4393862b0c8a185449b855d0a4224bc29188e7125613d46c589bb06ae0e9a4ddc06501021e640d38d6e8abb24ac30786131272185449b8611127618144dd8d8b0aba1c4431587271b263644499857108aa16c26c8c60f0c2624e449589bb1b26185449b8d8b0aba1c4431586851b2211743f2804b03b2237a6c9c27304ea237c02587e49b2324ac4dd83570c1e185449b8d8b0aba1c4431587270c2624e430284f11b1f16c46c6c56f085115763078615126e18142ae4d8b844a089c46f80490f313626278830105f604d26c3c92b0c1e185449b861112760c6c497852106ae26ea6c2c1371256183c30989390c2a24dc308893b0c0a13d4278830105ea10a40be856f10aa16c46bd816d0e4e148c290862b11ce24bc32283a701021e646bec2271adf0f54068492b8a26183c30989390c2a184427885391ade35f422a8459126624ac18d84229b07089c1ea85629aff0a942f74d7d9ade185430885130a7214ec307830105ea35f46bf8d8190aa02240c04d7f8a3e183c30989390c2a24dc308893b0c0a13c418082fb09620aac2f78d7b0e760b8c13982750c52237c3f2870f026a158c02583d1125535f630786131272184449d84f10ade15c421289329af70aac25885b10bde35e63928d778e7a1cea6bac4f506020bfc04080d89adf35bc6b9c6130c2a142a6b8c6810d931bf43644d6f8c2a1844289853b0c1e184c49c893b0eba0bec6b68d27122615cc5564d6d8ad213f2331c6310cc535ae09e8d698b7e29ca6b3c30105ea06026b2c5190bb1358e30a86110a2614e26b0c3eb0ddb0004376870d0c3d345e30a860f1a2d18d639886349abf110438e4d5d848e06e2269c47f07d10b3e30784d309f105661678159033520de6ae829f053620da6aec82d0552219a6adc60b089e12cc2754d5187b635426a1c4ed0c1e350a0a9c2ef09da066a0a7c153029e003a6acc1ab02f934ee2758d3b0831355e27586010e8e1bfa1ffc3ff093135562b384fc9aa708ac1044d5186360d626a7c059001d0596233842482c7059400481629a8b0c141ec84c71a8a13e41b384670651353618d83a29a971ad41734d4587b2351427c43ff87fe10042b5849c9a93002c030833b0789351e18283269a6734cc1734d4586920f126a1c3c50a36154a6a0c059011534fe318870a9a7b18ac393468b8e7a1a2a69dc7011a731cf437947078c5e1c1c2754d37855234d6256852703f20e4c34786e18e121b82699c6b30e8f1d243a34d3186ce126232ac7330ca91a8e39e86a29a5f1bac332c7210cc9275e28a853e845f08bc15981bb13ab275c4ea83029a5b08bc15981bb04092a2e5458a8d060534ae0d6813309e20c0a694c07b001d349e0dd82b304a1349628a84fc9a4718bc35d4a1f943a287c1814133835a04ca690c305001d347e1b18d1d8daa1baa68dc7210c7d346628c84fc866f0c1c19b4d178a321542300c6070c01345639e866c9a2718342b08d1185ce1c4c38a86b89a1f1bac39ac7210e690cf6005833c8e3b0c1c19e46ef87d2188e377857d0c461c7232bc70d0cad3436276830105de055c24d80dd0331342e27a800f002a342600883a68c43000431186208c7b1ccc31e4ce399c60d9230ec61d0001341e00a800e8dab1c8436a46838d821cc434c46278c4e1a0a682c30900320e6c1944d038c2a184417f82f500b600641cd8539040e0242680ccdb0dcd335e0008cd703711936398864c99ff05b40a24cfd8ae615c467dc23719e20fa267cc6fd0ddd33de38686ec99eb0d2c2844cf387d608e4678c6ef0dfa1a7a677c019001d33b60b680ec99d7039c51a4ce98d3219f6398867c99cf090c11b46398e6218e234ec70d0d3933961b18ce380021b54670c7210c39337e66e83148db31bf436c4cdd8da6336e39886c099b306dc0008cd78cfa1cc430b4cd580ae003a669c4410809) (ReplayFast.packedGroup 6 0x261c03286ad1002069422e82750e46248c573823115ce044c3078615022223643568801034a1d8418082f502fa04dc02c814f198e003c4a7873902a20afc31989830cea12e40c74cc78c22183c30a89890c26261c39189230ae60a9408987610c0a01640a7800f129e05444c184a30b7e17aa573c60f0c2a044446c86ad10020bec17780ef159303cc6854a89834a12c40718da2950b04ec6b446878e2a1a1a51cc1150e39288e0d28d9e8e470bec17a8939049d1ade3098611083a1a962b485908cbb036c6a743ef85ce04ac35b825d8e521972089c60f0c2a1ab440082fb05ea005c00c8113049e3602089c6110c1e18544c48613130e13c417d82f519d5044642586150c1e18444c487610c26261c17d82f505de044c1338111001e005c00c824f124615cc6c08a84829736ac57341138112212c30786130c2a261c356880104ea11740d280650c2226243b0830105f60bd4089800f002e004400c824f124615cc35280ef029605f4118c8830962038c6d189330251052e07786110c1e18544c482f510961d84089800f05f6005c1278923054a1c8c0088613130e1ab4400827508ba069430284f506020bfc0ca80d70f5e052c0948a2313ee268432e825d018a18ac0a6c6b705cd052e30a860f0c26261c42587610226003c39185a312f60bd417d8017049e248c00c86ad100218444c484f101c6039c4418973010602140a5814d08460fbc4738541129e260c2eb88f50b7e08c466346a59b02294c4df81251469044e30786130c2a261c27884ed06020bbc35285a312f6044c22480df0331212e18080571b251a9630786150d5a200427884ed0d4a036c06f8a55089236d2352c4ed06020bbc352819882930c0417a814902f91c8e56486150c1e0bec17a8017049e2a2451c824112451a96077860f0c2618544c386ad100209d422e86111312181418082f505de212c0be856f110616bc25882ab0e461c9431986290d4a1cec13085eb057637026dec6290e4a16c26dcc8e70a8223d4554484b8c22183c30a89890c26261c278830105f60bd406e80db04a610940be892312e6212c2b98a349b6b03ec4bd4db385f60bd412c4ceb885209644b98ceb124535be2b782529a87185430784f51a86155a67ec1a5025a0344537c65d0e521912356cdb11ade03bc30a860f0c22262430989870c0a04146d98109020e037406d88d9110625ec044844f0b4609ac1628a6f16062b2409d813919fa16bc39782610c621ab26b7cdb51b6203bc03286150c1e1d8418082f505de003c02b805900b635bc0a9888311b236e46df8089021e25ec25e8dbd0c22183c30a8989055612c40d1860505ea0bbc0bc866b0ce618cc31786750e86063c2f582bf1b8316e4149894e9b7f1844307861513120aac25881a30c0a13b41628dbf02f219ac33986330c5e19d43a1818f0bd612e42dc849d130536fe307861505ea0bbc6dec139051a253a6ddc7490d4936e630786150c222624309898705f60bd46dbc56f0ae6094c4914db589e20c0417d8011026936ce18082f51b62036c0be4d6f86020bd46b74db186020bec27881309b5f185430784f506020bfc17a83a306de017c030836b130603540bf815312d61ebc44188d9013604ec4fd4dad8e1219826d5c9bf06862b5a6d4c5130a75369e02f800e9b4b144c2a84da3855605ea6bfc5731afd368627586478cba1ca4381462d8c5a191a0adc15b001d367e096893302f536760f081c69b370f9c67882349b33294456182fb05de099c584825f0111364e02c815291eb1854308860f11ea364c4c44d97900a168c3fe4d958c261844307898b0b4626026c9c5251201364630a861105fe0bd4102854091eb185430788f492cb09d46bd491b8c2a184c28848f58a42149c47e48e79272358c307861512ca18444b4891b0a46239c47a4ceb8ae633aa562c573150b2a1456282411469246e6b18ac312722a043078d8d123609045184d8d85f60bd41274d8b86ae0c926c4c3191ae335c40db4d878c62192a6c2c2ff1272183c6b1861112d218544b282f5041623d42918aa89b03184c30884f10b2616642b484229aeb13d418082ff0126024402b80d69adf01640be4d0b84ce0222571c4f506020bfc02480d89273184c30a81e30a1524de18a8d71036924d630a86130c22164c27d8538926719b439e865a925f18b4389492b88ba35ea039c2ff05ea01cc0e089138022082a039c2ff05ea003c47381bb00a201cc10448e785fe0bd410348df8c2a184c285804b0a1122ae06f800e9097039c072884a8ebb06c412c40898c2a184c04485088abb18543098508811324ac30786131272185449b861112761d74044892f0a4215744998571160e1f9456985910ad22bec2058a308fcb184c30882fb05ea1664194801b049d15763f2830d0c1e185449b8089125e0f34308893b0a4212b430989390c0a0bec17a855d00ca0e4c36e86df0c5218b438787410ac60b8411082250bde239c46f856f0ae6244c3ccc1bb04b115763078089125e157401584f506020bfc06c8d0b0f311f962ae802b09e213d41ac860f0c2a24dc308893b011224bc290892b06020bec518813508461f940928a5101ba110408e436981b6003a044c089125622ac583838106d20cfc495860f0c26184427884ed0b32164411d856916122bec56182350d321864360831515a6)) (q (ReplayFast.packedGroup 6 0x824088860f0c2a068c308898909620aac01580ad12e609bc118817900da23f41c084bd1002184c4c3845d04ea030c0718923008a03bc17d82ef1b2206ec13381d086d318443078615131212c4155802b015a25cc13784bd1002184c4c3845d04ea030c071892305f60bd412942318c1e185401580ad12e612f44008611131212c4155826f0c26261c22e82750186038c49182fb05ea35bc33686290e4a183c30a84bd1002184c4c3845d04ea08c2061c1a3018509be02280ef0c2a183c27884ed06020bec17781370332236409d826f130502b6054804501de1844307861513120aac2588613130e181427884ed06020bec177857108aa02b409b819911b204ec4c1849d093216e41f085eb0e7e18ac37a841701ca0da2056c60f0c2618544c386111312011407782ab096213c418082fb090d02a602280ef0c22183c30a8989055612c4309898709e20c0417d862f026e02b401580a912e6121e1b48455034609d407280c3825a24cc0bb40a9815a18bc30a860f0152260c2488061008a13c406184230c2a183c3b08d068187125407786150c1e13c418082fb05de343409884db11b102b631786150c1e02a44c18495008a03bc17f82fb05ea0bbc6958801015a343456488d88167026c50640ad8c2a183c05980ad12e502ce30786130c2a261c17f82ef05ea0bec02280ef1a56200413a845d0c22262430285711b7a030a056c60f0c2a18bc0308761001e101c307861505fe0bbc17a82fb008a03bc695880109ea0c0408880d90f5e18bc0548983092202cc4a98035133626e403483e91b0a1b9c056861913621b0418c40b389e20c7c21140a98c2a183c24384b312f6011407784f109da12d44b582ef060212e446c819d0776111c1f08611131212c4317813706b6137404a80a90f5e02cc486821b0ba618cc37d84890b7211bc06f806102d6059c17a828e8ba7011407786110c1e18544c482ab0962068c17f82fb05ea0bbc320866b019e05dc01581251a562002243c6110c1e18544c485d3129e16fc24345d38ba60bd4177828e858709ac16182e68cef161c27e44878c5e04dc1ad86110c1e18544c482ab0962184c4c3860505f60bd424386fb0c661ce46db85ea8ba711bc02280ef0c22183c30a84f109da0c0417d82ef0a3a174c2b58267089202244bd80fb06d118be02280ef0c2a183c276830105f60bbc0cc88d9097a136e5648800897b01140778db084df09bc1b4c131100109be307861505de13b402280ef0602066446c84f101ea25ec0c7c3ed0891056e6bc85ae818b0fb421140ad8c2a183c00a831d0642254c4b980ad0189056617a82ff040a18543088db8808b1844307861513120aac2588613130e181417d82f5008a18a439d893902b2147c6bf85ef124615bc12c41598222276c0ac860f0c2a044417a82ff1272082c47e81f314ed0566307861512720114314873b0c22262415584b10c26261c3028d7f0bde248c2b78db2821b1984317872d0b61042e28f84f505fe0bd40308209074a23d4473410580ba0da2062c60f0c2a13d417f8301022203643d784f105f604d44d080351001030e307861509ea0bfc180811101b21ebc39d86f30cda18444c482ab0962068c30989870c0a15c422a85ef0a3e02b46d1841900d20c341d38d84815b185430784f106020bec072813510010116308860f0c2a262415581a30222184c4c3860509ea13c418082ff0cb61c940618923008a200422e8275025604a401580e501b225cc3d78033006a238c4a980ad036206ec47e80671b1e087c186831b11ce0f3c69a40ad8c0a0bec17a810a808b13c418082fb0262044430786130c2a13d418082ff015a1ebc06c8045008e1442056c60f0c2618544c380c512f6030c491826f015a09cc08288e2815b183c30a80c3124603144bd86b503461844307861513120aac30287250c26261c227826f05ce1c04278830105f60bd409a8105015a004c085c2590ade16c2056c30105f613c409a80bf0c1e184c30a8987089e1d8430282f500a202b4007818f04a615bc2d740ad8c1e184c30a8987089e18444c484b10346044430284f509da02b446c84bd059213ac48683cf079236144b58daf01620dac1a683c4815b185430784ed0602042c04482bb0586253c48680ad02b1041618082fb09e204d4015860f0c2618544c3844f0e02190c30889890962068c3b08605009601044a983d309d6356c06784bd1306025446c810502b6054a062c60f0c2a1ad430889890556068c30989870c0a043408788d9011209ac16282e70c1e185406189230c2613c418082fb026a031413787af008a1442137c1110c2a183c111821f11c634b447e40c58c2a183c023804b0f5e088c47140c38d6a19dc32d86110c1e18544c482ab0346044430989870c0a13d418082ff04de044c40086ad09b6113c22c897b12a636c4086810f11b2022416282e70326025406a87af018a185430784f105f60b7411180c311c6064c02588d9021a04ca062c60f0c2a184c4c386ad08b2254c227897b09b6196c089880104de1ad433b861113120aac0d181110c0a273c086810f11b2022416282e70326088c06288e30096266a356c60f0c2a184c4c3826f0c2226242b98725046318142d8418f8c1e184c30a89870212041c4bd85a30111044e13781a308ba038c09441118c22183c30a89890c26) (q (ReplayFast.packedGroup 6 0x183c1b480150076056c10ec441023505de08581768187185430880c311cd042e309861105f60bd400783210036093c2cc408982160dc404441c1860e00541a6832482b723d457d8a310c1e13c42118ad3081621d403688f68217056408586b702ee239c47a86110c2a056c0bbc4f507460e9c28b848682b715046cc410b86020bec278813105ea06040ac856f008a184c30784ed0892056c11881c10a4605dc442810b10f10706309860f11fe23e4085c5a3021505de27884ed089215bc0ac82f50602060417d813102b608c40d280a9026e0c1c30a86130c22183c302821d02ee25fc07280fb12ea294421181c10a8108c6308860f1b2a042c4c0421d8c0a09ba0adc0450c26184430786050faa1f1440288070ffa08c415484b104d6148c227815b0bdd056605480a7060e0bd417f820502b2003c06f80db05f60bbc68582f505fe082427884ed04b611240e88d2d126a08746c0437185f60bbc133410d834a09d422e810d025105de25882ab0bde05dc161c74305271c24339426f84ea24aa118c6130c1e365a10ec3070c2618442cc81c186360cea0acc1c100363602085c0fb14a902a608580a882a714541d2410b85ea0bbc14640b181622204434813f104902c626d88bf02762532057c30709f902a617a830102fe029c18386130c2213d427682ff0152054c24e849b015e15a405885930b220fd400780130382042c06c843482a702a417a830102fe029c18386130c22183c27a84ed05fe159c2ea851d0a2a164424c83a504120fb41fa84350676003c01f80d8821713d41b684870d6e0e9a058c2f505fe081402286110c1e2544475852302b22aa41b68486815302a4308860f0ace175a054c2f5060205fc183860f09ea0bfc05480af129a02c406a81530f3a22fc09d89d313f6019c03480c1013608746c289a712860824102852f002636741dc8677046102c630780af129a0bd4180817f0152029c27884ed05f60bbc0858a7304de299423f8a69016204c40cc8a410fda2b2445f426f860e184c30884f507760de41bf84fb0a2e0ce42c8810f86360e9a085c0950c1e18444a882ab096225342b7832b008a1814276830105de04ec45f81990162042c58285eb090211e439c8af70c660eec3718943078e0ec2085c48313ce05b451740b1860e03742b48cd2815f297c55b8289152102a6308860f110e220443485bf156d029e2b7830105fe0bd4085817f06e2017c053820909120bd4177828d00be0a4c05480950c22183c05780b104de043c4438825110221a42df813f14e502a6308860f01510a4e308860f09da127424c85150ad61752087c2f505de0a3428f810f03461844307860512a2253445f84b1055617bc25c82c902761d140c886310cf5043e30784db14bd029e1b8805f012a0bd4180810b02fe000c2b783070c2a184c30884f509da0bbc2e984fb0b22176428f85410a2a353424e829306720cec05380af016209bc2b1821d13b6184c308860f0c0a13c418082fb021e04d403387b10f661ea43b7845912c90876308860f1202225447d8a8511d5043e0d18045043a184c308860f0c0a13c418082fb0056013c098810f011218641ea8067019e240447f86490556348c16146198c26184430786050f621ecc3d4826b08b235ea2ecc05f060e13d418082ff074a239c21a88f501b2029c57789eb06720e1c1a68ad28ba7017c17a830102fe13d424383a5086a029c22a44878c2a184429d437185ea0c04085817f09ea0bfc06a848700c610d41b5837108a910d630a861111ce150447a84348ac70114308860f0c0a221c3c08839106e0f5411385230ba61cec314870f0ac5174e308860f110e181427685ef0bd2128c2dc849d1101136e09e813911ad122618386150c26142c19c834b091112f61448cf2891313d41d1848903763602244c2ff05ea364410544878216185430882ff05ea018c10485170a720dac22a426f8c1e09bc42044558c2a183c2a8426f8c22183c487890b1ad62422085c4f506020bfc17a810b00ba03540c0826f11ce358c21ac60f05fe0bd44f5820906d30da43c0806d0f250da6034806b107109be03084f50006185430982311a9a1422118c4f507460446183834b064d011630a860f06020bd408880450302220a056c34d009d02a628a85d8808b0444307861509ea0c0417f82fb05ea0bbc02280ef015a036469587af100202a44738069133604944e540c38a8223d44f540a98c1e184c30a898705fe0bbc17a82fb008a03bc0568d2b100213d4180811101b21ebc05486111312030c11885710ae625cc4918d4d12a6246c01a899b00ce1e6447e423189ea044405483a50a3e183c3098615130e0bfc17782f505f6011407780ad1a56200413a845d0c2226243028d7a818713d408880a907460e9428f860f0c2618544c382ff05de0bd417d804501de02b4695880104ea117418080d90f5e18444c482ab0962068c30284f109da15bc35b85ef0e7618a438087250b5e11244bd8433086a279c4dc80c709d502b6054804501de1844307861513120aac25881110ec2184c4c3860509ea13c4276802b015a25cc25e880108ba09d41b4856f018636146a683a50746147c20e85ef0e7618a439285af089225ec219843706762b82061c1a30c22183c30a898909620aac01580ad12e609bc118817902220bfc17a806d11fa) (ReplayFast.packedGroup 6 0x221c0408180814f00ec278842507e20374053404b8c2a184c67a4041809601042ae83530696020e01d86110c1e0c0427882fb05ea096409a810b0852249c4038a3501ce25da03cc27303b5012e02086110c1e184c30a830109ea0bfc02587b301ae0d4c284404b8082012c1a9804b002602fc0f680508097010401d86110c1e184c4c584f105f60bd40258065002e01e44aa8083146a0d2c21480b392ee02162ba807e81071844307806500f2255418082fb09e204d440380410076020444380e512ee0d2c21440798c1e184418082fb09e204d4403803b0c26262c0228035010626fc08689a08097183c308830105f613c409a8807036200ec17a818100f2221c07280e312ee249c214804b00ce24040dd8d7280970c34308860f0c26262c02282fb05de266c041803312aa239418d822f0185010601d86110c1e0c0427a84f105fe0bec17a804101ae1ecc02581350302201c443807901c601fe129892680f3272c4d080c113ed012e02086110c1e1d8c18084ed05de012c46d819d033601e432e40778736016c046404b8c22183c03b888700ca13d417f83010082035c3d986131316011427884ed05f604d4403807900fe0c340418955010a00cc472804b13ee026404d890f12da0f142a689391a050216020860f0c2213d417f830101ae1ecc03b888700fe13c402286131316019417d8135100e0c34041895500f218544d0804b0a15020e22e83d5044e069c01a80d1068a192c35f86d080ff183c308830105f613c409a8807007613d41ac842912aa25dc01a80e5134101e601d86110c1e13d42788019002e0d64085814b12a901de308860f0ec601e404188db00ee01fc00740838c22183c3b1830109da0bbc0ce819b0cba01fe00c8085010601fc48040798c22183c089895509ea0bfc180804101ae1ecc002803b0c22183c3b1830109e213b417d82f5026a05f4403865d01be054401a8425088e26144dc897707c6260203bc60f0c2213d417f83010082035c3d980450c2a13b402d807700f20f14480854112d225b429280b28227010427884f506b20064040860f0c220bfc18080d70f661d8c27682fb05ea0bbc09a89a102fa201c019865d11ca067450b8d4311b603cc0e5893a810300ec308860f0ec60c0427882fb05ea04d40be880700b2003c06f816504a625dc0738926809700ec308860f05f60bd444380e501c625dc493831b04b206ec04940418c22183c309898b0aba05642ae811306ae0104307861102b61c4c38a872b0c26262c302808111ca012c0f6880708ba042c2d8415b808a18142b0408183aa35ca03fc60f0c2225a401d80450c2a07bc2928541160e2b4c0868a30808f03942558a22808300ac01d86110c1e184c4c58045060213d427882ff09ca138c1ea83cd0f6625a406a8049008e020403f806511ca201c480888704e60a9c51180e50081044e02286110c1e089411388e500921eca086c03b0c22183c278830d08260102085c03b0c22183c309898b09e20bec17a8259085201ce493857512ed010e5838a81048e28c2020c42912ed00fe3848648807b089c1ea80cc807715bc308860f0c26262c30a860506020bd401d803d0aba00fc0c088870082201c13a845d0b621c9c39486450e22010c571850a8087068c01580450c22183c30282ff05ea1ecc026822707aa360c0f6810b01a1010646f803a807f00ec308860f007e237c403403f80ca00ec015856f0c22183c309898b008a18140d2827508ba16c439387290c8a00fc6be87b2807f184c01d855d0c2a0124285403d807600ac2b786110c1e184c4c58763008a1854302830105ea001400a80111b02060444381a3007e255428883d108b2010401e88070f6609d411385b10e4e1ca4322871101a2360c033851f00e6240201fc6110c1e0bd418080110302221c0d18013005615bc309898b008a181417f8043007e201c3d9827508ba089c1ea85b10e4e1ca4322871101a2360c085c0670a3e082c480403b8ade184430786131316181418084f509e20bec17a8135100e15740ad80ef021a042c6c083590076044c00b824e8227183c30888070ec60c0427882f50cba05f444380e512ee108c06e8441001e212c08d410b8c22183c309898b06020bec2788135100e117413a856f0c0a16c439687090cc206940ad80ef0256157439387290e061c9439e86dd0ec613d417f82f5061a1adc0bb810b063625a4110818101b2221c3d98113006601a449388e51a5a030a110c045079a184430787630c0a0c0427682f500ca19740be8887095e13ac1c7835b0932261423b847b14d1042e308860f0ec615740bb86050ade0c0417d84f1026a201c309898b02b603bc08682f512ee0ca4072888702fa060403c80db021505de18e831f0fc9056e2ae86110c1e184c4c5856f06020bec2788135100e09d4302845d0b621c9c394871102b60d2c6b98177066a25b402283c71b021844307860505f60bd412781bb120208842b041778c1e184418082fb09e204d4053880682b71574308860f06020bec2788135100e13d41ac86b709e213b422380a78c22183c17d82ef014d0566139827511ca012c40340a784ce029a054c0591155029e118893a811312c46d182c30bdd00ee0ac80a9014e0c1c30a86110c1e13d418082ff05ea060404480db02ee239c2a080c306d2035406c8195001e)))) (q (q (ReplayFast.packedGroup 6 0x166237ccd330ae91bd636a83628de7198431546e588de0fa2367c4330d9d1b8e19f86a686230c4419f83210d6310ac35846df87ce1b7619f842b06411b460f181ce8d9f097c080467786ae19da360c3850631175e30e86a70daa175a049c69d02f9023e0498003011d14462a585108d7f09ec13546bd876a0d3c18f46bb84be08e2317c3a90c5e0c7a35cc5190cd11ade33083188d6b00940d045d78bae0d82359ccdb06291ac61f386eb0dce1b5466d83610bae0c42356c33f063d1a9e330831485ef14646aa42eb804218720f4c1e904c60742109c02102f9079611d8234839b0bac17b821303ca099c0e646a18a3217aa34bc21303ca073a34ac161035613e2349c40d07cd1a4668e83648ccf097c333468d8dda0f9a342c71d06420ea419f8cdf06c119ee1a3831e8cf30d2c18f4677802a351a33ac3a5064519ce24382e68cdb0d2c190466b88c609aa317c33f0c5d19a618284fc8ccf090c11a466199b60002329c1d503a1194600f81a08203049401081010cae05f2327c38b00e1192e00f86208c93188434f82348c8f068436d83608c8324bc061424b8496077c0e3463f848a08d231dc5c909f918de3928d770a9918ce10981dd039d18c61e386988c5f0e1418a462b870a102c18c462984b6074a312c1a50c3f0d9430dc42b07521c7230cc481063e0c841d4842b06ca34740d2461780421882301ccf90d0117fe02c8cee8bfb08640e745fb87860c7a2fcc2410bdd17de20682451b35175e19f83a9063d0f4620585d680e3007c060861d07a201c22fac2430bdf08d467481b88bdb016400c8d208bd70c146aa45e98a320c1c6aa45e78e0e1d3a2dbc3070b6d176600d81c88baf0f9c2eacd010631174e183865c8b6f005c32e41a589020faa0d1c4e5125e0dfa085c3d3021501060d280408113068c044404788ae011a2d8c05d1a91043622b810c814f182405345af8c1635fa2d1c1a31b45166630585b082f3068c0bc417b834605ea2c9c6070bf915d630385fe8ac7181c2fd40c9834e0322065c1a70195158630585ae8abf18242f440d1834e0342066c1a7019904b60d2812c82530694094412b834a04aa2a6c6090bd5150630485ee8a4b18242f344eb8c1217b2272c60d0abd136e35f869089131c2437c44878e1219e20d0c6b1034111ee35886a088f31ac432944778dfa19a222cc6fd0ca1113e38a86e4886b1c5436f44058e2a1a52201c7150d19100639486ce87e31ca435343e38e1a199a1edc70d0c9d0f46390863a84531ccc11443cd8e6618da1e3c7310e350e3e38584ea86ff1c14275437d8e0613aa1bdc70109d50de637f84ea85cf1aec17343278d720b9a114c6970451000630b80008343189400040cf834e033a0c9c1a10325035e30880d680ef006403b42a580360c9a039c2a500e500f60d3803c86ef18346c1437188ce35421b4c3db1a990d3613e8d26864b0c1419240d5835e035219dc30906f506660d4819886530c14194433986161002191c30506450c86183833a863f0c1c19c431d8616100a180c30b08090b0e184837685730c241bf4135835a04d2097c1ad025d04c60d6813085530c241bc427386120df2137c6110bf109ae30985b6832f06a40cb42318c1e180a117c6110bed089630885f4810b0c1404242218e521a120cec2e709d634fc35e419b8d660b9a0c8c2e70d7e1af20c0c3c30e3905fe3a4869282fb187c0004177818202820adc61b00010566237828119e5054624283648243036c0ca8120829f27cc1c58b0c8297026c04e8898829325844af852311e1044e0c1802501460004670863e821b068c07282710259042e01a821f00ce33f206cc58309f9035e15c85f681a70f6c27c40c38c1a158205fc61104fe162c2db40b383560602053c2ab0bd9021600a8d8a8107118426683d909f102060d38069095e05ea03fc1a3054e019c0bd40738c1212a42bb85ee808309d422e84eb0c8e04a201dc0810106010402b80950c22183c3b1804506020bd401d802b01a6003c3d9807f034e089c1ea80cf110e19040be814f029205443a4813712a2236c4c28675057e12e40c8403b80760bec17a860f0c2213c4039842912ee184c4c580850c1e184418082fb09e204d4403803b00e610a44bb80830ec60bd44df8a3501ca04944438a530cba05f2041c0730022005c04140818c22183c6b3888700ff01cc01d86110c1e13c417d82f5085225dc04080e900fd0206308860f007613c4039842912ee184c4c582fb05ea021451a407380820254308860f008a18543098605060213d427882ff05f60bd402580a70102015c02e805f02fe221c0d180b301b21ecc11383d5017e147c6c187170e121924067803d00d225a40398135100e00d407289551aa225da05fc4f505fe0bd410483a5086902ce1ab850880e70104053808100ae272c01d8a350c22183c02e82f5060205fc443804b0c26262c27a84f105fe0bec06c813513421ecc4038033006a01a403388e512aa25a44808d511a5a01ca053c03b0c22183c309898b060213d427882ff05f60bd400a80190036060406c8259026a221c3d98927100e038c51a89a10aea00d44bb831f12a90206308860f0ec6003c040803b0c22183c309898b060213c417d82f50aba28d41ab8135100e029c05940818c22183c18084f105f60bd42ae8357026a201c053897701ca) (q (ReplayFast.packedGroup 6 0x12f430a861305ea14241a98939026607bc2cf85d31ab235d2099c0a900861854309850b1272075449b8a8c809702a402184bd0266012c56d4133954202a402181330c2a184c51e814f07520d843698cdb02920c520a7c03b008602a452c84bd0e3a357c21583d11609052619f8508826702a40218aa10e7a1ecc00c814e815302a40a481c10265052639e84f5074a00641d04133815204cc00c84f10846005c1288aa10c2a18446c68d810e7605241c28a2715ae2aec122891f0a4224820a4c6130c22256c4ac8ac5123104ce054873d0c2a184c17f82f50266082c0de850a826702a444281330e7a1f5400d88788267094430988f3117e0522054c4bd060e02a4007813300ba1d82099c4bd04a205540a4813315421854309860f1a2e14642a987610ba60bbc4ed838b117e258a177c4bd0aba0cd444282ff05ea1cf4104825102aa052425e86150c2621d428583531272072c3ea859d0f25055605484f50e7a0e842ff83a4815302a4099c03b148d02a6308860f09da0bd417780dd01b61c8201dc6a50152184c30884bd01de04cc01d815512f902a6099803b04a202a435280ef097a1854309852112f205560aa87ec826702a435280ef04a2010c25e84f105f61f9409989c50712049451e43898c2a184c3088388807702a435280ef04a2010c25e86150c26184427882fb00761f9409989c5147a04941c4c7ff0a42200a01dc03b086607045524383859a15d201dc043007610b458181c1162100ee021899504a202a401d84bb15420e241c186050e0e1d3c2b140a9897a1cf427a8591015107063fe84bc82ab13c4276856b089102a646d8d170c261a9407784f105f612f405481c102661fe446c872b04a218544b1887505fe0bd439e88db041213b417785ff066a257407a88c902aa0662054ca9511b2094435286150c26258c43a82ff05ea1cf446d8209002e03bc25e84f109da237c19087610152112246fc33f15420c5436286d506c20ea468b48db82ae157419f804315b612f41a989c500421a9a46cc4bd0e7a13d42c888d88bff12f418385ff0ec1236635282510e7a185430982ff05ea258c10388748b3f094402189f303e62a322cec59d0b3e24b2352c6a5117f166c55948b584b610ac2fb48ab8e8e15d244ac04b0f65224e43788c7027224fa447c0df09260582442c25115420e2c4ed479d9016224c09e888e8ec312f4308860f09da0bd417787ed0ad61c8614684991ac9055e02584bc82ab1844307815702aa3592352c4bd09ea1cf412881490b23012c1d04127824e0672128c73d00862c3425e82510ffa2bea128c591097a1cf449c8a8107c2010c58686150c2613c417d82f51a2e1fb42b38ac3160e0944121850900960cd45698421081224722c8c4bd0e7a010c58685e90e7a24e45408b090c26183c17d82f5160e2b0c12882430b4a168449241498076239a021cab3097a012c54a8613097a010c27a873d00960e845508611070a239c44289390c26185417f8509097a2a8402183850bc22ab427a873d00960e8447385bb067e16e430884ed05ea081c0a484970ad21644203879d06261c74362845587521c82021c04312722a8439e8afb08fe16e42768497097a012c56986150c26142c0ea861109e22a0422a8681036e08ec3528b07084210244b8857312dd1a9625e804b1b011156550873d0c26185428484bd00962b4c23f833f0c221b2436c8761062e0d9458384070752164427d845480871cf425e804b15a618543098509067e142c0ea861112722a04021823b036e1a043648317080e1a946d94043897a012c6c089390e7a2a0425e804b0c2a184c2848ad3067e142c0ea8b07008606dc34086c9062e104c51840438e7a010a443c011015122162cd8966897b12f454e48838d920c5a440c94b027221fa3d9c73d0f662c3243cca9505f60bd417f82ef143e1cf455486150c2213c45528423081623bc4ad852312ad052630a8611029121d6309861112ce148c479486989020fa2356c6ad062d212e34e8234897b13fc5594045890612f201dc0450a4200ea420c061092209ca41cc8b5114e03ec3e448258b7622fa403c05b07360cea402c207011520062f2819c8ffb15ac3f6c3071a311f961c081c10f651f565548a7703e6276a3d8c0130f611f16059815e8f672bdc1c28ada8f6307840e2473d8e7a1ebe19f855c8e7b185430882ff05ea1cf4289853b0a720e7c49c82048f53091c0db473d9ac60e0454a86130c2a142c49c81d50c221cf40f78da88e7b24dc53b473b8e7a2b5c39d8ad1081a289a3cec4ed07da125a3c9c9f1142601c44e047818a2613f23b7ccdb062d1cce39984e48ec7185430783b90aa11d8667c86c908120c5c36e83e48e9335dc1bd473d8e762bfc2058a348e7710242098a2e8e6724bc3a647318a2e0cea0d3c1a706fe0df4316825d019e0b8c096472b80360c92394c56b0926037c18e4727867e1432314c20d0c511c960f186d103a2071c13b872385a2099a390c6d506c11c6e6bb8d4a8e2b0e1418c8363080e11bc18e471384b60742388c1e303a11c3601285d68e17104c18c40a9861602a20a1c17d07c6050a384c2b304560c0a382c385003e175a381c9e713ca0c0a380ca6914ce0c0a358c44502350c4618886c50daa0d841d486b10e391bfe0008cdb0d811bf6234813083cb07940e346fb9a7a) (ReplayFast.packedGroup 6 0x153201cc3bf016d00be07b827d037e06b40d487cb03561ef40088017000a000c0d7803903c2057c3f38139134a296c0ec802f0042025c3e88a3f13f203f408c41e18006001400b8011007206b40d487cb03561ef400381e102c21fcc09d8a5b03b2000c0d781a905e6025c4fc8215016907660ec800101d21dba0f0c1ad03561ef427981e101d21fbc21183f309fa1744119c2f305da0a3a0f0c2f905e606b412741d9800219f40d781ab0d4e06e41c081ef011d00e64d78a7903b2078414085ff1496185c010869f000218d401c81d503a2096c55c8241046517fe0d681ab0f7a0be40d482f3023603143f780e9049f093c3ec41e1835a06a43e581ab0f7a057c3f3813914c107660d681a90f9606ac3de81610fe604ec53041bf81ee004400b827d000a000c0df81d9135e00b40928a4b03c2090455c41e1835a06a408c825b0c922ae20ecc003000a03dc00b8011037e17fc0f080e30c3606a407b801705f20bcc0ec80970ca50766019822304e20324322822103b1194e127889e83c3000c00280f7002e00442ff8033037e0be40d582f303c226b230dc1af0356068400086a70d9619f41c08317011e039c0f781b88bff06fc0d481ab035a010c3298813105217fc0e58119109e03cc4d1802d000117fe0d581a9102606fc17c81af05e602d441e8099140207861278241108906fe0d781a9035606b44d481250066290c08c81bf102620a40e580b503c220f20dfc1ad035226a40928a43023200cc0d780e3037e237444f81cb016a240c0f0c09913f906fe17c82f3049d03de13e82f9035e06a40d582f305fa0bb44ef81e101ee1e1c40983cd111627240718043113e06fc4ea40f781ee272207ec1cb016903de00281e101ee03c44e681ab035e17fc3bb89dd035a06a408c825b01fa08e434f86c904fa277c07283168bff00140d681a903c203dc07889cd0232000c0d78097005a271c4cc80b50396015207ec005035a06a40f080f701e2273408c81af035603f43bb861b079a072c41440f783c209f44ef82f9035e06ac17982fd05da272407b80fd0eee1cec1e6899900261cf400040f79392078413e89df035e06ac398877701ee03944ee85ff11061a7a39ec65313a91cc60f083cd139209f44ef82f9035e0bcc17e82ed035a1cf44cc856300aa275402187308e7b27240f0873b01ee024c2ff89dc8ca7336c33e831701ce06da2ffc0e304650f360d781ad03aa00cc02a899883c306b40d587bd03521f2c07e80f70fc2277439e846f000a0be417689ef04ce046c2158cf313ca110427f89e081fb001400181a903560a0409c815f13a103de00281a9035a096c08c89cd01ee194c0f040f7835206b407e80f70f95078600281ad0352096c08c89cd0ec209f44ef876303c206fc4cc89c9024a00e43ec83cd01d217fa3b1c005035a06a412d8119139a09f44ef82f905e60bf417689d51392010c3e5873d01fe1fc406287ef01d23362021c0e501c6010a3b0c1a9035a222c07987d0818b13cc062473d835a06a43e58005000606ac0b087f30276274239dc1af035606b43bb87bd006620a4398c61b039606b40d587bd0352204c0028119109e03cc4e6461b835606a440981af0eee000c30d427d800a000c0d781a9035606b400a80191392266413e877710261ef40928033139a20a408c81cb0c3702d4398883c84fb005400c89990c36075413e461b802a00644cc89c90036001400182f9035e06a417981ad0c36049407189cd0232093c3ca889f11ba072c05a89030e6302644e3461b8032006c398427d8032006c13e861b0e63272417682fd05f20bcc4ea81ad049e277412087d88c37272417c81af05e6038c019824f0f2909f64e482f905e606b43e880e3049e23720f3c1e70c36015213bc27d04ee074210ac21505191c8602e819501b61f122c0c353063d09fe285827f0b02094a384c22707aa030a2b0c27508ba04ac53780ce840309d42b041ff89060fa20fec20103fa095a0fdc1fb03fe095a2abc3e71a020c5a2aac05f07760cea236c71d0aaa155c28c846c8d87146c1df833a84cb09940e946a588620f9a34ac4790d9519860f080130da2071c3d8865583a20b4413b803a8c3709e40e84615837e073a309c1e304f60742308cd650bba159c137446780360ca4139872b08ce131c1ec82948c1f0c7c38e8559898a1562302c7490a9917fe36183168ba708640e942b3838a0acc0e3459f88fe135a2acc46101a5135e1b28d1d07d50d261a4829489ab135426b85588b3b104c18b459183c6143a2b1c1af035a004c0f0804c8abb0a3c0af44f989a2065a27ac48f04e513c61c2836089db017c28e8272831f117c0c744bd8d1607da236c4cf05a902e605d80b909a2045c169805d03310b5616a8230885b0e64398413188da04c21c4c22f0a320c0e6aa826e85ff161415a84fd0a3208ba17dc5650aa90bd62b2853c8147009431e86550146186c081403b80761c22177c03b0d29034e01d80d2810700ec04142978076351214ac03b09f1095e01d830284ab0a54174829684a3095c17882548383198418b414f8c4e06d201dc03b029e13ec3b184bc82af220446a41558276219a0a7c03b02930c24099c51b09f902a648389090b762412025c60307d1010e6b8831680771cf427a84bd0b2212f40548043112a1ebc054804302ae2b6c025803b14b2))) (q (ReplayFast.packedGroup 6 0x36b401f845b0fcd1fc62b78589110212c42a64415835e1e6c111822711c2140c4a3417f815206bc0d4819f034e05fc09c829d0f1a105427384e108ae116c22e88cd1182234c32287ed0fde06441118227111a141446847ef835209c4283888c8fdb13cc17c81a90e8a09ac2b785890fd91ece27984ef05f20bb43cfc79f04d519160d4875b03560aec16088a90bc7179c0584415835205fc09c81af0f1a1d6c14e81a701520be40cf81ab05e610544468033044609c43f780b10f66234430683d5037e0aec45485e711a6178c67e80d101c619144528d3d0442166403c856f0eb9178e1388223006606a40d582f305fa0194033816d0f3a04b4105865f03621a1c03c41bf84e2088c01982e7037e00fc2f147b3835e06a43c6819f0a8e152446580bb11320f240a582bd131e1eca3f7c1a704e206bc0d481390f1a088c019829d033e181c16081bf03220b9c0b68751007e034426e8574882b06a40bf8139034e02a420a826904ea09b445488d3114a140c25f88d08c23162c13744bf835204e40d7878d053a13cc05f86bf0f7a23542b7854d097e1d022f3c4f309de0bb43cf86be882b05fc09c81a9082a0af415d8899039622a22edc1ed04dd12fe4978708882b05fc09c85db035e06a43c680a9033e06ac17984150436089c44c88d10a8a14142a585491182232c058861107a612fc11785750f7a179a20ac17f0272176c0d781a90f1a0a740d3819f029a0b9c12e803f0fce230420a850711a51fb62a688d4882b05fc09c81a9082a22940d381af0f1a067c2ed829d029a0974173803f0fce230428288d10526064437b874505e61fb4137856f0b1e23342558080882b067c0bf81390bb60a740a6825d034e038c20a812c810303940968081083200b435347ed82fe0a7409c80a9035206ac3de88d5014e15342b985230ade22941a6879c8fcf00d41e987c5825a178e0b680d08bb706a4306860b11a2140c4694415835205fc09c875b05e61054304838911a910560bf81a90272069c0d7878d005a068436586f1006a2304071875b053a02a4279819f035613dc0c8814d05ce1bdc12e8293025202044498415119a0c4c18d8ad90742147427e8d550ad6108220ac081035e06a427b84ab00fe05ec0328071074e0e944fa830d00be09f420a8a2908620faa0dfc033044606fc096417f835605fc2ed887e8b27166c2c945db83560bcc117826f0eae0bda0f6c4ef05da1e7a0bfc1a90356207415f81af0efe069c2ef829f03da21f413a845d0bb635940bf821b044e20fc2a4887a82ff177c6b282750c1206ac0d7877f035220740cf819103361c640bf87c51a2621ec2a3854910e220fc04d820e8bb706ac0d480a909de0bb45858231016206a40d5881d098618240d7877f033e176c43d822707aa06440ce872f0bc616622edc1a9035620742618609035e1dfc0cf85750e961d3c3a88d3d0322166410d85e3107e1c1c2a583c910e107b62ef81a70bb635940f647e58b1a21ca0f6c0a9161606ac0d7877f03521f9443d85210a46224c41a81ed138600d4019886b0a0e20aa0f6c1af09ee06b40f6850706ae342402641ed835e0bcc17e81ad00aa013c0f689128fcb06ac0d7877f035a140c280882b0fc3015401989c28bb7177c27984ef05f20bb4118826b0a32159c2ed40a989de0bb42dc823101511f660d781a90f0a089c45c47d5835206ac45d813b10c905560d481ab02a91f460d481ab035a1eec09d87c88f9f00f40b681288f9721f409c88d28f8b06bc0d5877f0e120f2443d854710e11ef609c84b111a9069e0d481ab035a1f3c09c87c281530bcc2dc822f035e06a40cf81ab035a02c430387b10f5e22dc3cd894b10c21fac26184b10f7a089c111821b128e238405485030a0a152c4a4893d1282117401a83d301360dfc0d3862d02da032a3dec1ab10c20bcc2dc822f129612c415581a9116e130c16681ad0fd606bc3cd8607033e1ef40c887510c021f144a3859b1292140449e83d308b606723e2c19f03221c640d787090f351ef60d488b7098606b43f581af0f36181c0cf827104ea23844a48503128e0f5428380c3127a1c5c22d87068f67033c31683268ce703cc134867303251ec60d481ab0b8216f40ab47af835206ac2dd815582aa22f23d3c0dd000a04c60f581d100a6143c13c81308f4b0bf417981ab035e20123d1c31f0e3a0cfc21585568f430d4c30c479f85ee08c208bc11709a2066220fc41f05291e5615b822b04091e4e28a85670be2176a3c3c17d07b61a74076813d046d1dde3638cf70ed113ee27d83008edf0e6c154476988160fa23b1c51b05710a9618282a48ec311fc39ec3e91a1e171239dc1e30a19194e0d781ab05e613dc17e83a1011e194c1034731800a0232329c1af0356005c046463589fe2af230dc409146517fe0d781a9016d0fce0d781a904fb0eec05b424f8bc2104c123857c805f0d0c017421d848208da10ac1a9035a037410e41e1953205e61a189aa81ef0be417982fd05da1c0c20589de818b298c27f8a6c805f13cc0d781a9035606b4002827d01ee005c01787770ed21e1c50e80e501c61e7c3ca84290b1a163c2b787a50f4e09d422e82ab0962078406287a3027605e437d866e83c306bc0d48787035a1da40d5877702361e8407a8a431496010c0ecc1d50a1d06fe12e814c805f00bc50e40fd8556) (q (ReplayFast.packedGroup 6 0x6ac0b78081027a04fc0d4875305e6027414f82991046203c17f826e813b02040b7813f027a06a40d584b7016212d440b854f101a0af40d687b50ea61ecc4108275035e1dc403c881f07aa089c0cf8d1280f305bc040813d027e06a40d58079096e12d40588547102d01e60b78081027e04f405d809d035206ac3a9817110460a7c2518609035e1dc40d687b5015213cc17c819f0e0e0df43a18689080215342b78079102600d41a2830d018609ac41040c38ade06a40d584f30ae210a440c40798ade06a40d5875302e2208c0d78771035a1ed417c82f30a02141441088090ae600cc11180790eba203a05dc1a9035a06ac3da845b08ba204c2808820813b02040d4816f027e04f40d5875302e2208c14f8609035e1dc40d687b50152067c26e83c907a6205c40985470a961404058880d10420b0410d82750df102060b780a9035e06a40cf81ab05e61f4405d875910221e1411080810faa09d404e84dd07aa0f2445c88b10a8e152c1c480b1112e0554165821b05561be204ec16f0fa202043ea845d04ea08840d481ab0176204425281af0f0a02a40cf809d016212dc383838f0e9e361c331817f0aea0b743f381db115a00cc2828888813b08840b787d101021f5422e81a9035602ec40884a5033e06341c786631b0e1c1c3968275035e1e143ac81891162030c2a48171112e16640aa821b013a15c43f380cd1166043c45640c3835202ec110816f0fa202043ea845d03562044252819f031a1c1c38b88b90fb2030a0edc6631b0e1f120c6c0bb035205bc25a88b10313151c0bfc0bb0fb206a445c816f0fa202043ea845d04ea06ac40884a5035e1e143ac80a902e21c240aa87170e1e0aac01f8d77031a029c2b785710ae6148429188b3113a22bc0bf879c810308840d480bb0eb205bc0d581db0312020425b87b3016108860d480bb0eb206ac17986070c1202c42ed88bc831306a405d816f0fa2115c22d88b3115a043c28087d9035222e40ed81af0f0a141c444803301a200fc0c4410f835206bc3c281ab102213dc0328069021e22ba0edc1a9035e1e1407ec3d507a622e428088ac810305bc0d481ab0176204425281af0f0a1f440cf870706f60e3c3a186891a2a34e46c38663010222e42818501111222b411182710fcd02060b781a9035602ec40884a5035e1e143e880a905e613dc2ad8227010215bc1378155014e148429188af0f3a03f4459817f113a09b454487e700ca043c456417f835206bc3c282f905e605fc03280d1006609640dd888882ff0bcc27b82fd04160e9c0dd831b0a1903f60d481af0f0a06ac40882f305fa03942bb85a3113a019410581b103762224019827103b502060d481af0f0a06ac40882f301fa22f413785890b1622cc44e826d05461f9c04040bb835e06ac0b7813b0eea088443183d5044e06a405d80b102fe12e405482c58aea19043a64221835206ac05d80b10c0e05fc0d7816f02761dd43aa84b90fa202a40d681710aea05546b2874b0e9e1d442518b0b1a7a08843ea85030a021f844134221835e06ac3ba819f04ea11742cc87070bca0f240c8885b0436152c41d40bb82fe06bc0d5816f02761dd43aa84b9015213cc17c81a9033e088443185490a8e150c0b8883b10b602ec1628155043602641e48a0b142a182417b8a1104d6283c3ea85ab0b5a2002110c1ab02de04ec3aa84f309de0be417682210f3e1f52110c1af035604ec3ba83d5044e183425c87d1033e117411081ab05e6128c433822f0b960b160d5875505e6128c24f886710ba036413742218e0e062638b80c282ff06bc0d5816f02761dd43aa87d103520b741668189030a0b2416280b1107621342a485e710c61f541ea85610066072c413416f835206ac0bf88b702de251c1108303859a0b240588549120908860d5817f10c206a445b875f02de251c0b88881055612c40d687eb0442252422e8275060606bc3cd80a9033e0e0c05884c30aea1d3c3a8870703220f2410d84c19282152c4824383835e1e6c0d488b7033e15242a389051282086c26083c9033907b62618382831b18dc2cc417185e60e220b7c1ad02fe1fac110894908ba09d418181ab10c206bc3cd81a9116e067c17982fd044e0f5420a888104de05c401e82a3054e05bc0b9891711d233f401988e10376081a0b8c75f035222dc0d582cd03da02c201ec18d07aa089c0ce82e702e205d401f8dad007a060c094418d844e063220ac22708ba09d41558415031b06340c5818705ce00fc6d687ce882b0aac25883d5044e117413a819d071e06240c28d87007a05b40204221860605fc3af81ad0fd606ac0d7879b035222dc05484f305f21844110827104d209b44708929122e140c2f3894701620f54261826b035a1fac0d58861035222dc0cf856f0b1a162c4a288810956115c302430382fe1d7c0d488b7015206ac17986070c12265c05888810b960c0a110c17f0ffa184420a81ad0fd606ac43081af0f3606a445b80a9033e0bcc17e82e71a96053401f8dad0fe635dc110893d0ff22384019810d128a1fc413788810a0212c405381db128e06c41ea852301a223a4032820a8ff305fc3fe8611082a1fe23fec75f035222dc0d582cd058a02c42f389288c2306ac0bf8861035222dc17982a30556245c30888808ff306b43f581ab10c206bc3cd819f05ce1fcc283893c8fe7) (ReplayFast.packedGroup 6 0xf61108079035e06a40cf81ab035a22dc3f5879b02e6022409483890c1611740bd87930a8602c4166803d128e042c4a0854b120a086c04c8327080a083a085c19f044206a445b81af0f3606b43f581290712182c22e808902e606ac03c817b0f26150c05882cd007a251c261810b0a3e0f2404d8175043e23a4299815709621c1c3a1854082eb0c9c0ce862d02ea03320bdc1ad0fd604a41c4845d0c1602240b981af0f3606a445b875f044201e40cf81ab05e605ec4a38415007a252c166822504de02c20bdc1a9116e08840d5830302520e243058089021605cc0d7879b00f2147c0cf81ab02f606441a6874511d2019c4f6808f0a62055c258854082f706b43f5812907121174305810b02e606bc3cd81a9116e088403c851f033e06ac10f821b11d224140bd85350a92055c49f80b1096215041e784c30e9104a6044810b02e606bc3cd81ad0fd6088403c851f033e1ff40948993031a251c281850111c2015401989bc825308843fe8089021605cc0d7879b035a1fac0d488b700f2147c0cf81ab0f26150c05886070312251c113803d0322138422b8745128a15042c4894a8113042c0b981af0f3606b43f581a9116e1d7c11080790a3e067c0d582e504d209d413683830712245c2f380b1098604a42c5858d02ae2514258845701ca1504044874300ce01a438388e911260f5429a8946825306b43f58275071209a41c184f30d7d042e0d687eb09e615bc085826904ea0e0c35f8388821701e4179856f0546252c1128515035a1fac3af84f3021603944a283cd0849042e0d7879b098223a410f8173035a1fac110819f0216139c270845d00fe0e2414987fd05cd042e03c82f30ade0a8c4a582250a2a06bc3cd84c111d206b43f5875f044213cc0d481ab021624f409484af0956224c4a2831b08420f362b584fc825306bc3cd81ad0fd61304474810b127a019c10f8173035222dc110819f00fe288c33782930066097447081290a0e06141c4860b05cd0a8e15183890ae225142b98917035a1fac13a83cd035e1e6c26088e900ce087c2b78173044201e428f84f305f20bcc12c842903620c6c0fc893d0fe61a3a151c1af0f361304474821f0546251c3048173035a1fac110819f0ffa140c28088e1127a09c43f982e6879b06bc3cd84c111d2087c151894700ce06b43f581ab127e023c2a683890a0614041e688e08a9b06bc3cd83cf098223a4033821f0ade13cc17c82f30ae615c448b894504b210a40d8830d1a6d13062b781af0f360be4179817b02ae0d34111822711c2251c28183890ae61e6448b434d82f6055c0d7879b035222dc03c82a3128e14d449f83cf00d20d3431680cd0132026c260434d835e1e6c03c817b02ae0a8c4a38535127e01a40d687eb05f20bcc3388a8904a6245a151c4b10c1205cc0d7879b035a1fac0d488b70ebe088403c851f033e06ac20a83d507121ff41bb87170e3224bc01f81910a9a09a447083830a0e179c49e80b108b6130c1bf417b82e606bc3cd81ad0fd601e42998537128e24fc03484af054619c40bd834d01c6245a1a6c2f905e6094a151c1af0f360f5411380790a3e06ce49784e482e708840d7879b035a1fac03c82e1054e05cc15182ab11d2245c4a58533128e161401981b311c215bc1a64585835e1e6c1ea80790a3e034401f871709c906ce47480790a5a245c0d7879b035a1fac3af8033005a238431081bb0d0206cc27e85851505160e2a083cf0e9115de0d581af0efe21841108079043e089c41a85330ab514960d681ab0f86160c2c288731092039c51044178a621eba063c1a90356088403c87930aee043c09d8543016212dc30381af0f0a12943e8856f033e16242c588b3113a115c072826d018d043e11085770fa201e43c9856f0a3e06bc0d4819f03561dd44088543097202c430385250b12162c42e8843093e115c13680e7018f28ec24284831456105c28b810f0dee34e44e4866306f6031c0964525835206ac40882cd097205543d784a30b4614922bbc0790f2615bc110851f035206ac09e813f0a8602c42e084b7058215dc411829f0abe168e45587388aef06a40d681ab0f6a16242c58819101e039c51d4249835206ac11080790f26150c058881d057e069c2b7819f050a1ec414485890b1621cc424826d01ce352c35182488ab706a40d5887b027223422a6c03304e203440b981908a8713bc1768230871308841c4894882af08840d481ab02ad148e27982f905e603940718253084a2452200cced0c9a00021c4c1a903561f2a1c1c221035206ac49488a7027621321bec2430c460f9a1a2c1af03560024002808b0a6e023217fc1a9035a001408d42c580b609ca137c5150c7508be28a856509fa068c2e48538844306a40d5816314b9068e28985650aa5063611383d51a2205fa0c4c56500f105fe11384e482e3089c1ea81a282df145c087c05b073a09ca061c30909f901e60d481ab02c601e452e40bb89ee0c2418283a08153017c1df85fe813b02742df85bd11ad027641288b68103015c2ff4079835e06a40d580a902de020409f813d0ee201e440f822707aa027405d80b105820b1205dc09d035605bc040813f035e06a409e877100f2207c1ea860d0ea6067c17980bb0e121c5c38384a3093e208c40c822f04de172c06c40bb835606a43a981ad0f6a11743d98820813b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5409f882080ff00f427982f9021e09aa01ec221035e06ac01e88610efe01fc11182271056156c04e803d00fe08840d58861035e1dfc113855b0112088c415821b107e0b8c0d4881d035a1f0c22e80bf025603cc0e58852817f00f403f857702ae06ac0d7877f043e20d403c822110c2089c2ad853510de12b4170851f0cb635dc08584ea8133060c0c58da1025502260d581af0efe088c41581ad0f8600d4282886a80ff06a40d5803d103a06b43e181af0efe21843ab822100f20be417980c90112060c05f82df05360a0c14c8835109214b403f838908ba02640958033105606ec12c852509f902660d5803d011206a440e81af0efe026441f809b10e2153c43082210162044c0c582bf1156196205fc1a90356088401e80c9011220740d7877f013220fc04d88710a9e02c4303818310c20afc0d687c309e60be40cf80bf02520e24066814d04ba04ac22b826b0b1221ca094c45d04ea0fba05fc113035600f40d4881d035e1dfc04482210316032443082bf035a1f0c3ab8079033e00cc01a882b10d6141c1c4860b04ea066c0a687471a7a02fc28a85750c7602c2089c1ab007a06a440e82210192218415f81ad0f86067c1798112811303240d5803d10c208840d4881d057e06b43e1819f05e60224089c5b9050a08942b785430162181c124838908ba09d437d814c811306ac01e8861035a1f0c0d7877f011200cc016882b0c421a04089829b053220d40da8849037629d2089c1ad035600f43e180c9035e1dfc0448033105600d44358507071209d430588610352207415f875700f2067c173814d090e34f405f85150c7606ac01e88610352207415f81ad0f86088417c819f05da02c426181930ce603bc08940bf835a06ac01e87c3105621ac283838904ea117417982250ade1662044c0c9011206ac01e88610352207415f81af0efe01e427982f9033e033c01f8129071209ac06680bf0f2621244cb829905cd04a60d581af007a1dfc04481a9103a06b43e182f905da158407780f30227099c42940cd835a06ac01e87c304da01fc42440c9811206ac01e8221035206bc3bf8157019212b4254889310e6042c0668d650226052c09480ce829706b40d587c3035e1dfc01a802d10d61a9c096c31b15b104a608581ab007a21840ab829f0c1206a440e82bf035a1f0c03c851f09e60be40cf8643007e35dc173855f04ea15bc1358388822700f40d581a9103a06bc3bf809b10e2026441f8221019a02c4085808910c201e428f854b03da1ccc2ad40cd835606a401e881d035e1dfc0668871022602642a7883e822700f40d580cd10e2055c06484a910e606a411084ad11261364430829f0c12022440e82bf035a1f0c0d7877f0eae067c33988530bce0e2413a832705ce18b424380cf032600ac01a80f510d621dc19a8370819b06ac01e8157019212a443981a9044212b444984d910c20a7c3048089103a0afc0d687c3035e1dfc3ab819f013619cc42985e7071209d4193862d089e033c066802b006a0194435836906e20d6c19583b08193055c064810b8b7213bc17681a9035608840ab803d10c216f411880b0819306ac01e8861053e182404481a9103a0afc0d687c30eae088403c851f09e60be40cf84eb0e861d140c8826904ea09b442983891092179c05884c30e0e115c3f2826a811306ac01e88610352207415f81ad0f8606bc3bf822100f2147c0cf84e909c60f3c1ea83c91126156c43885350a62055c41b808909d61d140c8827104ea20ac04ec5030711022611081a9035616f4021c547016100f611080790a3e06bc0d4803d034e04e43c68089013a010c16d8287057a19141c4845d0216055c3de80a70e7e1d043a2825d0c5a04a409681db025605b41e48113019104a6110803d027206a40d7878d034e022404e804305b601e428f828702161ef40ab80a70e861fcc4608741125e00cc446850506ee156a085c221007a069c09c8089013a010c322838908ba06a40d582c101620af444c81af0f1a0a7403c851f033e15242ad83d502161e7429b88c700d212bc0948717007e1b8438380cd07220ebc2a788ca825306bc0d483770f19042e1ea806703ee1a2c38784e4813b06bc0d48221007a04e43c6807903561834304855b11aa14c429988c7011e01a44c64089835e06a4110803d02721e3410d82271132156c2a481af0352088401e81390f1a089c2ad80790356087c3ce853302ae359404e8ab4808706a4110803d02721d6c14e81a7033e06ac179804309c2115c22e845b119a0e2446087b30fde02c40c887ed0b721ec42c48224808706a4110803d02721d6c0d381ab008609a413a826d11520e2445285e7016201fc3d88189097e156a03fc4f3017d010e0d781a9044200f409c878d053a069c03c851f033e06ac19381911a960b9c2018435125e1d1468a87f3011206fc0858043033a1ef425788930a6206342ad4043844200f409c81a9035e1e3414e80790a3e1364272855b0086055c275809d0a8e15240a588ca808706bc0d48221007a04e43c6829d034e01e428f81ab0a6614c43ce88c700ce07e403f80430725042e0cf803d053a352c0448327125e18b40d781a9044204e43c680790a3e06ac066806700d21e74449853502fe156a044c1af0352088401e81390f1a0a7403c851f03560f3c1ea88930ab614d43ce80670979) (q (ReplayFast.packedGroup 6 0x208c40a809d8a62139440f40998e8a147c0d4819f03560e3c27580331045011e0d581af03521dc40cf8047071e0f3c1ea88150a6a207a023c1a903560262021c07f044200f4016813d035206b40d5813f0f6a09d40d787710c1601e40cf80470f3a010c04cc4a30942208c29b8814808708840d581a9007a00b409f819f00fe182c09e81af0ee206b43da8275008e1e7422e80790a3e010c41180898a6605c440f40478536087c0c8404380fe088401e802d027a06a40d681ab027e1ed413a845d035e1dc430580790a3e067c14f84eb03221d0c113821f0e0e207c3ce83cf0a6a2052020c07f044200f4016813d035206b40d5813f0f6a09d422e81af0ee2182c03c851f033e170425b82c10082208c251829f09d61d0c3a2870703220f3c1ea821f102a207c29a879c808300b4160803d096e170403f8221027a06a40d681ab027e1ed413a81af0ee2182c03c819f0082128440a85310a6e207c3ce822705361be2020c079044200f4016813d027e00cc16084b70b8201fc0d481ad03561ed422e860b033e0de43a38592806706ac0d781a90ee20f3c1ea88150a62207a016c07f0c1600f411080790a3e06bc0d4819f03561f4422e8275008215bc3c9802d027612943c28543016212dc019803507a6031c021870705c2087c3a185410f3a14cc0aa4033807a06a40d5822100f201043c9802d0276150c05884b7035e1e14252856f00fe1f4422e860b033e00cc1e787070e5a0262019c03d044200b409d81a9035601e402087930eb2150c05884b7035e1e14252807f0fa209d422e860b0a3e22bc01980430a6a14a43ce82a700ce288c071889d008e13f42c388b2808706a40d78785033e22e43ec83d5017d00ce0d488ad035e1e1422e860b00660274444402d80f201043c98221007a1f440d781ab0eea010c01a802d10ae0224250849f08ea2164353812d10b9022601e8221035206ac40881af0eea1f4403c80410f26150c05882cd097215bc03f827508ba182c0cf8089014e1cb4397870703220f3c1ea885910c614d42988836814f117404cc59b040102260d581af0eea088401e87d1008600d442b8033104e089c2828862808706a40d5822100f201043c98543016200f440884b9035e1dd42b7807f0fa209d422e860b0a3e067c02180a710c60224170821f105a14d429988590b060552044c1ab033e1f440d787750352204425c80a710c60b3404c83cf0112105c42c40a7844e0f5404c4043835206ac408822100f201043c9854301620b3401e81af0eea1f4403f860b033e128c250849f08e611d4066815510b2217457a88630a6e163c1cc8227105a210c56c82a1063204a436580f1034101060d5803d0442010409d87d100f20bcc05384a30942127c238815510b22174112852b019e01e4110803d008204ec0d581af0eea010c43183d5044e01fc3e8827508ba147c0648183025606cc32f40cf835621643aa81af0eea00d401688570d4e13f418d856b159d03260d781ab0eea0f5411380cf007e1c5c1bb40a7835e06ac01e8221008204ec3ba804310c612e403f87d108ba182c03c851f033e05c2021c1af035600f4110804102761dd425c807f0fa209d422e860b00f206a40cf80cd0086209c053838f0e0e361c3a180fd105a087c06888590a6203240aa88370b76067405882c90a9220ea07ec0cd0356147c17c82f30a6605542d78799108503460d781ab0eea087c03580d1006a141442b40c9819a147c0d585350a6220dc2758154814f00f41108041027606ac0d7877500fe1f4413a860b00f206a41e783c910b2216c29a882d0a8e087c05882cd01920222021c079044200f409d80cd035e06ac3ba84b900fe1f4413a845d0c1606a40cf80a7079e0f2442c885b0a62055407e85bb008503f609d81ab035e1dd40cf87d10972033405383cf10b214c40aa8535106e00cc111851f011213ac0c2873f04ba04aa066c1ab094612840aa853110b1029e0198223013302641c78d87019d02260d781ab0eea147c0cf84e3079e216429a8531106e05540c8874509d501060d481af0f0a088403c81ab01121f6410f821b0f3a225c29a88af079e15240204089807a06a40d58811094a06bc3c2807f04421f4413a860b00f2147c0cf80890162032402083cf07aa0f2445788b9116214d4298854b0f3a055444b82a709d60b2c38d4041844200f40d481ab0162032425b8811094a01fc3e8845d0c1601e428f84f309de0be40cf82f305da06b43838743014e055411285150bba15ac291804101de099c224883881930bcc2dc82250f5d02760d481af0f0a067c282809c818f00d41e980bf83b60e3a044c03d035206ac40884a5035e1e1403f82210fa2117430580790a3e067c0448565013b05c445c4089844200f403c81a909ba147c04484e50aca22e2044c1a908fa06ac40884a50eb2147c179870f1aee029c0aa826f044901fe01e822100f2147c0d781a9033e06ac0d6807f0276129409e87850f921d6445d80890a0e140c45680fd11721f6422d860d06ee1c5c3f9870704d212dc2f18382811300f4110807f027606a409e88bb035a1f240d78785094a01e428f81ab111200cc044856f0f26150c06380b102aa1ebc15585410e7e097408688b30b1a22740718a3a8113088401e807f027a06a409d88bb09e60be4135407f807a088403f81a90356) (ReplayFast.packedGroup 6 0x22408a8b7b03a2007c0f58b2680930dfc02484bf0012044c068807f004a2822068c0090772146c18f80d1067512fe28f84b1800a0024186822a809303bc1bf84b718ee0e142eb84b10042012459344af86a604c21bfc37f09530034257437784560dda1bfc0050a3e0024186822b06fe037c612437f8a3e0014004830d095212fc115837e897f12a428f800500120c3411580df18da0e142eb8089004a2dda254c51f000a0024186822b095203745f744a98a3e0014004830d0456003426184a9097e1aec34f86c90db212d463044bf897e31e2261c56b1a31130636881e3038e19540e2403b84ee00ea115c1e3045512fe06e83850bae2fec0108b29097b0d4c3d344b98012286c0898bba896f002453e811288db30ec06d8c0485670f0c10c846d0ba508ae0e381c5056607440e7827704560824168865303f512d631784f089632fdc0128b7a8227146c08944af82660fec22d44ab870a1a12254c28918d50f3628e83cc894b091463841578902055a085c40b0215128e60180dd194d12861f58d010629127e1408238890f102c1e7447d812618fa238c02104f90a6e12384130535084e092847104250a6e1c3829a88eb13c466e86c088e702245c341bf8c4e11ec0df447187b603aa233c3810629117631082d288b70ee438e4457862a0cfc2fd444f870a1c3221ec38108050a1614282d2886b120421a443b8902068421ac6f10db61892210c481082f1a443b4441587821c72201c49504e5100620483d28173102c05c43f383de35721f7c00902190f961c2831083670e140d94223844605ea05cc6b5079d01260c083c30432174c2fe80b900920c7a07fc14701fe08e21eac3e3028d06ce0d986190da60cfc35940fb87a20c64365847908f603ea1c9c3e101de0e4a086c07f02190f4e0d083cf8de21b2c141428588160a121d8c0090d9233e406cc31901b20fa21c9c13701c1022600481810432174c1e1808901790e3e1448ca48713001400483b902260cec27b87a5074d0e0e1c681f300e104362aa83bb0219066626a819886ff31bc06e8bf086fb10341f44379981a036c62342fb88120bea1bbc37701be03745f443779856036c5fb437197ea036c6144369974a03745e342e185c22e921a6cc7701ba2fd21a4ccad01ba301a0d3ccf9034d0d1e20580fc866b120468f840910d10a6e14d8cec86631024352432f848e1002196cc1101b6312a193c38d0d6d0c0e20582fb831a0684177c331065e155a157c40b055d0b9e35b81a107021bc4372827285cb33a411b42e3848609045e542e181b62eba16fc40b03190b7601382db8c42069a16cc495057106de12081b685a709040d342cd804e1882165c431059300a46b042bf804e068215ecba301b62eb2157c40917950976011825c832710240c942ab809e013419f81d5126d0a9e0d087870de20fa20c4c02908620622151c343081606760ce83168543102414fc481019d0a7619981a10d990a6e34a83188533104c35b42938812102c5ed428789021bb41f242238b0207ac0e781d1008e088a142c6c919f20a0e36f831684fb0e142eb42758572131424d4271800a0d4c029426f835606bc045426d99e20f9a134c093046d09761a186a684b307ac0e840fb846a03ec07542499222226c07a87d6832f132c0cb4227844e228c07987dc844f03fc07d87c6844b04bc3ed4223866a1442110c43b06a20c8210dc4ff1715083e27f8b92840306dc0fcc84b0cfd07de0af849c83db284427f8a0483b7189c23d81a483231b041c286cb032236220dfc2430349064623d8190837718c42be41b389020d8a0d3c6810d3e06960c881b6833b1b1c67b86a48327090c1f3837d0dce19f466d81b90a4e0c620c8c1d50e2608d20c7c1eb00a5063637886cb07ce0cb418b418b86a210f4190418983421bc40d2417f941e104c4fa417b86a60c820bac48119c905ce36d836282e311fc0abc6c1070a1bd436241558126339a0a6c3810d6d052e24d802c825b0a242418cfa82570ee42c041298812102c5b4411783421bc40ff40d988de0362089c3b9021f0cec086c60f0571042e1dc87a281fb00a4218868c81b30e0413940d187021b8a067c6ed07d1033602c82ee81930d1c1a440c788ce0cea01ec3d7007900ce1578032817f017c13e40b180b61dba053c51305f50276262818e8133147427a408985a6045a03fc05f07e501e62b18660808f118c35f40438aca142a020c24d038500f61ec832480671744147402d835206ac03c851f044200f4016813d027e010405880430066136426e84b5102e011c411829f09d61d0449781ab035e06a43b8854702fe207a023c1a90356088402080b1007a00b409f813d00f21d4c1378542808716e42a14033835206ac1108041016201fc01e802d027a06b409f87b508ba06bc3b8860b00f2147c0cf804305b20af440680470066208c27587430e0e0f542a4881e806701e403f860b044200f4016813d027e06a40d681ab0f6a117402182d9008202c4023809909b60b740d787710a3e067c019837f125e027440a80a701121e72053c06b03ed0276019851f035206ac04e4047835206ac3a982f30946128424f8823102a2064295826f01b20892021c1a90356088403f803d005a04f40d6813f0f6a11740d787710c1601e428f80430e32011c3ce829b043e026427184a30942))) (q (ReplayFast.packedGroup 6 0x36ec1f8829f007e1b8434384050e96032c1c881d704221804293852109be08a40cd413f827e068e0248bc28327146c64d415795ca130209fc049032604fc2058c9b02ae327a09fc40b09061da43738cdb06320e0409b800907c2146c09f419389061da402486e719b6102c18c81930702144c2b28c7f193614e414485df0ec1064e20584830ed21b9c66d8319070204dc00483e10a2e04fe138813f04e5056e3c085650a1a142429e853903aa16a40f785df0afe06d42bc8c70827f131c24d41098aca14e2024c3e1009202245df84b7090e0f0c35a8b7e80930124044815b032612dc24383b9078604fc5c881a1003e042459e413f896e0ea421084870c4e12dc1d4840b0a261594188813f0702042c29e83f30659064e024808906be316a0adc089177d0126044804902b6002456081131989056e0248bd306b612dc1d48cc517a6303c06d8421189104fe210819306fd028e2b2850c811304fc0ad80a302120b4c05186c90482022402481a30a261594117825f0bf208d40f786990a7a19f41c081b7062a0754393422f8c2e2d220d1c6171689056e05181090092022409f82d306922ccc0e9864b170d04260028109095d04fe0448049027e0224006878104fe318a09fc00515f2130463d40a3827e02241178cb104be012465680ef00120ddc0e98ca7170e00940c1827502b6175c051842b0702083438e83c1034508be04484f0827f02241b4410388661024136866681a310cc12f817d1ac2195c34e8103027e1aea044c379011203440248009050a319453a8c6904be10cc2fb8c67021631ac0e9811316ea08bc63042b3801a0bda068c08906f22edc228804917962f2428981d3021603445e78bc516ca08be012829083a71594159410b801a11b2084c1eb021205ea044c2e102160b841bc81d3026e102c142808918c22dd414f801f0f422c920e9c28506e2012414284710a26102c25b83c10d2e0c441c085650a7214f415b8205068a068c10b825703d22fba0d1c00d03a6068c11782d488e32fe406d8c2c85c30b84004851b07721d8c19d846f07021282236c5151aa90b86170813701122f145b284810c320a2c1a9801f1639115e2838baa88a310240df83ce889f1a0c31f44399a5e33fa138c40b06760ae41c0846f04e10de626e837884e317543b44109821209c220bc49900590fee0f181c4830329140c043ef8482076a1bcc35f09610896120823508f6121a015c0ef00560494112435f801a1e0413fc0050aca09fa1a6c3870bad0bae00284c081ff0a24241802105d605f46b086650d3a03fa068c3ef0012034215dc387062103460688113004a27d2148c47f051706846b086db0c3d0a0e204828283670904205812c832711fc20b414b85da0bcc148814a8127295c0494181800a13045f74093800a13045fe40498a0a064c09b80890092024c06e8c8116fe113c5ff40938092064c64081b31905012602481b10a3e0c3427180490326024c12081db03e206041f0813701120aec2518cab170a0a24012826883e31b2c36d84b48303141402480930482076c36586db030212d46534193832612a40f841938516064c06f80891872113c5b742bb801a130a145c19301ba037c5f541f1809213940c9c1f10326320a0fcc1f9036d064e0f88ca703e2064c22783850092024c12081db0d96115c5c341f18326024c24384b7075206041e1840b08ea1ad45c8419388da024c205819307ca0de20c9c04901260904205832b090e11e4313847b01d606e411a823709b607c415d83850a060d7c14583d109661abc2d38451091210e20c0c049050a024e5df800d08e213f40c9856907f60d3402484a9030212ac5b38be317c20094049866683270d34077800906ee064c2398ca688e3144427a834d08e212f458e4511832611cc28d8ca688e7064c2788137069a09f4012847289e32f1c06f8bae87130eec38e434d83260da213ac02503060d340be4193832606cc00684f509fa2f1413a85670012044c1dc861b0f4509d609b83e10772002413a4193979a01241c482e10866064c5e54389801a13c427e85670a2201240d8851f061a0e245e245118a062f3a283c0db176913960d884e48a0b0c3428f80490362138a281c47f06bd1406241828907ab00940c183d502f913c627884f58a362f12278c35f08fe14645e7435f870a12841d4835f0da61b5c66d8cf7062a1b741f544a1863e1c7419f842b094113ae1e185fd0566141418f44e9989a036c60944e7892a10cc139838107a113865d980db17510d3632b8102817330bc06d8bfa809302e4024810b017213841a644e5861a147c271c51b0711138602480b907c2137600481e303a20ee451c837684ff13040f182f304fe071a25fc0050e4902e625f80b889b7300c06d8c3889b300942198d60857b0a44016422b881608aa05cc049017213645dd81b305791366024840b07ca318205ccbb70092102c1f284b7078602e45bc44d5984a036c5f744cb97fa036c61844b98c5611fc3bb44b788161e8a1bfcc1501b6313a1bbc3b902261c7427784f308910d361ad84b884eb09d438e422b848a03ea08ac58106a607ac0e7854b0a1901261bf8009009208ac25b83b90226078c38e8a4f022a0742115c0490a3e0c34115800500120dda115c37f026e0384002851f00120c34115813706fe01241a684ab04fa) (q (ReplayFast.packedGroup 6 0x2bc146815d111e1ac20ebc46508d20ce20dfc05900b612720dac309137506ce10b8264834f089c124419d8036071a0ccc5690639064e2b4841d067105de0bb8d46831b0e1c1b1418988fe170a0bbc3290ab20c7209fcd4708be0a52095c39b0649043668d81768207005c0c940ff86120f32056c015015903ee03080fa81c3018407040fd84822f0a068c30719a902fe2b38515015d02f619f84668157017c10c83bf033202f2022c4ff167100fe01f813f0312011407e840b17c5011601f80bf0346011409f8029086206846b086cd08de120c5a683430d4e0ccc1c080aa808b02fc0d1803f027e10c412c825b008a063407e40bf807e034409f80290862068407e8d610d9a10242378483169633441a1851d017e1a9a068c03f027e03bc0f581cf04b20b44133827b0a1e0cfc0ce840b020502fe1c0833307520b0a055c3a90a360b0a049c3df08c20d6201fc0ef07c2034401f80ab00fa024c183843304be011417b8b3a815700fc06882230126097c2198b370bee2c7201fc0d101de0f8401f807d1672008421d8ca880fb16040bd835303d613342878463089100fe03e80ef01a200c41f0830d034604ac01f81b301fd01f606881a701a203bc03e80bf00422ce403c80ab16fa11445cf40bf996e0a8465440ab8b020d4c0f581cf04b202ac16881e704cd01f607780d100620f84186812b007e2e7c0868b1a807f00fc1c4804900be0eec28b831f069e0d4422484c509a20aa405f807d074d06ce35a8501090e2f9a07fcba101fe2c6a0d3c6b5079e121c081c40917c90346651843304be09d402280d10042040c6528567165e10cc07781eb039e0964168826704ee16d4287833f0b2a101c2ab410382062cba0d1c3090345040e03c81eb034e040c62f41a78bfa2e620d1c51d1aa906362058be682af016c089410d881200841e9410b83b60f3a06cc007098102e637886cb01b1024619e876280930c246d3403f80be0432018c031012200fc02481b2807f042c0188091007e003400284ff09c2102c0c683ef0a32055c05c410b80920244018810b04e2001426084bf01b6298a098c5f113ad042e024803101220844120840b026209b401f81a307de0644378871f04c20f9c08585a10af6069a098c049012200c409881b384fe13fc27441a7983e036c62a41818a3a0034002815782ae12fa098c091006204c40d881808347308406d8c56826300c40488131034e13fc05c41318346102c01f851d00620244024813104e1069e01f851d0346102c098c3ef036500c60988303006208bc098c031026105c627f8ca882b713fc65941578982078c0f482f3038e3554129403183460c0c0188049000a05c2018c1a3060600c2029c4ff18d100c6018804918bd00c60ab81a3048200c402480531935055e0da81a280a712040d387688063068c120840b007e14741d881d703661a0434f8479036e08dc07680eb027a00c43b486e719b60c6418b833f00a503e62ef81ef0a7d0246048834701f208bc04840f981220d1c07c40fb8a3a100a07cc09109fe03bc01f800d047a0bdc0df8be481c3147416c4091807e01240488bd101c232f42058cc108660f9c3738cdb0c5632fc28a83c70cfa03bc00683d1062e0e0419f84bf02b5024607c80fb007e012400282b3012210cc12f85f702ad0246002809081f303e407dc049047e08a45dc40e181c201241c98bd1007e14740048c4509ce3302070c0fb053e00fc28e800901de0f84070849504e60e04024800d09fa08ac1e885670866333a14fc0ef009212fc5dc40fb81f608fe01f82b3047d03ee01f851d01de00241f0840b0482038421e80fa847f01245ee810317b504fe01480d081270084068409195d21304639403f807e024409f823f0996001404980db14e2130211fc049007e024409f823f08ae102c1bf83ef031908fe62c80db184504fe09f80910092330c1a38bd6827f04fc1a38091179d04fe0248091047e04fc63a423f809202445ef80f988160904169845919f203ac1f380f90c410246048823f0346012401f830304ff311406d8c0a83031354002818084e3309c06d8bf2847f024401f800504e208fc0d183ef05bd09c626a81818302036c52e84c0847f024401f8049047d09b660d80db18a1098660e80db18a508fe61b80db180102460d1840b01fa02420c9c1c70392077c0fd417195321302048c0910346102c024823f02e2064a11fc513193d02460d1840b01fa0244098c04918fd02460d1823f0862102c35284ff0dce336c18b833f0cfa19341e882a301de001402984bf02622ca2029c381000a002412081b7037203ac07681d503de01b4091816b0122014c589423f834603bc024823f097e317a11fc049048208fc23d823504be328a11fc40b00921bc40d9876907ce11fc2198cca82af055c638423d897e2ef20d1c0cb034508be27f8bd4837f0cc40df86f0845303bc25f42119762036c5d341b58816090417782a6827f2bac175403f807e06d409f41d78816090415341b589fe32e20d9c6cb0de2002406c413f807e0124652403f807e04fc0cdc4ff191100fe1c9819b051204fc241803f019604fa0cdc13f0366032e27f8bcc807f102c3b4812d0dd21bac37386f1047a08fc332873519b611ec15f8cff0b8e08e4163828909061cf430484ff062e0c6413082ef06860d0425686ab0d52) (ReplayFast.packedGroup 6 0x52c01a832b012e068c138403580e2011c06d80350296159c10680ae80e3011c06d8aa3006200d40388aca812f13cc27781a9035a1ac2023ca99006a2a8c0d481ad0232046c12d842b012e033c5498035154606a40d68119023610ac12d8097019e030c12480bf060e28742058225008e0f9c11d86e70de2336c23d8239050200b407183730d59038e00184ef0932197413680e3039229fa071c40b0d820f441c689e28187096c183800f01c6052c06181a30405038e0d481ab01c5033e0d481ab00e217b406780e382be05640b040cf80e213dc001824900c20ca405f83a4812f00d427984230d420922038c23f0295011e0d481ad0232046c12d842b1b3500d655184f3084a00d45148a3300e228640238563133e04ec5128409079e19444fa807f03c1011e51982f305f2094c50d824304f610245128047000a0442023c1ad1466090c0d481190236096c023809680e328cc17982f904a606a40d680db0232046c12d842b008e01c450d824308a2289404bc20106960762038c1a90356025c1f383eb081211bc51281610036099403080710391025e0d481ab0de211ec11c828103c6057c00181c6806b2a8c0d482f3035a00d406d8097048209145418ae50b6e0c1c4f681190236158c12d842b137a033c1f386f108f608e4140802d0e4211bc507801f1ac1033e0d781ab035a102c07380e915aa1d9400d80c1020a283a04bc0db154606bc0d481ab035a025c57281190236096c21582350d3e33e41f383eb081611bc56a8161015a09944de864b141d025e06d81a9035a046445a811a806b0bcc17c825309e6109455181af035200d45318a6b048a10343cb88a105e60bb40f0828d00fe00b44fc846f012e033a01ac4f3084a2a8c0d482f305da06b401a824515ca09fc07180e90f9a04e414687e884ff09141208a8309e6109417982ed04fe0a84151c46f042d0a860d581a9103206bc3bd84ef10e60fa424c86f100fe068404b8a0e84ff13cc212840b15aa04ee1a582a4806b0bcc17c825309e610940d781ab035a09ec205840d15aa2b9405689bd02761ee43b980350696211209dc4ef035e06a40d581ad01ca05b43e389ed027601dc24c87de84f706a40d58847114204ec09c8cfa84cb01fc02e81e08493052c0d481ab05e60bb4132828f00c2057a11fc5eb041b14740f0414b89de052a101c005000613bc0d481ab005a057c24c41e58716191a0e5caf114560a6456640ef835e06ac3c7806d0ef1003600680ef02ba088a077c1cb0ad60c2c00682f305fa03bc0f3800c839700340f0815d80ba079a077c0570491028627f8a36806710c421b8b00801b080c17982fd00e209d4050800d006603742b5800f002e0922019c275035206ac176823f03c2057c0b0803302b901c610186d1001206a40d680a100e20462066c215153102860778a4480e3080c038869b04f6000c12d81cb03c901c614f82fd01de002427982f903520bcc0d6863d00e22b7452682150232033413281cb04fd01c614f820d01de0024101856303de06a40d68a9913fe29144d582150236007c0668aa308562764060807101420d746b0429f89fe2ac213dc0ef001206a40d68a49158e046413d81cb0c6a13cc17c82f305fa0854066826504ff082405f826b008509ee368820281df0be417680ef04ce1c44101427584460984132427181ba08fa136c2f305fa082402c865284cb13bc17982ed051e125c01641e189de0bcc17681e084c306a40d582f305da037c447855c8493349410440cd801213bc02c80cc847f13bc17982ed01b60782101c2f305fa0814101822b047b06bc0d580090e6108ae10182fd05e6081410381af035608ac046800b00b2088c28a84fd0467088c277856b019b1264066422b800e0bf417982050006081c0fb8780844713bc24e822e842307ac026420381760bf41798205040e0e7c54941e1851a105a006c4f309de06a40d68307001a0c2c3584087810e34a205dc30d035206ac17984f705da01ec1d180bb06ce0dac0168203006206f406f8aa2837b00b4061c2f305da0a3205dc0bb00f607bc1c081af0352030c00480b713fe276403889aa81870bcc17e807b041214bc27b830d074613bc0d481ab05da06f410880030572030c2b48567051e07820dec22305fa0bcc03d8205037a082429a84f305f209ac285422389ee0c3403d83a304230c2417982ed001e06d41b782168407058414641e182be126a05dc07b05fa0bcc2b18204809f06bc0d6804e80f7078403d830d0406194c10880bb010e088c115422f846600b2115c00f044f00c45514223801e088c27e421185e60bb41b6851d051e00b20f0c07b010e07841c082f305fa081c1ce852f0a6a08420f0c30d03de0e0427b835b07420e8c101852f0a6a021c03d81e114e9079e0d781a90169078611381e703c102d610c80b483c313dc18684f306b214340ea81e1126d08a62378281005907de27781a903560bcc17680cd045215ac14781f6845313bc0d481ab0932125c2e7815e819b13cc27781a905e613dc176802d019a0a32113c307015e003c018822301122afa111c2f305da088a108c1ef14f6079c53d82f305da084418380af001e00c4576822381be0ff410bc28d005908464da830d09e613dc1ac8add068624dc0ea850c83cf06bc0d682aa82bb173c27984ef035206ac17982ed035a)))) (q (q (ReplayFast.packedGroup 6 0x6bc0d481ab05e613dc17e82ed001a023c4f189c9024e1c0c21180f7006204c44f4813b03421bc436582df07d20f9c18b89e108de10ac19f81610b620cda09dc1af0356023c0bf8029004a27840e989c6826305fc0d481ad070a1bcc3fa80f11185049e0bf81af0356023c01c84f30352223c394805d080e10a44e38131004a1bfc4f4408d811a0e1c54f408d809a00e40bf808d001a019c03780f101ea03cc0d086db14ba06a40d5805d111e049c023c047151d049e2ff83a906c22bb2037c06f02e5019e0d581ad00ce1efa046ca1d02fe00e402689ff004a0a640068a5d011a04c4555408d953e2a9c0bf802503421b2c36086f303ca1a9c20383a9075a0cfc394831f15bd019e0d781ad0fa6019c3b540718306050411480b680df06bc0d481ab00de2054033878880df06bc0d481ab00da01ac3b8404d809a083401c800d00e204c4006817f000218e40d086db0352067c0d581ad13222a7c50e8aa7070e05b4193882f102a01bc3df840f08220d8410f81f5030e06141e4812680e30034106804d00e213cc21481af035628ac57881cb02da104c0fc877a80e3068436d813705e60bb4151818c809b01340f3817f004226ac001813a809b05fc0128021005200e4502899d140e158c4fe808d009a282c05f8a0f00e207c44e340718012000c038404d82fe0094010899d035a06bc001804d03aa158c4fe8029140a281c0a7820c811b05fc0128021133a158c4fe8029140a00e417982fd035a02344e38387044a02fc1058a0b03e61f4c0788172844b158c4fe8a0f03e30a6c4fa414f83e6053c0f84215804200944ce4211837e271a106c1af035604e44ec4203890a0f520dfc05f0d8505ce0d781a90356224440580690f05057e0d781ab0f5623b4033886c828706ac0d687b700d21f4a086cadf02b2298a05bc0250306050a031c10d0c3900e627982f903560bcc17e82ed051e00e4547842900c602dc5498ab514ba287c555828902da104c42e40b79526018c01c84f308522a3c50e822305e60be4129817f05da0a3c0d781ab13b2016c0478181039207bc05b8617135502de3408aab048a104c6ae80b71229018e179815f04920bb4147802d09de06a40d5806282bf0bcc176828f005a08f40af80df07f22a3c10189d8807300e4124815f844e2a4a08fc11f157100e617982ed051e00b427781a90356083401c806382be028403181bf13b200b4237817f15262a7c4ff83870d6a05ca01cc2f305da0a3c5478223005a11bc0bf81af03522ad452e828907aa00e44ff420d801209d4099c5690265080e0bf82f9035206ac17982fd05da06b455a8a1f14ba0a240b687bb102203d442f415981be05620e4c01103920232003c00b000e09ba100c49d057902860d481ab00c202840b04159835206ac0ac41f980d620ca0e4c0bb04dd060600b807a82ff00745224159892201840b0414b801a350208fc031157d02360d781ab00220232027c01506ae013a08cca63145205b44f040cd8efa1e4403687ac8143124424a8248805f13cc27b832b005d01ee0d781ab04de01ec046401d803a2a3a017c359005d025e1c086a680e306bc0d5808f011a016c115403585e60bb4247802d051a0414130401d803a033401a406380ba098201cc05f0071007608f8097006a037418581a9035a018c00182ff02320fdc12d813303ce007400982751a4a29d4050824105ee19240138a071406282c0bf8190803b00d406e8215012e047c03181a9035a046417f83f709ee000c0f3830b09e60d64038801d0da213f42a2873a80e3096c00b807082670c2c0994063823e00d406e830b09de06a417982ed035a04ec031811b02320fdc12d800f037e0a3c0a5815907f601c20acc4ef05e61c84024849c829700341ba84fc827706bc0d6821080c700d408f848f012e037418581a9035a04ec08c825b001e018c10c82f905e60bf417681cf0da2075453a80e7143d018e01a811f0926123c031413b806a15ac18581af035613dc69283a102730034047411f806a037404b82ed019e00b4179828f09e60c2c17b8428820b0bcc17680610519039e12081f8812f00d406e81a9035a025c07383ed0235039e01a82f305da00b414780e38ad61ae204bc03501ba033c01a84f701ba0c2c0d481ad02360fdc33480e3012e098402c806100060ca43c083a4812f13bc04b83750939038e01a81ad0352037408d83f70d71033e17982ed005a0c742b5828e812f00d406e830b035206b408c800f04b6005400d8096816f0be417982fd05da2a2c1448a5a812f079c038c0710c421a7c11a80a1048213fc54340718046009c4ce40479ac21884237869f093e00b201ac047006a0cac27984ef035206b422282ff023e096c04b80db016e030c018807109fe2c3a038c0c309e610942778071047218fc1408a25005a34c4194407185e60bb434f8cf9054601c2061c4ff160102de02384f3006a0cac0d681a909de111408f80970012096c0d780b70186282457e8a2d0c7e0b3434f40c3806a0cac0d681a909e613bc222811f012e036c0a5800904b6011c06781810a3a0ae423780710de211ec0618234819f00d419581ad035213cc2778445023e025c02380db04b61264016828104721a7c67c807109fe29b42408af281870b8c53a407187d60fa42178b0f081a28da023c0350656011c06d8096808f) (q (ReplayFast.packedGroup 6 0x31a01fc00701a500e60038082806b001c14b4033800e0b3a017c007052900b60038256803b09640c7810704f21bf2006c1950242046c13c8134800f00b400381ab035e007403b805900320034045401d805a00bc0308a9f005a00bc02e89ff00aa068436d8007006600241c0801d09e613bc1b1836108de0ea41d68a99063e1c7418d80cf089100be14f81af035200bc05a8054805f00bc01a802d035206ac23786210d3e001c0b1828102fe003454786bb046e08ec2ec8a87048228da01ac02f08de08bc54c802d07720382019c03913fe2764023803900aa00b4003801d09e613bc0d781a903560bcc17e803500c2056402b844708de00bc01f8209040a10b41d4804d0066231440d80690f150136003872b067e06bc0d6804d0066013c3b64033806605fa027c1ab035a1f0403487f6809b05fc07a829c807f001c0bf806f009a030401f80f5010a013a01ac01d09e613bc27b800d078a01bc01a809b089601360bf806f009a03d40d781ab0199011e01c8055000e06bc0d6832b015a00bc032805f13b211bc02b800d00de05fc4d580c1009a03d4079804680bf01ac551404d835e06b4033805f009901ae195802f08de06a40d5802d02c60bcc176828f01c6001a032c03913fd015e01680fb045d0156003817f035e06b40148054807f019c0358142806b06ac0af80ef00d601a4418402f806a00fc55e8035007e10ac0178adf00ae05fa017ca29005a001c0bf801d05f206a417982ed035a037c0c98ae504a6099c017405788662ba201fc007085619b201ac057006a00b409b803f00ae35840864057807e001c0d7807f035a02b4047802d02b235845514055804a023c0568a04809f35844db403f80722a6454f81ad000e06bc056808f03421b6c1b283a90cf2001a01cc15d005b13bc17982ed005a08045588007035606bc03b801d05da13fc28d80ab00c900d6003804f00a900b601680c5006a02a401a8007035606bc03b803909fe019201cc007035606bc01a807700f500d6016803500720e0402b81ed02fe00b435a86db007e2bcc57483ad06c100fe0bf8025005a0204310869f007e1ad436d84ff15ba0d8c09e86bb1579020601680c480af001c00c8057001a09ba01ac02d006a031203dc9ef142228dc0b6803e806b001c03d817f010200a40be83db006a1074203800d09fe27bc5878007146e0cbc6768a8704761762040c02d153101ee01a8407005a13cc00e84ef089605fc0d481ad093201ec5748adf14c62b74219828709021fec07888ce80f705fc019802902fa33dc1f380c2806b00d40de4065805a298c08c803f140900d6279801d09de00b42258007060a0ffc24c856b000e0c1427b803502a613f2016c007003a13cc27782f305da019400c828d005a01ec1a5866d089202741fb848f0cd2001c27b85150ce901ee003822300e30ee433c406585e60bb410b8007003a19b404e811080ab05fc0148021136500d600283f5065100be12281a6800f015400e84ef000e00bc0ac84f3006a111c09b8a9302fe0be40d582ed035a00c408f810d145a108c13380331602097c42887e301ca24c202ac007014200ba01ac007005e018401a81a9035601540b08367063e0cfc003807f006a06a40d5802f00c205841b38581011e025c5494055800e00bc0ac8a930112047a017c055005e001c01a82f305da0a3418f8367005901560038035005e01fc5498381067e0d4c04786a6805f2a640bf81af035a00a40d086cb005e019419f81eb00a901965498467006900be549817902fe00a454980970069001e549802f00e213dc01a83a3070205fc003841305320c64010808f0d8a26d422a8080800f019427b80350746088c549802f0176001c1d08381143228ac19a8a2d00db15ac692402f805e019627b8035074601641d0806d03ee2a4c05d80070f0100be111802f0ad60782017c4f7006a0e841d182230a2a2a4c05d800700f6355427b8035074601c45498065070205fc57889bd004200bc2eb8ae480f713dc01a83a3044601c4549838100f6002402b808f0c3a1b5404c8407016e2bc4535808d02ea11bc18e8afc816f13dc01a83a10a2a2a4c05d83a3000e355204cc071152613dc01a83a300f6015c0a6808f842a05fa046c36315e101c627b803507462a4c0e48059001208cc05d800707423494111406d835e06ac002814a80bf01b43b3404d835e06ac0d680670f6e01ac3b2403f82fe00940be83e300e100d601a8a92807306bc0d58138806b00e40bf82f305da013407d808d00be00d4047828d005a11bc05b816d02fe288401f8a2c811f03fc01c40358072013401a8039009a03ec0bf805f004a0be417982fd05da1c040d086f1011e286420583e6811f05fc215843108b6298a02fc039009a03ec0bf82f905e60bf4176808f13f2017c03f84ed0132298c23782cb0e01023e01c804d02fe03dc02f8035011e282207bc039009a026407b81bf141103de02680390a3a0cec1dc804d02fe03dc21881bf140903de02680390a3a09cc237817f05922a62047c03f1401023601c804d011a08440bf82f905e60bf417686b50de2023c237848f0e061da44e4408f8a3a00b40828272811b013401c851d035e06ac17982fd011e016c1628181040e00e4026851d061213f42e68108809b06bc0d5804d011a03dc09c89d081ef023427984ef05f2) (ReplayFast.packedGroup 6 0x3609b800d17062f0c64d80d5191a090406c810b193a15ac0368c9f03b601c2085c25904b607ac120840b03b617bc0c886cb03de02f464f40d98482036459740d581aa0442006c081023e0454006813916ca2f045e28b1d02161c1405f8bc882730a1409c80d51701003608a8081023e04ec5b28bc5163a007c006413b8276000c5c2413b822a03540018b30826f002c5c18137191a2f0c12081a31942104c0ed86cb0e3e0c5c2bd833f0b5201f459781eb0a1d04de0058b83003a068c09b8b2e827302045968285166504d600e8134826f01f46504021804a008458c413580fa2cba098c30b1ad904be0b88c9a81cf13ac0734121817632ea073c0e7033631fa073c0e70bfa07542e9825b0242317a073c0530bfa07542e9825b01ce032a093c1db017104860738bc2823f02ec6414111803a2cba082c4ff192d03ce05d8c6e81d304442864015849a165a003c015000d026e0748144810f31740188c62801b068408f4003817600340018121010e03cc5c5408780fa035407b8be50bd22f9a001c35b0176003408280770242049c09780bb001a19e41d4834b0cda10ac043800301e62daa001c00d00de19b433c83a9085602ec5c680190006030c36784d708de026c604412f81ee02ea093c12f0482003409380ba810f007c043412f8242003407986a116ca01f45e5408783421a3436d8086825718a43244121801a02ec0908241024f076c08fc6f10db60d2c336867908560ea41f3808786c2101c1c08322801b047c006812709d602ec1428bcf08fe021c5b2412781760a14090c1151639047e006830705ee042c05d400d801a045405d8b2d09d632645c0802b88fe021a006c11f01760d6c08a8081024215bc12181db0de21c7c21a8077084e09445e0840d0d2615ec21585a106420d44015807d183200345cb41218bd2325208fc115165903861d180e0807f00fc07040bb8102045408f808118c62ccc040864b0d021a7c05d81a4823f13ac5c3411b850a2f1208cc40b0575042e157810a8113102c144808882170b8c08541138016323a088c0750a15043e120828904d1027e0a3809f02a104360218d52812701e404940978922025a025c40d0095040e0d086cb19ae040c66c4109810a3272082c34b0c3104065a980bf16a1031e1aa80c6806b006401a80c68137065404d40e38016317a06dcb7309fe2dc203bcc4101b601dc6198beb020a097c00e866d164210ac0808bae81b7310408280e301b630e403b80f71885038e03b8c3b088219b206dc1091882038c03b8c330d4230fc06d8beb0866097c2fb8bae81b7309407180770d4230fc5d7866d03d20d2c215866b03b2036a071cc3b01c601da066c027019901de03b84ff188101de6128c3700ee30d2043c01f051501f612180d880ef01dc086807d188630e42818c3c80fb310461c810d00ee0f840e9808700fa043c23f8b6f09b22faa087cbed189e2c8c219825f02022ed2043c3e100620c1c0f485650d7a1a5c2898781036615b401685f30a7214ec04383a2821b01dc1838c3308a20bdc61f407780ee04260828c4080ef020461d403f80ee00fa083c01f02a9041627f8c3680f70c2c03d4003800601ba081c1d503de02f605180bd01c103fe227859c8127078c28580930b2103ee12d871081f3006c03740f78cda19e421583a90b3d03960eb812e812f037c27d884081230a2411b408397b22f7c2f08bda80ff31fc1c78c36807300e4063407b8ad21e02038c6db01c9017620682450ddd00be5c4801f1669002e038805d0a360ee422d800b063e118435e802f074e1314161403f863e1c74221803e80170ee428d80a70106159403f80970016172429c839700f60c7a03fc3b90a3601fc264809081eb07740ef802c80cf07740ef8067049a00b2079c34b0bf503c62128d4681331034346401180220262077c61d03421b54072c6cb0e29038628982f481b71ea4301869281b3007c16d40d5803e1172069c24105ca06da067c48106f9033623f8ce28193143c1ef8358801b036c00640c7803204aa050c0a1152d031627e857f0a71030e002806e80ff133403f40c1818209041218bda818312945dc40bb84822f1a019c3d9006502ae0dd823680d7001403583208113120c21c81fe809702ac07c804b1ab9003e1838089001d01be1a5806e816f12ec3038d56811f0f2c253808e816b11e438f40b3872a00ba056c3b30cf502ae20682470ddd02a61c28cdf06c501be190806f063d02961a583531659028627f8aae813b006c0324077878201da04cc30910a902162b5830b1a3100760f5801c80eb11ac135406b899a01aa01ec01502f619dc2c0845f099a00f4017405180d213f200ec1cf060a0d5c00a8677010a007402883dd001e029403a8098813705a40b082b10165026611680d4812f0b5c11840598a721e5429e400b80160162047c453061e34ea046c3551a8d022e62f8c9f03e62d6a01dc01b039e07440ce81c505a200ea041c5651b49020635e8221005e10fc20a407f899e154203dc351005d01de1da802e8017002c68c406f899a0c941eb806a800f15a420e800680db0c2c03640078672001c0bb403b800e00ea035c007027d01a600380d880cf001c0814065800e130202fc007021d0176003815680b3001c0894057800e107a02ac00703f5013e00381fc809b001c0644047800e))) (q (ReplayFast.packedGroup 6 0x2d8a00ac7110055001600a800502b500561c6825d001b00ac03c8044800315a40a48000800f03ec32440058056078c03d8030800300142b4830b0f0204c401f800703c601e436885fd0082151415b873b002a0cfc203800d01020094000804d003e008459740018002019c66d8b61070e0c4a010c0810041003602a8c8f0616001401f81e3008207bc00385fd00f215a43c08055192601545ac80590c9e2e02003c1b30051001601580050ad20154040800700c6017424580930b66112a003c1cd03c601e403d80550102106c01a86130b1a1c440e381c304ce005c1748208800b00ac00282190da10016040800519360014015808100f6021403c807f001a012c0038ca5040630da003c56900aa020460b8067183900160158005010201ec0428079001a012c30e86d509fe016c0038c4080b715a402a8c9900ce32d2002c56900b600ac5c28c39180602140c1807904aa32ac598800519022f1414481250f91016e27c819700b5001600280e480cf00140774063800a066202fc00501a10126002804880bb001419c405b800a0c0201fc03f0055016602a8b2c80af06c40154027810231fa010c02700990036010800c800b0014032802a804302540138021003e2c7a02ac09d0055014e20581c08097012c040820f171d012e04080db0096020403c871104b62e3414482390d3e0134310401180a600445a740538006014600b806480232e540088b9901022e7409482bb00162e6a026cb8300462c5a006c021001a2db2025c0030ad61464028404383be09dc0e1403f8c6606cc0168263036603d40e84029802e092c03380288063010c3098030807b0ef4030848d0ec500661ca8057003100e61448483022e05f413483e3013500de5af8387194d00a600b8028806b0324285403380162f0a018c0a300ea010a014c0550389008601480208057039c0014025810204ba007c18b007d000e001800f00a500761d680cc80330234059401189fe2e7a007c00f0336000a007c0030436000c16e8241019500360118b14800f0eb40a840038006001c62f40098d7a0382003c1150102000c003800b01e62c945ba802b18c1001e001800d18d5000e0018c7f00062e0c0018009001a003c0088c9b006a007444380df178609045ad81db000e1b2c00c83870e15001e65080070ad201ec0388c9e800f32840038c8c803b01fc03b848517860874087869f08ee1b6404f4011800603645e1400f80063274008800e803300746464011800600245e18c9b003a042c646400f8006327400780030012036464d8b2f003e068437884d308fe1b6c1b184a71ac2113467183af0756192c39b80a115360dec6bb8d390022129c325869f0d0201f40d2808f083202a4039401188fe06242e282c10b4a02da007c00d000603645ef4009802204cc0078003001a00245e18c9d191a0fbc205805b0a3602e2004cbc300320e6c1948ca5193a101c120812d186e00240da4011801a000c0078011004a00c428b839d108230da018cca50062221c61b40318062016c6508c37191a124406f824300660a040b38c9f178605ac209824f016a03b2019c03308262f0a018cc370736124404b803901610096001800f004a0164001800f004a00c428b839d02de11bc01b8c9d00962f0a01bc05b199a33245a18293003e0b9a018c00d0006003c0088025194a328461b8c8d0062016c001800d0486323464e8251084e10240198281193e2f0c2f0805d124211bc06b81668067090c67380ab0d3e020c2f084590d92034c2ce80eb006e2d02012c019018e03c40b28d0480230034001800f194a0e3c01e80330022037406080910d3e18840128c00807b000c006800f007a013402cc011191a00c60188c9c809b0034001838f006500f61c780330022002628d800880672cbc0838ca0801f000c5ad8033000600d401e800f02663272007c01d191a146c0078061186e02245e1403d800600cc00e825904b607ac6508c8d048617d40ed81ef01161b2c05e403380062d6c0018b2f003e00cc6468383193e03f40814033861201f4650851b007a0e642b280590aa6031428480a706aa00ca01ec64b0d02022c07e81b8806b000c0068ca4801f2f0c120840b024d000e0018b7f00060204007800b022a2cac640802b1905003e001800d1915000e0068003001602ec007828516c9003e05d8b8d170203dc5c240038016003c00180810236047a007c00b022a003c040800d02422cb464c802b191d003e00581150cf201bc1d4801900062cc45e28b5d003e09040958062801b003463f800d001e31f45bf800b19020454595801f006a02fc13e8c84806b0454595801f18fa02046418401190d003e040800d022a320c5bf8b2b003e1a84643866d177e10ac04c400d801a003c62f8081010e020401e804d01e62dd45928c61003e068437882b318ce31a401a84d50d9e2eda01ac0cf176d003e006800f006a32340188108806b017c5c140098012201c1cd803504e5017e15981351941003e00280090102003c0618c91022a04e45e0404d80121474056805f076e0134035400d801a317c5ba808118c601b462e80e318c20454592801f03421bc4365828318ce02fc13e8c6480db003462f808118c62dd408a8b25003e2edc0d0862100021a84378869f0c9a319c349863f048a1034215825b01d6084c091811d17dd) (q (ReplayFast.packedGroup 4 0x8400f81a10d960012010c001001a2c4c59881191665007600080190056078c01d81cf0e220b4400d8015067e18cc016825b00f200340e1804104760ad415680e90c9208d42a585490a8a007c34f871d015e1b2467c842b0ada359423783eb167e16745a3400f809e003a00dc02b00ca005c0f181cf05e2010c309810c8033000401581e30bfa01e4006800717062cbc64e801f00ca027400b8c8d16b6014c2058327067e028c64f40158056078c0e7831f0a961cea002c315062e102c002400d8002005400c8115178e2f1458e801d178213ac5b2801f001a006a00ec0f90055006e1a682910bae10045aa8385020100660038bc2802b001c019400d80a200aa003c4ff191200ac0f18069001a008c27f832b000e00545e685fd05ee2e2c65c801d007204bc620851b007a018400c8303192d006600d8019008d00560008cb0800f0004015800d004600545e38caf048a001a00ac02b002a2f2c17d809d1781005627f830300aa325a002c037000300ac00081e300f217f400280270e22096c0408ca1004211f45e140058056078c00280170029001600280550209001627f8004802b00540e34021804200a200ac015005602740158065005601e412d823b0102005c30a8219004a31fc324802981022cbc00f8b82804b13fc64b8005800a) (ReplayFast.packedGroup 3 0xc80050002003c02b800700062edc024805f0816318415d8b56800f0194002c00f061a001c006802b002e1c4436882d1000a002c00d804f001100160028bbf0002003c205802b000e003400a833f0da2004c002821900162dfc029801f005e0f94598400180020014641400f80aa001463e400d98fe0016000802b03c617f4006801900161c4401d81cf04b60b4400d8723001e005419f8005170203fc00885e917122e1c5c284b91719001600c802b03c600ec0e7871105a2006c391800f002a019400b801d03de0014052811316b2193c6494005803200ac00a833f0016019400b8079001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24570 : (runProg 6 (evenMask 217) (s24570,get4 s24570 0) p24570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h114 h116 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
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
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s24570 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5053,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1139,(R Z6126 u89 89),Z1139,Z1139⟩,⟨Z2133,(R (R Z7334 u21 21) u85 85),Z2133,Z2133⟩,(R Z3236 u55 55)⟩,⟨⟨Z289,Z5186,Z289,Z289⟩,⟨Z1466,Z6384,Z1466,Z1466⟩,⟨Z2313,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2313,Z2313⟩,Z3495⟩,⟨⟨(R Z536 u9 9),Z5508,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1657 96),(R Z6646 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 Z2671 116),Z3759⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5862,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1924,(R (R Z7108 u21 21) u85 85),Z1924,Z1924⟩,Z2976,Z4767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5070,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1216 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2183 u110 110),(R Z7368 u123 123),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3325⟩,⟨⟨(R Z323 u5 5),Z5240,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1530 32),(R (R Z6464 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3561⟩,⟨⟨(R Z564 u67 67),Z5636,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1756,(R (R Z6781 u21 21) u85 85),Z1756,Z1756⟩,Z2748,Z3854⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1971 u110 110),(R Z7172 u123 123),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u51 Z3007 51),Z4862⟩⟩,⟨⟨⟨Z181,Z5114,Z181,Z181⟩,⟨Z1315,Z6236,Z1315,Z1315⟩,⟨Z2230,(R (R (R Z7432 u21 21) u85 85) u123 123),Z2230,Z2230⟩,Z3392⟩,⟨⟨Z354,Z5272,Z354,Z354⟩,⟨(R u32 Z1576 32),(R Z6514 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),(R (R Z7703 u89 89) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3632⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5727,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1819,Z6851,Z1819,Z1819⟩,(R Z2786 u114 114),Z3877⟩,⟨⟨Z926,(R Z6024 u123 123),Z926,Z926⟩,⟨(R u119 Z2020 119),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3121,Z4915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5143,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1385 u19 19),Z6310,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u112 Z2273 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3437⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5368,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1633 32),Z6576,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2461 48),Z3677⟩,⟨⟨Z666,Z5809,Z666,Z666⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6977 u21 21) u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z2865 u52 52) u55 55),Z4720⟩,⟨⟨(R u83 Z1018 83),Z6066,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z2083,(R Z7269 u74 74),Z2083,Z2083⟩,Z3163,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5057,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u85 85),Z6142,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2144,(R (R Z7342 u21 21) u85 85),Z2144,Z2144⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z293,Z5197,Z293,Z293⟩,⟨Z1485,(R Z6396 u123 123),Z1485,Z1485⟩,⟨Z2320,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z2320,Z2320⟩,Z3514⟩,⟨⟨Z542,Z5541,Z542,Z542⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6684 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3763⟩,⟨⟨Z738,Z5871,Z738,Z738⟩,⟨Z1932,(R (R Z7113 u21 21) u85 85),Z1932,Z1932⟩,Z2984,Z4775⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5078,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1224,(R Z6198 u74 74),Z1224,Z1224⟩,⟨(R (R Z2188 u74 74) u110 110),Z7403,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3331⟩,⟨⟨Z335,Z5253,Z335,Z335⟩,⟨(R u32 Z1534 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7665 u21 21) u85 85) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3577⟩,⟨⟨Z588,Z5658,Z588,Z588⟩,⟨(R Z1763 u114 114),(R Z6804 u123 123),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2763,Z3861⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5974,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1977,(R (R Z7186 u74 74) u123 123),Z1977,Z1977⟩,Z3052,Z4867⟩⟩,⟨⟨⟨Z186,Z5122,Z186,Z186⟩,⟨Z1330,(R Z6250 u89 89),Z1330,Z1330⟩,⟨(R Z2238 u123 123),(R Z7439 u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3397⟩,⟨⟨Z374,Z5282,Z374,Z374⟩,⟨(R u32 Z1580 32),(R (R Z6528 u89 89) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z7738,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3639⟩,⟨⟨Z645,Z5744,Z645,Z645⟩,⟨Z1846,(R Z6867 u123 123),Z1846,Z1846⟩,(R u119 Z2822 119),Z3881⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6034 u74 74),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u48 Z2039 48),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3132,Z4926⟩⟩,⟨⟨⟨Z262,Z5147,Z262,Z262⟩,⟨(R u32 Z1419 32),Z6324,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3447⟩,⟨⟨Z478,Z5459,Z478,Z478⟩,⟨(R u96 Z1643 96),(R Z6594 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2468 48),Z3699⟩,⟨⟨Z670,Z5816,Z670,Z670⟩,⟨Z1900,(R Z7050 u74 74),Z1900,Z1900⟩,(R u113 Z2927 113),Z4741⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z6082,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7293,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3180,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1174 u19 19) u21 21) u55 55),(R Z6162 u123 123),(R (R (R Z1174 u19 19) u21 21) u55 55),(R (R (R Z1174 u19 19) u21 21) u55 55)⟩,⟨Z2154,(R Z7350 u89 89),Z2154,Z2154⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z298,Z5213,Z298,Z298⟩,⟨(R Z1515 u89 89),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2339,(R (R Z7645 u21 21) u85 85),Z2339,Z2339⟩,Z3534⟩,⟨⟨Z550,Z5592,Z550,Z550⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6712 u123 123),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u116 (R Z2679 u115 115) 116),Z3828⟩,⟨⟨Z748,(R (R Z5907 u21 21) u85 85),Z748,Z748⟩,⟨Z1948,(R Z7120 u89 89),Z1948,Z1948⟩,(R Z2993 u114 114),Z4807⟩⟩,⟨⟨⟨Z149,Z5094,Z149,Z149⟩,⟨Z1255,(R Z6216 u74 74),Z1255,Z1255⟩,⟨Z2204,Z7410,Z2204,Z2204⟩,Z3339⟩,⟨⟨Z342,Z5260,Z342,Z342⟩,⟨(R u96 Z1548 96),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7671 u21 21) u85 85) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3613⟩,⟨⟨(R Z614 u74 74),Z5687,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u51 Z1785 51),(R (R Z6821 u21 21) u85 85),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2774,Z3866⟩,⟨⟨Z883,Z5992,Z883,Z883⟩,⟨Z1999,(R Z7193 u74 74),Z1999,Z1999⟩,(R Z3078 u52 52),Z4902⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5132,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1355 u89 89),Z6276,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2249 48),Z7453,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3418⟩,⟨⟨Z379,Z5303,Z379,Z379⟩,⟨(R u96 Z1603 96),Z6544,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z7852 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3660⟩,⟨⟨Z651,Z5752,Z651,Z651⟩,⟨(R u116 Z1852 116),(R Z6912 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u119 (R Z2834 u115 115) 119),Z3886⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6042,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2047 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3151,Z4942⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5167,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z6346,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2302,Z7536,Z2302,Z2302⟩,Z3455⟩,⟨⟨Z517,Z5476,Z517,Z517⟩,⟨(R u96 Z1648 96),Z6618,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2482 112),Z3706⟩,⟨⟨Z678,Z5845,Z678,Z678⟩,⟨Z1907,Z7073,Z1907,Z1907⟩,Z2958,Z4751⟩,⟨⟨Z1113,(R Z6096 u123 123),Z1113,Z1113⟩,⟨Z2113,(R Z7309 u89 89),Z2113,Z2113⟩,Z3189,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 (R u83 Z1193 83) 119),(R Z6174 u74 74),(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨Z2162,(R Z7360 u123 123),Z2162,Z2162⟩,Z3318⟩,⟨⟨Z308,Z5230,Z308,Z308⟩,⟨(R u32 Z1520 32),(R (R Z6458 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2343 u110 110),(R (R Z7651 u21 21) u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3553⟩,⟨⟨(R Z559 u67 67),Z5618,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6739,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u119 (R u113 Z2718 113) 119),Z3832⟩,⟨⟨Z773,Z5954,Z773,Z773⟩,⟨Z1956,Z7142,Z1956,Z1956⟩,(R Z2998 u114 114),Z4848⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5101,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6228 u74 74) u123 123),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2214,(R (R Z7426 u21 21) u85 85),Z2214,Z2214⟩,Z3372⟩,⟨⟨(R Z349 u67 67),Z5264,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6494 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7687 u21 21) u85 85) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617⟩,⟨⟨Z621,Z5706,Z621,Z621⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6827 u21 21) u85 85) u123 123),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R Z2781 u114 114),Z3873⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6004,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2015 119),(R Z7206 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3105,Z4908⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5139,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1359 u74 74),Z6292,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2259 48),Z7460,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3432⟩,⟨⟨Z405,Z5309,Z405,Z405⟩,⟨(R u32 Z1627 32),Z6566,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2456 48),Z3668⟩,⟨⟨Z658,Z5799,Z658,Z658⟩,⟨Z1866,(R (R Z6972 u21 21) u85 85),Z1866,Z1866⟩,(R u119 (R Z2839 u115 115) 119),Z4212⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R (R Z6054 u21 21) u85 85),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u112 Z2061 112),(R Z7260 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3155,Z4981⟩⟩,⟨⟨⟨Z282,Z5182,Z282,Z282⟩,⟨(R u96 Z1445 96),Z6362,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2308,(R Z7544 u123 123),Z2308,Z2308⟩,Z3465⟩,⟨⟨Z521,Z5498,Z521,Z521⟩,⟨(R u96 Z1653 96),Z6634,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 (R Z2487 u110 110) 112),Z3722⟩,⟨⟨Z695,Z5857,Z695,Z695⟩,⟨Z1919,Z7087,Z1919,Z1919⟩,(R (R Z2967 u50 50) u57 57),Z4760⟩,⟨⟨Z1121,Z6110,Z1121,Z1121⟩,⟨Z2122,Z7315,Z2122,Z2122⟩,(R Z3210 u110 110),Z5026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5054,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z6130,Z1140,Z1140⟩,⟨Z2134,(R (R Z7335 u21 21) u85 85),Z2134,Z2134⟩,(R Z3260 u123 123)⟩,⟨⟨Z290,Z5189,Z290,Z290⟩,⟨Z1472,Z6390,Z1472,Z1472⟩,⟨Z2314,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2314,Z2314⟩,Z3496⟩,⟨⟨(R Z538 u9 9),Z5511,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1658 96),(R Z6648 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 Z2672 116),Z3760⟩,⟨⟨Z735,Z5865,Z735,Z735⟩,⟨Z1927,(R (R Z7109 u21 21) u85 85),Z1927,Z1927⟩,Z2978,Z4769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5071,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1218 32),(R (R Z6192 u74 74) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2184 u74 74) u110 110),Z7369,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3326⟩,⟨⟨(R Z326 u5 5),Z5241,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1531 32),(R (R Z6466 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7658 u21 21) u85 85) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3564⟩,⟨⟨Z565,Z5649,Z565,Z565⟩,⟨(R Z1759 u114 114),Z6792,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2749,Z3858⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5966,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1972 u110 110),(R Z7174 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3009,Z4863⟩⟩,⟨⟨⟨Z182,Z5116,Z182,Z182⟩,⟨Z1316,Z6238,Z1316,Z1316⟩,⟨Z2233,(R (R Z7433 u21 21) u85 85),Z2233,Z2233⟩,Z3393⟩,⟨⟨Z356,Z5278,Z356,Z356⟩,⟨(R u32 Z1577 32),(R Z6516 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R Z7704 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3633⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5731,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1822,Z6853,Z1822,Z1822⟩,(R u119 Z2815 119),Z3878⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6026,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u119 Z2022 119),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3126 u53 53) u57 57),Z4916⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5144,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u83 Z1394 83),Z6314,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u112 Z2274 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3439⟩,⟨⟨Z471,Z5414,Z471,Z471⟩,⟨(R u32 Z1636 32),Z6584,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2462 48),Z3680⟩,⟨⟨Z667,Z5811,Z667,Z667⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z6980 u21 21) u85 85) u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2866 u52 52),Z4732⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z6070,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z2084,(R (R Z7270 u74 74) u123 123),Z2084,Z2084⟩,Z3175,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,Z6150,Z1147,Z1147⟩,⟨Z2145,(R Z7344 u89 89),Z2145,Z2145⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z294,Z5198,Z294,Z294⟩,⟨(R Z1490 u21 21),Z6398,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2334,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2334,Z2334⟩,Z3528⟩,⟨⟨Z544,Z5580,Z544,Z544⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6686,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3764⟩,⟨⟨Z739,Z5872,Z739,Z739⟩,⟨Z1934,(R (R (R Z7116 u21 21) u85 85) u123 123),Z1934,Z1934⟩,Z2985,Z4778⟩⟩,⟨⟨⟨Z141,Z5083,Z141,Z141⟩,⟨(R u96 Z1229 96),(R Z6202 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,Z7404,Z2189,Z2189⟩,Z3333⟩,⟨⟨Z336,Z5257,Z336,Z336⟩,⟨(R u32 Z1535 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3578⟩,⟨⟨Z590,Z5671,Z590,Z590⟩,⟨Z1765,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1765,Z1765⟩,Z2768,Z3862⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5982 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1981,(R Z7187 u74 74),Z1981,Z1981⟩,Z3055,Z4868⟩⟩,⟨⟨⟨Z187,Z5126,Z187,Z187⟩,⟨Z1348,Z6254,Z1348,Z1348⟩,⟨(R Z2240 u123 123),(R Z7441 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3399⟩,⟨⟨Z375,Z5287,Z375,Z375⟩,⟨(R u32 Z1581 32),Z6534,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7774 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3641⟩,⟨⟨Z647,Z5745,Z647,Z647⟩,⟨(R u116 Z1847 116),(R Z6881 u123 123),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u119 Z2823 119),Z3883⟩,⟨⟨(R u83 Z967 83),(R Z6036 u74 74),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u48 Z2041 48),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3133,Z4927⟩⟩,⟨⟨⟨Z263,Z5152,Z263,Z263⟩,⟨(R u32 Z1420 32),Z6338,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3451⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5463,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),Z6598,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2471 48),Z3701⟩,⟨⟨Z671,Z5834,Z671,Z671⟩,⟨Z1901,(R Z7052 u74 74),Z1901,Z1901⟩,(R u113 Z2936 113),Z4742⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z6084,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7295 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3181,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 (R u83 Z1181 83) 119),(R Z6164 u123 123),(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z2156,(R (R Z7351 u89 89) u123 123),Z2156,Z2156⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z299,Z5217,Z299,Z299⟩,⟨(R Z1516 u85 85),(R (R Z6454 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2340,(R (R Z7647 u21 21) u85 85),Z2340,Z2340⟩,Z3536⟩,⟨⟨Z551,Z5597,Z551,Z551⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6719 u21 21) u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u119 (R u113 Z2708 113) 119),Z3829⟩,⟨⟨Z749,Z5943,Z749,Z749⟩,⟨Z1950,(R (R Z7126 u89 89) u123 123),Z1950,Z1950⟩,(R Z2994 u114 114),Z4812⟩⟩,⟨⟨⟨Z158,Z5095,Z158,Z158⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6222 u74 74),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2205,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2205,Z2205⟩,Z3341⟩,⟨⟨Z346,Z5261,Z346,Z346⟩,⟨(R u96 Z1556 96),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7680 u21 21) u85 85) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614⟩,⟨⟨Z616,Z5692,Z616,Z616⟩,⟨(R Z1787 u33 33),(R (R Z6822 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2775,Z3868⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5994,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2004,(R (R Z7200 u74 74) u123 123),Z2004,Z2004⟩,(R u116 Z3092 116),Z4903⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5133,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6284,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2253 48),Z7456,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3420⟩,⟨⟨Z380,Z5304,Z380,Z380⟩,⟨(R u96 Z1604 96),Z6552,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2435 112),Z3661⟩,⟨⟨Z652,Z5785,Z652,Z652⟩,⟨(R u116 Z1854 116),(R Z6914 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u119 (R Z2835 u115 115) 119),Z4124⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6044,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2048 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3152,Z4957⟩⟩,⟨⟨⟨Z276,Z5173,Z276,Z276⟩,⟨(R u32 Z1431 32),Z6348,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2304,(R Z7537 u123 123),Z2304,Z2304⟩,Z3456⟩,⟨⟨Z518,Z5478,Z518,Z518⟩,⟨(R u96 Z1650 96),(R Z6622 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2483 112),Z3708⟩,⟨⟨Z679,Z5849,Z679,Z679⟩,⟨Z1912,(R Z7080 u123 123),Z1912,Z1912⟩,Z2959,Z4755⟩,⟨⟨Z1114,Z6100,Z1114,Z1114⟩,⟨Z2115,Z7311,Z2115,Z2115⟩,Z3202,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5067,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1209 32),(R Z6178 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2165,Z7362,Z2165,Z2165⟩,Z3319⟩,⟨⟨Z309,Z5235,Z309,Z309⟩,⟨(R u32 Z1521 32),(R (R Z6459 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2344 u110 110),(R (R Z7652 u21 21) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3555⟩,⟨⟨(R Z560 u67 67),Z5624,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1749,(R Z6746 u123 123),Z1749,Z1749⟩,(R u119 (R u113 Z2719 113) 119),Z3842⟩,⟨⟨Z774,Z5956,Z774,Z774⟩,⟨Z1957,Z7149,Z1957,Z1957⟩,(R u51 Z3004 51),Z4854⟩⟩,⟨⟨⟨Z178,Z5104,Z178,Z178⟩,⟨Z1307,(R Z6230 u74 74),Z1307,Z1307⟩,⟨Z2217,(R (R Z7427 u21 21) u85 85),Z2217,Z2217⟩,Z3375⟩,⟨⟨(R Z351 u67 67),Z5265,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6496 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R Z7690 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618⟩,⟨⟨Z622,Z5707,Z622,Z622⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6828 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z2782 u114 114),Z3874⟩,⟨⟨Z920,Z6012,Z920,Z920⟩,⟨Z2016,(R Z7207 u74 74),Z2016,Z2016⟩,Z3108,Z4910⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5140,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z6294,Z1360,Z1360⟩,⟨(R u48 Z2260 48),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3433⟩,⟨⟨(R u65 Z443 65),Z5312,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1628 32),Z6568,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2457 48),Z3670⟩,⟨⟨Z659,Z5800,Z659,Z659⟩,⟨Z1871,(R (R Z6973 u21 21) u85 85),Z1871,Z1871⟩,Z2840,Z4236⟩,⟨⟨(R Z1015 u52 52),(R (R Z6056 u21 21) u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2067 112),(R Z7262 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3156,Z4984⟩⟩,⟨⟨⟨Z283,Z5183,Z283,Z283⟩,⟨(R u96 Z1446 96),Z6370,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2310,Z7547,Z2310,Z2310⟩,Z3467⟩,⟨⟨Z522,Z5502,Z522,Z522⟩,⟨(R u96 Z1654 96),Z6636,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨Z697,Z5859,Z697,Z697⟩,⟨Z1920,Z7088,Z1920,Z1920⟩,(R (R Z2970 u50 50) u57 57),Z4761⟩,⟨⟨Z1133,Z6112,Z1133,Z1133⟩,⟨Z2125,(R Z7318 u123 123),Z2125,Z2125⟩,(R Z3232 u55 55),Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5055,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u85 85),Z6134,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2135,(R (R Z7336 u21 21) u85 85),Z2135,Z2135⟩,Z3264⟩,⟨⟨Z291,Z5191,Z291,Z291⟩,⟨Z1476,Z6392,Z1476,Z1476⟩,⟨Z2315,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2315,Z2315⟩,Z3510⟩,⟨⟨Z539,Z5537,Z539,Z539⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6652,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u116 Z2673 116),Z3761⟩,⟨⟨Z736,Z5868,Z736,Z736⟩,⟨Z1930,(R (R Z7110 u21 21) u85 85),Z1930,Z1930⟩,Z2979,Z4773⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5072,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1219 32),(R Z6194 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7399 u21 21) u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3327⟩,⟨⟨Z329,Z5242,Z329,Z329⟩,⟨(R u32 Z1532 32),(R (R Z6468 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3572⟩,⟨⟨Z567,Z5651,Z567,Z567⟩,⟨(R Z1761 u114 114),(R (R Z6794 u21 21) u85 85),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2750,Z3859⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1974 u110 110),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u51 Z3016 51),Z4865⟩⟩,⟨⟨⟨Z184,Z5117,Z184,Z184⟩,⟨Z1317,(R (R Z6246 u21 21) u85 85),Z1317,Z1317⟩,⟨(R Z2236 u123 123),(R Z7435 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3394⟩,⟨⟨Z359,Z5279,Z359,Z359⟩,⟨(R u32 Z1578 32),(R Z6524 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7707 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3635⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5733,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1844 u52 52),Z6864,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u119 Z2817 119),Z3879⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6028,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z2025,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2025,Z2025⟩,(R (R Z3130 u53 53) u57 57),Z4920⟩⟩,⟨⟨⟨Z247,Z5145,Z247,Z247⟩,⟨(R u83 Z1403 83),Z6320,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u112 Z2275 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3445⟩,⟨⟨Z472,Z5417,Z472,Z472⟩,⟨(R u32 Z1638 32),Z6590,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2465 48),Z3684⟩,⟨⟨Z668,Z5813,Z668,Z668⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u119 (R u116 Z2867 116) 119),Z4733⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z6074,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7290 u74 74) u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3176,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5059,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z6152,Z1148,Z1148⟩,⟨Z2146,(R Z7345 u89 89),Z2146,Z2146⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z295,Z5203,Z295,Z295⟩,⟨(R (R Z1513 u85 85) u89 89),Z6400,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2336,(R (R Z7643 u21 21) u85 85),Z2336,Z2336⟩,Z3531⟩,⟨⟨Z545,Z5583,Z545,Z545⟩,⟨Z1712,Z6688,Z1712,Z1712⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3823⟩,⟨⟨Z740,Z5879,Z740,Z740⟩,⟨Z1943,(R (R Z7117 u21 21) u85 85),Z1943,Z1943⟩,Z2988,Z4779⟩⟩,⟨⟨⟨Z146,Z5091,Z146,Z146⟩,⟨(R u96 Z1235 96),(R Z6206 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2193,Z7406,Z2193,Z2193⟩,Z3335⟩,⟨⟨Z340,Z5258,Z340,Z340⟩,⟨(R u96 Z1546 96),(R (R Z6484 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R (R Z7668 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3579⟩,⟨⟨Z591,Z5674,Z591,Z591⟩,⟨(R u51 Z1773 51),(R (R Z6819 u21 21) u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2769,Z3863⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5986 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1990,(R Z7188 u74 74),Z1990,Z1990⟩,Z3056,Z4870⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5127,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1351,Z6262,Z1351,Z1351⟩,⟨(R u48 Z2243 48),(R (R Z7442 u89 89) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3412⟩,⟨⟨Z377,Z5293,Z377,Z377⟩,⟨(R u32 Z1582 32),Z6538,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z7779,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3651⟩,⟨⟨Z648,Z5746,Z648,Z648⟩,⟨Z1848,(R Z6883 u123 123),Z1848,Z1848⟩,(R u119 Z2829 119),Z3884⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z6038,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u48 Z2044 48),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3137,Z4930⟩⟩,⟨⟨⟨Z267,Z5157,Z267,Z267⟩,⟨(R u32 Z1425 32),(R Z6342 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R Z7514 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3452⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5473,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1646 96),Z6602,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2475 112),Z3703⟩,⟨⟨Z676,Z5837,Z676,Z676⟩,⟨Z1905,Z7059,Z1905,Z1905⟩,(R (R Z2942 u89 89) u123 123),Z4745⟩,⟨⟨(R u116 Z1031 116),Z6090,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2110,Z7306,Z2110,Z2110⟩,Z3182,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u83 Z1191 83),Z6166,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2158,(R Z7352 u89 89),Z2158,Z2158⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z300,Z5221,Z300,Z300⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6456 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2341,(R (R Z7649 u21 21) u85 85),Z2341,Z2341⟩,Z3540⟩,⟨⟨Z554,Z5601,Z554,Z554⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6732,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2712 113),Z3830⟩,⟨⟨Z761,(R Z5946 u123 123),Z761,Z761⟩,⟨Z1951,Z7134,Z1951,Z1951⟩,(R Z2996 u114 114),Z4828⟩⟩,⟨⟨⟨Z159,Z5097,Z159,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6224 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2208,(R (R Z7424 u21 21) u85 85),Z2208,Z2208⟩,Z3351⟩,⟨⟨(R Z347 u67 67),Z5262,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R (R Z7681 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3615⟩,⟨⟨(R Z617 u74 74),Z5697,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1796,(R (R Z6824 u21 21) u85 85),Z1796,Z1796⟩,Z2776,Z3869⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5998,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2009 119),(R Z7201 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u116 Z3093 116),Z4904⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5137,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6288 u123 123),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2254 48),Z7458,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3424⟩,⟨⟨Z403,Z5305,Z403,Z403⟩,⟨(R u96 Z1605 96),Z6558,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2436 112),Z3665⟩,⟨⟨Z656,Z5788,Z656,Z656⟩,⟨(R u116 Z1858 116),(R Z6916 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u119 (R Z2836 u115 115) 119),Z4148⟩,⟨⟨Z989,Z6046,Z989,Z989⟩,⟨(R u48 Z2050 48),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3153,Z4965⟩⟩,⟨⟨⟨Z277,Z5177,Z277,Z277⟩,⟨(R u32 Z1432 32),(R (R Z6354 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,Z7538,Z2305,Z2305⟩,Z3460⟩,⟨⟨Z519,Z5480,Z519,Z519⟩,⟨(R u96 Z1651 96),Z6626,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2484 112),Z3710⟩,⟨⟨Z680,Z5851,Z680,Z680⟩,⟨Z1917,(R (R Z7083 u21 21) u85 85),Z1917,Z1917⟩,Z2962,Z4757⟩,⟨⟨Z1115,(R Z6102 u74 74),Z1115,Z1115⟩,⟨Z2116,Z7312,Z2116,Z2116⟩,(R Z3207 u110 110),Z5022⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5068,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1210 32),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2170,Z7365,Z2170,Z2170⟩,Z3321⟩,⟨⟨Z310,Z5236,Z310,Z310⟩,⟨(R u32 Z1522 32),(R (R Z6460 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2345 u110 110),(R (R Z7653 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3559⟩,⟨⟨(R Z562 u67 67),Z5632,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1751,(R (R (R Z6752 u21 21) u74 74) u85 85),Z1751,Z1751⟩,(R u113 Z2724 113),Z3848⟩,⟨⟨Z775,Z5958,Z775,Z775⟩,⟨Z1960,Z7155,Z1960,Z1960⟩,Z3005,Z4858⟩⟩,⟨⟨⟨Z179,Z5105,Z179,Z179⟩,⟨Z1310,(R Z6232 u74 74),Z1310,Z1310⟩,⟨Z2224,(R (R Z7429 u21 21) u85 85),Z2224,Z2224⟩,Z3384⟩,⟨⟨(R Z352 u67 67),Z5266,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6498 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),(R Z7697 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3619⟩,⟨⟨Z628,Z5712,Z628,Z628⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6831 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z2783 u114 114),Z3875⟩,⟨⟨Z921,Z6018,Z921,Z921⟩,⟨(R u119 Z2017 119),(R (R Z7213 u74 74) u123 123),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3109,Z4911⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5141,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1373,(R (R Z6302 u21 21) u85 85),Z1373,Z1373⟩,⟨(R u48 Z2261 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3434⟩,⟨⟨(R u65 Z447 65),Z5342,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1629 32),Z6570,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2458 48),Z3672⟩,⟨⟨Z663,Z5804,Z663,Z663⟩,⟨Z1873,(R (R Z6974 u21 21) u85 85),Z1873,Z1873⟩,(R (R Z2862 u52 52) u55 55),Z4512⟩,⟨⟨(R u83 Z1016 83),(R Z6058 u89 89),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u112 Z2071 112),(R (R Z7263 u74 74) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3157,Z4985⟩⟩,⟨⟨⟨Z286,Z5184,Z286,Z286⟩,⟨(R u96 Z1450 96),Z6374,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2311,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2311,Z2311⟩,Z3488⟩,⟨⟨Z529,Z5505,Z529,Z529⟩,⟨(R u96 Z1655 96),Z6642,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3756⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5860,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1922,(R Z7093 u123 123),Z1922,Z1922⟩,(R (R Z2971 u50 50) u57 57),Z4762⟩,⟨⟨Z1134,Z6114,Z1134,Z1134⟩,⟨Z2128,Z7319,Z2128,Z2128⟩,Z3234,Z5046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u85 85),Z6138,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2136,(R (R Z7338 u21 21) u85 85),Z2136,Z2136⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z292,Z5192,Z292,Z292⟩,⟨Z1482,(R Z6394 u123 123),Z1482,Z1482⟩,⟨Z2319,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2319,Z2319⟩,Z3512⟩,⟨⟨Z541,Z5540,Z541,Z541⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6680,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u116 Z2674 116),Z3762⟩,⟨⟨Z737,Z5870,Z737,Z737⟩,⟨Z1931,(R (R Z7111 u21 21) u85 85),Z1931,Z1931⟩,Z2982,Z4774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5077,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1221 32),(R Z6196 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7402,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3328⟩,⟨⟨Z330,Z5247,Z330,Z330⟩,⟨(R u32 Z1533 32),(R (R Z6474 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3575⟩,⟨⟨Z568,Z5652,Z568,Z568⟩,⟨(R Z1762 u114 114),Z6799,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2754,Z3860⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5972,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1976 u110 110),(R Z7179 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u51 Z3019 51),Z4866⟩⟩,⟨⟨⟨Z185,Z5120,Z185,Z185⟩,⟨Z1327,(R (R Z6248 u21 21) u85 85),Z1327,Z1327⟩,⟨Z2237,(R Z7436 u89 89),Z2237,Z2237⟩,Z3395⟩,⟨⟨Z366,Z5280,Z366,Z366⟩,⟨(R u32 Z1579 32),(R (R Z6526 u89 89) u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z7726 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3637⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5743,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1845,Z6866,Z1845,Z1845⟩,(R u119 Z2821 119),Z3880⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6030,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u48 Z2038 48),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3131 u53 53) u57 57),Z4924⟩⟩,⟨⟨⟨Z261,Z5146,Z261,Z261⟩,⟨(R (R Z1409 u89 89) u123 123),Z6322,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2279 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3446⟩,⟨⟨Z475,Z5453,Z475,Z475⟩,⟨(R u32 Z1642 32),Z6592,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2466 48),Z3697⟩,⟨⟨Z669,Z5814,Z669,Z669⟩,⟨Z1899,(R Z7045 u74 74),Z1899,Z1899⟩,(R u113 Z2924 113),Z4736⟩,⟨⟨(R u83 Z1023 83),Z6076,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7292 u74 74) u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3179,Z5002⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5060,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z1173 u19 19) u55 55),Z6158,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2151,(R Z7348 u89 89),Z2151,Z2151⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z297,Z5211,Z297,Z297⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2338,(R (R Z7644 u21 21) u85 85),Z2338,Z2338⟩,Z3533⟩,⟨⟨Z548,Z5586,Z548,Z548⟩,⟨Z1723,(R Z6702 u123 123),Z1723,Z1723⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3827⟩,⟨⟨Z747,Z5883,Z747,Z747⟩,⟨Z1946,(R Z7119 u89 89),Z1946,Z1946⟩,Z2991,Z4805⟩⟩,⟨⟨⟨Z147,Z5093,Z147,Z147⟩,⟨(R u96 Z1238 96),(R Z6208 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,(R Z7409 u123 123),Z2203,Z2203⟩,Z3337⟩,⟨⟨Z341,Z5259,Z341,Z341⟩,⟨(R u96 Z1547 96),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3595⟩,⟨⟨(R Z613 u74 74),Z5679,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u51 Z1775 51),(R (R Z6820 u21 21) u85 85),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2770,Z3864⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5990,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1992,(R (R (R Z7190 u21 21) u74 74) u85 85),Z1992,Z1992⟩,Z3075,Z4900⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5128,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6266,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7443 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3417⟩,⟨⟨Z378,Z5298,Z378,Z378⟩,⟨(R u96 Z1601 96),Z6542,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R Z7794 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩,⟨⟨Z650,Z5749,Z650,Z650⟩,⟨(R u116 Z1850 116),Z6898,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u119 Z2833 119),Z3885⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6040,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2045 48),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3150,Z4932⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5160,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),(R Z6344 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R Z7515 u89 89),Z2295,Z2295⟩,Z3454⟩,⟨⟨Z512,Z5474,Z512,Z512⟩,⟨(R u96 Z1647 96),Z6612,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2476 112),Z3704⟩,⟨⟨Z677,Z5844,Z677,Z677⟩,⟨Z1906,(R (R Z7070 u21 21) u85 85),Z1906,Z1906⟩,Z2946,Z4750⟩,⟨⟨Z1095,(R Z6094 u123 123),Z1095,Z1095⟩,⟨Z2112,(R (R Z7308 u21 21) u85 85),Z2112,Z2112⟩,Z3184,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5065,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 (R u83 Z1192 83) 119),(R Z6172 u74 74),(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨Z2159,Z7353,Z2159,Z2159⟩,Z3317⟩,⟨⟨Z305,Z5224,Z305,Z305⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6457 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2342 u110 110),(R (R (R Z7650 u21 21) u85 85) u123 123),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3546⟩,⟨⟨Z557,Z5603,Z557,Z557⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6736 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2713 113),Z3831⟩,⟨⟨Z772,Z5951,Z772,Z772⟩,⟨Z1953,(R Z7135 u123 123),Z1953,Z1953⟩,(R Z2997 u114 114),Z4831⟩⟩,⟨⟨⟨Z161,Z5100,Z161,Z161⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6226 u74 74) u123 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2209,(R (R Z7425 u21 21) u85 85),Z2209,Z2209⟩,Z3352⟩,⟨⟨(R Z348 u67 67),Z5263,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z6492 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7685 u21 21) u85 85) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3616⟩,⟨⟨Z618,Z5704,Z618,Z618⟩,⟨(R Z1812 u115 115),(R (R Z6826 u21 21) u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2780,Z3871⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6002,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2014,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2014,Z2014⟩,(R Z3101 u123 123),Z4906⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6290,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2255 48),(R Z7459 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨Z404,Z5306,Z404,Z404⟩,⟨(R u96 Z1607 96),Z6560,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2437 112),Z3666⟩,⟨⟨Z657,Z5798,Z657,Z657⟩,⟨(R u116 Z1860 116),(R (R Z6947 u21 21) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u119 (R Z2838 u115 115) 119),Z4172⟩,⟨⟨(R (R Z1013 u19 19) u52 52),Z6048,(R (R Z1013 u19 19) u52 52),(R (R Z1013 u19 19) u52 52)⟩,⟨(R u112 Z2058 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3154,Z4979⟩⟩,⟨⟨⟨Z281,Z5178,Z281,Z281⟩,⟨(R u96 Z1440 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,Z7539,Z2306,Z2306⟩,Z3462⟩,⟨⟨Z520,Z5493,Z520,Z520⟩,⟨(R u96 Z1652 96),Z6628,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2485 112),Z3715⟩,⟨⟨Z694,Z5852,Z694,Z694⟩,⟨Z1918,(R Z7084 u89 89),Z1918,Z1918⟩,Z2965,Z4758⟩,⟨⟨(R Z1119 u21 21),(R Z6104 u74 74),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2121,Z7313,Z2121,Z2121⟩,(R Z3208 u110 110),Z5023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5069,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1215 32),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2176,Z7367,Z2176,Z2176⟩,Z3323⟩,⟨⟨Z318,Z5237,Z318,Z318⟩,⟨(R u32 Z1523 32),(R (R Z6462 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3560⟩,⟨⟨(R Z563 u67 67),Z5634,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1753,Z6770,Z1753,Z1753⟩,Z2734,Z3849⟩,⟨⟨Z777,(R Z5962 u74 74),Z777,Z777⟩,⟨Z1969,(R Z7170 u123 123),Z1969,Z1969⟩,Z3006,Z4861⟩⟩,⟨⟨⟨Z180,Z5110,Z180,Z180⟩,⟨Z1313,Z6234,Z1313,Z1313⟩,⟨Z2226,(R (R Z7431 u21 21) u85 85),Z2226,Z2226⟩,Z3385⟩,⟨⟨Z353,Z5267,Z353,Z353⟩,⟨(R u32 Z1575 32),(R Z6506 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),(R Z7700 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620⟩,⟨⟨Z634,Z5720,Z634,Z634⟩,⟨Z1818,Z6841,Z1818,Z1818⟩,(R Z2785 u114 114),Z3876⟩,⟨⟨Z923,Z6020,Z923,Z923⟩,⟨(R u119 Z2019 119),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3115,Z4912⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5142,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R (R Z6304 u21 21) u85 85),Z1376,Z1376⟩,⟨(R u112 Z2269 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3436⟩,⟨⟨(R u65 Z450 65),Z5362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1632 32),Z6574,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2460 48),Z3675⟩,⟨⟨Z665,Z5807,Z665,Z665⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6975 u21 21) u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z2864 u55 55),Z4536⟩,⟨⟨(R u83 Z1017 83),Z6062,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u112 Z2073 112),(R Z7264 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3158,Z4986⟩⟩,⟨⟨⟨Z288,Z5185,Z288,Z288⟩,⟨(R u96 Z1452 96),Z6382,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2312,Z2312⟩,Z3493⟩,⟨⟨Z531,Z5507,Z531,Z531⟩,⟨(R u96 Z1656 96),Z6644,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u51 (R u49 Z2589 49) 51),Z3758⟩,⟨⟨(R Z721 u110 110),Z5861,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1923,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1923,Z1923⟩,Z2973,Z4763⟩,⟨⟨Z1138,(R (R Z6122 u21 21) u85 85),Z1138,Z1138⟩,⟨Z2131,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2131,Z2131⟩,(R Z3235 u55 55),Z5051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24570 ok24570)
