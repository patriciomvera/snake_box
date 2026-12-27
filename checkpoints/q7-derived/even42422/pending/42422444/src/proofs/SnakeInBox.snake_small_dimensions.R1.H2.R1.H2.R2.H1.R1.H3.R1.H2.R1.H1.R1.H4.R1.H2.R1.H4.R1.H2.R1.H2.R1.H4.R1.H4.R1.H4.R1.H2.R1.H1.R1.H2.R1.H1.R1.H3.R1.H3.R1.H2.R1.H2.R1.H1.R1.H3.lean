import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23183 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8855419025868775440412) (lf 90119) (lf 90119)) (node (lf 11068316686594672459788) (lf 134151559979046) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948559) (lf 882795697253154842) (lf 16174948559) (lf 16174948559)) (lf 3211535)) (node (node (lf 112710479126669) (lf 9298140892434703007788) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 882783601417109512) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587355) (lf 134151425343524) (lf 17114587355) (lf 17114587355)) (lf 3162451)) (node (node (lf 87421443301523) (lf 9372026971011221946454) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325179) (lf 9224011624975863758860) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091621) (lf 129755526316140) (lf 139104396091621) (lf 139104396091621)) (lf 8043465042451602014224)) (node (node (lf 122606218076311) (lf 1107974028549603342) (lf 122606218076311) (lf 122606218076311)) (node (lf 1663051) (lf 882796795959492622) (lf 1663051) (lf 1663051)) (lf 69827243499579) (lf 7896026202248525037592))) (node (node (node (lf 4764803079) (lf 8855220868584682405918) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 108864805806150) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1125984577425653786) (lf 119311441649815) (lf 119311441649815)) (lf 3473689)) (node (node (lf 17043571204103) (lf 9298077846437966217268) (lf 17043571204103) (lf 17043571204103)) (node (lf 8120639513) (lf 882795696045195272) (lf 8120639513) (lf 8120639513)) (node (lf 1810641) (lf 1107993271613702182) (lf 1810641) (lf 1810641)) (lf 3285391)) (node (node (lf 10330428900450345598984) (lf 1157507576733286408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564833) (lf 882796795825274892) (lf 1564833) (lf 1564833)) (node (lf 8523735119) (lf 1126008766681956422) (lf 8523735119) (lf 8523735119)) (lf 6715371526736136437776)) (node (node (lf 1351717) (lf 141297311399958) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 134153573089294) (lf 130305886871749) (lf 130305886871749)) (lf 1711438235534573628) (lf 6198817663272125448220))) (node (node (node (lf 110510650499205) (lf 8855355976573503766558) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702701) (lf 108862456578118) (lf 11879702701) (lf 11879702701)) (node (lf 8255135819) (lf 1107970178648227866) (lf 8255135819) (lf 8255135819)) (lf 3522857)) (node (node (lf 113260302041231) (lf 8043681238323460374586) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107355) (lf 134149545803784) (lf 12685107355) (lf 12685107355)) (node (lf 1876133) (lf 1126034058402283558) (lf 1876133) (lf 1876133)) (lf 3219847)) (node (node (lf 10404369013426501148682) (lf 725164211797442572) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 112713432342661) (lf 1126007668378386444) (lf 112713432342661) (lf 112713432342661)) (lf 1135043461982863540) (lf 9371873810140984098832)) (node (node (lf 3691323431) (lf 1157536165243994138) (lf 3691323431) (lf 3691323431)) (node (lf 44535523139599) (lf 1125977980356378638) (lf 44535523139599) (lf 44535523139599)) (lf 1153061709118423230) (lf 8043537106642709839900))) (node (node (node (lf 1812062219) (lf 9371765736944066543656) (lf 1812062219) (lf 1812062219)) (node (lf 4094074917) (lf 1126029660020228204) (lf 4094074917) (lf 4094074917)) (node (lf 14832853197) (lf 1125990074983792676) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 10403111059) (lf 9298086866831360507980) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 9076707886164538376200) (lf 12685107373) (lf 12685107373)) (node (lf 15369576617) (lf 1107996566926999602) (lf 15369576617) (lf 15369576617)) (lf 918841536971112478)) (node (node (lf 1286173) (lf 1157562552583929868) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 675618016813301774) (lf 44535120453641) (lf 44535120453641)) (lf 140204310192311) (lf 6641539518842936737816)) (node (node (lf 11879653543) (lf 90170758905892) (lf 11879653543) (lf 11879653543)) (node (lf 122609439662223) (lf 107762206261270) (lf 122609439662223) (lf 122609439662223)) (lf 3318163) (lf 7379535384781250838556)))) (node (node (node (node (lf 1597587) (lf 9372026939125384740892) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 1157562554328760358) (lf 15906250925) (lf 15906250925)) (node (lf 14027432081) (lf 9076536759274302636058) (lf 14027432081) (lf 14027432081)) (lf 3440913)) (node (node (lf 112711552835717) (lf 9297969756748374245422) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096552431766) (lf 6051207670890045292552) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967038111) (lf 891803990382493734) (lf 14967038111) (lf 14967038111)) (lf 3293523)) (node (node (lf 118209782161559) (lf 9372026973210245202010) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 6051225687487578062860) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590605) (lf 135253084520558) (lf 139104127590605) (lf 139104127590605)) (lf 5829873768000938803216)) (node (node (lf 8191210140627843104918) (lf 738678859641421846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1486237360290619402) (lf 9076545759876487626766) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140204713140411) (lf 8043699234030272217112))) (node (node (node (lf 2617434119) (lf 7527091324072197799966) (lf 2617434119) (lf 2617434119)) (node (lf 12819226791) (lf 141303083466860) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962077846) (lf 134153573187610) (lf 999917878962077846) (lf 999917878962077846)) (lf 3293467)) (node (node (lf 25840603750411) (lf 9372080995515052818484) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622839) (lf 1098968478158979080) (lf 16711622839) (lf 16711622839)) (node (lf 2105561) (lf 891803993067012134) (lf 2105561) (lf 2105561)) (lf 3457393)) (node (node (lf 972878685320454280) (lf 141300398620680) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548449) (lf 9076545758776975998988) (lf 1548449) (lf 1548449)) (node (lf 16175177937) (lf 1062960570116702282) (lf 16175177937) (lf 16175177937)) (lf 9371729694952907980816)) (node (node (lf 160532187676709) (lf 1157560354231730198) (lf 160532187676709) (lf 160532187676709)) (node (lf 130305886871693) (lf 8707754993589701623822) (lf 130305886871693) (lf 130305886871693)) (lf 139105067245789) (lf 6715326497336932417564))) (node (node (node (lf 92919001391241) (lf 8855364983772758523934) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 1107994370789785670) (lf 11879686313) (lf 11879686313)) (node (lf 138003542139083) (lf 882796797435887652) (lf 138003542139083) (lf 138003542139083)) (lf 3162419)) (node (node (lf 9346855575561) (lf 7896134307331279798330) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845889723) (lf 909834885995773960) (lf 16845889723) (lf 16845889723)) (node (lf 16443547845) (lf 13154238514) (lf 16443547845) (lf 16443547845)) (lf 3391869)) (node (node (lf 102814874558611) (lf 747686058225090572) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412634141899923931268) (lf 9076689873965052117004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023543) (lf 9372026932528314974224)) (node (node (lf 100067236446375) (lf 141297579835418) (lf 100067236446375) (lf 100067236446375)) (node (lf 61029271330891) (lf 6125057705276382412822) (lf 61029271330891) (lf 61029271330891)) (lf 1056893) (lf 8043555121041219354652))) (node (node (node (lf 15944059559947) (lf 9372080988917983051816) (lf 15944059559947) (lf 15944059559947)) (node (lf 103366442524836) (lf 141303753916526) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832738461) (lf 134153573269540) (lf 14832738461) (lf 14832738461)) (lf 3424585)) (node (node (lf 434201) (lf 9150666036628746534988) (lf 434201) (lf 434201)) (node (lf 16980091061) (lf 1126034056389017608) (lf 16980091061) (lf 16980091061)) (node (lf 16711753897) (lf 135247849963570) (lf 16711753897) (lf 16711753897)) (lf 981896882039767116)) (node (node (lf 121508719730843) (lf 738678859104550926) (lf 121508719730843) (lf 121508719730843)) (node (lf 119310502125765) (lf 7305604285601620901902) (lf 119310502125765) (lf 119310502125765)) (lf 1144050661371592886) (lf 6715371531134182948888)) (node (node (lf 97318121808009) (lf 1157562554194542628) (lf 97318121808009) (lf 97318121808009)) (node (lf 999913480378728590) (lf 909834886935298070) (lf 999913480378728590) (lf 999913480378728590)) (lf 3449251) (lf 8855274910680699322396)))) (node (node (node (node (lf 13221568645) (lf 7895963155152276619294) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 111061479538738) (lf 12684992653) (lf 12684992653)) (node (lf 745559) (lf 7453232287984164061210) (lf 745559) (lf 745559)) (lf 3178773)) (node (node (lf 918828891648401540) (lf 8855364992568851546158) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651826838) (lf 7305586267904576503816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1056849) (lf 134151559069734) (lf 1056849) (lf 1056849)) (lf 3375457)) (node (node (lf 118209782210711) (lf 9372081032898448162936) (lf 118209782210711) (lf 118209782210711)) (node (lf 516145) (lf 882795696313630732) (lf 516145) (lf 516145)) (node (lf 1135039063399366828) (lf 909835983762571334) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 9371648630159615164432)) (node (node (lf 270367) (lf 141297310908438) (lf 270367) (lf 270367)) (node (lf 119860593516738) (lf 909805195020877838) (lf 119860593516738) (lf 119860593516738)) (lf 138005018534075) (lf 8043708241229526974488))) (node (node (node (lf 13745036271623) (lf 9371765731446508404766) (lf 13745036271623) (lf 13745036271623)) (node (lf 855780697969049742) (lf 17248977092) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384969) (lf 891797395997245466) (lf 14564384969) (lf 14564384969)) (lf 3359007)) (node (node (lf 43433863667727) (lf 9371864823832450269238) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 882796795556839432) (lf 12416524441) (lf 12416524441)) (node (lf 9445732885817342951584) (lf 909818391576526886) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3252619)) (node (node (lf 50029725442059) (lf 134151224229896) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105529) (lf 134149814239244) (lf 2105529) (lf 2105529)) (node (lf 16846332147) (lf 134156257181804) (lf 16846332147) (lf 16846332147)) (lf 9371765723749927010320)) (node (node (lf 99517145063557) (lf 1157515274522755098) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132676) (lf 9224263827654508593166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445872510601273245884) (lf 7600770212876601507868))) (node (node (node (lf 756688309946753156) (lf 9150566932148176764958) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686377) (lf 111061479833674) (lf 16174686377) (lf 16174686377)) (node (lf 122610245001371) (lf 1098969579549671460) (lf 122610245001371) (lf 122610245001371)) (lf 3326259)) (node (node (lf 82209907429036952849055752) (lf 9298140900131284402234) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 1126007668109950984) (lf 4094124085) (lf 4094124085)) (node (lf 909383) (lf 909835981346619442) (lf 909383) (lf 909383)) (lf 3506557)) (node (node (lf 120407194820755) (lf 891801246301208588) (lf 120407194820755) (lf 120407194820755)) (node (lf 5839118407) (lf 1099008060846604300) (lf 5839118407) (lf 5839118407)) (lf 66528440148023) (lf 6346382606463792283672)) (node (node (lf 1384489) (lf 1157560354500165658) (lf 1384489) (lf 1384489)) (node (lf 61029271330831) (lf 7453223278585886048278) (lf 61029271330831) (lf 61029271330831)) (lf 2105597) (lf 8043564128240474112028))) (node (node (node (lf 42333143965709) (lf 8043618180232095678508) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 141304023384186) (lf 1499191) (lf 1499191)) (node (lf 8523604059) (lf 891802893555384356) (lf 8523604059) (lf 8523604059)) (lf 3162443)) (node (node (lf 30238650343447) (lf 8043744299713359953998) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 639588116256112652) (lf 4228341791) (lf 4228341791)) (node (lf 136354744303784) (lf 108864805388358) (lf 136354744303784) (lf 136354744303784)) (lf 1144027568137027662)) (node (node (lf 1302559) (lf 141300398669838) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 882795696447848462) (lf 14564270279) (lf 14564270279)) (lf 16712130805) (lf 7895990173451506008088)) (node (node (lf 6789194545579406164104) (lf 141300398866470) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 7453376400973216923670) (lf 5436465169) (lf 5436465169)) (lf 3178761) (lf 8043681221830785957916)))) (node (node (node (node (lf 882795696314450053) (lf 8043555122140730982430) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8707709976289488437388) (lf 135250735710258) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839052823) (lf 107762474696730) (lf 5839052823) (lf 5839052823)) (lf 3277079)) (node (node (lf 1171471) (lf 9372080992216517935150) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 7305604282303086018568) (lf 3825639449) (lf 3825639449)) (node (lf 1827025) (lf 909834888009039910) (lf 1827025) (lf 1827025)) (lf 3490145)) (node (node (lf 963870386419859607) (lf 141304022384673) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 96718788214909369626001440) (lf 1098968478427414540) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523751535) (lf 1062958371093446726) (lf 8523751535) (lf 8523751535)) (lf 7600770206279531741200)) (node (node (lf 1319071) (lf 1157533965952270358) (lf 1319071) (lf 1319071)) (node (lf 12249124497688531386380) (lf 891820487888912398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1135045111048782010) (lf 9372026936926361485336))) (node (node (node (lf 9740061028098951421958) (lf 9297996769550045495326) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7583703085) (lf 141304022990970) (lf 7583703085) (lf 7583703085)) (node (lf 14564270233) (lf 909811794506760218) (lf 14564270233) (lf 14564270233)) (lf 3260709)) (node (node (lf 113810124972175) (lf 9371909859828724056118) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232283) (lf 9076545756577952743432) (lf 67624059232283) (lf 67624059232283)) (node (lf 16242213058) (lf 134151559561254) (lf 16242213058) (lf 16242213058)) (lf 3473785)) (node (node (lf 50031738740763) (lf 1157562552315494408) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 909834886264209420) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104933028069) (lf 137455329034350) (lf 139104933028069) (lf 139104933028069)) (lf 8043699229632225706000)) (node (node (lf 1026915284316102788) (lf 107762945310746) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8707854107422429315212) (lf 9076707889463073259534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 115457138711701987074490430) (lf 9150296715071022415900))) (node (node (node (lf 900812294652559497) (lf 9372026940224896368670) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168229171789875) (lf 1126010968322555978) (lf 168229171789875) (lf 168229171789875)) (node (lf 999920078253801626) (lf 909817289648783396) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408193)) (node (node (lf 6493974569610265067656) (lf 9371864833728054919240) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 9076689871766028861448) (lf 8389107765) (lf 8389107765)) (node (lf 581671) (lf 1107994367903711282) (lf 581671) (lf 581671)) (lf 3506559)) (node (node (lf 981871590655615122) (lf 134151224262668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 113263121064130) (lf 6051207674188580175886) (lf 113263121064130) (lf 113263121064130)) (lf 140204444672215) (lf 8043483061248158040088)) (node (node (lf 97318121824421) (lf 1157516374705487908) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858267791) (lf 747680008897871894) (lf 114912858267791) (lf 114912858267791)) (lf 3195139) (lf 6863008536317934354460))) (node (node (node (lf 9887797112474236461066) (lf 9298077842039919706156) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 65424633258007) (lf 630578722004631560) (lf 65424633258007) (lf 65424633258007)) (node (lf 6375989279) (lf 909817292064899108) (lf 6375989279) (lf 6375989279)) (lf 3342667)) (node (node (lf 30238650327047) (lf 9298140911126400680014) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 8707502790911056789516) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 111063828643914) (lf 68727060930605) (lf 68727060930605)) (lf 1144052856904466556)) (node (node (lf 34636696870927) (lf 88520216395790) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564270277) (lf 1098968478561632270) (lf 14564270277) (lf 14564270277)) (lf 2056315) (lf 8043591147639215128600)) (node (node (lf 1523884) (lf 909818394999078950) (lf 1523884) (lf 1523884)) (node (lf 5436416017) (lf 9076707893861119770646) (lf 5436416017) (lf 5436416017)) (lf 3244301) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 17314168838) (lf 9150566931048665137180) (lf 17314168838) (lf 17314168838)) (node (lf 11068532865974057410572) (lf 141303620091942) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448465) (lf 7305649328194964455450) (lf 14027448465) (lf 14027448465)) (lf 3244303)) (node (node (lf 112711552868493) (lf 9372026947921477763116) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 7305550239107557474312) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 1107975676206366756) (lf 14967070879) (lf 14967070879)) (lf 3195219)) (node (node (lf 100615582834835) (lf 9298276023513268551766) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292335) (lf 882787999732121612) (lf 12819292335) (lf 12819292335)) (node (lf 139104396091597) (lf 134156257886316) (lf 139104396091597) (lf 139104396091597)) (lf 8855121781696298680336)) (node (node (lf 122606218076303) (lf 1125988427059118094) (lf 122606218076303) (lf 122606218076303)) (node (lf 12175256455500821782538) (lf 7305658328797149446158) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1702429936701104218) (lf 8043600154838469885976))) (node (node (node (lf 1543626759) (lf 6715425577628246376478) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567662002214) (lf 141300533329990) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 135804653068487) (lf 891820488694218778) (lf 135804653068487) (lf 135804653068487)) (lf 3490073)) (node (node (lf 25840603766799) (lf 9371864822732938641460) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 7305649318299359805448) (lf 12416639157) (lf 12416639157)) (node (lf 2105565) (lf 1126007670123216934) (lf 2105565) (lf 2105565)) (lf 3375473)) (node (node (lf 828750302635278472) (lf 747686057956655112) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105535) (lf 7305658327697637818380) (lf 2105535) (lf 2105535)) (node (lf 111225898279995991998988336) (lf 1108019662040252486) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9371720687753653223440)) (node (node (lf 1315079681447624741) (lf 134151224344598) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112713566560397) (lf 1107993270003089422) (lf 112713566560397) (lf 112713566560397)) (lf 14020102025499227553852) (lf 6346391615862070296604))) (node (node (node (lf 92919001325701) (lf 9371864810638310735902) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702697) (lf 141300532625478) (lf 11879702697) (lf 11879702697)) (node (lf 6107521051) (lf 1125984577426145306) (lf 6107521051) (lf 6107521051)) (lf 3391789)) (node (node (lf 113261375783055) (lf 8043699252721969889338) (lf 113261375783055) (lf 113261375783055)) (node (lf 16845873339) (lf 1107960283043086344) (lf 16845873339) (lf 16845873339)) (node (lf 16443613413) (lf 9224480013630762303526) (lf 16443613413) (lf 16443613413)) (lf 3244411)) (node (node (lf 87421711769747) (lf 1157509776025010188) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571875973) (lf 7453376395475658784780) (lf 125907571875973) (lf 125907571875973)) (lf 1117027414004498612) (lf 8043744265628499492880)) (node (node (lf 2751782919) (lf 1062938033081122842) (lf 2751782919) (lf 2751782919)) (node (lf 52232104534087) (lf 1126034056791670798) (lf 52232104534087) (lf 52232104534087)) (lf 1153061708849987774) (lf 6862963500321660567580))) (node (node (node (lf 5033287691) (lf 8043618178033072422952) (lf 5033287691) (lf 5033287691)) (node (lf 11363464596172608782372) (lf 1157562559026380908) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16980353243) (lf 891820489365307428) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 10335994003) (lf 8855419052257054507084) (lf 10335994003) (lf 10335994003)) (node (lf 12685107357) (lf 134149546295304) (lf 12685107357) (lf 12685107357)) (node (lf 16712081609) (lf 1126010965704917042) (lf 16712081609) (lf 16712081609)) (lf 981891931754414110)) (node (node (lf 1946378253) (lf 725162012908371982) (lf 1946378253) (lf 1946378253)) (node (lf 1477224663142154248) (lf 9224047654872394416142) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1144050661371822294) (lf 6862900447727854010392)) (node (node (lf 101716168335497) (lf 134151425761316) (lf 101716168335497) (lf 101716168335497)) (node (lf 999913480378728646) (lf 891795194289471510) (lf 999913480378728646) (lf 999913480378728646)) (lf 3326211) (lf 7527109337371195686940)))) (node (node (node (node (lf 13020315780) (lf 9372062967922403770396) (lf 13020315780) (lf 13020315780)) (node (lf 12684992677) (lf 13154656306) (lf 12684992677) (lf 12684992677)) (node (lf 16174948553) (lf 9224110711864247484442) (lf 16174948553) (lf 16174948553)) (lf 3457297)) (node (node (lf 112711552966797) (lf 9371756733043346669614) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 6124994647185017716744) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 17114587343) (lf 909818389160411174) (lf 17114587343) (lf 17114587343)) (lf 3342675)) (node (node (lf 100615985488019) (lf 9372081016405773746266) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 693631311784656908) (lf 17114325167) (lf 17114325167)) (node (lf 139104127590573) (lf 137452107808878) (lf 139104127590573) (lf 139104127590573)) (lf 6641530507245635469328)) (node (node (lf 8191210140627843104910) (lf 1157515274254319638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410416455883) (lf 9224119712466432475150) (lf 120410416455883) (lf 120410416455883)) (lf 139105067229403) (lf 8855355973274968883224))) (node (node (node (lf 4764917767) (lf 7600878300367170224158) (lf 4764917767) (lf 4764917767)) (node (lf 11745419407) (lf 13154656366) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568621101206) (lf 1107993270808395802) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3326235)) (node (node (lf 43432789794827) (lf 9371846809433940754486) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622761) (lf 9076536749378697986056) (lf 12416622761) (lf 12416622761)) (node (lf 1777825) (lf 1098987171870195750) (lf 1777825) (lf 1777825)) (lf 3482023)) (node (node (lf 1269787) (lf 891801246032773128) (lf 1269787) (lf 1269787)) (node (lf 2105533) (lf 9224119711366920847372) (lf 2105533) (lf 2105533)) (node (lf 16175177905) (lf 1099008065007353930) (lf 16175177905) (lf 16175177905)) (lf 7379517363785671557136)) (node (node (lf 99517413531813) (lf 1125988427595989014) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629957) (lf 891790798927478798) (lf 130306960629957) (lf 130306960629957)) (lf 139105067245757) (lf 6862900449926877265948))) (node (node (node (lf 110511187435657) (lf 9371873817837565493278) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 1157560357452955718) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 7305658340891777351716) (lf 121510733373595) (lf 121510733373595)) (lf 3195187)) (node (node (lf 82208726765350394861289480) (lf 8043708259921224646714) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 138001528610971) (lf 107761267228680) (lf 138001528610971) (lf 138001528610971)) (node (lf 16443547813) (lf 16376168498) (lf 16443547813) (lf 16443547813)) (lf 3416479)) (node (node (lf 120407060603027) (lf 88520081686540) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026930679425286276) (lf 9224263826554996965388) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523817079) (lf 9298275985030361579536)) (node (node (lf 11678318759) (lf 134151224377370) (lf 11678318759) (lf 11678318759)) (node (lf 52232104534031) (lf 738672805616582678) (lf 52232104534031) (lf 52232104534031)) (lf 1056889) (lf 8855211860285916020764))) (node (node (node (lf 24740152582155) (lf 7527082324569524437036) (lf 24740152582155) (lf 24740152582155)) (node (lf 1098981675520925860) (lf 141304022384750) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16980353181) (lf 1107993271479484452) (lf 16980353181) (lf 16980353181)) (lf 3457353)) (node (node (lf 434205) (lf 9372026965513663807564) (lf 434205) (lf 434205)) (node (lf 12684992669) (lf 9224479997138087886856) (lf 12684992669) (lf 12684992669)) (node (lf 136355549839560) (lf 1126035154961088562) (lf 136355549839560) (lf 136355549839560)) (lf 1144026468625399884)) (node (node (lf 990895282853224602) (lf 747686058359308302) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13490512069) (lf 693632415322816526) (lf 13490512069) (lf 13490512069)) (lf 1693423836756623416) (lf 7895963151853741735960)) (node (node (lf 101716168319113) (lf 91270270042150) (lf 101716168319113) (lf 101716168319113)) (node (lf 999913480378695822) (lf 107762206752790) (lf 999913480378695822) (lf 999913480378695822)) (lf 3482023) (lf 9150422815860589019164)))) (node (node (node (node (lf 11074117765) (lf 8043537107742221467678) (lf 11074117765) (lf 11074117765)) (node (lf 15906349229) (lf 10805428274) (lf 15906349229) (lf 15906349229)) (node (lf 22683533398) (lf 747682207921127450) (lf 22683533398) (lf 22683533398)) (lf 3293461)) (node (node (lf 918828892453732493) (lf 9371873826633658515502) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974220062870) (lf 6051225685288554807304) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585337443887480864) (lf 1107976775717503014) (lf 1585337443887480864) (lf 1585337443887480864)) (lf 3408225)) (node (node (lf 819742003801809042) (lf 88520082333708) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 499769) (lf 7305649320498383061004) (lf 499769) (lf 499769)) (node (lf 1080994217999302828) (lf 1098989373040967750) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 6346391609265000529936)) (node (node (lf 270365) (lf 107762945277974) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 78072707956750) (lf 1679437) (lf 1679437)) (lf 1144052860663513306) (lf 8043744270026546003992))) (node (node (node (lf 22541666230281) (lf 7896044219945569435678) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 135253084872822) (lf 3288719377) (lf 3288719377)) (node (lf 16711885015) (lf 1098987171064889370) (lf 16711885015) (lf 16711885015)) (lf 3473695)) (node (node (lf 81605370651179753903570950) (lf 7896134305132256542774) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16711622825) (lf 7305658325498614562824) (lf 16711622825) (lf 16711622825)) (node (lf 1990885) (lf 1098989370893484070) (lf 1990885) (lf 1990885)) (lf 3408249)) (node (node (lf 50031738724379) (lf 141303619846152) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 1107962482066341900) (lf 1450145) (lf 1450145)) (node (lf 16846348531) (lf 1108015258624966764) (lf 16846348531) (lf 16846348531)) (lf 7896044212248988041232)) (node (node (lf 99517413499013) (lf 747686059164614682) (lf 99517413499013) (lf 99517413499013)) (node (lf 8117504253868195217548) (lf 8707773007988211138574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827243729007) (lf 7895918118056491204636))) (node (node (node (lf 900803498022609028) (lf 9298140884738121613342) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686353) (lf 141300801060938) (lf 16174686353) (lf 16174686353)) (node (lf 138003676356763) (lf 9224119724561060380708) (lf 138003676356763) (lf 138003676356763)) (lf 3391797)) (node (node (lf 79724190736521) (lf 9371927876426256826426) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124077) (lf 7453376393276635529224) (lf 4094124077) (lf 4094124077)) (node (lf 909351) (lf 1062958370958917682) (lf 909351) (lf 909351)) (lf 3539325)) (node (node (lf 120409073901723) (lf 909815644810723340) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027664488512367419398) (lf 134149814730764) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 140204444672243) (lf 6641530511643681980440)) (node (node (lf 22542605918217) (lf 1125988427864424474) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 9224110709665224228886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105593) (lf 6862999529118679597084))) (node (node (node (lf 42334217707533) (lf 7600977387255553949740) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 1126035157578367094) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087583) (lf 1098987171735978020) (lf 6376087583) (lf 6376087583)) (lf 3244363)) (node (node (lf 47830836387863) (lf 8855401038958056620110) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 882783601685544972) (lf 8523341883) (lf 8523341883)) (node (lf 136355549610152) (lf 134153707749446) (lf 136355549610152) (lf 136355549610152)) (lf 1080983770423492698)) (node (node (lf 17044242358287) (lf 891801246435426318) (lf 17044242358287) (lf 17044242358287)) (node (lf 119310502125705) (lf 7305649321597894688782) (lf 119310502125705) (lf 119310502125705)) (lf 16712130777) (lf 6715425574329711493144)) (node (node (lf 12550791341) (lf 891803990382395425) (lf 12550791341) (lf 12550791341)) (node (lf 7583965261) (lf 891795196973989910) (lf 7583965261) (lf 7583965261)) (lf 3211529) (lf 8043699236229295472668)))) (node (node (node (node (lf 1006706695) (lf 6715398556030482104350) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 141303753916466) (lf 1433647) (lf 1433647)) (node (lf 7986667543) (lf 891797393312727066) (lf 7986667543) (lf 7986667543)) (lf 3293463)) (node (node (lf 17043571204107) (lf 7896026217641687826484) (lf 17043571204107) (lf 17043571204107)) (node (lf 8120639541) (lf 693629116787933192) (lf 8120639541) (lf 8120639541)) (node (lf 2105567) (lf 1062957275339915302) (lf 2105567) (lf 2105567)) (lf 3514795)) (node (node (lf 963870386419851410) (lf 137449759055994) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 9076536751577721241612) (lf 1564861) (lf 1564861)) (node (lf 69826572574799) (lf 1099008064738918470) (lf 69826572574799) (lf 69826572574799)) (lf 7895918111459421437968)) (node (node (lf 1319069) (lf 909815645481811990) (lf 1319069) (lf 1319069)) (node (lf 114912724082885) (lf 909834886398427150) (lf 114912724082885) (lf 114912724082885)) (lf 1144052310303523002) (lf 9298275989428408090648))) (node (node (node (lf 9740205143287027277830) (lf 9371783745845017919518) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288670225) (lf 909835987185123398) (lf 3288670225) (lf 3288670225)) (node (lf 16711884953) (lf 1098989370088177690) (lf 16711884953) (lf 16711884953)) (lf 3309861)) (node (node (lf 113811198713999) (lf 9372026953419035902006) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450035) (lf 107761266737160) (lf 67624193450035) (lf 67624193450035)) (node (lf 1941733) (lf 1107976775717994534) (lf 1941733) (lf 1941733)) (lf 3506553)) (node (node (lf 10404224882845128286218) (lf 725157614727577612) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1614019) (lf 107761535664140) (lf 1614019) (lf 1614019)) (node (lf 139104933028021) (lf 1126035154961088622) (lf 139104933028021) (lf 139104933028021)) (lf 9371864802941729341456)) (node (node (lf 1026919682362613892) (lf 141300398768154) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707854109071898083468) (lf 9224434964440348983310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204578693311) (lf 9297870667660967264284))) (node (node (node (lf 1006739467) (lf 9372080983420424912926) (lf 1006739467) (lf 1006739467)) (node (lf 168229171806259) (lf 141303082762348) (lf 168229171806259) (lf 168229171806259)) (node (lf 1126021967399051418) (lf 90167335862308) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3440961)) (node (node (lf 7674638256168252850316) (lf 9372026963314640552008) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 9224263824355973709832) (lf 8389107757) (lf 8389107757)) (node (lf 16175112361) (lf 1126008766681628722) (lf 16175112361) (lf 16175112361)) (lf 3539327)) (node (node (lf 981886983952629915) (lf 141303619878924) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117661167575234) (lf 675618012786769934) (lf 117661167575234) (lf 117661167575234)) (lf 140204444672183) (lf 9297861658262689251352)) (node (node (lf 101716168335525) (lf 90170758414372) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439695047) (lf 1098969578610147350) (lf 122609439695047) (lf 122609439695047)) (lf 3227907) (lf 7896026204447548293148))) (node (node (node (lf 9887797121270329483274) (lf 9371864818334892130348) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65424633159703) (lf 9076428662987640897544) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 1098989370759266340) (lf 8523603999) (lf 8523603999)) (lf 3457357)) (node (node (lf 47832447049751) (lf 9371927887421373104206) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 639588120282644492) (lf 12819325111) (lf 12819325111)) (node (lf 62129722466349) (lf 134153976184906) (lf 62129722466349) (lf 62129722466349)) (lf 5829855753602429288464)) (node (node (lf 52228882915343) (lf 141296774529038) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502109321) (lf 9076536752677232869390) (lf 119310502109321) (lf 119310502109321)) (lf 69827377979483) (lf 9297969744653746339864)) (node (node (lf 1523886) (lf 1157536166049300518) (lf 1523886) (lf 1523886)) (node (lf 7583965201) (lf 134150485819414) (lf 7583965201) (lf 7583965201)) (lf 3260685) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 1204357) (lf 9298140883638609985564) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 1157560355305472038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432137) (lf 7453223280784909303834) (lf 14027432137) (lf 14027432137)) (lf 3375377)) (node (node (lf 95118293049477) (lf 9372080991117006307372) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505322663) (lf 7453124191697502322696) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038159) (lf 1125990074984284196) (lf 14967038159) (lf 14967038159)) (lf 3227987)) (node (node (lf 118207768879251) (lf 9372081014206750490710) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292319) (lf 675616917301673996) (lf 12819292319) (lf 12819292319)) (node (lf 139104396091565) (lf 1126029662369038444) (lf 139104396091565) (lf 139104396091565)) (lf 9297843639466133225488)) (node (node (lf 105014031999119) (lf 1157562552718147598) (lf 105014031999119) (lf 105014031999119)) (node (lf 1486230763086635018) (lf 747675610851360782) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1702429936633724986) (lf 9371765728147973521432))) (node (node (node (lf 2617368583) (lf 7896017198347805163550) (lf 2617368583) (lf 2617368583)) (node (lf 11879702695) (lf 111063829061706) (lf 11879702695) (lf 11879702695)) (node (lf 135804116066455) (lf 909834887203733530) (lf 135804116066455) (lf 135804116066455)) (lf 3195163)) (node (node (lf 43432789811215) (lf 9150566944242804670516) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 7453223270889304653832) (lf 12416639145) (lf 12416639145)) (node (lf 1810593) (lf 7453376409769309945894) (lf 1810593) (lf 1810593)) (lf 3408241)) (node (node (lf 972878685320454294) (lf 88519813251080) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548473) (lf 747674511339733004) (lf 1548473) (lf 1548473)) (node (lf 13577380161132323012656) (lf 1126034060549767238) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6715398548333900709904)) (node (node (lf 160531650773029) (lf 141303619960854) (lf 160531650773029) (lf 160531650773029)) (node (lf 130306960629963) (lf 1126007668512604174) (lf 130306960629963) (lf 130306960629963)) (lf 1711438235534458940) (lf 6420178592157042720796))) (node (node (node (lf 110511187370117) (lf 7896134291938117009438) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702673) (lf 134153707462726) (lf 11879702673) (lf 11879702673)) (node (lf 8255135771) (lf 1108019659087462426) (lf 8255135771) (lf 8255135771)) (lf 3457325)) (node (node (lf 113261375897743) (lf 9298077849736501100602) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001394393243) (lf 1125974681821003784) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676933) (lf 108864805060658) (lf 15906676933) (lf 15906676933)) (lf 3309947)) (node (node (lf 102815008792731) (lf 738678858970333196) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026932878649893058) (lf 891789699415851020) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1135041812513980596) (lf 9371927853336512643088)) (node (node (lf 3691307015) (lf 1157554856941944858) (lf 3691307015) (lf 3691307015)) (node (lf 61028197556295) (lf 9224480000436622770190) (lf 61028197556295) (lf 61028197556295)) (lf 2105473) (lf 7527046286976412385308))) (node (node (node (lf 5033385995) (lf 8043699242826365239336) (lf 5033385995) (lf 5033385995)) (node (lf 134702591025317) (lf 17248977006) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853149) (lf 909834887874822180) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 3557007385) (lf 9298140910026889052236) (lf 3557007385) (lf 3557007385)) (node (lf 12685058221) (lf 1125974681821495304) (lf 12685058221) (lf 12685058221)) (node (lf 16712081577) (lf 129749754937394) (lf 16712081577) (lf 16712081577)) (lf 927848737702264884)) (node (node (lf 10478020867438799962124) (lf 1157507577135939598) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 180325276262408) (lf 6051225688587089690638) (lf 180325276262408) (lf 180325276262408)) (lf 1144050661371822262) (lf 7600770210677578252312)) (node (node (lf 12416524455) (lf 141303620075556) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 909809593067388950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3350935) (lf 7600896313666168111132)))) (node (node (node (node (lf 9463472261) (lf 9372080982320913285148) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 17248583730) (lf 11611185293) (lf 11611185293)) (node (lf 14027399313) (lf 882796796764799002) (lf 14027399313) (lf 14027399313)) (lf 3490065)) (node (node (lf 774704907479523460) (lf 7600878309163263246382) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107989974287310998) (lf 675614714251886600) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14966972575) (lf 1062940778772709414) (lf 14966972575) (lf 14966972575)) (lf 3359063)) (node (node (lf 118208171532435) (lf 9372063014101892137072) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325151) (lf 6125057699778824273932) (lf 17114325151) (lf 17114325151)) (node (lf 139104127393965) (lf 135256306385014) (lf 139104127393965) (lf 139104127393965)) (lf 6862891436130552741904)) (node (node (lf 8191210140627843072142) (lf 747686058896179222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 113263389532354) (lf 107761669390350) (lf 113263389532354) (lf 113263389532354)) (lf 139105067032763) (lf 9298077831044803428376))) (node (node (node (lf 4765048839) (lf 7896026205547059920926) (lf 4765048839) (lf 4765048839)) (node (lf 12819226767) (lf 17248583790) (lf 12819226767) (lf 12819226767)) (node (lf 1108004270018969750) (lf 1126007669317910554) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3391773)) (node (node (lf 43433863536651) (lf 7896125297933001785398) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416622745) (lf 9224110701968642834440) (lf 12416622745) (lf 12416622745)) (node (lf 2105553) (lf 9076689888258703278118) (lf 2105553) (lf 2105553)) (lf 3506545)) (node (node (lf 32437673631771) (lf 1157554855733985288) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 107761535172620) (lf 1515697) (lf 1515697)) (node (lf 1153054011597390000) (lf 134153975480394) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7600878292670588829712)) (node (node (lf 95119098552453) (lf 1157562553255018518) (lf 95119098552453) (lf 95119098552453)) (node (lf 121509793800333) (lf 1098987170259582990) (lf 121509793800333) (lf 121509793800333)) (lf 9445872513900345000124) (lf 7379409283991684235292))) (node (node (node (lf 110512261177481) (lf 8043744273325080887326) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 1126008769299300422) (lf 16174686381) (lf 16174686381)) (node (lf 138003542139035) (lf 7453232293481722200100) (lf 138003542139035) (lf 138003542139035)) (lf 3277107)) (node (node (lf 82209907429036952849072140) (lf 8855419042361449857082) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856923) (lf 134153573040136) (lf 16845856923) (lf 16845856923)) (node (lf 15369543845) (lf 135253084520498) (lf 15369543845) (lf 15369543845)) (lf 3441021)) (node (node (lf 120409073885339) (lf 107762945196044) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026932878448541828) (lf 909804097925365772) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69827109511255) (lf 9372080975723843518480)) (node (node (lf 12215189671) (lf 141303619993626) (lf 12215189671) (lf 12215189671)) (node (lf 61028197556239) (lf 882795696984719382) (lf 61028197556239) (lf 61028197556239)) (lf 1056881) (lf 9297933718055750565916))) (node (node (node (lf 24740957888523) (lf 9371765739143089799212) (lf 24740957888523) (lf 24740957888523)) (node (lf 134153036562613) (lf 135256306098294) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087639) (lf 1126007669988999204) (lf 6376087639) (lf 6376087639)) (lf 3490121)) (node (node (lf 151736094523416) (lf 9372062994310682837068) (lf 151736094523416) (lf 151736094523416)) (node (lf 16980091053) (lf 5682236762817187397644) (lf 16980091053) (lf 16980091053)) (node (lf 136355549839528) (lf 909835989533933638) (lf 136355549839528) (lf 136355549839528)) (lf 981897981551394894)) (node (node (lf 8117414157133615939724) (lf 88520215904270) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514274869385) (lf 6125057700878335901710) (lf 110514274869385) (lf 110514274869385)) (lf 1693423836756623416) (lf 7527046284777389129752)) (node (node (lf 12416524453) (lf 141298384650278) (lf 12416524453) (lf 12416524453)) (node (lf 999912930287337614) (lf 134153573154838) (lf 999912930287337614) (lf 999912930287337614)) (lf 3514795) (lf 9297996768450533867548)))) (node (node (node (node (lf 13221601413) (lf 6862963501421172195358) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 17247879218) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 1098969578878582810) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 918828892453707908) (lf 9372026949020989390894) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655833) (lf 6125012661583527231496) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 1125991174495420454) (lf 1827037) (lf 1827037)) (lf 3440993)) (node (node (lf 963857191877664914) (lf 17247879201) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499761) (lf 7453223273088327909388) (lf 499761) (lf 499761)) (node (lf 1135039063399170220) (lf 9076707920249398837318) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 6715326490739862650896)) (node (node (lf 270361) (lf 141300398735382) (lf 270361) (lf 270361)) (node (lf 59928820162635) (lf 1107963581577969678) (lf 59928820162635) (lf 59928820162635)) (lf 1144052860663513274) (lf 9371909843336049639448))) (node (node (node (lf 40133852274697) (lf 8043618172535514284062) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 141303754555510) (lf 7583703087) (lf 7583703087)) (node (lf 14564384921) (lf 9076689881661633511450) (lf 14564384921) (lf 14564384921)) (lf 3522847)) (node (node (lf 81605370723237347941498886) (lf 9371873831031705026614) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622809) (lf 747672312316477448) (lf 16711622809) (lf 16711622809)) (node (lf 1876163) (lf 9076707902657212792870) (lf 1876163) (lf 1876163)) (lf 3424633)) (node (node (lf 32437673615371) (lf 1107974028146950152) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105521) (lf 1125976880844259340) (lf 2105521) (lf 2105521)) (node (lf 137455464251635) (lf 1126034063099904108) (lf 137455464251635) (lf 137455464251635)) (lf 8043618164838932889616)) (node (node (lf 125906229502117) (lf 1157516374034399258) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707800064226900869260) (lf 909805197436993550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826975227999) (lf 8043492070646436053020))) (node (node (node (lf 900812294115631236) (lf 9371927861033094037534) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 134153975898186) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 107763145785380) (lf 138003407790235) (lf 138003407790235)) (lf 3522871)) (node (node (lf 97316510998665) (lf 9372026955618059157562) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124061) (lf 891787500392595464) (lf 4094124061) (lf 4094124061)) (node (lf 974919) (lf 108859033698354) (lf 974919) (lf 974919)) (lf 3359103)) (node (node (lf 120409073868947) (lf 1157554856002420748) (lf 120409073868947) (lf 120409073868947)) (node (lf 118211393167559) (lf 1107962482066833420) (lf 118211393167559) (lf 118211393167559)) (lf 136905775538391) (lf 6862891440528599253016)) (node (node (lf 10920724719606218145800) (lf 1157562553523453978) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912858300615) (lf 882796796496363542) (lf 114912858300615) (lf 114912858300615)) (lf 2105585) (lf 7379508363183486566428))) (node (node (node (lf 42334217805837) (lf 8043699245025388494892) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 1157562559697469558) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604055) (lf 9076689887159191650340) (lf 8523604055) (lf 8523604055)) (lf 3260747)) (node (node (lf 30238247673863) (lf 9298122896727891165262) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228309023) (lf 7305550241306580729868) (lf 4228309023) (lf 4228309023)) (node (lf 1941613) (lf 1107994373138595910) (lf 1941613) (lf 1941613)) (lf 1144034165206794330)) (node (node (lf 34636696870935) (lf 909815644944941070) (lf 34636696870935) (lf 34636696870935)) (node (lf 13490512009) (lf 7453223274187839537166) (lf 13490512009) (lf 13490512009)) (lf 16712114393) (lf 7527082313574408159256)) (node (node (lf 12483674284) (lf 891803996489564198) (lf 12483674284) (lf 12483674284)) (node (lf 5436448785) (lf 9224263832052555104278) (lf 5436448785) (lf 5436448785)) (lf 3293449) (lf 8855355975473992138780)))) (node (node (node (node (lf 1543577607) (lf 7600842271570151194654) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 137449758998578) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248573974) (lf 84669777723418) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3408153)) (node (node (lf 25839664226315) (lf 9371765743541136310324) (lf 25839664226315) (lf 25839664226315)) (node (lf 3825541145) (lf 6125057697579801018376) (lf 3825541145) (lf 3825541145)) (node (lf 1826977) (lf 107763280494630) (lf 1826977) (lf 1826977)) (lf 3539297)) (node (node (lf 1253401) (lf 725157614459142152) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 9224110704167666089996) (lf 1564857) (lf 1564857)) (node (lf 69826572574767) (lf 134153707044934) (lf 69826572574767) (lf 69826572574767)) (lf 8043492064049366286352)) (node (node (lf 1319065) (lf 1157554856673509398) (lf 1319065) (lf 1319065)) (node (lf 114912724082829) (lf 1062957273729302542) (lf 114912724082829) (lf 114912724082829)) (lf 2072701) (lf 9372062965723380514840))) (node (node (node (lf 9740205152083657170950) (lf 8043681222930297585694) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7583703081) (lf 1157536168196784198) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 9076707896060143026202) (lf 1794139) (lf 1794139)) (lf 3326245)) (node (node (lf 113811198828687) (lf 9372062982216054931510) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624193450011) (lf 891787497708077064) (lf 67624193450011) (lf 67624193450011)) (node (lf 2007269) (lf 1125991174495911974) (lf 2007269) (lf 2007269)) (lf 3539321)) (node (node (lf 10404368998033204142090) (lf 725162012774154252) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630403) (lf 134153573072908) (lf 1630403) (lf 1630403)) (lf 1135043461982863588) (lf 8043708236831480463376)) (node (node (lf 1026919682631049348) (lf 891801247240732698) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1695823) (lf 134149948948494) (lf 1695823) (lf 1695823)) (lf 1153061709118619870) (lf 9371657643955939688476))) (node (node (node (lf 1812045835) (lf 7379517376979811090472) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 141303620665452) (lf 1482805) (lf 1482805)) (node (lf 1126020867820175514) (lf 134151424852004) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3473729)) (node (node (lf 7674638256168252850312) (lf 9372081006510169096264) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 909801898902110216) (lf 8389107741) (lf 8389107741)) (node (lf 16711983305) (lf 111058056986674) (lf 16711983305) (lf 16711983305)) (lf 878288799225069596)) (node (node (lf 981886983818403986) (lf 1107974028415385612) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117661570228418) (lf 882787999866339342) (lf 117661570228418) (lf 117661570228418)) (lf 136905775308983) (lf 6198817661073102192664)) (node (node (lf 92919941079177) (lf 107763146694692) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 9076545764274534137878) (lf 113813078204559) (lf 113813078204559)) (lf 3260675) (lf 8043600157037493141532))) (node (node (node (lf 9887797121271134789642) (lf 8043708252224643252268) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93696104730989123407757334) (lf 6051171642093026263048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967070935) (lf 9076707901557701165092) (lf 14967070935) (lf 14967070935)) (lf 3490125)) (node (node (lf 10256777031044749778950) (lf 9372081009808703979598) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325103) (lf 1098956383799328780) (lf 12819325103) (lf 12819325103)) (node (lf 68726792233005) (lf 1107996572161851466) (lf 68726792233005) (lf 68726792233005)) (lf 6715299469142098378768)) (node (node (lf 86441664369572614550798350) (lf 134151224279054) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13490495625) (lf 9224110705267177717774) (lf 13490495625) (lf 13490495625)) (lf 69827377979451) (lf 7379517368183718068248)) (node (node (lf 1417261) (lf 91270270533670) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 6125057707475405668378) (lf 14027448525) (lf 14027448525)) (lf 3293453) (lf 8043744272225569259548))))) (node (node (node (node (node (lf 1597573) (lf 9371927859933582409756) (lf 1597573) (lf 1597573)) (node (lf 11879686309) (lf 1125991177113255974) (lf 11879686309) (lf 11879686309)) (node (lf 16174948557) (lf 738675008666370074) (lf 16174948557) (lf 16174948557)) (lf 3408145)) (node (node (lf 112710479093893) (lf 8043591159733843034158) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 639585921259388936) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 107763280003110) (lf 17114587351) (lf 17114587351)) (lf 3277139)) (node (node (lf 118208171548823) (lf 9298239996915272777818) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325175) (lf 1098960781845905420) (lf 17114325175) (lf 17114325175)) (node (lf 132507057627309) (lf 16376168558) (lf 132507057627309) (lf 132507057627309)) (lf 9371630615761105649680)) (node (node (lf 122606218043535) (lf 725164212468531222) (lf 122606218043535) (lf 122606218043535)) (node (lf 1486237360156401674) (lf 1098969578073276430) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 140204713140467) (lf 8043618169236979400728))) (node (node (node (lf 4764852231) (lf 8043591150937750011934) (lf 4764852231) (lf 4764852231)) (node (lf 11879702671) (lf 141300801765450) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568621101254) (lf 107762475188250) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3277083)) (node (node (lf 43433863553039) (lf 9372026952319524274228) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 738665113061720072) (lf 12416639129) (lf 12416639129)) (node (lf 1777873) (lf 8707755006783841157158) (lf 1777873) (lf 1777873)) (lf 3441009)) (node (node (lf 7969822190145161576584) (lf 107762945163272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 1098969577939058700) (lf 1548465) (lf 1548465)) (node (lf 13577380161132188794928) (lf 9224480031222948347974) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9150368766067990708240)) (node (node (lf 160532187643941) (lf 1107974029086474262) (lf 160532187643941) (lf 160532187643941)) (node (lf 121509793849485) (lf 7453376396575170412558) (lf 121509793849485) (lf 121509793849485)) (lf 139105067245805) (lf 6641539521041959993372))) (node (node (node (lf 110512261111941) (lf 8043708244528061857822) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686383) (lf 141303620354118) (lf 16174686383) (lf 16174686383)) (node (lf 67626072629275) (lf 747687701452734500) (lf 67626072629275) (lf 67626072629275)) (lf 3359023)) (node (node (lf 1187857) (lf 9371864826031473524794) (lf 1187857) (lf 1187857)) (node (lf 12819325083) (lf 891820487486259208) (lf 12819325083) (lf 12819325083)) (node (lf 15906676901) (lf 111063828348978) (lf 15906676901) (lf 15906676901)) (lf 3375485)) (node (node (lf 120407194837147) (lf 1157515273583230988) (lf 120407194837147) (lf 120407194837147)) (node (lf 918844288368394372) (lf 1098987170125365260) (lf 918844288368394372) (lf 918844288368394372)) (lf 1135043461982748852) (lf 9150666003643397701648)) (node (node (lf 100617059377319) (lf 88521021702170) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 693636813369327638) (lf 43435743043599) (lf 43435743043599)) (lf 1056895) (lf 7895981168451274506268))) (node (node (node (lf 1155085) (lf 9372026945722454507560) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 135250735710318) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980353229) (lf 107763146276900) (lf 16980353229) (lf 16980353229)) (lf 3342663)) (node (node (lf 237593) (lf 9371927886321861476428) (lf 237593) (lf 237593)) (node (lf 12685058205) (lf 1108019657879502856) (lf 12685058205) (lf 12685058205)) (node (lf 16174882985) (lf 16375463986) (lf 16174882985) (lf 16174882985)) (lf 1144021519950659638)) (node (node (lf 121506572230797) (lf 725164211931660302) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614661) (lf 693632411296284686) (lf 114912455614661) (lf 114912455614661)) (lf 1117028513516011702) (lf 8043492068447412797464)) (node (node (lf 11342766217) (lf 1125990077601628196) (lf 11342766217) (lf 11342766217)) (node (lf 936862535504150670) (lf 134150485327894) (lf 936862535504150670) (lf 936862535504150670)) (lf 3416479) (lf 8043618171436002656284)))) (node (node (node (node (lf 11074084997) (lf 6715371534432717832222) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 108862456250418) (lf 15906218149) (lf 15906218149)) (node (lf 16174948497) (lf 7305658335394219212826) (lf 16174948497) (lf 16174948497)) (lf 3522833)) (node (node (lf 918820095555379332) (lf 7896134300734210031662) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107986675685179542) (lf 882787999463686152) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 17114587295) (lf 91266847490086) (lf 17114587295) (lf 17114587295)) (lf 3318163)) (node (node (lf 118209782145171) (lf 9372081028500401651824) (lf 118209782145171) (lf 118209782145171)) (node (lf 516153) (lf 738667308058443788) (lf 516153) (lf 516153)) (node (lf 1135039063399366860) (lf 8707773038774536716358) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 8043483056850111528976)) (node (node (lf 1318945) (lf 1157516373765963798) (lf 1318945) (lf 1318945)) (node (lf 119860459299010) (lf 891790796242960398) (lf 119860459299010) (lf 119860459299010)) (lf 140204578857147) (lf 9371864807339775852568))) (node (node (node (lf 1122313) (lf 8043600158137004769310) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 16376168609) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108007568553853078) (lf 7453376403172240179226) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077)) (node (node (lf 43432789794823) (lf 9150503894947532996662) (lf 43432789794823) (lf 43432789794823)) (node (lf 16711622837) (lf 747672308289945608) (lf 16711622837) (lf 16711622837)) (node (lf 1712289) (lf 9224263840848648126502) (lf 1712289) (lf 1712289)) (lf 3539313)) (node (node (lf 50029859676187) (lf 88519813742600) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 891789696731332620) (lf 1515681) (lf 1515681)) (node (lf 16577896691) (lf 1107996566927294538) (lf 16577896691) (lf 16577896691)) (lf 7896026197850478526480)) (node (node (lf 125905692598437) (lf 738678859909857306) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886822541) (lf 9076689875064563744782) (lf 130305886822541) (lf 130305886822541)) (lf 9445872513899808129212) (lf 7526983236581629083676))) (node (node (node (lf 110512261243017) (lf 8855419026968287068190) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 1157562556476244038) (lf 11879653521) (lf 11879653521)) (node (lf 138003676356811) (lf 747687705479266340) (lf 138003676356811) (lf 138003676356811)) (lf 3309875)) (node (node (lf 82209907429036952849072136) (lf 9150566947541339553850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 1107993269600436232) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 974959) (lf 137452107808818) (lf 974959) (lf 974959)) (lf 3473789)) (node (node (lf 102815008776339) (lf 141300398653452) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 9076707888363561631756) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 5829873772398985314328)) (node (node (lf 12215238823) (lf 1107974029354909722) (lf 12215238823) (lf 12215238823)) (node (lf 61028197523471) (lf 7305649325995941199894) (lf 61028197523471) (lf 61028197523471)) (lf 2105599) (lf 9371720694350722990108))) (node (node (node (lf 24740957921293) (lf 7527109346167288709164) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 141303754948726) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087631) (lf 7453376408669798318116) (lf 6376087631) (lf 6376087631)) (lf 3539273)) (node (node (lf 1237015) (lf 9372081008709192351820) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 6051171644292049518604) (lf 4228341807) (lf 4228341807)) (node (lf 131956697792680) (lf 1062958376864809030) (lf 131956697792680) (lf 131956697792680)) (lf 1135020368882270286)) (node (node (lf 990895282853224588) (lf 107762945212430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027399367) (lf 738668407570071566) (lf 14027399367) (lf 14027399367)) (lf 206716776947768) (lf 9371720692151699734552)) (node (node (lf 11342749833) (lf 107763280912422) (lf 11342749833) (lf 11342749833)) (node (lf 7583965263) (lf 1126007669049475094) (lf 7583965263) (lf 7583965263)) (lf 3547567) (lf 9371783744745506291740)))) (node (node (node (node (lf 13221798021) (lf 7527046288075924013086) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 17248976946) (lf 130303739076749) (lf 130303739076749)) (node (lf 7986667591) (lf 9076545766473557393434) (lf 7986667591) (lf 7986667591)) (lf 3211543)) (node (node (lf 7527046286980976582788) (lf 9298276001523035996206) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639543) (lf 693629112761401352) (lf 8120639543) (lf 8120639543)) (node (lf 1827033) (lf 891820489499525158) (lf 1827033) (lf 1827033)) (lf 3473761)) (node (node (lf 963870386017198226) (lf 141303753916449) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 466993) (lf 738667312084975628) (lf 466993) (lf 466993)) (node (lf 1135037413527748780) (lf 9224281872839343685702) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 7526983229984559317008)) (node (node (lf 270353) (lf 891801246972297238) (lf 270353) (lf 270353)) (node (lf 59928551710733) (lf 1125977980355887118) (lf 59928551710733) (lf 59928551710733)) (lf 1144052860663316666) (lf 9150666008041444212760))) (node (node (node (lf 40134926082057) (lf 9150422816960100646942) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 137452108128378) (lf 3288702993) (lf 3288702993)) (node (lf 16711885001) (lf 9224263834251578359834) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 81605370723245044522893318) (lf 8043744286519220420662) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1531963) (lf 1098969577670623240) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 9076861025044543668262) (lf 1990851) (lf 1990851)) (lf 3449251)) (node (node (lf 50029859659787) (lf 1125988426656464904) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105505) (lf 891820487754694668) (lf 2105505) (lf 2105505)) (node (lf 139104664576181) (lf 135256305746030) (lf 139104664576181) (lf 139104664576181)) (lf 8043681215233716191248)) (node (node (lf 1026919682631073957) (lf 88521021210650) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8707854109071898132620) (lf 1098989369282871310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 115457138711704186634616894) (lf 8855148809891132719132))) (node (node (node (lf 900812294652502148) (lf 9150666011339979096094) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 168228903354419) (lf 1107996569813041226) (lf 168228903354419) (lf 168228903354419)) (node (lf 1126021967399051466) (lf 891802890870865956) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3350935)) (node (node (lf 114908697043081) (lf 9372080998813587701818) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107771) (lf 1098987169856929800) (lf 8389107771) (lf 8389107771)) (node (lf 974887) (lf 134153706717234) (lf 974887) (lf 974887)) (lf 3383707)) (node (node (lf 837756402579759250) (lf 88520082178060) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 963883583378350274) (lf 1125976880844750860) (lf 963883583378350274) (lf 963883583378350274)) (lf 136905775538359) (lf 7895909108658213191704)) (node (node (lf 10920724719606218129416) (lf 747687708901818404) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912858300559) (lf 7305658333195195957270) (lf 114912858300559) (lf 114912858300559)) (lf 3162371) (lf 8043591149838238384156))) (node (node (node (lf 9887652997286160605194) (lf 9150503889449974857772) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 65424633258023) (lf 7305541231908302716936) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054815) (lf 9224263839749136498724) (lf 6376054815) (lf 6376054815)) (lf 3293515)) (node (node (lf 47832447000599) (lf 9371909873022863589454) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 7453124193896525578252) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930637) (lf 1126008771648110662) (lf 68727060930637) (lf 68727060930637)) (lf 1144046259834699888)) (node (node (lf 52228882915351) (lf 1157536164438687758) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399365) (lf 738668411596603406) (lf 14027399365) (lf 14027399365)) (lf 9445854497302812229816) (lf 7896017195049270280216)) (node (node (lf 1425580) (lf 891803994342080550) (lf 1425580) (lf 1425580)) (node (lf 7583965257) (lf 909809595483504662) (lf 7583965257) (lf 7583965257)) (lf 3178765) (lf 9298077833243826683932)))) (node (node (node (node (lf 2617319431) (lf 7895990176750040891422) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 141304022384690) (lf 61027123585063) (lf 61027123585063)) (node (lf 135804250415303) (lf 1107970178647736346) (lf 135804250415303) (lf 135804250415303)) (lf 3424537)) (node (node (lf 43431850270731) (lf 7600977391653600460852) (lf 43431850270731) (lf 43431850270731)) (node (lf 8120639529) (lf 738665109035188232) (lf 8120639529) (lf 8120639529)) (node (lf 1810649) (lf 134153573285926) (lf 1810649) (lf 1810649)) (lf 3309933)) (node (node (lf 1677910025) (lf 725162012505718792) (lf 1677910025) (lf 1677910025)) (node (lf 1564849) (lf 747674507313201164) (lf 1564849) (lf 1564849)) (node (lf 62129856700463) (lf 1107994367904038982) (lf 62129856700463) (lf 62129856700463)) (lf 8855148803294062952464)) (node (node (lf 1319057) (lf 88520753266710) (lf 1319057) (lf 1319057)) (node (lf 121509793849541) (lf 107761669881870) (lf 121509793849541) (lf 121509793849541)) (lf 1711438235534573676) (lf 9372080980121890029592))) (node (node (node (lf 92918464454789) (lf 8043699237328807100446) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703057) (lf 1157554859894734918) (lf 7583703057) (lf 7583703057)) (node (lf 6376087579) (lf 134150754254874) (lf 6376087579) (lf 6376087579)) (lf 3506473)) (node (node (lf 95668115996815) (lf 9372080996614564446262) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924949019) (lf 74774173073416) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876165) (lf 1108019659892768806) (lf 1876165) (lf 1876165)) (lf 3187075)) (node (node (lf 10404369013426366930954) (lf 1157507577001721868) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1663171) (lf 1107993269868871692) (lf 1663171) (lf 1663171)) (lf 9298276040563618513076) (lf 9150512881256066826256)) (node (node (lf 1368103) (lf 909815645750247450) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1107963581578461198) (lf 44535523139655) (lf 44535523139655)) (lf 9445881521099733975230) (lf 6862945485923151052828))) (node (node (node (lf 5033271307) (lf 7896026211044618059816) (lf 5033271307) (lf 5033271307)) (node (lf 3557187621) (lf 1157560360003092588) (lf 3557187621) (lf 3557187621)) (node (lf 1126021967331803290) (lf 1107975676205875236) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3506497)) (node (node (lf 7674638256168252833928) (lf 8043708269816829296716) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 1098989368880218120) (lf 12685107381) (lf 12685107381)) (node (lf 16711983273) (lf 134153975185458) (lf 16711983273) (lf 16711983273)) (lf 981891931620196380)) (node (node (lf 981886983952621714) (lf 1125988426924900364) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1646665) (lf 7453160223793056235534) (lf 1646665) (lf 1646665)) (lf 140204310421687) (lf 6420178589958019465240)) (node (node (lf 11342766245) (lf 141300398850084) (lf 11342766245) (lf 11342766245)) (node (lf 122609439694991) (lf 9224119716864478986262) (lf 122609439694991) (lf 122609439694991)) (lf 3293443) (lf 9371765730346996776988))) (node (node (node (lf 95118293082253) (lf 8855419034664868462636) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 639585917232857096) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070927) (lf 9224281854147646013476) (lf 14967070927) (lf 14967070927)) (lf 3539279)) (node (node (lf 10256777044238889312262) (lf 9150666042126304673878) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325087) (lf 9076437672385918910476) (lf 12819325087) (lf 12819325087)) (node (lf 1639378441399271468) (lf 1126010970671366218) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7895891089861657165840)) (node (node (lf 87421577519247) (lf 141303619895310) (lf 87421577519247) (lf 87421577519247)) (node (lf 7969930299079227113608) (lf 747675606824828942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727731871803) (lf 7527091320773662916632)) (node (node (lf 59926403915789) (lf 141298385141798) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 738675004639838234) (lf 14027448521) (lf 14027448521)) (lf 3326221) (lf 9371909845535072895004))))))
set_option maxRecDepth 524288 in
private def p23183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c2e788ed0536174447782d90baa23ac11f81970dd6171432c83191b66002c463814305e2210a44ec4ad066e0cd402680de812f173c26085d30baa128c19b832b02de1fe404b84ec84e704a43c740978b9e09cc451889d0ba223bc2ea88eb095a0cdc19a81ab036207bc43d80df012e1cea2a7c4c10baa174c0ef84ec84e7174c2e788ed0536174447782d904ba13042ea88eb095a0cdc19a8331064622f429f852f09da07bc0ef80df05161cec1f78197047e0fec2a78a1b140a134c1398d7e917b13042ea85d309da077c50184d314c906d60da84ec917736cc46348b18bd61aa2455c8c70afe239a44ec4bb1b7921b619a832b001606cc430c00d0431025e0b081fd09f201bc04b8954906317542e984ed009e13aa335c5d30b9e15922a3c56f06ca1ae4355866a8a83151c25985408fbf004c0054731801a002a373c00f001519062f7864087df173c1f786e70e62251c00280151ba23702398c5d10b9e22fc2e988bd0baa22ec1f788ab095a128c198832b147e22c41dd80671ba2297427c886d0106022c39887df10620a7c14d889d10c137462ea85d3097a13aa51fc4f714510fbe45585cf0baa22ec2e888bf0dce0fbc45884f714ba28a445ac5d30ba20cc419584c90a8e0d3400b8268913b22743c2c1ab04dd0fbe2e785d511761e1443083ef005e174445f84a9066e0cc445a84f910da373439880331bad22d64558a5d097a22d245cc0e100151e163c288ab14ba138445ac8ab0b9e174c2e884a9093614f42978a5f14520dac51f8427082e22e2418c5d10b9e22fc16e85d511760fec11f81970ba622f42e283370ade1acc35a85e70bd218b4304869502ca0334249812b02f602646dc88308f0b173c2ea88bb0ba222fc27c886d07de00bc25484a3066e0cc419581290f0a039c6e843ef87de173c2e988bd09520cdc19882a1116a375e094878487df173c2e988bd0ba222fc2ea88bb07de13dc45884f910da22ac2e28335065615bc35a85e90c12376c6e689330e6212f411f85471bae37766e482189bb7173c2e988bd0ba222fc2e2856f0d6a17a430485d511760fbc27b88b109f221b445584ad0946376c6eb837d0775375e03380830e62065c6eb43ef9156173c2e988bd0baa22ec2e2892d06ea0df46ed83ef0d4e17a435a856f116b0a7c1508861009e1e121f7c8ab0b9e175445d85c5095a128c24d852707e60fbc1fd88b1116a1cc41dd80d307d5376e11e823f10c201343984dd9847e375e1fd80d0915712ec4554dd5847e0fec2934dd385b21692455c5d50ba2143c28885cf09460cdc19588ab1ba31f7c045816e915713d42e785d3117a175445d85d1117e1714254833706620b742d28dd10d920c5c14f82a10bce21843c286a50252149c02783f71155374616e856f0b4a373e35986cb8d961b226e6c4ad066e0cd404180de9b97174c2ea84ec808f011c0054dc9835613b26e1cdc313c9371e2678a649b8b128c19b832b02dd37062e786e709460cdc198832b02de1f7c0058dc113ca09bc44e8dc384be285a6e0c5cf09520cdc198800f0252039c3c24dbf86560c8c31e82ce8d7f018c1c246878826000c34386a10bb917c635f85f09b7b17542e8850e9b7709240d581f08f9b36ec16b82d30f9936ee3e182db0fd936e6191849b031536de0cd816a9b6b066c0b58db38292002a6d8c4c1037115b6249856d0d2936be0cd814b02d515b62f486b50ad936b626081ba9b4f14c425c4d9f867611fc6d38d9f07160d326d5c94d129e0ce26d4c49b093a0ce26d3c4610699369632c83189b3f0ffc6cf84b09b470cec1a5478184f21e026d0c52f0ac9367e1b483e49b3b0dac1f54d9b8a66158a6ccc5ef0d39356e0e382888c2f356c30b4d978bd21ad2100c3190402196434cc6cb0c8517b62f68699092519f634d867c8dab1b5c36a4d958d82185a6c9c44318fd251e25f834a928b251c4a2833893cf279c4f483389b2314cc25c4d8f897612e2091c19d02451d760cc819d0eb9363619e800a942b285430b4d8b898a12e2093c19d024d362633986849b0f1a3c3624d858d62180a6c1c33f072136062ea8507080e09342964357867a0d5a2dcc5c70b7135fe2e685251afb0c6435486ab0cb935ee36586a48d871a1435886c29af308340464d77899612e2346c6d70d1935d619e835c8c331a8430c4d73895a128c00580111ae300341dd4d6f866a0cac00b80150431352e2568337066a020c06d45e19aa20e222edc5db0005177e00185e10bbd18960b98141016e1894300c6c10c0134fe008800a942b1b0434146738d6219ca31ec5d10b9e285469f85928bcb179431e4a159a9628526b6c5d50ba2358a6b5c33f002a0e8c1a64d4180ba35026a2c0031a8a06a2308c6bf0c2135a602e8163027d1a2634786889acf1a843434d4b9a9634fe2998d3e9acb0dac2754d638742143a6a5c43d0ba617442e78595056e358c1388d4a9ac734fc2e985cf0ac6358620a8d5f8826096c6aec6890d1e193a6adc6c10c9528562698a149ab300540054d5784ea26a26aac6490c6f1afc31b45f78d7e17da326c6a10c99354e1c38d51800619cc6a7c6b10bb5353634786769a97159469f4d49834e351e0018d458c6e1afc2eb4d4380ca07fc1cb8d4182c601f2332c6c10cc927264e4844314a534fe26b84d314d1241e27d84fd120d34f626c84d31485) (ReplayFast.packedGroup 6 0xdac4dd466b8cd620ec09788d2820b128c195833702da04042ea85d10b9e025c1c7850f11061bdc27b88590209220e08085d10b9e203440387ef0afe13dc531487b867a07e4433c80909712166485813311ad202619a832b0f33132c26182188e9317442e785310b291c8e251849b08b51c4619e84b88c6b0cf41ee83908bdf17bc31a46f7938a058c4aa46c98baa174426185108bcf1b242f386a50a4d1bae6be85268d670db402a466b826604b442a465b857e357a32cc2010e2201d4391420180e201cc3e741018baa173c251833706560804080816f101111de1b68052820f14543228954820b27041cb89428203040407785d50b9e12a419b8331024a0412081cdcf0ad504062e885cf0baa243c16e85c50202179c364810309ea1692081c6590baa173c37b865b020635cc08341038b9e1754100893f08ee0cc419581030f3209a407288a68cb7196c2e785d504020cac19a84770432220c25686590dee0cdc03781ff0e92262c06d80df1ae607dc0fc80e1045636fc4ec465b8b9e175408085e70d92174448782dd0b8a169232cc477040217542e783350656025c32c82191106191403a89548cb311dc08085e70d9217442e785d5121e1714198832b09ea1bac6e9826f114d11de083800f0baa173c37b80e70f3211dc005462d899a0d2a23bc337066212a40818124820f17542e784a9066e0cc407381290f3104062e785d5020204160738798820312a419b8331024a08042e785d30baa12b419b833502021d2406f8049009613ca080c5cf0ba6175448681051202041c14f810110cd041e2e785d50b8a1acc2e9856f1219040619b8331095204a42e785d50d26064c37b85c5009e010c46d83f9092611dc42c8101001504162e785d50cb2174448782dd0326174c48685c5020e0414084885907de0a5c17a83190b9e17542e984a9066e0cc4094862d0cb61d2402484f28cb717542e786f70476219c021800a8c5b17542e7804b009e1d2411d8866843b17142b742018b9e175410e820106620cac2a782688c3f174c2e78da08bd30c64090865b05231adc30f427d8cb60c6210ec8a704fa03a43cc420589460cdc195814302d508062ea85cf0dee174c486821d0402002c070820510b2042c08683ef120215a42a889d1140a286c31e8dbf14ea0afc46a42058b9e175413e87990ba6243415085c5040a179c359856e840b17442e785d5121e0cac100821d0dee002c07084a3066e05ac40482dd04fa1e640ca80670b8a126c31686c902ca1684097857908b62422100c5cf0baa09f43cc8331065608042f4820504da17542e784a909360cc4191829105120fbc07b89010cd610aa102c5d30ba2081426582910a7d17a6102827d0402173c2ea87990576174c2e8887b052317542e784a909360cc4191852f052210ac451421d8b9e175413e87990ba60cd4198832b002600340f884ed097a09bc07488a684030cd41918201043a08c210fc4bf09d50876463827d043a0034069837500a5087646385d50ba622f426084eb06d62652100c98f0b9e174c2ea890d04fa1e64150819500ce174448785c5112a2684110821f043a25942f488bd0342083444182db0401231e4c784d9133117a604c85cf0ba61754486827d0f320a840ca8067005e034c09087490c3e08cc2f48609019522f6490898f0baa173c19a833103e2262c0e988669177187c35b86089147240407b83ee8cab1304275427d8d2a22ec081c0ef0baa173c2e9890d0b8a040445181050206038442c880912020fbc2b48551052e0bd44e8812d11aa15ac6df86bd04fa17bc32a48bb917617542e786f7001522ee25483370662003409448a389460cdc195869501c205aa34ac337066212a4092429b853615ba102ca1714060cc419189a505120812305c4930c3e1adc34a45eb8bd6182a43dc4bd0a7d210e6ae82568e770cd4195808f043119162ea85d10b9e191439d890e8ff3132c0dd47958f3a15443ca478f8ba617442e789110aa2241239dc4fb11091bae2618dbc8c8b17542e786448ca7286c6ab8a048c8b13dc27e888285b317542e984ad09520dfc275409785b2025c321c32b066209a4139460786620cac191828d038e038416781fa85b3173c04b8331065609ac6e188a285770cc4195826884c717542e981e709d9081613a83ee836b08ac0e541af8bde183a04bc097002606bc6d88205035e174c2ea81b4840b06bc04b80131b5906be04b80670342173c2e985d111de175447585c504c623641fb820510f606bc27542738ba617442a04205847213e416d82050a4e35ec3214263812e019c0d085cf0ba223bc2ea88eb04e600bc026873b032e08fc1fd80d10c0e179c3218263114606ac43d84f905b60812131c5cf04e6013c3c7804d04c61cea139c0970026173c254833706620aec39d82d90ff202540d588a301ca09ca16cc09700ce06842e785d111de175447585c500fe21ec11c84f905b6081432285eb0d9e169215dc0970026031c15d81ab01210aee2e784a9066e0cc4451827304c7174c2e788ed0536174447782d90baa23ac11f8197012e004c0d086eb0b8a128c19b833106560c8c07287f902d622f42f386530d92098c15d83190cb617a435a856b0a9236cc00588c701c2095414683ee8577173c2e888ef0b8a22ec4218145118e0aec2d048bb8b9e1bac17888ba917b)) (q (ReplayFast.packedGroup 6 0x149211ac40d01b5087e11a8522843b1744157853b0aed05be0cd816e840b0b742d1404382120a9c021416d898a0d220b5c4c506990206218848507fe12c2021c435024900fe10e816d008602642e885cf0df2040419b84a3065600fc01780d300161d340408197047e0fec067880d0c0a05ac6d9820502961b5c09588d710b6242c31882f108e605f201fc5cf0ba20cdc19884a902521e7c01f84a302da1be4195893301ce047c40689a5117205aa10ec5d10b9e3714040880c818f14cc2ca4081807e17442e78331065603ac13688a880970d1c1a584c5076d012611581fa808b17542e9836b043d010e01f897f0092010c0228375007e17442e7833709520cc4195826f025222a4074879e808b011408085d10b9e23741fb85d31222010c1a783630cda1a6c35d8049007e1714198832b04de0a6c45440458ba2173c46e8337095a0cd401780dd0e9a03240224049808617442e785d30baa0cdc256833500921d3406e83750ca90126021804b06ea012c00780c703de0152022c5cf0ba20cdc19884a902521e7c10e8100808717442e78337095a12a419a8331008a03743a6808102521e7c024854f008507561d1808e810301142e785d101020754406421d87f608fc0cb803501a20d9430786630cdd07562e785d1066e0cc4254812901ce1e7a0b6c03f010f005451840818ba2173c37c80810016021c042823d1109020600285d10b9e1be419b84a90946126c195816b1172052c214890b08222412025c03f0ba2173c19b84a906620cac094879f04da03a44544049807e17442e7833709460cc4195816f04de203407288a8808b17442e785d3122201141f7804502da0df411c85cf0ba2012c3a68197005e020434d860d019e012435486ab0d72174c10e8910809304042e285250092288a040c5cf0ba2012c3a6804502da00bc2e989110c7e010c0df81e710d20a7c0ea404b808a17442e78337095a0cd406d804b0f3e020411e888500fe154211ec5cf0ba223bc01f81010baa07f427d851514b902062e885cf0102154211cc5d10b9e040419b84ad066a0fec1f9874d11de036c02580810aa21e7a0b6c1010ba2173c11e823f10d201343a640498ba2173c256849b079e05b2022c5cf0ba201143cf85d30baa13cc0f380490e9a010e256849b066a0c8c0214045808a03bc2e885cf0ba6244401785c5032a0a8409086230d361aec2b7416d87d623f2022c5cf0ba21a543cf88dd005e17442e785d312220a8408085c5052d010e1f582310ba2173c47e81011132147c2e885cf11fa2264053897a80831a6c306403f897a17442e785d3122217542e2833709460cac0b6803f1ba201040b7880d00861e7c150856f0d6a1adc30486a7008a22742764045832600bc08085d10b9e171419a832b0e9a014411f83fb1baa07bc11c80d0808705b425e8830808305b425e85d10b9e0104418879e8083019c0b6802f0ba2173c2e98911020217140ca82a10ade1ad435b8609008237643a640418ba605b46e884bd0baa0134276403f82da00bc2e885cf0ba6244437c81010baa171419b84a306560014006827302de20340c9804111ba13cc1fb8043007e1e7c3a682a1047e15bc35a86b70c121a9c0688dd500de13d44368884808317442e7832b09460cdc006816f101a064c007802f0ba6244408085c5066a0114020879f0e9a0a8411f83fb0ade1ad435b86090d4e03446ea823980de13d410c888482db0cdc25684a906620cac0948dd1047205b4139837f0206196400982688cb3173c2e8879f0df20cdc251832b117205ac2a8c0e7101905b62e885cf0df20cdc19884a902521e7c11c84a30656039c406816b01c205b22a3c341116908e625e8dcb047209cc254849b06620cac191826903be0a2430f842a8473173c2e88337066212a4094879f0ba608e42978562847317442e78331064608e21f7c29f054221a4027879e852f0fdc2a34239851a0a5c45f42018a5e041e25e84b8820b08ac06241038cd6041419e85d50ba2173c25684a3066e0cd4195816f0206038410080970a2a041c32c80df001600442a8420182da08e2083c5d50ba2041c04b416d8ba61744198832b0016005c0b641038cd6080408183ef06620c8c11c828d0a5e174c26486458ba214f2100c337066212a4092832b094605bc2ea85d10b9e12b419a80970a2a19144ce89550402154426485e701be24b408f87068bcf0cf4008836d069115463228a28847312b425186c90775040e138861f066e0cc425481250656128c0b7866b0ba6173c24d842b0206179c40587ff0aa208e22f3c2710c3e12a424d842b0cd60cdc198812501ce040a14bc5d10b9e1e3c11c8904820704042e985d10b9e17143b7879d0f3e179c16d829709f2040c2d247238a5e14f2317c69b0c5d1bde29784b88cd720242ea85d30c86372413945e78ba6173c3ca41b3836609ca2a0c54f0c8508e607b89a882db09a42a0410586560c8c08282cf067a14c433585310af20cf44338101012e0fcc251832b066e05b42ea85d10b9e171428a86450dee20343e7859f0472179a335c4ad0946219c36483bb06bb132425c410589460cac19b816d067a173c3a4872310f612cc0fd810506ba216431ac66b100e1fbc09c87bc86bb0cf425684a309360cdc19181891b7202f431a835d06b20ecc0868341001521662ea85d309d6) (q (ReplayFast.packedGroup 6 0x143c25684a30dea0eca46cc0470baa12cc46bc5d306aa13aa10bc0470baa174425985110a1e0d6410b81cb018601346e64217808e0d642ea85d10966144428784ad09460cd41988dcb008a0dd41d9821703e123562688a3c91a707740e548c9898a35b2463c2470a5922fe184818a809f013c1588128917b25bc4b884b0916b007c0148a909153077c42c81cd03760a8c181828c8bff17fc33c48a784e20732433c1df039917e60b1807d0bf2176a126c4c103de0dd443381b906b209343cf48a3898212e209ec5dd0c4e04f244cc2e504820ce244ac27704ad223e2138114910b0e5c5964883872e2c8243dc24d0a5921ce6cb819290e30a940dd486d88020d62434c1ed0ff309943fc440988120a5a30cc41b0c31219e26081ef06ea13ba42cc1df0395186613c86188e930df43a4484b89de20c6123879e8fdf00843f7482d84b6203632685dc90170aa42bb429384f2096a147c293063a0a3a383c4d70e0d202600a8348900f07940e547ff83ca09fc0e647ef80362dca3e7c4070a591e7e200852c8f3b006c5ae416782b2066c0b384b08f2b14c408346a188861a823c7c36706b11dbe1b583588e9b074c0d24749802216f2399c02115151c1e26a84cf19511be620a86f586d60d6a379c0150b791bc621985768ddf0cec25f84b88ddb09c436bc1d10399186608f801d01fe18642ee46c98036177a361c5df0c9e095a165c2a505190b1616282ca8d83133433446b788120372165c2cb06711ad62c384b88d6707640e543ad875a0d32358c3890d571054354c3bd1ae91a9e221835906b60ef420a86a18712362432f469d803a177a34dc2ed0b611a5e12f86908d27006c06485db0bf201ea348c2570d1f35540d4467b86760d76298835c8cdb133400b834c8cd3005c0de46638a6235da330c3970709197e22184128cbb22c4323404b8676012a10fc5cd043d16de00886b2840b1724102456f8b96374a2b5c2a51ab5064e2e5856e82cb064c0b241978b8e16da065c1970195149e2e5856a81a3065c06840cd832e03320cac5cd0a4d04860ca81208b4317242d045a58b9216922cfc5c90b3d168e2e485a28a47173429146578d3619b22f1c6570bc5194632b86508c57195c31545ff8cae17fa314c68f0c51186e347861a8c271a3c30945fd8d1e17f22fac68f0be91966355867a8ca71adc33446278d42189a2fcc6b10bf117ce36085f289271a7424946478d2e124a318c693092518b634884928633197c18c45d78cba0c62001c5d70005178e2f180028bb317640014191867635620bec19102f9033e0cb80ce852f067c14b4235833e08d20eac01503a9180e00b862c82db0cec0b645478676151a0b5c33b02d5170e2e68dd48b830aac6dd45bf802635e22dec33b128d037e0cf80de81b3067c06c40dd833e03721a4c33b0691036e0cf80da871b0cfc1c6418d833206320c4c199031114b62ea852c869b0cec1a6434586760d121adc33d06b50d6619e8358825306740944125833a04921c7c33f071d16c62e885b08b5f173c2e145778ba615da0c5c199031516b62e785c08a4b173c2df451f8b9e16f228dc5d10b5d12de2e885ac8087067402143f38632124c6cc866087db0c64331866087cf03840bf815e85b30fb424c83e6818f1b5c32340478ba617442e784a90946126c02382d90a66031c31e85930ac61594166842908b20a1c19f863085b3194c16c4391838e13b21bfc3a30431011e023837f07220cfc1f94391808e0dfc5278a43095a128c24d83e3147a115c220839107e7080452343918baa173c32c86f50a361bca1bfc04705b3290c2678a4a808f17542e985cf095a128c24d86530d4e12dc1f583f3067e0e341c8845b05b20a1c0708565039a002c259804709d50b661bf854f0baa174c2e784a909360cd4198832b064610a42b18569096613b413182d91ab60e8c10c81f687e7194c35383f3050e187c2688a6487e7128c24d8457095a194c35384b707d617542e985cf09520cc419184290ac615a425984ed1ab6147c53589ad0c0610641f9451f8952126c21484ad07d61344529897b0a3e149225bc54f0baa174c2e784ad0952126c19a832b064608ac3358049039607dc14382cf03ce10a42b184b3096e13ac16c86a907c635b410c83a31ab205541c746a98456072c08280c3029e356444e465389a21354534437f8baa174c25684a909760e84275826306fd011e25684a9008e194a353cd3d09a227fa33bc10b051916162c28d870ced1a5610a81f88c07180c1e289768cdf20cc46480a50e650fbe11583ee8bbb1774001466b8456073a063c5d10b9e031a32cc5d10b9e1bb4377857b0de1195606480b48ca70d041bf463f801a22e2318c2011405188e21e82b71abd0a6e030829a89f713ec504460f905a0294397460d9096028c3a046038c1a180c521460d879a0f3c51e4525878e1492301c3c714a51546251849b08ad14962e885cf11ea23dc2bd88f08a3f10644d0451d80ca1456223838889f7287c13a89ac87e717542e783f3111d09ee13d898f0ca609e44f644118b0a1b0c20943f781c205fc08d427b8ca609dc13d899087e723dc28e88f287df05fc062434b90e215f4440434792c20e5c531433791ca238c27c8874853f146c43984f911c10a6e0b98023016e000c6a78602852f092c06d423d880a118425842398b9a) (ReplayFast.packedGroup 6 0x235a072c7b301e21d5a03fc047067a196c03f8d91120901fe077833106460a34480887f0eda011c077849b095210ac6ba8147067a01fc480865b06620cac25c827b0a6206cc166826d03f20834537854d1b86226a03fc0e501de011c19e88d50cb6022425684a90946126c1988323076e01fc25c853308560a346ba814704f604941a688e70efe20a407988ac8367011c077849b095210ac6ba83bd11aa18f44da8a0500ca1a820a3c887039d01fe03f8089095a128c1db80e510fe23541a389610aa2017c0a389d511b6110c0b2c7f3107e04b4461414780fe1544072887f02b6287c15b81470c9e096c149827114ea187c53841498baa174414f8841025e1fd20a1c7a3103204cc40a407f80fe011c19e85d10b9e050c1318596828b152c4e84143808e0cf4251832b1b5e002a03fc4a3065636dc483814900fe03d60fe81f880ff21fc07780e5143e37140b0833506620cac191814300fe051407a820d13cd051e43f80470cb61a742f3893881eb097c34b81a90c76184c2ef80f501d9051643f8a1f11aa018c4c2820d017e27a411584fb0d2d050e483814903f103960778047067a17442e7849b064606240728143028a051c2cb800b10fe28e4251832b002a05ba072c047008a03920a7c0d300a503960d980ef09360c8c0c4887f01ca241c0a78a3882a30b340fc40e589520cc40778125095a128c04483b102ca196c2ea85d30ba218bc3c6875b01ca0544450475b8ba20cc419580e504d22282317c4a9066203bc09288d50ba20cac4738013001a277c494811f0c862834136825f0ef506ce0b280ef09360c8c0c4887f008e0cf446a80890ba212b425484a306620f041d887f71472239c0a7800b024a00343ad811f1251059647a887f011217540b282db05ba18bc3c5890710d61dd40d98d6f0f8a13dc3e541b390fe235451c865b0ba61744198832b0a6214fc13480130366239c3e241658cb6174c2e881650f162414298853c920b011c022887f147121ae077849b0646062443f85d10b9e128c1958145028e05bc2cb819114711e2e43f862f120e1dd40448331065628c46b78015002e256c137886a8eeb022425684a3120a0eda3b6c54b14e91c8e43f8a708c5f03bc24d83230312050c0a7862f0e4629c2317ca1f01de12a424d833106460a342158a7504f2106c3ed416581de12a4198812501de126c1918189025623d443f88d50cb602242ea85d3095a128c19a832b12120edc2d086d10c5e059407380eb072e1e2c3ba84f91bba1db20a8c1b109d9053e2e885cf02a2053c2cb486b84e6235447a839713ca07fc6e1886a921303bc24d8323031204ac43f806702ca18bc36885a0920f3634023490583220ec2350c41b0d41240602384ad0946022447a809711fb01141d848f5811223d452f84cf14b523de29988819102011a47ac089008e21fc53185331103196c388487f91ea23dc25684a30112011c02283b1012e16cc47e4097807e025a19bc5d50ba20cdc43a888109ee21fa47ec047008a28d43918a30866f07f42ea85d1120e0cda47bc047008a28b247ac089008e011451448f3802e06e2391c65b0ba61744391482187120ef44108d7491e3203c42f80f30ed1235646a8045144d23b6212828a91d723440968804866f17542e8833691cf0cd4198832b0646239c1cb8daa91cf022451448d591aa294a471c0650711238632682568cb712fc25e8a308203111432d403f820213dc01f48dd8b661042312c0610046189241dc57b1075236e1958323059d23261d1838c912718f44da89fb0d4f01943534891841a004c0dc488b8726179e2f38a38911314cc2154887895a126c11583e89093003c0ee80568a1f003c2874821882a104a40ec9f10c7a28e2287c1dd037102261e080890baa174425684a3097614442878741842a0eca39fc4c309711ca60028047067a098e251832b1b6902264648a2d011217542e884ad0952128c24d84d313e212ec6e582630a1e14440e3892907260ea40fe866b129e028c45e472782de056238fc4d314051a8e03085de81130224023833d1b1d1a4e10a81f6809b013406e46318d9618c233bc3930cd9040e22084128113011c0228089020628c4298852f147216cc51a4103808e17542e884b30a2228c410a81028c1b14bc51883c1808a011a111c4d3099e281210fc2cd03f5031e0228a348163222c443857b1111028e02d86928113022452988c914590226044852f14c902261c085d50ba212cc288850f008e13d42e985cf095a126c534808907d225ec6a58217037e073c6ba86770222028c05887270a961ca2058c4f5096617442ea850f0a2212b41c0849b01120fa44bd8d4b042e06fc02381cf1aea19dc08880a3122a171410f83c1079602c4063871e843f13d425985d10baa143c28884ad0702126c04483e912f6352c10b81bf008e073c6ba86770222028c53485d30b9e1cfc2a58740818f197410f40a38baa173c40e80a70c1a0bdc11980a310920fec29186a3018e088a40ec9150baa171440e83c107960294410823f0cba148a40ec5d50b9e1714449889107f608fc29186ad103a236623d85ec8cef0cc4191828c842f19dc534408994d20e0410b80890cef135c4ff40898396079c02381cf0baa174425985110a1e0cf419883231b9a236446d8089017e19dc00548db808e0e042ea85d10966)))) (q (q (ReplayFast.packedGroup 6 0x11a394cb93171e0f145c842a983be0aa40e6472383e62162317c1df03ee07e4433814904520a8c3174145841a0512126c4c1001e07bc0dc820f04991c7e2608d908ba3132c37b414583ee07e40a285d08db3091405d80da8d430c2c18081fa8d3b10dc301465b86060bec0fd46478616151a322c5970b3614c42d84643802e1334306463d88fa01342188602810302043014089871a360c1ac8d7508fa0222303c20f098e145a2e8c013041a22442e88607037918be16f80468c5718c42d0461f843607da306c1f903ee06e40de85d505be1832303c2df0c0d184e166815c8c1b0bf4303c243008d179e234816e8bab06f415581b88ba7003c0f581b88ba308340098891055606f22e7c62b0cf1171600781dd03720b940dd4551884a045a1dcc20b03f10ed61dc84a10769153e24585ac8a9b0b8c046437f87420dfa2a3c48b0b5d150608f803c8a7f110425444fb83f60b840fb446b894611ac0ad44b183ce072a044c431011112b61e6838889530e246c4841289470b342cb859b03f2056c29882ed0b621a540b7449b842610ee16181f8878319cc35f414d842a1a5404982e3029a36da152c1fb039607dc17d82a5066d0e460fd833703ed0d1e244818c86730c1424682d907d206341ff811106b50cde12482e1008d0cd60ef84f08663262448f832b833e067400781dd00a10c8e0cf8199062308ac05f42f7802a282a14fca0b033e066c00a81d5011e28441c980630bb619cc14f42b5833e066c15a896d00c6016c508894b03aa282a162c4d9141d0ad615a822b13d60aee2698a12856b067c0cc80be853f1afc1e68a1284e7037c131c24503ed08f62ae880a84471a64101421787420e320d9c2ed0a1a146a0d6c43b056a04a20b3c4e10971052e2128d74829313040db4147875e20220a2c1f705fa07e2086c1e50502073201fc03f1131031e01f8166812f00fc1624089807e08f2040c03f0101021e01f8d9e809b00fc2584047807e0ce2022c20903ed00fe022865b007e0cfc25c8533009a031c023404d808a196c01f833f097214c46e34045808a0134111804d008a085a026c8810a5e2994440852f0e3e011602281f7065601340448335012d013602281cf1102072c01f81fb067e0134005860706460cac1678155071e14bc1d18a30809b011419581f70396022419a8d6f035a08640868a30808b00fc440833f009a002c0a2852f010e011c0228145008e00fc32d80890baa174c2e784ad09460eec1c681b3072215a20a2c8810a8214d2085c8eb10a5013608580050456011c044803f0952128c24d83310646051422d815501c2052c0fc842b051a35d41ad81cd071601342a7873a809b12b419a804c828b042c002822b008e00fc25684a909360cd4198832b06460e3c0a281f3059e1ca4070842b051a0d6c0e68263011212b4251804507750516440810b0a6a022419a832b03f2025c086c20d0c85042e3068880817304bc3f640978a9e086203fc65104b100fe482803f00fe022425684a3076e00541d8407f807e01fc00a8013057609cc518407f807e196c04485d50ba60cd4195807f043206b4276407f817223d4023833d11aa196c03f809703fe12e40fc82cd0b220cdc08584431361042e0fc82cd1b7e2354221854f1369025e47a85d310ee025c46a8047067a196c25c81f90a660b342c883370886051203fc8f5008e0cf446a865b097207e4166859100fe250a05cc04711aa0114473407f88860cda01fc907007e01fc6e28089095a128c1db8047067a235432d863d097214c41a688e7017204341ad8a03095a126c443814703960fa4085889d017d043602380e1021e0d540a388928173196c023833d097214c42e885cf0946038424d84590b2e21fc6ba810f021a02e40f981cf103902e6251849b08b223d404b8337139205244e6407f808e0cf432d85d10b9e12b4251849b066a0cac03f803f01c2116431e8db70972165c299853101720d646ba810f021a280c08281cf039a07cc131c04d011902e624d88f5095a280c443814707d207dc08580bf14de020c2a58096807f00fc0238331064618f41a3898f1aea0f04146814680ff00fc023833d0cb60cc419184b90a6601fc14f89a9051a35d40a384d7131d01fe32d8047067a12e429884a309360cc419580e108b236dc136807f11aa110c4e6407f8ba6200c07588a4807f011c19e85d30ba203bc03f803f0172098c14f890284c702e401f88f504c601fc0778047067a17542e984f7053e23fa05cc26300fe03bc47a887f008e196c25483311116049c49c811f0baa174c2e8879709ee1e6a01fc41b10fe105427d80471aea23d4131803f08ea23541cb839500fe174c2e885c5095a126c2f686470db217ac0cb831105f20bdc1f48099019a02e427b889701761d2a05cc5d50ba6215c05c874689f7246448b83c18ba6173c6cd4263808e12b4251808911fa098a1a3c047067a0a7e32d84a9093609ee44484b884c7098c03f88f510fe02242ea85d3095a128c1e083b1012e23a428c8a6a84c701fc0778047067a196c2e984a909360cc419184b90a660a3421588af1aea051c13d407f80fe03bc43f8263053e0d1c2988a38868f196c2e98644853f011c32d85d30ba212a424d83310656005c2a3826906b614fc297842a84c7011c13188f70e45098e02289010a9628d20d9c65b0baa) (q (ReplayFast.packedGroup 6 0x6640cd84af0c6a23a447387350a320b7411b823f069621ec46642dd83361f9c25283290af2146c46882dd033220d423d82f9033e1cd42e3818f10c60fb436d85b911d623342a588cf09c623041fc83f291d7063c1f686af033e1e6c39a4863833220d423d819d0f0e067c39a85c7031e0a741508863119e139446683fb0cba08e228cc199033618d425283290af2146c47488e7095e0ccc2968519119923a60cc819b0b0215f408548e78332066c2bd80b9817220e246dc19f03360ca41998219002a023a3bac9bf12820e5c4e1458587460054464838f0eea021c1a4451580ca0afc22385150b66161246bc2410431235609580e2917b044424481889177022c2f3424b8496037a459c0610bc522be1d0838e915b00b42f1484580c621121ffc35b07fe35d2452c2e504d11cfe297873e914314cc2cd48978a62169c2cc488188c20eda422c01b079a1782415c679071120a61168227008d0eb600a83ac903b097c0d4881584b21f6e0fe877d856e07e2301c33b0c051cb610b847f071d1a8618d82c90d42191204fc4a50332067c24e809f08b2115c39687db06221df402f88148fb7066c0cc849d065e067c2578333033a1f6c00a808f075e0c442df852d01820f8c23b81f110130dac25f84ee8fb7067c0cc819b095e12940a882cd042a055c1d88765800a023a396c4a5093a027c22b8459033e06640cd84af02a20b340ab80050822023c10a83b1013e129424e84570e5a018c33d897c8e5b19ec52a44118822016c0318952882325d402f893a813f027c208871b833e0664307c4d909a20c444fe409f895e127404f8411069e0faa208c09f0716104430783230e5a19b438d472d8c1e10441918715053e222438c809f071606640cd843d04be1c6c396800502ae0adc12c864f0d121be4209472d867e0ca4199800b02d6055410c81f88e37202402d894c8e2b0cbc19483330642251402d89688c1f067c0cd81d50c1e21ac510460f833e066c0ea880908220ad404f80610716066c0cf808f000a024c0ea8199087a183c0f981571371183e19f81cf0c1e0adc0fd460f84e20cbc0cc8321033a357c20a8115051a08045174411813e0e2c0cf819b10821dd4208896b00b625240ea89ee8823027c1c5877506660c84118819f0336134c4bc805b12ae024c2df81fb03fa0ad44f082b710390fbe19781990642067408988ed02290a7e14f805b00c2250214fc93b00ba259a054c2b704b1027e19f80a911020a7c1f784ab093a10ac21e8411013e1e5430784d51aea2282307c49d095610ac21e809f0c1e35d438a827909aa283a38ac4d5132d183e252849d08b6067c0cd81d509560664257843d0c1e1c540ab882911791c560cf8199056e0c444b689630836357a1f7c32f06420a3214fc881067e12740cc84a5033a0fbc138829e87df1cb4089429f81521044440833f093a1294396829f0e36066c0cc843d02ae0adc19781990642067414583ef0e2a25b214fc4a5093a0cfc396819903360674000843d0f2a045422d841502ae0adc6af829e8e5b038438dc79508b5027e0cc819b033a21fc4c08061139e28643ed809e8e2b357c20a8114813f12ac24e832f033e0664190819d08560a344d3860f0e5a1c5404f871b01ee1bea396c19f0332067404d80fb0e351c560cc819d0eca03dc422460f833e0664307872d013620aa307c19f0332027c05587148823067c0cc80c109561274197819f03320c8421e841100b601844ae89411296225c215828d127a106c13c860e912f06640cd819d0fb703840ab82b7022604541388d60882306640cd843d1276260402e896708aa260c3ed80e10822055a3edc96d130212ac24e832f033e066c190842b12c60a3420d82790fb5104615b89790b66104420a84171aea25ca440c0a9112e0e340cf819901820cfc44088ad127601844528940915b017402d8967114b115429a48a189ae27d244ec4170832269a44cc4d9140102a619f82010152225e0cf819b03aa28ba054c0a910d6225a054c1990152041444bc95900b625f2443c19f0332066c0ce8886912706640ce80e111170a1c089471992a2016c4b940a981522102056c4d3148102a60cf819909b2252402d80c112d502760cf8199015202b404e87189113252c02d896c910f0394034871a910312bc25286ef097212ec1dd487f833e0664060487792a213544ae486b833e06641ee80c08fb71cbc03487da8c1f183c459485d939e133c4e3485789b2248a424c4d909a227f2420ca4109a627d23fac7f5124520a60cf819903360014047838b0181207612f868f8d1e096240cc25f04b120564fc84d314a12026255849d095e129445e47f7937a13544e747f589a624ba3f9c4bd0ae213c23bec94909a6255a395c19f033a21743be80330e551b6620186d88fdb0aac15181cc8f971114209446582ae11940b747c586ea0d6238dc71b01e21bfa1e0c3c10bb51e6e11f83fb047110be15081211176033a216c42f092e10b23cbc33b067e119c2d383b08f1b0a84293478b891e06323bfc02500362aca3bdc49509420fa23bac3dd07191db614181ce881b103406e475b839a0c0c151803e846b003c11a8757854e07323a5c20d03f108d6028823510911ca6394874b079a0f3c668474b99ba0f1c66a41b18362072a317c22503e618ba3a3c1f903f6082c103873b8452) (ReplayFast.packedGroup 6 0x19760ce80e70f0d18c62d283f50c61191611f83fb0dd518ae0cd819f0e1e1f9c27f807b046e08fc3e485050a4914de0ce819b0eb214dc3aa459f8a06239a2cec3fb0cba170a074c4ff01d216e403d889709ea06640cd87970c6a20dc0cc819b0f560be4239819f0e1a16e40ce80b911ce167c36386cf0daa22c40cb85490b861fa427284e30b3a1efa074c07b112e13fc27a819f0332066c0ce813302721c243a787970c6a160423882f301d21eec16b85a30d8e1b3c36a88b1032e15242e187b709ca138c2ce87a081d306640ce819b0e9e14ec074457f8332066c27f807b112e1e5c31a8519100a23a2292c19903362004096884e806f06640cd84ff093a0c8429286350a32067c0ce84e509c60164315857f006600dc39b462b8332066c3e0812d1025167602c80330aff24dc49a85b3125d15b627f856d119d042e27f81990336042a2b6c199033615b227fc1990336056c03d84ff112e272a284c5090d69151e2cc85970a66151a27fc1990336056c42e807b0332066c0ad84ff137e22bc0cc819b02b626e227fc1990336056c4e3849d064216b427f859d095e0e042bf83e88b3b06640cd815b00f61a544a089d3033e360c4df859d079a1b822cec07b033e066c39e88fb11961fec2be806f00e223e443e850d11bd15fe02484d3136513fe0cc819b02b6274c27f807b0e7e272a29cc0230bc113fe19f862a887f0ea41c742dd81e603c4397410783de014207ac19f033a0df4029407b81ea14e40cc819b02b60b744e18107137e1dd421f819f0afe26bc2df894100be19144e985990b3a13fc34f85fd1a9a0e1403d83bd033e066405286e18182259a322c1990336056c16e8645020e1dd424e8329094a0c842bc851b0dc216b440588e50b0223ba370c579093a0c8446285ad101515fe0cc819b02b60b744e581a10c8a14e40cc819b02b60b7408387750dc216644e989b911b621d443c857f10dd202e455857b0afa230a3cbc49d064216b239ac4bd0ae213b2370c1990336056c16e8329094a146c33d89b88c8b129408384af07621914264833b0a7212e2322c19b0332056c16e89ca8a7306640cd815b05ba271c29c852f1395041e0cc819b02b60b744e589c7067e041c2978539899e273a21fc539087e191419f88d08c8b1294194843f0b6214e432281990336056c16e84af0eea1b8439a4775833e066c1c98775012616fc46d89b88dc31e5c370443f8a72191424e8321087d14e629c864585ba06640cd815b093a0c844e986450fb316b43d3c7a70afe15f442a47a7907620d2322c1990336056c16e89d3094a0ca428d849d0642214c41c85810b5a216a315c441137d14e619484a50c8911ee29687b6887f23042d742dd887e066c23d87d90272067c0cc81330e1221843db83fb047e173416e8329094a14e42d887bb05ae18ac31a82f3033206740cd874f0956063c31683f30daa0a5415081970f521ee42a4880a8c57129419485b111d514e621f819b08f61f6409c819f033204cc38488610f6e0fec2e682dd031e14e43dd82d70c5514e625283290a3610fc0cd847b0fb204e40cc813310c21edc322819b03321294194851b0a62067c38483fb0dba06743a7849d031e0c842d78549097214e41a587b881d303a43d34851835e214221fc43f08f51f6623d87d910c716e40cc819b01ce1eaa41bc53b01d21f4a3ecc7d9094a0ca441b86450a3520de0cf819b08f604bc38688610fd20fec0cc87d90c6a171c23985b905ba063c05c859714c213e427b87c30fc620dc36d82a10bda1aec0c94837833e066c3868837126e00d401987e109d21efa3ecc19b08f604bc25783330fb214b43f447d988f6127419085af0a921f6436d847b0b72067c0cd812f0e1a0fec239818f06951f6624e83210b5e066c09785b9033206742ad85590fb204640788571134511ee23d819d0f0e066c07387e68f3701044314559893a0c842ac85ae8b6b0a7411d80330632010442845a18332066c096855b0c6a067c38e83fb05aa12ac0c7821d10a6165c53985a10d9e1b4445885ed0b6a1e6a2adc49d0642156c2d748eb893a0c8446648d18652129439a85b0919b16bc2d688c18a66166223dc47b01ce1462431c03507f221460b180d0900b14ec3aac0e90fad11ee0cd847b0eaa2012401c54b032d1d560cd84a50652146c2d885310dbe166c39ac49d064208042d7447b8332066c3da82f1033e1c3c28c84af05ae1cd440182a108f61d542ce85970542172424e818f06420fb435e85270a9216ba23dc19b0332127419088510a4a18d40cc819b0f6a11ec2e4819f0e1e063c4308801047e0fec1f94861895e0ccc29648518b92066c0cf870f031e12bc2a485270d7a0fb43aac237047e1f2443d88008e6b167428c87350b2e0b74530819b033e1c3c0cc8755100213dc27c81650f9220dc49b803500661fc427487c0906f067c25784a5033a20dc274837d1ae2014241bc19f06520ccc0ce805900a607bc43047558336067c387819d09ca138c3e08059006624da39ac49d064216bc2ce819903361ed428c82dd033a154c2ad85590fba0464078859913550b7624e83210af216b416e46db8332066c41b812f0fd502e60cc819b017116e60cc819b033a1d5409787628adb200c09688508a3306640cd819d0ece04b43ac434b8b960a842b642dd894a0ca42bc851b033e))) (q (ReplayFast.packedGroup 6 0x10601b84ff00f613d40cf819b025a03a4090810b026a16e4386817900820fec1fc87e909c61f82020c19f03361c343df8033047601040674179833e066c38687bf006608ec14e81990f560cbc27a818f065202640b980a502f21f940ca87e90b9a170c32286af0c82075c0d0826104de1f4a0cac49d033e12bc0ce84e300b20fac48f817b884a0d6a020c19f03361c343df80330476182402086530d5a06543f484e306ca1f8209ac03701d213fc0cf81990336067409c87090e9e04d43d0803302f61edc27180591261064e0cd819f03321c241fc849d095e010432b80cf06c602641a783cf07d61ec20bdc199033613fc01b8139033e1c240b2c07b09ea063c0bd410b89fe00dc096807b09ea042c2748165033e06640c7819b0e1a1eac3f4847302f717342ce4165806e13fc03d84f5033e06640cd819d02721c243a787b70f5a0fec2e180350d5a195c1b24135806e13fc0cc819b08e211b431a85590f6504b60cc819b0db604e43dc4121806e12ac19780e90aed042e0cd810b09ca1faa085c03709fe06640cd813909ca1ee201bc037026a13fc0cd87e7033e1c3c11f852502ca08ec3e082330fa20c5c0cc87b5033a1d64190810b024203bc078856b0fb9042e01b81350c56042c03d831509ea1874365812d0b4505de0b9817b0c1604820b2c19b033e1c3c11d87c1033a1d6401a84e70fe104d60cc819b006e1ed40ce8759033e1c3c3f386df09fe0cbc1948203026a05cc0bb831305a60b443e487d702ca048401980350f821fc40d5826f0a6e059a0b2c07b033600dc10187e702ee13fc16987c90a0a14940b284f50c4222c40ca41778332066c27f807b006e1b7c101813501321ed40cf870f014a1fec0c986350b8e05cc3f382f1033a1d640c78177032e15b410285e8843b0a440904197854217a20c9c49d095e0c842d683e90a120e3a0bbc19b006e06643da819f0e1e1f9c178819d0eb2063c01980350f821fc4274856d0b960a840c941358406066c01b87e709fe06643da82f1033a1d640c78329094a04d42bc82b9096e1e5c31a85c70afe15b4150887304f904d60cd80370fce13fc0cc87b5026a06743ac819f0e1e05dc017803300621f042ef863b032e0b4c16887c9034a1f5c2e081ab009225a20cbc19d033600dc3ac819f0e1e05dc01987c1006a1fc4274856d0542172c3f381990f6a0bc40c7819384fa365c0ce819b006e1d643e087f109d215b4150819282ef080c0b2819b006e1f9c0cc87b505e2067c387807b09560cbc0c780cf008205dc0cb856d0aee081410e88970fae246c1688318832f066c0cf80370e1e05940cc87b5033a1d641978321085e03bc078828d0fb905de0cd819f006e1c3c0b280cf0c0a1b5402087e703321ed4178819d0eb213fc2a482230ada10bc07880f302ee1f743fe81970ac218d2111c203033600dc3f381990f6a0bc436f807b031e0814111831905a60b443e487d70a160f442a984b88447066c01b87e70dbe13fc03d81990b9a171c48d85250c6a161c28084b8840b06740cd80370eb20a5414c87dd0fae156c1e842038216080c096c579093a0c840cc819b09fe042c01b812d0fcd080e0cd80370fce0b5c2e4816503321ed4178819d0eb213fc03d84f5031e168c36886d307da0a5415087dd0ada156c46c863482cb066c01b87e703321ed4178819d0eb2067c38784ff00f613d40c7849107ea0fec0b285250a0e140c08587cd0406168c36983ed053a0a843e084e50ad9080e27f849d0332066c1908579025b15f4065c5ad0c6900de27f807b09ea067c0cc865d0a3204b438e822307e600dc18782bd05de080c08582050d9a1b3c36982910bd60b54428812102c60fc414d80ca85ab13fc32e812d0332067c38e851904460fcc01b807b09ea0af4101810b040a1b443cd883d0d9e22c4019881309ce170c292420389fe1974096822307e600dc0cc819b05e618d40cf871d05aa01ec27a849d031e12bc23a852507f6080c0a1850d107e01c429186ad008219f42f680cd07320f2c04c838107d2211a291c19f03321c741fd819484070fec03782030d321a940ca447583321b8c24e83210a0216b46c885ae87e7067c0cc84ff0cba04b438e807b033617342e4852510a6140c282883f012601c44894223833e066427f865d025a1c7403d849d03360c8411b823f0286149428288cd033e066427f865d025a1c7411f852500f6066c11b81430a0e20fc03885050216165c3d3869512bd00de0cc84ff0cba04b428c807b09ea066c111829505420a64417856d104e156c31a83d10216165c47482050da21b1c36a83f308ea21342ae80370b4214921f9c19f033213fc32e812d0e3a063c2f683fb032e14942a4803687a312ac19484a5043a14ec45084b68447067c0cc84ff0cba04b438e82d50a32063c2eb8da506321964458879b044616d434f83f309fe19740968199102620f403d84f507a2148c273852487a302640cc84ff0cba04b4371819f0e3a01ec27a849d033612bc19083d1108e0fa41f5838106aa213423a86350b5a16bc29985990a1220fc03883988d3f063c32e82d51b4a088c1f686d30bae17ac0cf819909fe04b438e807b09ea12740cd8321019a01bc038814302ca143408585a30af21f62111c19f033213fc32e812d0e3a0b5403d84f503360fd41fd81650a4a141c0a1806f0445) (q (ReplayFast.packedGroup 6 0xdd435343359b060cd41c745879862134c607458187ba21ac044457f899e31d22bec023116515be20a86868adb159c2b5c3070a9d15861b8855b883e0d6a2acc1ff01450b5e20f82d6852b019414a445f80ca0f1c22f882a8aa72f840708c188a9b2f340708c0088f712fc23d454b8d1211c229dc54d06e514de2fe863a8a4f13446964525891a0622291c1ff1a89146625e84bf1679142e02e85f88a1312f4665450789a23322175c2eb03f114166aa825888eb12fc23a450380b6177a280c601016513fe0a086290c9d13f62ef847089f3086c1de829a89cf134461344e389a2339a249c4551b05124612f8d4488f712f425d8d0288eb1344234447388da3322238c25f052111be25e8a2e88db193c31d881c88d312f4683445f804e22ca22dc11d01fd10be14081ce884313641fdc4d119390fe614381cc87eb13445fd43f389a22e7a1f6c1e7114d0f4663884d31895034e0698005029e034606880548797134468343a7864608ac0c74399892a127c2144373811a02442348db686cb011c6d484ab0851091e3e281e70396073409a824683af075c02683d507190d8e20a821c8697135c2698bbe81af035c1f4433587b6075a04ac08d0d6e025202bc00506ea015a18cc19b033e023218bc1e1008d0c5606b809086271aa4471430f901a096217cc4d116d50bce185856485e308a40e742ef85f6011a0ebc39d03ad0b6e0f381cc85af0dcc1ad41e3808e0a040f181cc85ab226c41180f30ee50b4e168882501e21dda168c0fb01ee1d8215cc3090319091e1aa824705710af612280dc85730d543cf84f2834f069c4708638854b13445c942a1861616b2123c24709e50a7626884d5177d0a664c084d512e509f62f2865104f90a562218386852318ec327827d834e0744453825684e713445de426f970e134c5de426184c22db2133c37108420d6a130c4d316ed08fe2678b88847b08e4345865e847301942f142378886238a11ac4d7175d08ce0fe861e8447071412b421d86ea0d6a102c44300ca354a101c4fd03510766108843a83af0e9c02641b388b600da0d7c1dd046906ae19d863c81030cec040419787421cb20cac2290395064e1258272831f0a940e74179844a1aca0a7c00d029d05de013877e82eb130419a4165860a22f20a3c2eb1175050e186878a82730cec34e4135886608f2096c4c5028d049623381b2809f10e40274121867e12e2085c1cd039e076c0ec873a81d3002c02980e101a30ac409240cf8996099c0db40cb84be069a05cc45f092a1172053c287039d026623184b680f7363c2d84041806e12740cc819b06421ed404c807b0332066c02087b108de12bc19980cb08f606640cd80b90f7617240cf87090f620fc40c78493035e17b4368823f019e029c3d281f30f460b6c27c85a48197066c0cf81990e1206743a786dd006600d43d081670f5902e619484a50b12146a04cc19b033200dc36e849d064216b42c784b90332066c3da8037093a0c842d6858f008221843db849d064216bc2a4819b033e066438483fb047e06743a780990f5a00d405c878d0f72156c2ac84df0f5204643d9805901ee247a05cc19b033e0664384819d0e9e00d41fd823f0d721aec4588193047102660cc819d03361d3c0cf87090dba12740c784af02ce13743d087b9053a00cc1a5852708da1ae43d985eb06aa033c04c83ea80f7163c2d64041893a0c842d6858f0332066c36e8d8e806f12740cc819b064213fc0208635119a06640cd84ff008218d401b80b9027204cc03d86dd0f2e161c25c850b03f1010602084ff006e02e40998199033a066c09c874f0542067c38485cb00f613d40c7858108e20bcc06587bb05ae168c36886d30bda0fb41fa83fb046e1ebc3db85070285032e03d84ff006e02e4099813901960bcc23885810082172c0c7862d0daa200a065c19b033e066438483f507f61ebc28187b6817300dc27f80e9006e13fc0cc819b0f56067c38685b900f6032c44b87970c6a0be423980410542172c0c780b901a21aec35e85ed07da0fd41fd87e30fd2141c28187cc81a3152c3c640b98336067c38684ff006e16e405c80350fc200cc3df823f09ce1fa205cc199033613fc03d80cb112e1e5c31a80370f5611cc0cf870d008216e415085cb09ea063c06887e902160c5411b87c30a0e14143f186310171042e0cd818f0b72067c38681990f5611cc06887e905f204b41fa81210b3e1f8a068c23f07f604b2065c19f033600dc27f810b025e1c3406587e908e60592065c19b006e13fc085812f08e601042dc85cb00f612740cc818f064204d43df8177092617b40d786d102ea1f0c06887e30a0605e406580b882eb066c27a832f0652141405c856f0f0a1f4a068c19f03361c3411b807301a200d40ba417989ea066c28385030f9a168c05c4177806e13fc085812f033604d43df819f0e1a0fe40bac4e70fc104d603d84ff006e04bc0cf819b0e1a11cc02085b90542172c24e8199031e0c8409a83f50fc6140c05c8175019715e42bd80ca82eb04bc0cd819f0e1a063c2dc8473026a0fd43f185030172141c3e68033047613d409085a302ea08743664135806608ec096c177092606bc0674121833e066c38684f5031e0fd43f185070a061f3405c83ed0da6168a085c4ff10c600da020c4ff006e010409980e9825e06640ce80e70ec5) (ReplayFast.packedGroup 6 0x188c255849d033206740898115084e0a1c4204623825e06640ce8113022a1054138833d0c461e5436547d584be2772311c1990336055c31181588ea70d7436545bd86d616f2097c12f0ea6097c4f18a45067a1f5241ac01b0d0d1f56517801711711d4e070819903360674089811504e2105412b864f0d12104c21e8158825f272c0978a4504be278c517870b86d6180a097c329065e09b40cf819b033a28bc5228451126204bc3a9870b006a0dac3ea412f893a067c0cc819b094a067407381630ec2256409781d508b21de2365c49d0d9520be1b5817a904b13644cb481b904a27ba3afc0f701f61d7a392c88d0e4a029440d482d93f2110c4d94765833e066c3b2482b800e12e2413c3cd1455209626c8a20904712740cc819b094a05640ab82cd08ad2086255849d0332067419e800902260454143842686ff0ca4199837e903b006c10247a7803e1e9a409c96b01462522406c4190d0d1d0625784a50e81202e269899e900b1c6c4fa40ad89b202b2401c85712551d063a083b087c712740cf8199095e0f8c0604801887a0adc01b47fb8d12353441047f1890a10aa3f5c6d900b1093e0e68243039d037e12780de8fd3128424f852d07d20e941f546e38fce1b8c61747e78886110461b459d898e06e2207c1cb0511094e207825283d3081c0f481b88a07009428142ef85460bba16ac59d0d0d0b4e16982d48fcb12fc1bb84ee8fc71f8c221844519fd1f8e616844118491f863f08c0b088230123f0c4451b250ce619c848d117e073a175c2eb02ad1496216842b08620d62061c0bf0a4a030a129c25301b5160e22085828fb30b7c13447d7890a0fa23e9c36f10da13aa3e8c3a306911f36222856c866b090419a46559b0a19522a2c4c30a891cde05e815e88d711ac24941af865a06ba38ec4d90e39183625e873688ef131c3064451802211da0a6c3a9029a10fa19ac15f061208c20ebc1d708a20cd23e4c1d30f87097c0d3444b887a057a0ebc3350896075a3e0c25f0bf10b2e33581b5009210bc17d82ca8f7f14c426187108f43086c0fd45938b4e164a217c22b064610bc3d047b986ea13c23dbc7ab18e51ece205887a8f631344697431780c22ed2117c1b5064608bc0f283168f5b1eb425e87b08c63130431847b18b6212ec3d6c7c5043a0dd40f3848509e210cc21547ab867e1e523d4c4d31a751e9e6a3874c8473077c0da40f981f208e22fcc0290bf11e9612f82568f4306d4115822f07211e6e19f800a8f2f134c629478d87ba0d623aac5a70a2d1b4600480050eaa1b423adc4d119b91d5631881df0ffe0ca40dd866304d9151629885448b8b34542678d108a1f36443ad4337864608ac02481b503ee0b240f283368657171419581dd0a1e081c3aa478b9a46133c68e478789ae345235cc4d10d711e1660180e1179d1dfe5f880e1185d1dde5eb80e1181d1dd65f980e1186108be142822f039d1dce2698d188ec713542688ce88eb731d42678c708543073c2b28567090e0a823aac195008d094627882510a591d3e2688cbc8e7b134c690473b89a232e239bc52f0ae214f2397c4d719b11c1e383871d19591cb62678cd88e3b134c26b8d1e8e1b34442698ca48dd72ebc2688bbe8dc7111468b46e189a6347a109c213058207e228fc4870a3d150629785408d7b1af464746df80461b7603185de8db7135c36d430d861a16ba36dc4d319051b560048da68da714c46c743018b4e0c0444b45458b4e1512355c01d023e03fa28ac5150d562372368c00511511b3e0ef81b88c2f185c12b45e9805217a2366c4430d191ac6220868d8bc61a1c33c86b0883b1a3420e45418ae21502306c005041e18321d2c3d507b60e9402646cb8642129419481b3859e06ca363c0e1009d0e961d2844b071d190622088448ad715ac26984d71a5d15ae2b58cb08c6b18d43208c4088d70b3422a846b0a8d1af62678c928d77097c0da866b03a209c40d346b997b2038460946b7899e2e5235ac4d31a71163e12e827c8adb018401181730b1e17722b1c56d0ac50c0e19583028cb314bc32c46b3899e31f2357c05d00c22bea356c0091b211aa610681bc8d4b14bc2b885628d3f14bc090469d89a631e234cc3bd071919f607780e28cbb043c0e646598ae2150a32bc36f0a5907d616381f48ca70b0410881f48c8b00243ca43038b8a234c0ee850f039a06ec12083030fda011a320c4d7182518f62678c5e8c6b134c2678c1681f3050407c825a8c6321640ef81bb0eb606e230fc7ed007d15ae2678cb48a83159c2b1856b1ae90c062c983010b5d10d600e8540829f0f3435f40a7886a053a027c04f014e187c0a5848d117d18ae0fe81508c432b0c2678abe8c3f052c02780bd014d187625984250acd182e185854e809f0a1c212804f02f5182615b825a809f073402781188c0b009445945f984ea1b0a2f6c2df04d917a613a882c8bcb1fb4134453783fe350c29b81a887c30f841ec804c8baf108c1f08d74886b10d406944ff89fe096a074c0e900a90c4e221868b0cf2197c20a83128b9b11541c741e3844a078a123c21d097a091a2e5c05d15ed17262698c4c8b8f134c61c41e38452078a2e1c01d14f917062698b448b730bb42ca45b5866a113c22481d68b63091c10e45a589a6311a2d1cc8b0b43134c66e459f89a633522cec0fb04b5163e31381408b13))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0ac876512990b1651b816d144a12740cf8199095e0c441f48a2b058a134451042c5833e0664188896f079a018c6ba84150a7d05b6515816d09a627ba135c6550bb505b6515807914160e3c21e80f312de008c04f833f065e066419484a5033a133c5198201096e0b143ea826b02da0b4434342c5895e0ccc30388a30982077c29681cd0aae13b20b6ca0b0faa1b0a079c19f033203ca083c96f01e70c44435881a816b12f438840ad86520ccc3cc4079806201e41c980ad000a268c4c984c9069902b601883c113460cec05688230ea502b601880ad13460f042648120815b0f04018833f1346067c0cc819b0a5e1d4c0ac843d016a0d0400580ad12c502d6018849d095610ac05a8687020e1bd44cb40b580f20e4c0cf819b016a023c00a83c0816b027c03c8393006224f402f838f133501e6018819f033203cc4cd846f127a01e404f805b1b06258c18883dd058901e6018899f00620f3c4b1846f127a03cc4cd80b5043608844c6807903ee07f44c9816d0342028c198416d893a0ca4257833304320dfc0b68d9d042d02d601880b509a2265a05ac03101e6266c1e789630a2e11bc49e833f134612ac24e819f033a176c6c289930992114448f80c9016a0ef437b842b1ae9145e018834113250fbe01385de879f00c407983ee80f300c4079899b033e066403c8963062221ac1624079806201e448f8011132501e600d803108de24f40648079132e028c2ec81fd0c0207dc10d80b5079e267a03cc01b006211bc49e80c9000a06640cd80a3000617640fe85f70c0207dc03c821b02c602d44c383bd02b235d421e856e88df00c4079899b033e066c0ea8992825f0cec6c540f3806204bc4b1846f132e0f1c35f8679004e0e0407985e288df11bc01884bd134511be01889a3133e11bc26789a688df0cf437b412f8062268c097899f099e08044d3412f867a04ba213c4bb0a2d0fbe4cd886b132e13444cf43c18062264a1a0c031033e067400d8027123e11444cb40ad802202b4188898c85ef0d7c30142c5904a263215dc5330acd03ce018896300c6266a056c031003e00a448f40a1841e1672028c813124500d601a819f03320c4440280ad006b067c01a819d067a11443ca8a2e806b067c0cc83110062014405080c101e6202c197833d01e60ccc15d88370e3e07c401a81d309a6278213dc33d006212ac24e84bf04f61bd2079c33d0f2a280201ac031065e067c0cc8321033a09d41448769101e1c84079803510be0d5439541c780be1982097c33f07c5028638d80a0820f00c444e40a1833e0664188884080a3067c0cc83110fe900c60978031067e014450780a101c211d436584d51b222862050c12f00a2283c0cc819d09aa136450c888b13d50146097819d0332014408a84251432133c509405181420ef40978051124a00c4435896d0036067c0cd80e1136e282c03085d90006075430085f7129603240b180b5046601da050c12f00a22494018886b12da006c0cf819b1b060e3404f8393141607544a580c90142038400189b70bee058c03c40a1825e282c018838d067e002c1a0835880a304bc5058031014207dc09784ab093a067c0cc819d08a20044507879b00a2038436584d913d611bc0e38426814304bc0cf819d0142041c4ed40a1806204bc1948333034202841628219141600440b542c5833e066c006808e81430dfc5054031825e067c0cd8a110062252c050896d00c60b145078027078e0bdc047839307810bde17b894a858b04bc50880a112da018c018894b0332067419e82c5022a002c4118415001a26dc492844310690b1609780a112da067c018894b142206740708765136e0e4c5058451103a2492050c12f0062252c24e819f0332129418880bf07c60fbc00280e1063211643114031825e284424e819f0332066c252819d00be0b1407089b708b2058c22180370e1e1ed43ac8a0b056e20ec01880a1124a25b422883e2858b04bc1628823136d0b16162849d094a04ac22c42c5825e28440cf8199033a20844db82c513d60c4408a896d082a197c34286731426211e1e68236858b04bc0df82c481eb004407a4107801e041a41fc44112bd20f64de816312a10b161f782c4907717743138d688e4b067c0cc8724907310f4343483789a6135c5334427884e0462367c4c10d9d20b61f58d82904306640cd81588da30e840b6460984be25a21aecd910d950a2e34385df087a193c3048036825f04bc1ae828b0da2224c44c46d185160d7409786cb113211be41084751b210a2e097834f05161b4423746d5887a00da368c34f093a067c0cc84af0b230c441f5446f825e0d3c145819d033212ac24e8427023220dc07086cb08ea09c4410835d0daa1b441c68d83097210f42c8846f0d16194412b87d506fe07e236ac12f069e06740cc84ab093a109c08c8837094a0d74070827108b200dc15b825b0c9e1a2423784d5139e110c52b446f8826105c536435d825e0d3c1ae80e1106e0d74097889310910d76365812f069e0d7423788368c4707cc01b446f8d960d740cc819d02260a1c365835d097a14c4090849d094a116401b82b7033a066408a8415022609c409784d9105a357a1aec12f08ea1b52145c4ab093a0cbc0cc8321033a109c1458118825f188c070812f0d9600241ae846f1b4e1b2a41bc4ab093a06640ce888e8c47) (q (ReplayFast.packedGroup 6 0xe8c0cc819b00e2027c0ad819f017e01040f980f501ce1274190822b059a01442d68069100621dc03c811f01f501a602084bf0332066c038809f02b203d4018849d0956039c2148005067601e410085691b4613a407b895901f601b4019806b00d224ac20c87c680db03ec018849d0956039c2148079033e0b740cf819903361c24036871281f700c424e81990956039c2148079033e067408386ff0dfa03ec37d41078336067403580690ea103ce1f180e780e206640cd809f01830564059c0050b7a010203ac071059a2964031805f00e2067c0cc819b059a257c4c183cf011900d601a807500f2106c524804106762914052c4c90ded026e26688f280eb1be4020405180620cbc0cf819906420c441444035806a01d4039868710d601040cd819f03aa027c4448037056e01446af841304e21a2c0e7865103e602cc12c825d04be19a438a405190d601040cd819f03aa027c1c7839311120674228807900620cbc1908341051207dc0fe805104ea1f74073878280eb00d403980410336067c0ea807900620cbc194833306420d944a88687110e027c38c8323051222da039c041033e0674039845100e900d60208079033e06740258035013601be011806f08a225ca04dc07100960b3401b809f0d0d00e636b803881270dac1a2404b80e2010401884ab093a067c0cc819b095e129422b8037012610a404d8821018202fc002835503e60234025409b81360674020819f006212742558093085211442528457065e066c03780a50d0e104415a80150b7e0c6445286090ef102960cf819d0e0206643b3849d095e02941f4879081370674020819f006212742558093085211442528457006e0adc03c81990336047c07389250f6a03c46af4093893a129422b819b033a1e4c07387fc80e3127419484a5064201c40d9407580ea0102038c09b020e1fdc01a807080eb03d4049407180ea01040cd819f03aa03cc03884d5026101c6020819b033e01d40ea80f3013601c203ac09b020e010409b8015084e0e4c01a829900f204f4083809b0afa19e403a8a5714920f1c35f407580f2008c083813d00c2177c32780750afa19e426a8a3b070e04cc1498a0e827b041c04d87f6826f041c04d87f701e6026c09b803509aa01c64ae8071130104de07980350263041c4de883d00ea25ca083c6cb04f6010207bc10701ee01e2083c0790332067447840f7820e03ec07b875c820f01e40cc819d0ed603c440840ad80f206640ce80ad00f206640ce875e81e700d414f40c7878a1472059c4bf0081026e02084bf00820cec1ae409380f200ac00e892a80e701e40cf8199005200740378311124501be2378078808302cc049809b0332067c020894d00b6041a020c041137206640cd8073087a05645058005006e0adc0cf808d0b7e07f44ee87d50d1d010604d8073087a01bc0cc819b0652129402e8061026e04c44a6896f00821ef41d480350a3628dc2bd87ba813701cc21e8a25013601944dc40b380f2067c0cc8029004627bc188896e813701bc255849d033e06640cd84af094a0ecc3a080c7000a0232049c4a5095e01bc04983b307760cfc039843d006e0adc03c85df0c9e026c2638a0b052628cc37b8a2e8137177c3278073087a00dc15b813d1415024e039843d006e0adc0cf819b0bbe193c50582590b7e1f52039c4a5095e01bc0498067076600c4255849d033e0664039886b144210a406080790832067c0cd838b07821ff4034874280e725bc04984a5095e01bc03383b300e6024c02d8079004600dc15b80b301e6282a049c06f095612740cc84af129a024c04d8741063200140aa80c7137105564a68079013602cc0b9896f01262894032806f0726067c0cc800d0182249c1de801d1aa20e0a04dc4af094a01bc04983b1129a127422c809b104504f63ea82588137055434a40938126026c059c19b03321ed40ce80e70ecd026e0ce819f0126066c505809b0e02039c387409b80f202cc4b78023012600dc15b809b01e7177c32782d48167024c01b82b700f200c4255849d033206744358a21085210643c9884d01e2357c50540ad903e03c43b8409380de0e2c049887f12dd024e03780738716027c03c80230d0e105420c8d75144101be03c816d00de17344dc807312de0e3c1c6843d077a04f2039c0f300dd01c60b1807480df28940b680790126253402f806f006a25bc011807110460b340048037087a1a1c20d8a330a6628bc05684b880e305b401a896f0126253403c8199033626e40b9807300f205b401a896f137205cc0118a250126253402f85d90c0201d403880b280eb01e401185dd0c4e01d2037c093129a01bc0b68079006a05444b78173137102ce41380b28127282c0b68079065e067c0cc819b033a1d9404984270026003401a8823114a1f54493896f1372047c0b98760884f067c0cd808e878300ac343413d8ada0a6c15b87a082771634213406f80de0f0203ac1730276200409e407382c61eba037c19f0332066c03987af00de1c5a039c19f0332066c03a80730e1112de261875488df0074011891c879f07cc05f43c1833e06640cd88170f4601c4389437f82c604f21a0c333064221ac118413d804605cc09e4331943a0b16220838682db1b2c03c8a0b02da289416289ef06620d0415b85e8868312742528457006d0cc60cc819b013e) (ReplayFast.packedGroup 6 0x9e45ec42e5883e012a0b6c16d0836106465642c99826134460742af883a18b20c5c30b05fa16520a9c48305fe054c0c542098b3212042ca40f38a62169c2a284c30a7a0abc07982e50412011c164859503f60c2c01f40f3896e130c2d38511080e14c429e80f30c1a15d41808461009503ce36980070986169c28885310a7a151415784e50a5606e407984810fb21652079c323112e16ec079437b88fe11241ea804a86cb0dec30140738cda0e6c1cf807900e6360a142c44310890a061428281008d0d760068d8c82d70e840b54355800a368a1a9cbd709a22f6214fc32504220a7a1a3c5a70b520eda1a0c1f90b2e119c34d433386120d1a08bc119022e03840c54131826206da09ec13d16310cc600b80c0865f1264253842886530e6c02543238a62164a190c3d50f1d017602e883a81f30afc0328447071219d433c86270c9a03e218cc35b0fe20d6217bc48d017a0ae2177c65d06b50bae1ee876e8567100c15942e19b2a116a06ec0dd094236da16fc05b06fd0b7603184ac85ab016c00d80c90a021762169c171082a046a145cc9f03a631a2122c4030db20acc122830b0515039616f80e485a310dc2bb42cf89e2195c27642bd84860cb418f80808577005c26681b903a20bdc21a42b582be056417185e6856702ec15e42a7854607ec0fc865b007d028610780a103f207dc0de85d50486066a0b9c0bf02e60312141c76d05060c24089429f83f207dc16382c1052d0a6622a8612852f08940234293848a1032145c5ad0b5e08c40ec809e84f7129c219835b07d5098e1b5876f0dea099c24283d500960e7c1a2425588fe0fa20f9c2cf05fa07da0f1c3cd00c614e20ebc4bf1aca202415986f10de90756218804a83670acc02341ab85c2068e1648046833f12fc1a2419d8aea012a03dc07b0b1602620cdc2df05fa011a0ccc217098a22bc02686d0831f124c22a82cd0a8d05ce20180de82db2f5c20b8bdc82ab134c664414584be337a09ec25f166104de1ba817a82670adc0ae4131864e0cb4136411588fe35d2083c287084a041a085c2c105d5041e6ba835b039e073427482bb0c1615a207dcaa904be2b0207bc37500a903d603183c70a7d03ce16f8046806300c430f40e780621fa2072c03105dd036e01881d6818300c431840b380620e92058c03108ed02b60188144813f00c40f1409d80620f8204bc0310b69024e018810a811f00c42c2408d80621d1a044c0311051021e018862e810300c41c84079806206aa039c031010101c6018864280db00c404440698062063a01fc031007d01460188096809b00c4043404b80620132023c031008d01061d084c5012500e606d829704c500de0bf83f7006b04541538128806301cc03880410336067c01c81d5002a023c1c980510bc619e4018806d059a00dc21e8387142100c6020819b033e00e400a808d041a01e4025803504ea00c412f89d6806b014403985df0c9e01e4145825b08320adc36a8034806301c4020819b033e00e40ea8015011a023c1c9819904e209540188035087a073c0f9815a809701040cd819f00720054046805100e6177c327832f041a229403c8199033a1b0c12c82d1013900e601c839300a201e4034802b00961064018809d856e0272018c34f093a12bc03883e307ca00c4255842900f2106401580510bc619e42ef864f0332066c0ce809f059a01b4145825901d60392036c05100d9027e0288079033e066401b88330cde10f416a896c813b20e401b404b80d201c403c802b00a2178c33380410332066c20c804b087a05646c1800508ea0ef403ac35306be368a037c33b014901a603980710332066c01a843d02b60adc01c805100820cec03c84af094a01a41db84c50bbe193c0378a3b141e11041498a4d1b222922037c0710332066c21e80c080db0cc4508406b800a16f2034c0710332066c01a843d02b2360c0598199033601c401a843d02b60adc0288079093a067c2578a0f0bd216444fa403980f200e401a802b009500e601c80710332066c21e815b071e0b3441f8952807301c401c806b006a10f441080b300d101ae0cf81990c1e00e2034c38f07c5012e03c841900a21a1a01cc05100f201a401c806b00e206640cd843d02b60e3c16689750882260a01cc06900e201440208079033e06640cd819d0096177c2ec864f0be601b401a843d02b60adc1668441143a293422885e904b624dc50382710192047c01c406d80e201442f186670702208c002804100f211d41e3834906be10641a9404b80d201c4028807900960b3401b843d00d71a1c20c8034809701a4038805100820cec03c81990336012c01a843d02b60e3c15b8a110bbe193c1498a55014a295a025c071008206640cd804b087a056400284750699012e1a7849d095e012c1f5838c809701e420c804a80d3010403c819f033a00ac03740518332066c038809f02b201443b280e7071e0f8c208405181ce01c40cc819b013e0564002815b056e010419d8031093a0cbc0cf8329095e1294190805100d202340ea83af03fa01d41f282cd056a08340f9851b04d201ac138828d081e096c377820103a219242af863700da068c058809d12d101b6304806314a901ae0cc832f065209a4018849d0956039c2148079033a0b4c304809d015a1c92034c051095e039c24e809f105a1042028c04101e6))) (q (ReplayFast.packedGroup 6 0xd2600a83a311920e3c25f804d0691112619f879505e7134c68e419980220662165c4d71a4505961ed844f1b05044e02f85e081bf118c17984510226037c2248749019a0b2c0b2848f08ca11042688a9b178e008440640df897e1d2437a85bd0ede0d9c00a82e501be1dea224c45105e61d240898463019a0a1c027866b02ca0be403184788803018c2f0431180c60f3423b4165953230c43f3884516d1044e089844908b6044e22884bf05e61d240b284630dea0dac03585bd0ede005424280df07d20ce425387d308021f9418c81ad03a2044c13887c3019a1f845498c07108a2d920b2c2f308a2118c2558749019a1bd42de876f090a005428f8c21183e2a5c5858c1d0b66037c3bd83e916ce117420180c908821d1206fc1b50cd60f6406f81650621118e231843108a1118e25284510cf6118c62244ab9836135460f44a588a210c417984510cf60e9c24ec1d70dea1dbc20087d6892709c4150c52f0ae20a82247cc3709a2310a20bc4170d0d122e02f853e890f0074346446389aa30ca228c45108c60cf4240c201185111e62688b6b18860f1c01384778882178223ac01b00c61a32228c451185511be0f384b10b620dd43e284bd109511a660f84cf18390bc624d8045021a011c14082f088cb018c17c446389ce308a230c44908b7133c26a8c3088b3079c3dc4451899e309a224cc3509a2310221dc33d0f2910de00e86c285e718d4179843700de305221bc2f3181910d625f8d9085e70bcc31a84d300de30fa218c4bf06763642213c0151b1910761be8426881f15c4297840e87ef1f141fb821c881f052c2128562875709d43e441a7838607140d341c19a92070436142f389a6309a0e7c0250db9033661d8c25083a103c06681cb8ae214bc0ce810d03c205f40e7419d8ede1bd4242836b0992072c40484f1106210040ce83ab0689073e140804705e6073a214c33d0e7d109e0088da2860f15c418386a484d305f413482f4819b0334617440f881e30f220fc1d304ea069a183c567060e21a4144441d8b8e3042208c4cb0159103e2678c38881b0cfc10040d18396231c39a405381a2014a0eac47d03a91026232815e880f134455a422d845a32621fec6f50ede0fde20a83bd0a7d0f5e193823086ab100410b4317857e096204cc4c506aa22bc04c851285170f5c145411b862e064204cc2ed013100d601a811a87e3005c050415382a6360a174c48305710496092851b05d21b0218fc6c10baa17b210cc08103ee13ec18f8218848b0afc122408f811e00543cd43e580261e6a1f1c36b0de50d9e1b3834507fa1e3a172c42305c90f861b584bf04a10f7e1908433009612143b743d5800a015c6d143d38d56097c30b43cf91ae07ea194c39f06510f0e1c6837b071d02763b7826701390a5e10f810b052d09261ff824906b50f062098a150d550efe26b8ba284930dc402541b3849206ca116c441194500fe113822d007e066c0fc43bb80ca018c57643b7876e135c2698b54876f2ca42678b248767015c25a86e6876300343cd4083810610221d2c2ed0a1a235a1b4c4310851023e02b808e862f015c6b5428b87be012a02bc4bf00ad048e145812285c30da42ad428b85621d5a13cc065062d01fe18982bf00fd093e0318247803613f202bc05708d1091612f8505019507362698c4880af015c26984bd193d059e25d8246821f134c5f540f1872e081202bc469097a043c02b80f102ce03845f6416781c61b1c2678c2a821f015c0b3812b097a332c12f810e82cf130423a8c63179a1b1c1c5405780ae1422093c4cf1745043e07180f1097a11ec087817b1a1a133c683410f897a12cc00484dd02ce0dd40e68271021e1a446ba81fd03fe07e40fb8b3d0566049a0e6c61d039a343426b8c9e824f001429d40f1897a11d46794057897a1304634805704ea09c425e80f105b6327a078c47b00ae09e413a827101de12f423a84b319e62b3464f8d0d039a073c12782cb0ac2043426f84e109b608a45d081270aca0d64023854f048a0ef40ec843b0a320bb416a80c90ab203c438184f70e09015e1d2828b097a12ec23a8cf30b62087412f87c3193e105412b81d10052192c170805685170e9433e847b01de12f42608009000a2b343e1869703fa07fc14581f703f22cf416582251b6602521d2c4bd098231a21cdc4d318cd0e4614080928717133c6354383865a0c9410c836183e607e203dc46300f509ee21b827a806f038401b40e7892a039a131c4bf04c5091624582448143131c0504355898a358a186c0150fa107a600781e88607003c18142f5897a196211dc48f061905f62b8852f097a14f4174865881ff159c2438564808b089402240fd89a23072066c4d1187102ae03284d1182501d603a80ab0d06106407e835f019903f60108382819b11d41aa40ab80ea1064268868300421a0431b8d95000a047c07f8271039a07440608c670196332203ac42100421a0c332841908ea001403a80210d16178c20c86831b2a17cc23a80ab00be019403183bf0786047c07f80fd05ea05f431985eb06aa0d7c21a803b04760332055c4d100421a2c2f1841901de1a0c6ca85f30042047c07f80fd08f202ac1c583d306c20fc401d438b85ea19fc2f788d502f90e0e08f85f31b2a10d437680fe86ff07fc3a64323872e017c2208d5284a30944275430184ee) (q (ReplayFast.packedGroup 6 0xc5e2c48167193104fe02382290ed9010e10e83750f8a010c16d40eb827e03ac18b40f7843a0dd43e287ad05b6079c258810901ee1faa0b4c06506fd032e0e980ca817705a40ae404383ce12c402180ba88bb017c1db4459845619ac403865b0519114e00986a8888f2c4402f8c6487af059c22c40bb817601620f9c1f703f20bf41eb81f2821f043c5ea4417882e01b2168c2d109d9105e27c806887b30afc40c43cf99f2133c67e43c9899e2ee21d0c3a1159d0eee2698a9c8743133c565437f857e111c27f436f80be2bba1abc0af0a390c7e266831e81330e8404c412588ce049213dc49704f5045623e811486570ecc195434580be0eea03dc1a100f50c2e25e8da285971b7423842b5899e3282093c127173d0abe6508249899e327211ec0230b8508d63ce8a8e844f089c53f80231519089e00d801d16b5088e1ec878e81db0f24157407b80f6015c0048d9101da01ac38e40ed81da01ea05ec23b0b2902d626c859e80f702d40a8807b043e089c05e833b097e364433d871d03ab0dac3b781d70f3e36041a240bd83aa02d40a8821f00f60b3405e821083ab02d403d82cd043e088c104821081f71fcc3d98734817b0cf40058019010a03ec0ae8157089a02f4124835906de0752111c7c506ba02f4085840883070cec03786d3085610cc1f0409d83220dac0bf809d089a056615a819e823b06fc26c870c81f7114c0c1815881e32cdc5818137167d02d6078844901be02d408e823509b208f400f820901f60b2c345865104450b2e32f84150dea2b5a11ec4bf067608f420a86f51b220b2a11ac67b0169047605a8449095d02d626c82350892037c05a830b00ca33cc08e8acc8617162467940b58a6202d4108423588920efa0e2c4bd0839047600f86cc81e3112406f845f00ca110c0e2811d005a22b420b867906fe03c4664833b03221172078c065115a19e41bf802d01e2339c0798ce4838b0cf43ca84c319950476662833b097e3644397407b80f6071402b8009000a04742de84d90469071603d81c501d909de3228cca839f016c5a141c58892073c25740ed80ae00246c884d70f2a343203dc4d9089201ec0e280ed01be135c13b836b097e0cec10f8d911b4e075c1ac835b090a20c429483e884ef10c45d741c580f607140e7c4bf00c60cec22480ed01be135c3a4830b1b22369c57341c5889212bc03d41c3838a070c3e1407b80f606b426c8b98835b0cf43ca8ba080f7112407680df079e01ec0d681cf08d906b60a881fd0d2e09c413a827717d233f4299835706ba1c442a881ad0c3910060318490879f112407680df00f610040e783ce889705c4225440180f6112407680df1672140c1e7c63b04be18ac0d4435789b233b2185c15103fa1e9a120c74914f1084626984d919e107c619d846280f7136423c845f089203b406f81bf059a087c0a883cf066a0904108843d04620c74185807b171e1ca4012840080f70cf41ae879500f607c42ca84b30a660b3c16886f109de20c41ab447989b211e219ac2cd043e0cd40a84209867634fa0c5c5a70a620b3410f82090b2a062c2d744798976119429987110b3d119626b84d319d1062e29885a70315117e22485a0878b015c35640ed89b203b21bfc3c5046d03b6076844908be0dfc0328465003e178c1898057000a08145cc446588ca01ac23c446595061d245cc437f81da112422f837f004a015c002820500ca178c33c846488bf001426983bf0b7a34421dfc4d319f10ea626b8cfc81db13640764345898a0d121d2c44308bd03de00687c5043a03dc24280d681db03b422483a5077e130c1d444798b122a021dfcbad0a621bbc5cc43a5974e0cf43ca8bb681db03b422483a506fe0f8c03080250bbe11242368cc6874b00941d2833b002a12fc1df8205869a0e4c10243bf9b221e1a1d2c06108f10dfe03084aa81db0e94076844906fe0efc224874906d6123c00f86a71509123e14c85dd1ace123c25b8af6891f17746b3848f01e2134c5da448f896e2eca1dfcba715ea123c5d4437f874a03b42248299077e00942ee8d670bbe18ec269837f096e2d321bfc749096e34a41bf8adc877f0e94224802509a62d1468880f11a310e960768449077e12e41d284c386d61a9a1d2c12f074912e61df80ed046b10c411a43bf81da112414c80250bba359c1df84af096f1be432f412f8a6604ba257c33b0f2a12b62698d2c877f131419d8d9101e60b2a076c44901da0a641df8b39166e2bcc255c0250d990efe1df8b9b173a123e1cb82950ce217dc6a143bf804a178c33c83bf091e03c421d8d02891f0cf43ca8cfa877f33b46778443072e0e1a076c449053203b459c8af3004a178c33c8847167503b60768b99067a12ec08ecd91077d03b62248299004a11e436685030c9e009466380030c22058c12f80ed0bf21b0c44a811d17d209c42a88cfc88f300942f1867919da11964238cf0874b135c5dc429980ca01842e5408b8b9a0a640458150831f11542e682cd043e05441d2818f0616165a231c0e11a7d0f7e1ef8462879f07ec0fc824104620c6c1e7446382ca0ca41e1445d96660804598444989b2118c224816508b9118e224833f0f2a116c1efc4a7093e01041f083df0de911761e18329067e1e5422dc4d31a0d10fe26984d71a110ea62698b9e827710fc1d48695042a04ea228c01f1505) (ReplayFast.packedGroup 6 0xec05980d70b02316462a8bff00ca0ff206bc0b3009a00ec2c087e101be035c0a685c900ca0eec10b8c48829b0afc335827104b619441898c6481af00ec059804d05d61f8406f82bf0dea130c20a8c7b11ba01bc63e40b3874e1e5a026c19701ae065c62b8c770076300c6398aa318c613240598b730fde0a140888c6f16260c344648233002a0132059c1971546315c63b803b180631cc26480b31896007c0888b13002a081408d8c6e8167065c148403b807605340cf804301660a0c0e6419f8b02010a0a6c03b032e035e3a48c62807700ec06b828b074e169206bc14d0076035c0e6812b033e31b41178aa1088211d45b8422f8456194c117838a833f00640cf4217803e1a320cfc33d0702002c636844715421534220848681af00ec0a683e301ae1e5c1fe805f02d3134c58640d781ae05a410b83fc82d305a40ce81cb1631035e5568b1d00be035c5be801b01e1035e58e805f01ae0a1a0a6c03b032e31dc0a683d082fb13241d6860d02fa146a0a6caa3088221141488b72807709ac01d8c65039a0e9c034806d04360acc1de819f00da01a41128229074e036e06d829f093e09ec023814d10620b4e1b881e509e5067e5b88aa11622044e00d824e80770b4c135819f154a0b545e8811f07c62dd400d8b1500b603242ec85f300760d7c1ac83d502250b565ba80e103222c54089814b0d65044e1de877b05aa05c4089847f08ad044e089815e862f2df463f8aad0036023c034806d163a0b5e10d83bd049d0b4e1d3826b058316042e4426b832e31bc135819718c50a4e0cb83d1052310bc2bf426b832e0cfc63984c90dee15fa119c38f1b060e4c1d183bd1626016c051823304d50a2e6308a9f0c822dba143caad17a600740784283867e0046008836d128d02ce23787c507ae09ec059419f80820c841b5876f07c20f6c13d8329033d085e031836e842b011409f419789a2319c26a8c8300de320209fc7ff027d04b61a085310b35024600a83af025a085434982930121026610b819701320d541f5427d86360c9c11884fa849f016c135408b8116063a0c1c6ef030614d211ac4c51b21078613882d2838f0a2c6c14111857e04420c1c4c9094e0de42ba825082d70afc2228d6882b30a1c15041379812017458d4127800a05aa088c44500b902a6540802304690036054809d037e049c006801f01e2017c0358191076d03c62f1867906d61dbc1de8290801b01ac1c0800d01e2017c2138a7a81e301ec1c0800d07fa2baa054c4d7013b04dc08881270dea1dbc2de809d082a0ef400a8cc309162ca204ec137070200340888ab9024e01ac37a876f0b7a130c1de8485002a037c12f8b2901522e2404e8223030632fa054c101015203c2088c1270b7a005437a8137070200340ac824f058204442de8015178a2bfc0cec05f07f9056609385bd002a04dc1c0800d14f6017c1fe80f715d504de16b8127066e1bd43b785bd082a0ef400a813702b2117429f41378702049c26180df05ae1bd420a8337026e152c0814137824e1dbc1de836b062e133c2de801504be09f433c8137038e2d5a0bfc10108d9056637a84150ede0ef42de80151656017c30c8bdf00d60dac1c084c3062e12a406f8b8b087a05fc0ac4137824e16f400a86f507020034088801500d60e040068bc3026e2eec0ce805f03ca078430c8b6304ce04a41418213008d0cde09384cf058212fc19e8da719710c5e031801b0bc619e414842d7870200342678ab505ae133c0938381001a097c13e868b0dea10540818ae485af133c1c0800d156a0b06093838101ed0a461c28393033d049e21f8127055d06a615f851482d30e04006816882e7110423a4169836a08ac335845904e205cc0b8817f02d2037a093c381001a0e8412786bb024d04de57c8afd0f7e2c02088c1b5045619ac22c811102e5044e16087268203006c36e40f7897e0cf419b8d9108761272054c64f015103c602f801b05aa112c2f040d7836a08ac0bf81728087035c05380430b45029e3a4824d01e2035c08080df01ee038462a855300f600a46678441043a0dd43e28415077a1a1c0898063165a029c5c640f781ae03c407b805f043a1f1420a83bd18aa01ec29f8cce81ef0cf43988b2c81e31d2406b81a90266321a074c06300be2bc206bc24d01a71d2400680d30d3a003406980d719fa08741ba842517d209d43e181d10fe633ea06bc4d701a703dc006c749001901f66a68290801b093418b813700fa0d740068549069e0d8c069805f168203c410e844104be09d420a88430825034e10e87c5082a10941de853f0f822fba006c33d0e62003431f82d7043a0dd43e2842301d2034c06b436398da111c1fb435d887e01f218bc07d00f609341cd410b811207ea05ec2cd043e05440c588d7021616ac05e4137820204da03ec04300fa06a416b833d1b22328c10e83750f8a105421283bd0a7e018c02f8b811642034c39841a980860aba0b0c6631945010e0218133843a0b6c2ae83d680fb040419e805702ce0d7423d888300ae3034590831700be07fc12f81a90c7618e42fe8d4d0c9a01f41c3825902c210f409943178dce312209bc24d01bd04063a48589198e0dfc18b858907520cf46c88cff026e09d41b18100875316241d4837f8b1203de67d8c99079e10a42374043808603da18bc589077e0c5a09bc13717d1)))) (q (q (ReplayFast.packedGroup 6 0x1a40368ac504360ef40898b35011e333a03bc009011601dc05e8bb5037e02745cf81cb01a502f605e80d301b6072c2a08b9b082a040c17a858f0d15036e00683c881a702cc5d040bd81662e9204bcd67012d01de03b8b9f009b0104190836b0dea098c37783e1009a155418c40b78dea1bbc2aa83e080ef0cf403b84cf174608045d04097857e11143e580bd04b5022e05b80d30116002404b8acb1a1605cc67c4097811602dc0698009012e036c32084cf19fa04341348cfa81b7006c1658cfe812f06fc5648ad1013a018c2208549012e1a3205bc0b700b304cc10e816703ce0b6c1ba87ad05de042402c84ef0762094a05bc08b001202dc6858acb00d201b410d82b3077a044c59d80d101d6309a05ec1e1028102de05e84cf00da01a4159833d08da036c06880b700c2120461540b78d9202da06dc33d167e080459e40d180d2089411480db00d902f603683bd00d2086c08984cf016f0cf456782011599014600d8050815f086c12740978152041c567408b816601de19084bf06d61bd43b78263008209441ed843308561554090405180d20b5c036403585c60252018c6291a9a177c0a080af11c500660088b76801300c400c80350012015c6c880d6806b006401880b704ed00660188019198a19ec0188cd7003300c405b8b8d0876006402180350a66041c0868227017a037c10f8151059a08a41128297008e050c2dc40358876006401a80df043e05441668229044a01dc3ff8267027e0a5c2bb805105da08ec0c0804b0b2a12cc3e94077859a087c03b8d7507fe1dec17b864704aa128a01ac043006a006c310403580c204ac021808b0bc6105433c8d7506b60ce41b88035012e04da05ec0610bc6337c33c8097908e3322045c0610bc61a2c32f8cde80ef0ccc0af81150a4a10ac253825480331e6c03b8b9300321ada03bc79b011601dc00cc0d10ac2025c00c40778f5601b4034864700ee11a420b8be680ef01a4112812d00d900c6018800900ae01dc287808580d6066203bc03100ee002402b8d910f2a1e2a03bc00900ae3644006806b079e002402b8d9100d208a40b285af00da089409680e3031a11aa018c03101f202dc0cc4031806202dc018807701a201a411282290f3601b400c81d9012e04ec023827b0f3e0b4a03bc031016e00c40d6803101a601dc21d8247159901de19e806100d2002c06f82250032054416681d9010a04fc0ab82e902b9019e3ed8076806300c419d84bf1b2219ec3c540318062019c0458b99158e308c03086c908d9019e0188b9919da05fc56340318062019c1d88b3680cf00c45cc8ced166e097c0ec87310bca0b6467883cd0dc900c601887ab19e500c60338cf30a622e64676825f01e6037c10f815104520b6467880bd079a027c0188213076a33bc1cb889e81e7097c67680f30a6e33ba096c267027e0f0c1bd82c3093604b20f9c4d503af134469b41d5826a171205dc41b0d5501462268051017507360088c5a838f004463c41a989a21354684419f889e071a0ccc01118cd06260088c84830709c43d24171968a133c5a4416995aa133c56c404f809e33c206bc0d709a21cb2082c1890209035e06b8cd4829b065c07c413799c2106c5f2413589aa1ec2088c419078103e60088c7081ef0b4427740d789aa33a2027c4cf19e9013625f8183007b129c2b9837904a10046008803d009e010c224804d1892010c068c3d7043a1eac09a82da809f065c631804d8e9200f601e8011009e00f4026803d0022013c01e8011016e0f7c2e440b787be03da026c04d070202ce25f86f50ede12141b383e8809b00f4008804d009f10ec634404d802200f4027804c814b007c0148a88809f0e0421d86ef0986088c29984a503ae087c0a888c70a560752026c3a7058100f6008819718ae0a4c0cb8aa30fde2dcc01e8c03050a1edc637403d98c6087c10d82cd02560cec01e8c6f00c60f3442285d9087a180405b817102be015c3c28d910c3231d201ec455046500ee185835f06ee00f40e880d08073173c6b4401180221694008803b17fe013405280430b0201a40368b6f04360ef414d8bcb009e18f2008c04d014a00ec06b801104fa07cc01c81cc802302cc07c80d7009a0294021803b00d201b410d83bd00220afc22284cf16e21894635804f179903e602680a5002231b206bc04d033e0292059c04d014a00ec059403980860c840cc808f0706235c01c82190b6d02ce6008011867a0042052c04d007602cc0528c6105162dbc5ff8c59088a315462e84c91ad62c3c16f826317950296059804d007602943f080df0222037c06b826101d62a7455286050cf20b7206bc0df01ae03ac55281a9079a03e413540d781be2dd4032868d035208f406b8b7a82232ab45be828518fd0296059804d0076053411780a502222a84075826082230afc2678b710f9a09ac075c061057e111400d85df0bba193c31380ea81af013c5ac40a580760134059814d045e023c052811101ae0eea088c0a5022205a2052c08f099e0cf409b823d014a006c135caab009e2a22052cb79014a2dea09bc2bf088a044409b806f163108be01d804d016630045498b65003608bc0f98bfd03fa0884135838d077a093c0478b0884d70e4c1d180a3161108be00d806900da023c10d83bd049e2c220a6cc6d07020c5c3cb40d78036007c5b640b3809a) (q (ReplayFast.packedGroup 6 0x1860518061015a015c1f240a380c2036c0df84c10b02093407481fd0e1603ac6838acd1742088405980a281d7134c5a940e983ee07e417e8231048604c206dc4d905e5035e194809b83da04e41bc84f280c312b403084c1015901862698d0709b2135c19d84cd00c236443858d2280c3018438584d9168e346c69283230e92007c56b4061841e026c360806105560ee413640af8e9202ba069c00f0141034600f830e819b136426985bd19a9032600f8adc815f2af4597801f015d03162c0871c80ef0da46d1402d805a01da05fc02d116902f654888b9153102be66d8cd306463342053c42502f60dc401b409f873a0c5204ec79f0f9e0e32048cb3b1a160c8c68040898112011c0c28090812f0a641a280cc8123031405f84030325022e0d5810a810319dc14a407d892e067a03bc01f15b500fe01f81f680db017c3584025804a01b2033c2230bae019a036c02d08a1018e266841c80c3005c18f400d8342003202ec1af0011013e1c080a6809b0e9c00440278012009c022c011189d009e013819900de1b6a013c4d31901008e2628015075e0d3200cc4830319002600481970012008c1f980190012008c2834019804600640048045004e134427e805b16760a7c0d4809f096101160118009004e02f403084e680471d2400cc0230032141c004402380460064004806f0ec5008e00484e30033006400483f30012011400c804d0cf6008c26a84d1069e1bac5e08159054211045b082710221013600c8045001213445da833f04020a7200cc009009e0024022804d003204d402e805b09a22d3467c809102f901761f7864f03060a8200cc0450012006402d833f0402134426a8b5506923422026c009008a0134031805d00b6087c114822509a204d45a6810d03b2011a02ec15103fa0d3c1f7863b034a074402e80fb03a9018e3d5804480bb0bc40c5404f804e0b2a022c00904e600241e5804d0676011400a88b900120174027852700fa0fd2027c02702a207f42008526808b0134004805d009e01dc0368063004e084c0228527078e135403e81d70502020410d8229049e011c3ff8b06810307ec0e482c703ca020203ec4d1083203d469c4063804e34ac0318d3480ef009c56f8ae900c7018c1e38476809f0cec0278077046a07ca03bc02700da34ac5a883c7015e087a036c0770ab20e5c293405d80120f2c004827300120d3c026805d013201b42688d3080db013c036811b00ef13445a9406d804201a602d81ff092101762e683a3031d016602d852280a30d44343404d809a014407e800880a3014402682a500110146026800900a20e943ad405180a20024026833f04021d8a028c009009a138a027c4d115c50136004804d00a20be4004804f001213443578349173d01460318061019a0d3c19f84d108c2080461f404d80320132027c4d104f1013627e802100471344543401984be009c03b4009804603e401181cd00a2008c00480190022013c63c4019809a01a403682b301a2008c00c806d077a01a410d805d00b200440758c0680cf0b84025405d804600240c4405994fa2a9c5498445057e1894267826a809b0134028c05900850136011801100120134027cc8516ee05cc553404d8046004463c8b77154e014458b4023809e01340118009171e336c02e8cd10882019c55e8cd503c62f8c0f88cc480bb0134011833f19ae080406b404f809a008c0048cdb009e334402e8b8f157a019e3208cd4809f306c0278abd00bb1d24662404f99b611145c780610036000c2fb8cc506922cbc064816300ce017201dc6270c9a025a011c04d00462e645d584cf0dde2eb42978bae8063053c6904023809e0134045802301e2018c22080e908e20afc018402381160134011825f088205fc56a807d05b9008e0458023009e01340048ad3003603ac01d809119d900ee5698d1319da097c01d864f04ae124c0ea403b8bea005419d8d5903aa1dfc08f803a8117008c027804d0012345c0458adb001201340278d1704be11c416c8d211a9a1b7c1e6884717ea037c31f86e5053e1792045c06304be006c3618d2504e2348426782a11a4d008e027804d0012022c04e80db0256034c109802281e31d24676402381a603a45a1847100b6177c011821517e1034e06980e9888211c46a686df05ba1dd41048cf081a7034c1f6869681b7037c3718061057e0f6432786291a9a177c6b4814106ae2d0a04ec08b009e01342368d4d013a2b4c22082dd15a9034e5a181ff1a1d027600d85df0202073a045c04f009a00245a5809d01162b6a04ecd1704be04043278259056e34841e687a10225013e069809d009a0d2402740d3813a01341a48cf2813b027402680d30e92013e19f8201009d034e04e804d0e9233ca04ec04d013a0cfc069820102e1034e0268b46817b097c03b409d809a0272059c3930d32044a04ec05b067e0274100846d0d9205a204ec46d0d922b5a045c74919ed01de2ef8d450c9e2052026c07701162e3403b808b001201345c88b970dea1dbc1f18415077a03a429f404d809a2e32045c08b017a010c03b80b3013902f605e805900ee023c034806d04360ef415980d11992306414d8be1099e041c66640bd80b201dc004804d157601b41de80690436044c596409d998e05cc55d408b80ee00240458ce30086018c562801b199e03c4671408b80b2) (ReplayFast.packedGroup 6 0x19410b401f808600940cc807b003e01945648cff03a6091200fc04300f6012c3fd868d0c9e007c1ec8ad0809701ec5648cff04be0afc0684039803600940cc81c31991006e01f807f020203840028c0d003631240508c9b0072328c1e282ae807f016400d805900fe00fc1fd80050096016403f8055022a00fc02b820500421d242034055807e065c02c803f00fe01f403883fb00ae028c002866d010607bc1be805480e300fc03f8059000a040402b83fb00e601c4105820701360c7407880810462045c08c81fb091a054a04dc0470cb6022408c82ff061207ea044c12908720f5203ec03f00fe01f4210810100ae02b400280a100e601c433680ed0416081c43d808901e2020408c818701ad020602b800501f621c203ec059007e01fc03183fa80b3136401f404b807e136401f807f0d7100fe03f810101c2161c03f803f0422325a01fc07f00ae00140408127015e009464480710cda07f4106820701da0e4c1cf8b231a8201642fd862702d632bc059807d007e012c6c0809a816719b41cf80ed00e2081c1058025000a00240bb83650096113c35080470166046a057c07f029a00f40a680b5010204c422280ae8263112439e40af81020afc02b83d90c9e18a46b58d690b81020603f8081023a0452040c0810262053402b8005040a007c057800500ae070c102413180fe04c2040c07f00ae001401281151912028465380810c9e04dc0de825d0efa096209bc02503fa083459183971a8217fc14a40e982f203a209ac1790721043e10583908203043c09a81370202001403580c106a504de0268bc8826b006c087c4d909a62fcc0358101821e01fe080804c807300e405b8114807304cc6248c870236132c01c845304ba01fa01cc2bf088a2c8444180388267008c64340b78266312405b8c8682670924650833f0ba2327a07dc0e5054d02760bc84c101fa077c04e80fb03be13b439182a9011902066a68081192d04c600d8c4a808b006c022412f892a05ba05fc2a909d900ae05f802b0e6504b63a78cae81b71c7406d412b89a22c92090c1470cd9046e39d8cab193e006c3858c50822b045400d8c4c822b326400b8cb109a216f4652410b82161cc2088c42d0f0100660ae801902ad042e25a80ad0222042c19e8113807a0432088c33b067a0842086c1971895042e25a8303009904262bb8174820f131c07e4009970200245c2806f047d040600280c080130404004826e820300945c38331174103f60ef8179041e03ee0fc886701ca06da07cc4c1001103d60ed87ed036d03ce11581f681e30ab415881ba81db129c24c83290cd901760ee83b30656003c0dd805d054608ac0e440eb9676016c5cf40e9811a0b0c0d1409181220cf403d802509a61b6c21a8c668177017c58b406789ae1ad403787a880b301c433681fd0726142a00dc1a1009a006c011803d00b232342148c9080b3008c05d8c8b01d22c7c02f8c87003600f402c8aaf03420e5c2ac8b7f00ce0ff464a40e98046321c1f1803c8177008c643801b007a010404740598e92321a01ec023006f323c2688c88804700dc00d8059016e010c01e8429025e008c6598cc1156e2c9c220805f0d1a00744178bda816f00dc00d80590852010464f4059803600dc02c80b7086202ea033c33d1b220f140338d8d06860d6435380df059a087c2268736817701bc6598cc107c60ff402f8b26816f016400d8037011f0c8405b4059806e006c0d08c9f05ea09a42b884bd05560cb4167403d803600dc19e8201193d00de01e803719620cfc02c801a807b00dc00d84d1194a0cfc1008caa806f00f400d80370a661bbc64e403d803600dc26885330dde325a01bc01b011e006c01e8037003602ec2688bd7195632bc65381c515660074191817d164502ee2108c96806f00dc00d808f993a0cec02cc201197100de00d8037007b134464b833b0e7e32aa01bc08f070215240d084d1195e325c25f803d017618ec32786c500b219d46b38103082a1d245598641170600dc1ec80de80b311042688059070e0e24290858304be080a05dc44113e627dc0778d4d0d12040c02c838707120e54076408f89a2329a00dc1a1009a1af400d81a1009a03a4006856a80b303bc02f806516461ddc0c8401b8342013435e81a1009a03a400d8cbb193a11b430d82630e922f6418080bb1569006e0d0804d01d203c407584cf196e097c2c08749011e2e2400d8059165103c607480410342013464e80eb8342013415a40e98342013406dc0db1952135465d40db89a21c1a00dcb8900362ae205ec3dd0f8a1dbc56540af8e922af2048c07b00c30534012c025087e1c2c38e8025804a0184265869e804b009438584d319f200940308091015e1c2c21f409180c21044269802500860cf403084cb0e16369c565801f0121009603084cb015a009410840af899614bc41580a080630b341f38334805b082c0674025802e028426c8773023a1364057833b00c2132c3a4802d004a02f402f83970646178c33c8da700622ec205ec33b15ea29dc26b8b49168a1c7c3208b4a805b005c03088690676132c2e083970116036c00f8029005a02f422082bf007300e414a40db86461cf2045c03f040e0af40dc403f807e082c045403f807e06f2059c1eb0ff102be27a833b00c2132c26c8da7015d028e0f4800f03ee07e42e9819b0379))) (q (ReplayFast.packedGroup 6 0xc0308000800700040068003000e0efa001c00109a600940038c79000e0004269804301920024001863709a6032c56e40098002135c26980250e920dac00486f50f1a34bc20a842517ee2b7463c827507a50026000801700b6002401280270e92135c2698019003601bc5fb8add028a107a00dc4d717f20eac5704019905e0f8c5a740178002135c2698017105e098c697401780020094013825f0e920024012802716be107c542400d8002005c006807b009e134c00c8acb04be107c5f5840f1a0d0066006806f00f6019c41784d3004a007c1fe805f048204f420f8b04802f134c01280910026319c1f180bb07f9004e0128c84801f001c08e400b82aa0002003c0070012002c0008581067e1364269873f1a39002e00480c5000100260038009001610a4000804108b5002e00080070012010421f400980021c7400380010892103404c8210800f0014003800900020cfc005820108c9002e00084d319ce0026004833f00160804047845b0001002e0008025004e134c26b825f034e06fc1a58d3300d20edc1a4843e801300142c0800780020cfc26b800704020bca003c6e10001001626c80018002006400540018002002c00d80fd0042002c00b801300520ed4000800f003605e400381df10b2219c004801d036a06541fc808704e203a409a803701b2048c0a4825d05ce001405c87e3004600ac663843717d100ae0158397110a10dc581402b973a34143208d008047219439c80330f110086000800b001e005c00d802915922b2c0ef8009003a06d41fc80e9150202a41888ad0803b000400d800b03be00240ca80010016219c005800103be041c00d8179051a008407b801d0a59002600480f480430004005817903be00b409f401d894e102c084401b80020e9c07c401981820002005c04d0001001e000804d000200a40bc80070032006c1d383b3001600c404b820d002600d41b0401b815a000400380290472025a00cc007000200a4074831d03b6002c448805d012e03cc11581c904fe030c125849908060412005c001064a001c0bc8029074e0ecc04b820d0026025406e8372800f000400382cd00921d2c0748325063a087c032804b000a04bc15c4007800205e408381df09822244003820b0e460024023822903920c1403240098982014c15487b302e9001e00081df036a130408381790052052400388670d9e06c407282a3008e033c1738055000a00f40c083f901ee231c2508456800f08a40fa4001808a0004210800a8003046c208800b00520454000805f0255000608d800b0676006400083f1099600a408a85e30cf219b43018393080a0b14440801b00450006005834f0592002c0148115074a002408d8045099600040118531003a001c045831d064a175413287f90366150a00ec0010046046c33180448003002c1a78039003a00040148115001600842bc80b9007e2a545578ab5005600ec33a80c6807f00a408a84410e92016402b80d3076a00fc37440218016008400ec00b005204540558029022a002c22080510bc1002e022801d0676005c005401980420164005801715610016002801880cb00142044063800a363201dc0050075016600286e680af00140854055800a055a005c005001500f6002815c805300f4014405383b602fa025c32504fe024a01ec09d009900a60028045005202da00ec01d192d008e0118ca280530cfc0144039809a044a01bc207021d00c6046804c80570d3c015402f804a0292011c023025900a600b800a80471c2c022401f800a064200ec0b7000a045400e8bd5003e321c0218023189200a421e8443045a00c46064029800a2ac4590805f067a11d400482af0296029c1de8c0d046e19d408d803b02c1007e002833d0016004c0998198803b00140218ab1003a321c08a833d004631243ef8b2100be1a3411686630235006e16680ad0a620d1c2cc4005805201fc08d864500fe00a408d8005007a16f4014807f006e006c0778055005e014c43480890096047c00f828f02da0444656401f803603bc01e800510d2038c2de807f00ae00e400f841500ee0e641978079091209c414486ab05f618540ad85f102420aea025c01b007a01540298005009616f4014807f00ae106403a8103022a0d3409381250c1a036a029c053000a00f42de802900fe043202ac053000a00f42de802900fe0434002803d0b7a00a403f8063080e2aca025c07f000a00f42de8029025900f603f8421005201fc00d8c97007a328c025804319322ac400e8053189202c464d83231642104464f4053805201fc0118036809700a403f80b6807b0f14014807f055d00a626c8025006e006c13a803d00960154014825f0d861f0c34b81d103fa0844269801b01de038c01e8057000a016405e843f159603ac2b0821d0f8a0dd4029809f01aa0b9407384ee80b3010c5654055806e097c20f801a80970214631403d804a00142de814d006e006c26c80050b7a097c20f84d30e922b5201bc03709a6332401b8005019900de01b807f000a321c62385bd007900de03f8005004a321c2de8036807f220c64d40398a5e006c0778005060d007e035801b01de015c002852f0ae203fc03b8566803700fc00285bd0036009401f810101c2066400f858109a611cc5cf8c2700721a8a00fc025033201ec070804301be1f8c00f8cc71576) (q (ReplayFast.packedGroup 2 0x1c0048063038e20bc00a8091005e2c5c0368012801b0004012839a800b0004012800d000a000c62f807b19d6001c670800900c600540ce8b32801b10fc00040098002000c05a400589ae0002001c0050002000c00740058002002400184d3000a097c006805f168a007c108400d801200040d381c08013) (ReplayFast.packedGroup 1 0x3001600240038001000a01bc0018cde80030004006807b001e0674033400f800a000c031801500de2cc2006c0050002009400687490022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23183 : (runProg 6 (evenMask 217) (s23183,get4 s23183 0) p23183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h41 h42 h50 h51 h57 h67 h69 h74 h85 h89 h105 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u106 := (R u42 Z2136 42)
  have u44 := (R u42 (R u41 (R u10 Z2140 10) 41) 42)
  have u46 := (R u42 (R u41 (R u10 Z2143 10) 41) 42)
  have u34 := (R u42 (R u41 (R u10 Z2145 10) 41) 42)
  have u58 := (R u42 (R u41 (R u10 Z2146 10) 41) 42)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s23183 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5183,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1116 u21 21),(R Z6438 u58 58),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2064 112),(R Z7401 u34 34),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3384⟩,⟨⟨Z288,Z5501,Z288,Z288⟩,⟨Z1395,(R Z6738 u34 34),Z1395,Z1395⟩,⟨(R u112 Z2430 112),(R (R Z7561 u58 58) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3697⟩,⟨⟨Z539,Z5859,Z539,Z539⟩,⟨(R u96 Z1602 96),Z6900,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2771,(R (R Z7759 u34 34) u119 119),Z2771,Z2771⟩,Z4746⟩,⟨⟨Z763,Z6162,Z763,Z763⟩,⟨Z1871,(R Z7097 u34 34),Z1871,Z1871⟩,Z3121,Z4996⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5231,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z6534 u34 34),Z1167,Z1167⟩,⟨Z2224,(R Z7443 u89 89),Z2224,Z2224⟩,Z3436⟩,⟨⟨Z305,Z5623,Z305,Z305⟩,⟨(R u32 Z1432 32),(R Z6796 u34 34),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2478 112),(R Z7595 u34 34),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3823⟩,⟨⟨(R Z590 u44 44),Z5968,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1646 96),(R Z6961 u34 34),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 Z2804 51),(R Z7793 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z4787⟩,⟨⟨Z883,(R Z6280 u119 119),Z883,Z883⟩,⟨Z1956,(R (R Z7134 u34 34) u58 58),Z1956,Z1956⟩,(R (R Z3181 u46 46) u58 58),Z5057⟩⟩,⟨⟨⟨Z180,Z5281,Z180,Z180⟩,⟨(R u96 Z1229 96),(R Z6586 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u41 Z2312 41),(R Z7484 u119 119),(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3515⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5712,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u85 Z1500 85),(R (R Z6836 u58 58) u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7631 u58 58),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3868⟩,⟨⟨(R Z644 u9 9),Z6042,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1751,(R Z7000 u34 34),Z1751,Z1751⟩,(R Z2995 u106 106),Z4882⟩,⟨⟨(R u51 Z945 51),Z6320,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1981,(R Z7169 u119 119),Z1981,Z1981⟩,(R Z3261 u119 119),Z5083⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5362,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u10 Z1324 10),Z6686,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2376 112),(R Z7521 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3619⟩,⟨⟨(R u65 Z443 65),Z5794,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1547 96),Z6861,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 Z2670 116),(R Z7710 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z4220⟩,⟨⟨Z671,Z6100,Z671,Z671⟩,⟨Z1825,(R Z7064 u119 119),Z1825,Z1825⟩,Z3044,Z4924⟩,⟨⟨(R u116 Z1022 116),(R Z6386 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2021,(R (R Z7343 u34 34) u89 89),Z2021,Z2021⟩,Z3326,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5189,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1125 85),Z6448,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u112 Z2071 112),Z7409,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3394⟩,⟨⟨Z292,Z5519,Z292,Z292⟩,⟨(R Z1407 u89 89),Z6765,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2434 112),(R Z7579 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3704⟩,⟨⟨Z548,Z5865,Z548,Z548⟩,⟨(R u96 Z1606 96),Z6932,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2777,(R (R Z7764 u34 34) u119 119),Z2777,Z2777⟩,Z4751⟩,⟨⟨Z773,Z6238,Z773,Z773⟩,⟨(R (R Z1897 u33 33) u53 53),Z7105,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3135,Z5024⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5249,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1185 85),(R Z6552 u34 34),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2237 u105 105),(R (R Z7450 u34 34) u58 58),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3447⟩,⟨⟨Z314,Z5652,Z314,Z314⟩,⟨(R u96 Z1446 96),(R Z6803 u58 58),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2482 112),(R Z7601 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3829⟩,⟨⟨(R Z617 u74 74),(R Z5992 u34 34),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1650 96),Z6969,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2878 116),(R Z7808 u119 119),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4825⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6288,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1960,Z7140,Z1960,Z1960⟩,Z3190,Z5061⟩⟩,⟨⟨⟨Z184,Z5288,Z184,Z184⟩,⟨(R u96 Z1238 96),Z6594,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2329,(R Z7491 u34 34),Z2329,Z2329⟩,Z3553⟩,⟨⟨Z354,Z5726,Z354,Z354⟩,⟨(R u85 Z1507 85),(R Z6840 u34 34),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u113 Z2556 113),(R (R (R Z7693 u34 34) u89 89) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3874⟩,⟨⟨Z650,Z6050,Z650,Z650⟩,⟨Z1761,Z7007,Z1761,Z1761⟩,Z2999,Z4900⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6336 u119 119),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1991,Z7307,Z1991,Z1991⟩,(R u48 (R u32 Z3280 32) 48),Z5097⟩⟩,⟨⟨⟨Z249,Z5417,Z249,Z249⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6696 u119 119),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2389 112),(R (R Z7528 u34 34) u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3654⟩,⟨⟨(R u42 (R u10 Z475 10) 42),Z5811,(R u42 (R u10 Z475 10) 42),(R u42 (R u10 Z475 10) 42)⟩,⟨(R u96 Z1558 96),(R Z6882 u58 58),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u116 Z2674 116),(R (R Z7728 u89 89) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4604⟩,⟨⟨Z707,Z6114,Z707,Z707⟩,⟨Z1846,Z7073,Z1846,Z1846⟩,(R Z3050 u115 115),Z4940⟩,⟨⟨Z1027,Z6400,Z1027,Z1027⟩,⟨(R Z2027 u119 119),(R Z7354 u34 34),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3333,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1129 85),(R Z6502 u89 89),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u42 (R u41 Z2084 41) 42),Z7415,(R u42 (R u41 Z2084 41) 42),(R u42 (R u41 Z2084 41) 42)⟩,Z3412⟩,⟨⟨(R Z296 u69 69),Z5562,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1411,Z6770,Z1411,Z1411⟩,⟨(R u48 Z2468 48),(R (R Z7585 u58 58) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3758⟩,⟨⟨Z557,Z5872,Z557,Z557⟩,⟨(R u32 Z1629 32),(R Z6949 u34 34),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2782 u117 117),(R Z7772 u119 119),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z4767⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6252 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7120 u89 89),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3150,Z5031⟩⟩,⟨⟨⟨Z146,Z5257,Z146,Z146⟩,⟨(R Z1199 u119 119),(R (R Z6560 u34 34) u58 58),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2273 112),(R Z7457 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3460⟩,⟨⟨Z320,Z5679,Z320,Z320⟩,⟨(R u96 Z1456 96),(R Z6808 u34 34),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2487 112),(R Z7608 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3854⟩,⟨⟨Z627,(R Z6018 u58 58),Z627,Z627⟩,⟨(R u96 Z1654 96),(R (R Z6989 u58 58) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2924 113),(R (R Z7843 u58 58) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4848⟩,⟨⟨Z923,Z6296,Z923,Z923⟩,⟨Z1971,Z7144,Z1971,Z1971⟩,Z3210,Z5065⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5304,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),(R Z6614 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2336,(R Z7498 u58 58),Z2336,Z2336⟩,Z3561⟩,⟨⟨Z379,Z5745,Z379,Z379⟩,⟨(R u32 Z1520 32),(R Z6847 u34 34),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7697 u89 89),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3878⟩,⟨⟨Z657,Z6066,Z657,Z657⟩,⟨(R u51 Z1782 51),(R Z7028 u58 58),(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z3009,Z4906⟩,⟨⟨Z989,Z6344,Z989,Z989⟩,⟨Z1997,Z7312,Z1997,Z1997⟩,(R u112 (R u96 Z3306 96) 112),Z5110⟩⟩,⟨⟨⟨Z262,Z5459,Z262,Z262⟩,⟨Z1360,(R Z6708 u58 58),Z1360,Z1360⟩,⟨(R u48 Z2404 48),(R Z7535 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3661⟩,⟨⟨Z518,Z5823,Z518,Z518⟩,⟨(R u32 Z1575 32),(R Z6890 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7737 u34 34) u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z4648⟩,⟨⟨Z724,(R Z6132 u34 34),Z724,Z724⟩,⟨(R u116 Z1852 116),(R Z7085 u34 34),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z3080 116),Z4973⟩,⟨⟨Z1036,(R Z6412 u34 34),Z1036,Z1036⟩,⟨(R u48 Z2039 48),Z7362,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3351,Z5152⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5217,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1147,(R Z6526 u89 89),Z1147,Z1147⟩,⟨(R u41 Z2204 41),(R (R Z7434 u34 34) u89 89),(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3427⟩,⟨⟨Z300,Z5586,Z300,Z300⟩,⟨(R u32 Z1425 32),Z6784,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2474 112),(R Z7589 u34 34),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3762⟩,⟨⟨(R Z563 u67 67),Z5950,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1642 32),(R Z6956 u58 58),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 Z2792 51),(R Z7787 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z4776⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6260,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1948 u46 46),(R Z7128 u34 34),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3156 u117 117),Z5053⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5266,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u32 Z1216 32),(R Z6568 u34 34),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2286 112),(R Z7464 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3493⟩,⟨⟨Z335,Z5697,Z335,Z335⟩,⟨Z1476,Z6816,Z1476,Z1476⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7627 u58 58) u119 119),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3862⟩,⟨⟨Z634,Z6028,Z634,Z634⟩,⟨(R u96 Z1658 96),(R Z6993 u34 34),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2983,(R (R Z7850 u58 58) u119 119),Z2983,Z2983⟩,Z4871⟩,⟨⟨(R Z932 u81 81),(R Z6310 u34 34),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1975,Z7150,Z1975,Z1975⟩,Z3236,Z5070⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5309,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6626,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2343 u105 105),(R Z7514 u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3615⟩,⟨⟨Z400,Z5760,Z400,Z400⟩,⟨(R u32 Z1532 32),Z6854,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7703 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3885⟩,⟨⟨(R Z666 u69 69),(R Z6090 u58 58),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7054,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3031,Z4916⟩,⟨⟨Z1016,Z6352,Z1016,Z1016⟩,⟨Z2010,(R Z7328 u119 119),Z2010,Z2010⟩,Z3319,Z5127⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5479,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1376,(R Z6727 u119 119),Z1376,Z1376⟩,⟨(R u48 Z2410 48),(R Z7542 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3670⟩,⟨⟨Z529,Z5830,Z529,Z529⟩,⟨(R u32 Z1582 32),Z6896,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2749,(R (R Z7744 u34 34) u119 119),Z2749,Z2749⟩,Z4732⟩,⟨⟨Z738,(R Z6154 u119 119),Z738,Z738⟩,⟨(R u116 Z1858 116),(R Z7092 u58 58),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3105,Z4986⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6418,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),Z7375,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3375,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5184,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R Z1119 u21 21),(R Z6440 u58 58),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2065 112),Z7402,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3385⟩,⟨⟨Z289,Z5505,Z289,Z289⟩,⟨Z1403,Z6739,Z1403,Z1403⟩,⟨(R u112 Z2431 112),(R Z7562 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3699⟩,⟨⟨Z541,Z5860,Z541,Z541⟩,⟨(R u96 Z1603 96),(R Z6922 u34 34),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2774,(R (R Z7760 u34 34) u58 58),Z2774,Z2774⟩,Z4747⟩,⟨⟨Z765,Z6166,Z765,Z765⟩,⟨(R Z1893 u33 33),Z7098,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R (R Z3126 u53 53) u57 57),Z4997⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5235,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u21 21),(R Z6536 u34 34),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2232,(R Z7444 u34 34),Z2232,Z2232⟩,Z3437⟩,⟨⟨Z308,Z5624,Z308,Z308⟩,⟨(R u96 Z1440 96),Z6797,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2479 112),(R Z7596 u34 34),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3826⟩,⟨⟨(R Z612 u74 74),Z5978,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1647 96),Z6962,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2864,(R Z7794 u58 58),Z2864,Z2864⟩,Z4812⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6282 u58 58),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1957,(R Z7135 u34 34),Z1957,Z1957⟩,(R Z3182 u46 46),Z5058⟩⟩,⟨⟨⟨Z181,Z5284,Z181,Z181⟩,⟨(R u96 Z1232 96),(R Z6588 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u41 Z2313 41),(R Z7485 u119 119),(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3528⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5720,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u85 Z1501 85),(R Z6837 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u113 Z2553 113),Z7632,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3869⟩,⟨⟨Z645,Z6044,Z645,Z645⟩,⟨Z1754,Z7001,Z1754,Z1754⟩,(R Z2996 u106 106),Z4889⟩,⟨⟨(R u51 Z946 51),Z6330,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1988,(R Z7171 u58 58),Z1988,Z1988⟩,(R Z3262 u119 119),Z5091⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5368,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1329 u58 58),Z6688,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u112 Z2377 112),(R Z7522 u34 34),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3620⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5807,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1548 96),(R (R Z6878 u58 58) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 Z2671 116),(R Z7711 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4236⟩,⟨⟨(R u10 Z676 10),Z6106,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7067,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R Z3046 u115 115),Z4926⟩,⟨⟨Z1023,(R Z6390 u58 58),Z1023,Z1023⟩,⟨(R Z2024 u119 119),(R Z7344 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3327,Z5139⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z5191,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u85 Z1126 85),(R (R Z6494 u34 34) u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2073 112),Z7410,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3395⟩,⟨⟨Z293,Z5520,Z293,Z293⟩,⟨(R Z1408 u89 89),Z6766,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2435 112),(R Z7580 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3706⟩,⟨⟨Z550,Z5868,Z550,Z550⟩,⟨(R u96 Z1607 96),(R Z6935 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2778,(R (R Z7765 u34 34) u119 119),Z2778,Z2778⟩,Z4755⟩,⟨⟨Z774,Z6240,Z774,Z774⟩,⟨Z1899,Z7106,Z1899,Z1899⟩,Z3137,Z5025⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5250,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1186 85),(R (R Z6554 u34 34) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2238 u105 105),(R Z7451 u34 34),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3449⟩,⟨⟨Z315,Z5671,Z315,Z315⟩,⟨(R u96 Z1450 96),Z6804,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2483 112),(R Z7602 u58 58),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3830⟩,⟨⟨Z618,Z5994,Z618,Z618⟩,⟨(R u96 Z1651 96),Z6970,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2879 116),(R Z7809 u58 58),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4839⟩,⟨⟨Z920,Z6290,Z920,Z920⟩,⟨Z1967,(R Z7141 u119 119),Z1967,Z1967⟩,Z3191,Z5062⟩⟩,⟨⟨⟨Z185,Z5291,Z185,Z185⟩,⟨(R u96 Z1241 96),Z6596,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2330,Z7492,Z2330,Z2330⟩,Z3555⟩,⟨⟨Z374,Z5727,Z374,Z374⟩,⟨Z1508,(R (R Z6844 u34 34) u119 119),Z1508,Z1508⟩,⟨(R u113 Z2557 113),(R (R (R Z7694 u34 34) u58 58) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩,⟨⟨Z651,(R Z6058 u89 89),Z651,Z651⟩,⟨(R Z1762 u106 106),Z7008,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u51 Z3004 51),Z4901⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6338 u58 58),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1992,(R Z7309 u89 89),Z1992,Z1992⟩,(R u48 (R u32 Z3283 32) 48),Z5098⟩⟩,⟨⟨⟨Z250,Z5434,Z250,Z250⟩,⟨(R Z1355 u89 89),(R Z6700 u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2390 112),(R Z7529 u34 34),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3656⟩,⟨⟨(R u42 (R u10 Z478 10) 42),Z5813,(R u42 (R u10 Z478 10) 42),(R u42 (R u10 Z478 10) 42)⟩,⟨(R u96 Z1559 96),Z6883,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7732 u89 89),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z4620⟩,⟨⟨(R Z720 u74 74),Z6118,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u116 Z1847 116),(R Z7078 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3075 u44 44) u58 58),Z4946⟩,⟨⟨Z1029,(R Z6406 u89 89),Z1029,Z1029⟩,⟨(R Z2028 u119 119),(R (R Z7358 u34 34) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3335,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1130 85),(R (R Z6518 u89 89) u119 119),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z7419 u119 119),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3418⟩,⟨⟨(R Z297 u69 69),Z5565,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1412 u89 89),Z6779,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 (R (R Z2471 u44 44) u46 46) 48),(R Z7586 u89 89),(R u48 (R (R Z2471 u44 44) u46 46) 48),(R u48 (R (R Z2471 u44 44) u46 46) 48)⟩,Z3759⟩,⟨⟨(R Z559 u67 67),Z5879,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1632 32),Z6950,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2783 u117 117),(R Z7773 u58 58),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z4769⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6254 u34 34),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,(R (R Z7124 u89 89) u119 119),Z1924,Z1924⟩,(R Z3152 u117 117),Z5042⟩⟩,⟨⟨⟨Z158,Z5262,Z158,Z158⟩,⟨(R u32 Z1209 32),(R Z6562 u34 34),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2274 112),(R Z7458 u58 58),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3464⟩,⟨⟨Z322,Z5681,Z322,Z322⟩,⟨(R u96 Z1457 96),Z6809,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2508 113),(R Z7609 u58 58),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3859⟩,⟨⟨Z628,(R Z6020 u58 58),Z628,Z628⟩,⟨(R u96 Z1655 96),(R Z6990 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2930 113),(R Z7844 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4853⟩,⟨⟨Z926,Z6298,Z926,Z926⟩,⟨Z1972,Z7147,Z1972,Z1972⟩,Z3222,Z5067⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5305,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),(R Z6616 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2337,Z7500,Z2337,Z2337⟩,Z3564⟩,⟨⟨Z380,Z5746,Z380,Z380⟩,⟨(R u32 Z1521 32),Z6848,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7700 u89 89),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3879⟩,⟨⟨Z660,Z6070,Z660,Z660⟩,⟨(R Z1787 u33 33),(R (R Z7031 u58 58) u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z3026,Z4908⟩,⟨⟨Z992,Z6346,Z992,Z992⟩,⟨Z2001,Z7319,Z2001,Z2001⟩,(R u112 (R u96 Z3309 96) 112),Z5116⟩⟩,⟨⟨⟨Z263,Z5473,Z263,Z263⟩,⟨Z1371,Z6710,Z1371,Z1371⟩,⟨(R u48 Z2405 48),(R Z7536 u58 58),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3665⟩,⟨⟨Z519,Z5824,Z519,Z519⟩,⟨(R u32 Z1576 32),(R Z6891 u34 34),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7738 u34 34) u58 58),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z4696⟩,⟨⟨Z735,Z6134,Z735,Z735⟩,⟨Z1853,Z7086,Z1853,Z1853⟩,(R u116 Z3086 116),Z4979⟩,⟨⟨(R u85 Z1070 85),Z6413,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2044 48),(R Z7366 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3352,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5223,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z6528 u89 89),Z1148,Z1148⟩,⟨(R u41 Z2205 41),(R Z7435 u89 89),(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3428⟩,⟨⟨Z302,Z5592,Z302,Z302⟩,⟨(R u32 Z1426 32),(R Z6789 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2475 112),(R Z7592 u34 34),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3763⟩,⟨⟨(R Z564 u67 67),Z5951,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1643 96),Z6957,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2795,(R Z7788 u58 58),Z2795,Z2795⟩,Z4778⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6262,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1951,(R Z7129 u34 34),Z1951,Z1951⟩,(R Z3157 u117 117),Z5054⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5267,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1218 32),Z6570,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2287 112),(R Z7465 u58 58),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3495⟩,⟨⟨Z336,Z5704,Z336,Z336⟩,⟨Z1479,(R (R Z6829 u34 34) u89 89),Z1479,Z1479⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7628 u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3863⟩,⟨⟨(R Z639 u9 9),Z6030,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6997 u34 34) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2985,(R Z7851 u119 119),Z2985,Z2985⟩,Z4875⟩,⟨⟨(R Z933 u81 81),(R Z6312 u34 34),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1976,Z7166,Z1976,Z1976⟩,Z3253,Z5071⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5312,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6676 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2344 u105 105),(R (R Z7518 u89 89) u119 119),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3616⟩,⟨⟨Z403,Z5785,Z403,Z403⟩,⟨(R u32 Z1534 32),Z6855,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u116 Z2667 116),(R Z7704 u89 89),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3886⟩,⟨⟨(R Z668 u69 69),(R Z6092 u58 58),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7057 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3032,Z4919⟩,⟨⟨Z1017,(R Z6358 u89 89),Z1017,Z1017⟩,⟨Z2014,(R Z7329 u58 58),Z2014,Z2014⟩,Z3321,Z5132⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5480,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1380,Z6729,Z1380,Z1380⟩,⟨(R u48 Z2411 48),(R Z7543 u58 58),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3675⟩,⟨⟨Z531,Z5831,Z531,Z531⟩,⟨(R u96 Z1599 96),(R Z6897 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2750,(R (R Z7745 u34 34) u58 58),Z2750,Z2750⟩,Z4734⟩,⟨⟨Z739,(R Z6156 u119 119),Z739,Z739⟩,⟨Z1859,Z7093,Z1859,Z1859⟩,Z3108,Z4989⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6420,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),(R (R Z7392 u58 58) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3376,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5185,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,Z6444,Z1121,Z1121⟩,⟨(R u112 Z2067 112),Z7403,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3392⟩,⟨⟨Z290,Z5508,Z290,Z290⟩,⟨Z1404,Z6740,Z1404,Z1404⟩,⟨(R u112 Z2432 112),(R Z7563 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3701⟩,⟨⟨Z542,Z5862,Z542,Z542⟩,⟨(R u96 Z1604 96),(R Z6928 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2775,(R Z7762 u34 34),Z2775,Z2775⟩,Z4749⟩,⟨⟨Z767,Z6168,Z767,Z767⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7103 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R (R Z3131 u53 53) u57 57),Z5001⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5241,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1175 85),(R Z6538 u34 34),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2235,(R Z7445 u34 34),Z2235,Z2235⟩,Z3443⟩,⟨⟨Z309,Z5644,Z309,Z309⟩,⟨(R u96 Z1444 96),Z6798,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2480 112),Z7597,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3827⟩,⟨⟨(R Z614 u74 74),(R Z5986 u89 89),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1648 96),(R Z6967 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2865 u52 52),(R Z7795 u58 58),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4814⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6284 u58 58),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1958,(R Z7136 u34 34),Z1958,Z1958⟩,(R (R Z3184 u46 46) u58 58),Z5059⟩⟩,⟨⟨⟨Z182,Z5286,Z182,Z182⟩,⟨(R u96 Z1235 96),(R Z6590 u58 58),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u41 Z2314 41),(R Z7486 u58 58),(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3531⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5723,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1502,(R Z6838 u89 89),Z1502,Z1502⟩,⟨(R u113 Z2554 113),(R (R Z7688 u34 34) u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3871⟩,⟨⟨Z647,Z6046,Z647,Z647⟩,⟨(R Z1759 u106 106),(R Z7005 u119 119),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2997 u106 106),Z4897⟩,⟨⟨(R u51 Z956 51),Z6332,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1989,Z7172,Z1989,Z1989⟩,Z3264,Z5093⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5385,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1348,(R (R Z6692 u58 58) u119 119),Z1348,Z1348⟩,⟨(R u112 Z2378 112),(R Z7523 u34 34),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3644⟩,⟨⟨(R u10 Z471 10),Z5809,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1556 96),(R Z6880 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 Z2672 116),(R (R Z7723 u89 89) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4440⟩,⟨⟨(R Z695 u46 46),Z6108,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z7068,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R Z3047 u115 115),Z4929⟩,⟨⟨(R u116 Z1024 116),(R Z6392 u58 58),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2025,(R Z7345 u89 89),Z2025,Z2025⟩,Z3328,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5192,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1127 85),(R (R Z6496 u34 34) u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2074 112),(R Z7413 u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3397⟩,⟨⟨(R Z294 u69 69),Z5524,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1409 u89 89),(R Z6768 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2436 112),(R Z7583 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3716⟩,⟨⟨Z551,Z5870,Z551,Z551⟩,⟨(R u96 Z1608 96),Z6946,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2780,(R (R Z7766 u34 34) u58 58),Z2780,Z2780⟩,Z4757⟩,⟨⟨Z775,Z6242,Z775,Z775⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7118 u34 34) u89 89),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3141,Z5027⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5252,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1188 85),(R (R Z6556 u34 34) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2239 u105 105),(R Z7452 u34 34),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3452⟩,⟨⟨Z316,Z5674,Z316,Z316⟩,⟨(R u96 Z1451 96),Z6805,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2484 112),Z7603,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3831⟩,⟨⟨Z621,Z6012,Z621,Z621⟩,⟨(R u96 Z1652 96),(R (R Z6982 u34 34) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2890 u119 119),(R (R Z7812 u58 58) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4841⟩,⟨⟨Z921,Z6292,Z921,Z921⟩,⟨Z1968,(R Z7142 u58 58),Z1968,Z1968⟩,Z3207,Z5063⟩⟩,⟨⟨⟨Z186,Z5298,Z186,Z186⟩,⟨(R u96 Z1242 96),Z6598,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2331,Z7493,Z2331,Z2331⟩,Z3559⟩,⟨⟨Z377,Z5743,Z377,Z377⟩,⟨(R u85 Z1512 85),(R (R Z6845 u34 34) u58 58),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u113 Z2558 113),(R (R Z7695 u34 34) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3876⟩,⟨⟨Z654,(R Z6062 u34 34),Z654,Z654⟩,⟨(R Z1763 u106 106),(R Z7012 u119 119),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3005,Z4903⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6340 u58 58),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1993,(R Z7310 u34 34),Z1993,Z1993⟩,(R u48 (R u32 Z3284 32) 48),Z5100⟩⟩,⟨⟨⟨Z255,Z5453,Z255,Z255⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6702 u58 58),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2402 48),(R Z7530 u34 34),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3658⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5815,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1560 96),Z6886,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7733 u34 34),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z4632⟩,⟨⟨Z721,(R Z6126 u89 89),Z721,Z721⟩,⟨Z1848,Z7082,Z1848,Z1848⟩,(R (R Z3077 u44 44) u52 52),Z4957⟩,⟨⟨(R u116 Z1030 116),(R Z6408 u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z2029 u119 119),(R (R Z7359 u34 34) u58 58),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3337,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5211,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1131 85),(R (R Z6520 u89 89) u119 119),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2189,(R Z7420 u58 58),Z2189,Z2189⟩,Z3422⟩,⟨⟨(R Z298 u69 69),Z5583,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1419 32),Z6780,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2472 112),(R Z7587 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3760⟩,⟨⟨(R Z560 u67 67),(R Z5938 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1633 32),Z6951,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2784 u117 117),Z7774,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z4772⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6256 u34 34),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1927,(R Z7126 u89 89),Z1927,Z1927⟩,(R Z3153 u117 117),Z5046⟩⟩,⟨⟨⟨Z159,Z5263,Z159,Z159⟩,⟨(R u32 Z1210 32),(R Z6564 u34 34),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2275 112),Z7459,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3467⟩,⟨⟨Z323,Z5686,Z323,Z323⟩,⟨(R u96 Z1458 96),(R Z6814 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2509 113),Z7610,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3860⟩,⟨⟨Z632,Z6022,Z632,Z632⟩,⟨(R u96 Z1656 96),(R Z6991 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7847 u58 58),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z4854⟩,⟨⟨Z927,Z6300,Z927,Z927⟩,⟨Z1973,(R Z7148 u119 119),Z1973,Z1973⟩,Z3228,Z5068⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5306,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,(R Z6618 u58 58),Z1255,Z1255⟩,⟨Z2341,(R (R Z7512 u34 34) u89 89),Z2341,Z2341⟩,Z3579⟩,⟨⟨Z391,Z5749,Z391,Z391⟩,⟨(R u32 Z1522 32),(R Z6852 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7701 u89 89) u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3880⟩,⟨⟨Z663,Z6084,Z663,Z663⟩,⟨Z1796,(R Z7032 u119 119),Z1796,Z1796⟩,Z3028,Z4910⟩,⟨⟨(R Z1014 u52 52),Z6348,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2004,(R Z7322 u34 34),Z2004,Z2004⟩,(R u112 (R u96 Z3310 96) 112),Z5117⟩⟩,⟨⟨⟨Z267,Z5476,Z267,Z267⟩,⟨Z1374,Z6712,Z1374,Z1374⟩,⟨(R u48 Z2407 48),Z7537,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3666⟩,⟨⟨Z520,Z5826,Z520,Z520⟩,⟨(R u32 Z1578 32),Z6892,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2734,(R Z7739 u34 34),Z2734,Z2734⟩,Z4708⟩,⟨⟨Z736,Z6138,Z736,Z736⟩,⟨(R u116 Z1854 116),Z7087,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z3092 116),Z4982⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6414,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2045 48),Z7369,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3357,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5227,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R Z6530 u89 89),Z1155,Z1155⟩,⟨(R Z2214 u44 44),(R (R Z7440 u89 89) u119 119),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3433⟩,⟨⟨Z303,Z5597,Z303,Z303⟩,⟨(R u32 Z1430 32),Z6793,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2476 112),(R (R Z7593 u34 34) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3764⟩,⟨⟨Z565,Z5958,Z565,Z565⟩,⟨(R u96 Z1644 96),Z6958,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2796,(R (R Z7791 u58 58) u119 119),Z2796,Z2796⟩,Z4779⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6276,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1954,(R Z7132 u34 34),Z1954,Z1954⟩,Z3158,Z5055⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5272,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u32 Z1219 32),Z6572,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2295,Z7466,Z2295,Z2295⟩,Z3496⟩,⟨⟨Z346,Z5706,Z346,Z346⟩,⟨Z1482,(R Z6830 u89 89),Z1482,Z1482⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7629 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3864⟩,⟨⟨(R Z640 u9 9),Z6038,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6998 u34 34) u58 58),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2993 u106 106),Z4878⟩,⟨⟨(R Z934 u81 81),Z6314,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1977,(R (R Z7167 u58 58) u119 119),Z1977,Z1977⟩,(R Z3258 u119 119),Z5072⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5353,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,(R Z6680 u58 58),Z1307,Z1307⟩,⟨(R Z2346 u105 105),(R (R Z7519 u58 58) u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3617⟩,⟨⟨Z404,Z5788,Z404,Z404⟩,⟨(R u32 Z1535 32),(R Z6859 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u116 Z2668 116),(R (R Z7708 u89 89) u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z4124⟩,⟨⟨(R Z669 u69 69),Z6094,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7058 u34 34),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3035,Z4921⟩,⟨⟨Z1018,(R Z6362 u34 34),Z1018,Z1018⟩,⟨Z2016,Z7330,Z2016,Z2016⟩,Z3323,Z5133⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5483,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1385,Z6734,Z1385,Z1385⟩,⟨(R u112 Z2428 112),Z7544,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3677⟩,⟨⟨(R Z534 u9 9),Z5837,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1600 96),(R Z6898 u58 58),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2754,(R Z7746 u34 34),Z2754,Z2754⟩,Z4739⟩,⟨⟨Z748,(R Z6158 u58 58),Z748,Z748⟩,⟨(R u116 Z1860 116),Z7094,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3109,Z4992⟩,⟨⟨Z1095,(R Z6434 u119 119),Z1095,Z1095⟩,⟨(R u112 Z2058 112),Z7398,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3378,Z5178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1122 85),Z6446,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2070 112),(R Z7407 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3393⟩,⟨⟨Z291,Z5516,Z291,Z291⟩,⟨Z1406,(R Z6744 u119 119),Z1406,Z1406⟩,⟨(R u112 Z2433 112),(R (R Z7578 u34 34) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3703⟩,⟨⟨Z545,Z5864,Z545,Z545⟩,⟨(R u96 Z1605 96),(R Z6929 u58 58),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2776,(R (R (R Z7763 u34 34) u58 58) u119 119),Z2776,Z2776⟩,Z4750⟩,⟨⟨Z768,Z6234,Z768,Z768⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7104 u58 58),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3132,Z5007⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5242,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1177 85),(R Z6540 u34 34),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2236 u105 105),(R (R Z7449 u34 34) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3446⟩,⟨⟨Z310,Z5649,Z310,Z310⟩,⟨(R u96 Z1445 96),(R Z6802 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2481 112),Z7600,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3828⟩,⟨⟨Z616,(R Z5990 u34 34),Z616,Z616⟩,⟨(R u96 Z1649 96),(R Z6968 u58 58),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2866 u52 52),Z7796,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4823⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6286,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1959,Z7137,Z1959,Z1959⟩,Z3189,Z5060⟩⟩,⟨⟨⟨Z183,Z5287,Z183,Z183⟩,⟨(R u96 Z1236 96),(R Z6592 u58 58),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2315,(R Z7490 u89 89),Z2315,Z2315⟩,Z3536⟩,⟨⟨Z353,Z5724,Z353,Z353⟩,⟨(R u85 Z1506 85),(R Z6839 u34 34),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u113 Z2555 113),(R (R Z7689 u34 34) u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩,⟨⟨Z648,Z6048,Z648,Z648⟩,⟨(R Z1760 u106 106),(R Z7006 u58 58),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2998 u106 106),Z4898⟩,⟨⟨Z967,(R Z6334 u119 119),Z967,Z967⟩,⟨Z1990,(R Z7303 u119 119),Z1990,Z1990⟩,(R u48 (R u32 Z3274 32) 48),Z5096⟩⟩,⟨⟨⟨Z247,Z5414,Z247,Z247⟩,⟨Z1351,(R Z6694 u119 119),Z1351,Z1351⟩,⟨(R u112 Z2388 112),(R (R Z7527 u34 34) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3651⟩,⟨⟨(R u42 (R u10 Z472 10) 42),Z5810,(R u42 (R u10 Z472 10) 42),(R u42 (R u10 Z472 10) 42)⟩,⟨(R u96 Z1557 96),(R Z6881 u58 58),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u116 Z2673 116),(R (R (R Z7727 u58 58) u89 89) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4512⟩,⟨⟨Z706,Z6110,Z706,Z706⟩,⟨Z1845,(R Z7071 u89 89),Z1845,Z1845⟩,(R Z3049 u115 115),Z4932⟩,⟨⟨(R u116 Z1025 116),Z6398,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2026 u119 119),(R (R Z7350 u58 58) u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3331,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5196,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1128 85),(R Z6498 u89 89),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u112 Z2076 112),Z7414,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3399⟩,⟨⟨(R Z295 u69 69),Z5560,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1410 u89 89),(R Z6769 u34 34),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2437 112),(R (R Z7584 u89 89) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3756⟩,⟨⟨Z554,Z5871,Z554,Z554⟩,⟨(R u32 Z1628 32),(R Z6948 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2781 u117 117),Z7771,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z4763⟩,⟨⟨Z777,Z6244,Z777,Z777⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7119 u89 89),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3144,Z5028⟩⟩,⟨⟨⟨Z141,Z5253,Z141,Z141⟩,⟨Z1191,(R (R Z6558 u34 34) u58 58),Z1191,Z1191⟩,⟨(R Z2241 u105 105),Z7453,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3456⟩,⟨⟨Z318,Z5677,Z318,Z318⟩,⟨(R u96 Z1452 96),(R Z6807 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2485 112),Z7604,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3832⟩,⟨⟨Z622,(R Z6014 u119 119),Z622,Z622⟩,⟨(R u96 Z1653 96),(R Z6983 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2921 113),(R Z7813 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4843⟩,⟨⟨Z922,Z6294,Z922,Z922⟩,⟨Z1969,Z7143,Z1969,Z1969⟩,Z3208,Z5064⟩⟩,⟨⟨⟨Z187,Z5303,Z187,Z187⟩,⟨(R u96 Z1244 96),Z6600,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2335,(R Z7497 u119 119),Z2335,Z2335⟩,Z3560⟩,⟨⟨Z378,Z5744,Z378,Z378⟩,⟨(R Z1515 u89 89),(R Z6846 u34 34),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7696 u34 34) u89 89),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3877⟩,⟨⟨Z656,(R Z6064 u34 34),Z656,Z656⟩,⟨Z1765,Z7014,Z1765,Z1765⟩,(R u51 Z3008 51),Z4904⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6342,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1996,Z7311,Z1996,Z1996⟩,(R u112 (R u96 Z3300 96) 112),Z5101⟩⟩,⟨⟨⟨Z261,Z5455,Z261,Z261⟩,⟨(R Z1359 u74 74),(R Z6704 u58 58),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2403 48),Z7531,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3660⟩,⟨⟨Z512,Z5816,Z512,Z512⟩,⟨(R u32 Z1574 32),Z6887,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7736 u34 34),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z4644⟩,⟨⟨(R Z723 u74 74),(R Z6130 u34 34),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u116 Z1850 116),(R Z7084 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R (R Z3078 u44 44) u52 52) u58 58),Z4965⟩,⟨⟨(R u116 Z1031 116),(R Z6410 u34 34),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2038 48),(R Z7361 u34 34),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3339,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5213,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R (R Z6524 u58 58) u89 89),Z1140,Z1140⟩,⟨(R u41 Z2203 41),Z7421,(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3424⟩,⟨⟨Z299,Z5584,Z299,Z299⟩,⟨(R u32 Z1420 32),(R Z6782 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2473 112),(R Z7588 u34 34),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3761⟩,⟨⟨(R Z562 u67 67),Z5946,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1636 32),(R Z6955 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2785 u117 117),Z7775,(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z4775⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1934,(R Z7127 u89 89),Z1934,Z1934⟩,(R Z3155 u117 117),Z5051⟩⟩,⟨⟨⟨Z161,Z5265,Z161,Z161⟩,⟨(R u32 Z1215 32),(R Z6566 u34 34),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2285 112),Z7460,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3488⟩,⟨⟨Z326,Z5693,Z326,Z326⟩,⟨Z1466,(R Z6815 u58 58),Z1466,Z1466⟩,⟨(R u113 Z2518 113),Z7625,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3861⟩,⟨⟨Z633,Z6026,Z633,Z633⟩,⟨(R u96 Z1657 96),(R Z6992 u34 34),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2979,(R (R Z7849 u58 58) u119 119),Z2979,Z2979⟩,Z4863⟩,⟨⟨(R Z931 u81 81),(R Z6306 u89 89),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1974,(R Z7149 u58 58),Z1974,Z1974⟩,Z3234,Z5069⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5307,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6622,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2342 u105 105),(R Z7513 u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3613⟩,⟨⟨Z392,Z5752,Z392,Z392⟩,⟨(R u32 Z1523 32),(R Z6853 u58 58),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7702 u58 58) u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3881⟩,⟨⟨(R Z665 u69 69),(R Z6086 u119 119),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1812 u115 115),(R Z7033 u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3029,Z4915⟩,⟨⟨(R Z1015 u52 52),Z6350,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2007,Z7323,Z2007,Z2007⟩,Z3317,Z5122⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5478,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1375,Z6722,Z1375,Z1375⟩,⟨(R u48 Z2408 48),Z7538,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3668⟩,⟨⟨Z522,Z5827,Z522,Z522⟩,⟨(R u32 Z1581 32),Z6893,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2748,(R Z7740 u34 34),Z2748,Z2748⟩,Z4720⟩,⟨⟨Z737,Z6140,Z737,Z737⟩,⟨(R u116 Z1856 116),(R Z7091 u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3101,Z4985⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6415,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R Z7373 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3372,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5229,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,(R Z6532 u89 89),Z1166,Z1166⟩,⟨Z2223,(R Z7442 u89 89),Z2223,Z2223⟩,Z3434⟩,⟨⟨Z304,Z5617,Z304,Z304⟩,⟨(R u32 Z1431 32),(R Z6795 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2477 112),(R (R Z7594 u34 34) u58 58),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3816⟩,⟨⟨(R u10 Z567 10),Z5966,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1645 96),(R Z6960 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2797,(R Z7792 u119 119),Z2797,Z2797⟩,Z4780⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6278 u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1955,(R (R Z7133 u34 34) u119 119),Z1955,Z1955⟩,(R (R Z3179 u46 46) u58 58),Z5056⟩⟩,⟨⟨⟨Z179,Z5280,Z179,Z179⟩,⟨(R u32 Z1221 32),Z6584,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u41 Z2308 41),(R (R Z7483 u58 58) u119 119),(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3514⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5707,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1485,(R (R Z6835 u89 89) u119 119),Z1485,Z1485⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7630 u58 58),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3866⟩,⟨⟨(R Z643 u9 9),Z6040,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6999 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2994,Z4880⟩,⟨⟨Z936,Z6318,Z936,Z936⟩,⟨Z1978,(R Z7168 u119 119),Z1978,Z1978⟩,Z3260,Z5077⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5357,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u10 Z1315 10),Z6684,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R Z2347 u105 105),(R Z7520 u89 89),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3618⟩,⟨⟨Z405,Z5791,Z405,Z405⟩,⟨(R u96 Z1546 96),(R Z6860 u58 58),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 Z2669 116),(R (R Z7709 u58 58) u89 89),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z4172⟩,⟨⟨(R Z670 u69 69),Z6098,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1818,Z7060,Z1818,Z1818⟩,Z3038,Z4923⟩,⟨⟨(R u116 Z1019 116),(R Z6364 u34 34),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2018,Z7331,Z2018,Z2018⟩,Z3325,Z5137⟩⟩,⟨⟨⟨Z287,Z5499,Z287,Z287⟩,⟨Z1394,(R Z6737 u89 89),Z1394,Z1394⟩,⟨(R u112 Z2429 112),Z7545,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3688⟩,⟨⟨(R Z536 u9 9),Z5857,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1601 96),Z6899,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7747 u34 34),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4745⟩,⟨⟨Z761,(R Z6160 u58 58),Z761,Z761⟩,⟨Z1866,(R Z7096 u89 89),Z1866,Z1866⟩,Z3115,Z4993⟩,⟨⟨Z1114,(R Z6436 u119 119),Z1114,Z1114⟩,⟨(R u112 Z2061 112),(R Z7400 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3380,Z5182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23183 ok23183)
