import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29577 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 918828892922937388) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 107762944655428) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 1107967979624251412) (lf 14027448465) (lf 14027448465)) (node (lf 3211529) (lf 1099009158747635750) (lf 3211529) (lf 3211529))) (node (node (lf 43432789811215) (lf 1135014320964337722) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 74769609572360) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401625) (lf 693636810953408534) (lf 5973401625) (lf 5973401625)) (node (lf 3440961) (lf 1126007667170033732) (lf 3440961) (lf 3440961))) (node (node (lf 819742003801809042) (lf 7895918111459421437968) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243487) (lf 693631313395269644) (lf 4228243487) (lf 4228243487)) (node (lf 1597603) (lf 738675004639838234) (lf 1597603) (lf 1597603)) (lf 3195259)) (node (node (lf 855771900802187406) (lf 630578723279699976) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 114912455614661) (lf 7305604285601620901902) (lf 114912455614661) (lf 114912455614661)) (node (lf 1684415537855774774) (lf 1125990074983727140) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 981874339165716504))) (node (node (node (lf 40134926082057) (lf 963865988708352046) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703085) (lf 5682236760618164142088) (lf 7583703085) (lf 7583703085)) (node (lf 981901281160872082) (lf 1125990074983677972) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293461) (lf 1107993268392067114) (lf 3293461) (lf 3293461))) (node (node (lf 82208726765350394861289480) (lf 1135019269370642508) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1515701) (lf 1071931485487251464) (lf 1515701) (lf 1515701)) (node (lf 67626206978123) (lf 82466727837718) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457353) (lf 1108016358136594506) (lf 3457353) (lf 3457353))) (node (node (lf 7969822190145161576584) (lf 7526983234382605828120) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466977) (lf 882782497342308364) (lf 466977) (lf 466977)) (node (lf 15772262573) (lf 891797393312661530) (lf 15772262573) (lf 15772262573)) (lf 3506559)) (node (node (lf 99517413531813) (lf 88520216100878) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 78070291939342) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827377979483) (lf 9224263839749136498724) (lf 69827377979483) (lf 69827377979483)) (lf 927831143905607708))) (node (node (node (lf 900812294652502148) (lf 963877534721294388) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1378133375436881971) (lf 74771756908552) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134154714497220) (lf 137447141097492) (lf 134154714497220) (lf 134154714497220)) (node (lf 3359007) (lf 1108016358136594474) (lf 3359007) (lf 3359007))) (node (node (lf 7674638256168252850312) (lf 1144030866671910996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451571470490) (lf 8781596009781667708936) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369947) (lf 1107967979624415254) (lf 8389369947) (lf 8389369947)) (lf 3342675)) (node (node (lf 120409073885339) (lf 6862945487022662680606) (lf 120409073885339) (lf 120409073885339)) (node (lf 1614019) (lf 7748515293456293724172) (lf 1614019) (lf 1614019)) (node (lf 140203907735759) (lf 7748515301152875118618) (lf 140203907735759) (lf 140203907735759)) (lf 837759150552727568)) (node (node (lf 10920724719606218129416) (lf 84665214181402) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 61028331806791) (lf 78070292037646) (lf 61028331806791) (lf 61028331806791)) (node (lf 14020102025499227619420) (lf 108856349114406) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 878304192522305566))) (node (node (node (lf 24740957921293) (lf 1135007172595253302) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 693629111956094984) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441748119) (lf 115454224449556) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244331) (lf 135247849668658) (lf 3244331) (lf 3244331))) (node (node (lf 30238650343447) (lf 6346364587667236257808) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 76968632680460) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 9076689879462610255894) (lf 6375989279) (lf 6375989279)) (lf 3244399)) (node (node (lf 103364831715482) (lf 7822203200455068467230) (lf 103364831715482) (lf 103364831715482)) (node (lf 1630279) (lf 1071934784021889038) (lf 1630279) (lf 1630279)) (node (lf 1974481) (lf 9224480007033692536858) (lf 1974481) (lf 1974481)) (lf 734173610880778264)) (node (node (lf 24741897609229) (lf 130849265991713) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416623758) (lf 1125977980356083726) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204578824383) (lf 1098986069003108390) (lf 140204578824383) (lf 140204578824383)) (lf 810740302842593320)))) (node (node (node (node (lf 1597587) (lf 981879287706239020) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 5239505895649074839560) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948553) (lf 84667361607700) (lf 16174948553) (lf 16174948553)) (node (lf 3391755) (lf 108856349179946) (lf 3391755) (lf 3391755))) (node (node (lf 5301985295) (lf 954873083104755784) (lf 5301985295) (lf 5301985295)) (node (lf 3825655861) (lf 1107960283042988040) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 9224065673668950442006) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 945864778902487110) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419851410) (lf 5829873772398985314328) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 738667307253137420) (lf 12819325103) (lf 12819325103)) (node (lf 565285) (lf 9076536759274302636058) (lf 565285) (lf 565285)) (lf 3342715)) (node (node (lf 270365) (lf 738667307118895116) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 9076491716680959082510) (lf 114912455614601) (lf 114912455614601)) (node (lf 140204310192311) (lf 945846087204618276) (lf 140204310192311) (lf 140204310192311)) (lf 734173611149213724))) (node (node (node (lf 1188989886728962057) (lf 1080959579020197934) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702701) (lf 639585917232857096) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 115454224154644) (lf 64327135158341) (lf 64327135158341)) (node (lf 3227927) (lf 1098987168514752554) (lf 3227927) (lf 3227927))) (node (node (lf 82209907429036952849055752) (lf 981897979403911246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 8781532959386884407304) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 945838390623125526) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391821) (lf 1126035154961088586) (lf 3391821) (lf 3391821))) (node (node (lf 32437673631771) (lf 8855148807692109463576) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 1071933684510441484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980222125) (lf 1098962979258712090) (lf 16980222125) (lf 16980222125)) (lf 734172510832263184)) (node (node (lf 810740302977712260) (lf 1098956383061966862) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 1125977980355788814) (lf 1679437) (lf 1679437)) (node (lf 1702429936701104218) (lf 1107975676206071844) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 1080953531236483100))) (node (node (node (lf 352269) (lf 1144013272338382900) (lf 352269) (lf 352269)) (node (lf 1482805) (lf 5682272789415183171592) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 115454224252948) (lf 52232641470535) (lf 52232641470535)) (node (lf 3490079) (lf 945863679390810162) (lf 3490079) (lf 3490079))) (node (node (lf 14161240211) (lf 1080981571400237142) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 9076897037348888281096) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 82468338548758) (lf 6241820701) (lf 6241820701)) (lf 3359067)) (node (node (lf 981886983952629915) (lf 8043537107742221467678) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734412161093) (lf 891789696999931916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144046262788374734) (lf 7748524308352129875994) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 927831143100301328)) (node (node (lf 11342749833) (lf 90162772344865) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556239) (lf 8781532962685419290638) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980599029) (lf 134148203560998) (lf 16980599029) (lf 16980599029)) (lf 927848736225869854))) (node (node (node (lf 9887797121271134814221) (lf 900827140340645946) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1499191) (lf 693629114372014088) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 137447141359636) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162419) (lf 1099009158747635762) (lf 3162419) (lf 3162419))) (node (node (lf 1252030385236410391) (lf 7600743184681767469072) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 945832893064839180) (lf 12684992669) (lf 12684992669)) (node (lf 778273) (lf 1107967979624677398) (lf 778273) (lf 778273)) (lf 3408241)) (node (node (lf 17044242358287) (lf 7896017198347805163550) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 675618012249899022) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727329169461) (lf 945846087204519972) (lf 68727329169461) (lf 68727329169461)) (lf 878296495538143256)) (node (node (lf 103915460010125) (lf 107762944606250) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 9076870019049658892302) (lf 5436465225) (lf 5436465225)) (node (lf 140204511707326) (lf 1071965570347876390) (lf 140204511707326) (lf 140204511707326)) (lf 900827139132686376)))) (node (node (node (node (lf 13221568645) (lf 819750800632234030) (lf 13221568645) (lf 13221568645)) (node (lf 130853696299150) (lf 630578717172793352) (lf 130853696299150) (lf 130853696299150)) (node (lf 1728595) (lf 90162772344852) (lf 1728595) (lf 1728595)) (node (lf 3440913) (lf 134148203626538) (lf 3440913) (lf 3440913))) (node (node (lf 113811198713999) (lf 1080973872671359048) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 891787497708011528) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 7231862349700968775702) (lf 14564368585) (lf 14564368585)) (node (lf 3162439) (lf 9224317901636362715206) (lf 3162439) (lf 3162439))) (node (node (lf 84628054252200188107210772) (lf 7600761203478323494936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 738667309669056524) (lf 12819292319) (lf 12819292319)) (node (lf 1646761) (lf 882790193923670042) (lf 1646761) (lf 1646761)) (lf 3473789)) (node (node (lf 1319069) (lf 891789696731193356) (lf 1319069) (lf 1319069)) (node (lf 14027399365) (lf 738668407570071566) (lf 14027399365) (lf 14027399365)) (node (lf 2023641) (lf 882795691884707876) (lf 2023641) (lf 2023641)) (lf 783715955829489692))) (node (node (node (lf 110510650499205) (lf 1144009973803499566) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686313) (lf 8781289765007005958152) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 3355787284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3375385) (lf 130849266286634) (lf 3375385) (lf 3375385))) (node (node (lf 114908697059465) (lf 963886879429279828) (lf 114908697059465) (lf 114908697059465)) (node (lf 67623924949035) (lf 8781541966586139164680) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 1125982378402299926) (lf 138003407855771) (lf 138003407855771)) (lf 3359055)) (node (node (lf 6107160603) (lf 7600842268271616311320) (lf 6107160603) (lf 6107160603)) (node (lf 1564833) (lf 882782497342373900) (lf 1564833) (lf 1564833)) (node (lf 138554170245292) (lf 891797393312727066) (lf 138554170245292) (lf 138554170245292)) (lf 756694357259911184)) (node (node (lf 161631833489447) (lf 10804871188) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249052440094493409292) (lf 78070291972110) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140204713140411) (lf 9076743930354720194596) (lf 140204713140411) (lf 140204713140411)) (lf 878294296917508126))) (node (node (node (lf 614415) (lf 927841589735833654) (lf 614415) (lf 614415)) (node (lf 29140480991253) (lf 675614714251886600) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 1071964470836232212) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211559) (lf 108856617779250) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 1144031966183538774) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 639588115719241740) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 1107967979624480790) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 15944730714125) (lf 7527046288075924013086) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459212463857270853) (lf 1071933684510703628) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1974385) (lf 1098962979258974234) (lf 1974385) (lf 1974385)) (lf 963877532305375248)) (node (node (lf 32438747504683) (lf 882795691481792545) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 7748524301755060109326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2089087) (lf 108856349179942) (lf 2089087) (lf 2089087)) (lf 963877533244899358))) (node (node (node (lf 112711552868493) (lf 927848738104918074) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 738665108229881864) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068102) (lf 1099009158747635732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3309875) (lf 891820483325509700) (lf 3309875) (lf 3309875))) (node (node (lf 87421443301523) (lf 6198817656675055681552) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 675616912738271244) (lf 1564735) (lf 1564735)) (node (lf 1056857) (lf 9224317875248083648534) (lf 1056857) (lf 1056857)) (lf 3506545)) (node (node (lf 86441664369572614550765582) (lf 7822257243650597011486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 7748308128972945932302) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443416757) (lf 90163309264932) (lf 16443416757) (lf 16443416757)) (lf 819744752580083736)) (node (node (lf 846773498580074636) (lf 10805133354) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 82466190835732) (lf 7583965261) (lf 7583965261)) (node (lf 1056881) (lf 115454224449574) (lf 1056881) (lf 1056881)) (lf 1080956280485314600)))) (node (node (node (node (lf 1122313) (lf 927837191689322542) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 8781280757807751200776) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 945846087204503572) (lf 185823505596499) (lf 185823505596499)) (node (lf 3178773) (lf 107757106135082) (lf 3178773) (lf 3178773))) (node (node (lf 113261375783055) (lf 927853684363739212) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416639129) (lf 1098953083654062088) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 8781388851895389683734) (lf 14564270233) (lf 14564270233)) (node (lf 3293511) (lf 1098993765584617546) (lf 3293511) (lf 3293511))) (node (node (lf 119307280507017) (lf 6420178589958019465240) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 76970780311564) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 1107970178647638042) (lf 16846282987) (lf 16846282987)) (lf 3383707)) (node (node (lf 1351717) (lf 78068144414734) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 78068144455694) (lf 13490495625) (lf 13490495625)) (node (lf 16443449529) (lf 7748524313849688014884) (lf 16443449529) (lf 16443449529)) (lf 837759151358033948))) (node (node (node (lf 110512261243017) (lf 918833290969448500) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 738665108095533064) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109380) (lf 115454224187412) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522841) (lf 1098993765584617514) (lf 3522841) (lf 3522841))) (node (node (lf 114910844559501) (lf 1080980471888609364) (lf 114910844559501) (lf 114910844559501)) (node (lf 138001394393243) (lf 1071931485487448072) (lf 138001394393243) (lf 138001394393243)) (node (lf 16779010202) (lf 82468338483222) (lf 16779010202) (lf 16779010202)) (lf 3195219)) (node (node (lf 102815008792731) (lf 7822338307344378200092) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 1107962482066341900) (lf 1515697) (lf 1515697)) (node (lf 69826572574767) (lf 1098962979258777626) (lf 69826572574767) (lf 69826572574767)) (lf 878297594512916496)) (node (node (lf 22542605918217) (lf 882787994900373526) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931085) (lf 1107963581577904142) (lf 13758931085) (lf 13758931085)) (node (lf 1144052860663447738) (lf 9224443983734231646244) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 878297595452440606))) (node (node (node (lf 9814001136677396004876) (lf 963877534855512118) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 93091568025198314593222676) (lf 8781325793804024987656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 1071965570347876372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375401) (lf 1126008766681628722) (lf 3375401) (lf 3375401))) (node (node (lf 10182981059645553180693) (lf 1144046257687216240) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8389107741) (lf 9076437672385918910476) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 9002893895968383074326) (lf 6376054863) (lf 6376054863)) (lf 3473761)) (node (node (lf 85837127663781805736280076) (lf 6641611579735509680158) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7822338331541218279556) (lf 9224470992137856385036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974511) (lf 9224317877447106904090) (lf 1974511) (lf 1974511)) (lf 1135014318145765392)) (node (node (lf 1342104577880981547) (lf 1125990074983677985) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131405532684431) (lf 945833992576909326) (lf 131405532684431) (lf 131405532684431)) (node (lf 115457138711704186097745982) (lf 135247849472038) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1134996726899245086))) (node (node (node (lf 918828891648401540) (lf 981886984287633466) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633159703) (lf 8781388844198808289288) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 693636808537489430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3506491) (lf 945863679390859332) (lf 3506491) (lf 3506491))) (node (node (lf 118208171548823) (lf 6862900443329807499280) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 7748308127873434304524) (lf 8523341883) (lf 8523341883)) (node (lf 1712289) (lf 9076897045045469675542) (lf 1712289) (lf 1712289)) (lf 3277175)) (node (node (lf 105014031999119) (lf 9371783759039157452854) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535120453641) (lf 6051225688587089690638) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826975031351) (lf 945846087204552740) (lf 69826975031351) (lf 69826975031351)) (lf 900827138058944536)) (node (node (lf 61026184060967) (lf 135247849406497) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 82468338319380) (lf 7583965201) (lf 7583965201)) (node (lf 3482023) (lf 137447141359654) (lf 3482023) (lf 3482023)) (lf 810742501865848876))))) (node (node (node (node (node (lf 1335429) (lf 927836092177694764) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 945863679390810145) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 84665214124052) (lf 14027432137) (lf 14027432137)) (node (lf 3260681) (lf 1126030756914511910) (lf 3260681) (lf 3260681))) (node (node (lf 43433863553039) (lf 1144016570873266234) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252279746710) (lf 74770146443272) (lf 135252279746710) (lf 135252279746710)) (node (lf 5973385289) (lf 7748326147769501958166) (lf 5973385289) (lf 5973385289)) (node (lf 3473729) (lf 9076743947946906239044) (lf 3473729) (lf 3473729))) (node (node (lf 963857191877664914) (lf 8043492064049366286352) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341871) (lf 8781343810401557757964) (lf 8523341871) (lf 8523341871)) (node (lf 15705063586) (lf 7231862351899992031258) (lf 15705063586) (lf 15705063586)) (lf 3219847)) (node (node (lf 855771900802154638) (lf 74769609531400) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119310502125765) (lf 693632412906897422) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114783959) (lf 882795691481907236) (lf 17114783959) (lf 17114783959)) (lf 1080953530968047640))) (node (node (node (lf 1188972293469110281) (lf 963877534318641198) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3288670225) (lf 6051171642093026263048) (lf 3288670225) (lf 3288670225)) (node (lf 981902380672499858) (lf 2818883604) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3326229) (lf 1126007667169984554) (lf 3326229) (lf 3326229))) (node (node (lf 82209907356971112272592904) (lf 1144026466477916236) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 1098953083654127624) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 882787994900414486) (lf 67626341195859) (lf 67626341195859)) (node (lf 3539273) (lf 1126030756914511946) (lf 3539273) (lf 3539273))) (node (node (lf 972878685320454280) (lf 7600770210677578252312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056825) (lf 891789696731267084) (lf 1056825) (lf 1056825)) (node (lf 16980517069) (lf 84667361738778) (lf 16980517069) (lf 16980517069)) (lf 3539327)) (node (node (lf 6641602578041397330052) (lf 1071934784021995534) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 1071934784022036494) (lf 5302231115) (lf 5302231115)) (node (lf 69827377979451) (lf 945846087204814884) (lf 69827377979451) (lf 69827377979451)) (lf 954852741669879836))) (node (node (node (lf 900812294652559497) (lf 981883685752750132) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168228903354419) (lf 1098953083653881864) (lf 168228903354419) (lf 168228903354419)) (node (lf 134154915848388) (lf 107756703334420) (lf 134154915848388) (lf 134154915848388)) (node (lf 3408159) (lf 1126030756914511914) (lf 3408159) (lf 3408159))) (node (node (lf 7674638256168252833928) (lf 981902377450422358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705688218) (lf 9003083039456151584776) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869853) (lf 1125982378402332694) (lf 6241869853) (lf 6241869853)) (lf 3391829)) (node (node (lf 120409073901723) (lf 7379454321087469649950) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 9002893890470824935436) (lf 1630403) (lf 1630403)) (node (lf 140203907735727) (lf 9002893898167406329882) (lf 140203907735727) (lf 140203907735727)) (lf 900809545336029200)) (node (node (lf 11879653541) (lf 88521021145114) (lf 11879653541) (lf 11879653541)) (node (lf 52232104534087) (lf 1071934784022134798) (lf 52232104534087) (lf 52232104534087)) (node (lf 14020102025499227619388) (lf 4966400038) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 900809546275553310))) (node (node (node (lf 42333143965709) (lf 1135014320695902262) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 693629112224530440) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415303) (lf 130849266286612) (lf 135804250415303) (lf 135804250415303)) (node (lf 3359023) (lf 137447141359666) (lf 3359023) (lf 3359023))) (node (node (lf 47830836387863) (lf 6420151563962208682000) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 76969169551372) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 945838390623420438) (lf 8523603999) (lf 8523603999)) (lf 3260783)) (node (node (lf 846764701413228684) (lf 6862999530218191224862) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47834058006599) (lf 5682272792713718054926) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974449) (lf 90162772361252) (lf 1974449) (lf 1974449)) (lf 878288798956634136)) (node (node (lf 97318390243469) (lf 3355787297) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855776862350) (lf 8781596013080202592270) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204310388927) (lf 1107993268392067110) (lf 140204310388927) (lf 140204310388927)) (lf 819747502097350696)))) (node (node (node (node (lf 106663500726404) (lf 1080958479508570156) (lf 106663500726404) (lf 106663500726404)) (node (lf 131404458745999) (lf 630578715964833800) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 945840589646282772) (lf 14027399313) (lf 14027399313)) (node (lf 3244301) (lf 4966465578) (lf 3244301) (lf 3244301))) (node (node (lf 43433863667727) (lf 963880282359513160) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 1125974681820905480) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 738672804811276310) (lf 14564384969) (lf 14564384969)) (node (lf 3178821) (lf 1098987168514785350) (lf 3178821) (lf 3178821))) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 738667307521572876) (lf 12819325087) (lf 12819325087)) (node (lf 1974473) (lf 9224110711864247484442) (lf 1974473) (lf 1974473)) (lf 3375485)) (node (node (lf 270361) (lf 76968632786956) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 9224065669270903930894) (lf 14564270279) (lf 14564270279)) (node (lf 139654554370230) (lf 1098968476816916516) (lf 139654554370230) (lf 139654554370230)) (lf 878288799225069596))) (node (node (node (lf 9740205152083657228297) (lf 1080971124630487086) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 11879702697) (lf 7231763262812585050120) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 130849265991700) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 1107994367903711274) (lf 3277079) (lf 3277079))) (node (node (lf 79724190736521) (lf 1080977171206242382) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232307) (lf 9076680864566774104072) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626072629275) (lf 1071939182068547606) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440973) (lf 9224480037820018114642) (lf 3440973) (lf 3440973))) (node (node (lf 50029859676187) (lf 9297870665461944008728) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 1098955282677317644) (lf 1564861) (lf 1564861)) (node (lf 138554573144268) (lf 1107970178647670810) (lf 138554573144268) (lf 138554573144268)) (lf 878287698908119056)) (node (node (lf 810742502000967812) (lf 90162369667092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 78068681359374) (lf 42336231399437) (lf 42336231399437)) (node (lf 1702429936701104186) (lf 1125990074983989284) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 1135014318951071772))) (node (node (node (lf 614413) (lf 837769597188259894) (lf 614413) (lf 614413)) (node (lf 31339638579237) (lf 6051207670890045292552) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 130849266090004) (lf 65426781003847) (lf 65426781003847)) (node (lf 3522847) (lf 1098986069003108402) (lf 3522847) (lf 3522847))) (node (node (lf 115459056910483) (lf 1135024764781297750) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124061) (lf 9224479997138087886856) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 945838390623223830) (lf 8389369933) (lf 8389369933)) (lf 3391835)) (node (node (lf 981886983818403986) (lf 9297915704756752678942) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5167980613) (lf 8781541968785162420236) (lf 5167980613) (lf 5167980613)) (node (lf 1144046262788374702) (lf 9224263834251578359834) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 954852740864573456)) (node (node (lf 11879653513) (lf 90170758348836) (lf 11879653513) (lf 11879653513)) (node (lf 61029271330887) (lf 9002893891570336563214) (lf 61029271330887) (lf 61029271330887)) (node (lf 139105067245757) (lf 135247849406502) (lf 139105067245757) (lf 139105067245757)) (lf 954852741804097566))) (node (node (node (lf 86321394720901) (lf 918836589504331834) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796967) (lf 7748326140072920563720) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1071972167417741332) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195187) (lf 1108016358136594482) (lf 3195187) (lf 3195187))) (node (node (lf 1252047977422454807) (lf 5829873768000938803216) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091053) (lf 1098955282677137420) (lf 16980091053) (lf 16980091053)) (node (lf 761937) (lf 1125982378402594838) (lf 761937) (lf 761937)) (lf 3441009)) (node (node (lf 86440483642843358226989070) (lf 6863008537417445982238) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 963883583378350274) (lf 675618012786769934) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 7852433461) (lf 1071946878649942052) (lf 7852433461) (lf 7852433461)) (lf 783715955561054232)) (node (node (lf 12684992677) (lf 108856349114401) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 9224443971639603740686) (lf 7583965263) (lf 7583965263)) (node (lf 140204243271870) (lf 1098987168514752550) (lf 140204243271870) (lf 140204243271870)) (lf 918826693899681832)))) (node (node (node (node (lf 11074117765) (lf 837765199141748782) (lf 11074117765) (lf 11074117765)) (node (lf 130854635823246) (lf 630578717441228808) (lf 130854635823246) (lf 130854635823246)) (node (lf 50033618231379) (lf 90163309215764) (lf 50033618231379) (lf 50033618231379)) (node (lf 3457297) (lf 135247849472042) (lf 3457297) (lf 3457297))) (node (node (lf 113811198828687) (lf 1135017068199903304) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 74771757088776) (lf 3825541145) (lf 3825541145)) (node (lf 1777877) (lf 7305649325995941199894) (lf 1777877) (lf 1777877)) (node (lf 3211591) (lf 9076870049835984470086) (lf 3211591) (lf 3211591))) (node (node (lf 84628054252200188107210760) (lf 7895909108658213191704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 9002749775282748817420) (lf 17114325175) (lf 17114325175)) (node (lf 16107765928) (lf 84667361706010) (lf 16107765928) (lf 16107765928)) (lf 3506557)) (node (node (lf 1319065) (lf 88520081883148) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 7305649321597894688782) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023609) (lf 8781532974780047196196) (lf 2023609) (lf 2023609)) (lf 878297595318222876))) (node (node (node (lf 92919001325701) (lf 819754099167117364) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686289) (lf 9002650693891923230728) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 107756703268884) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408153) (lf 134148203823146) (lf 3408153) (lf 3408153))) (node (node (lf 114910844559503) (lf 963886881576763476) (lf 114910844559503) (lf 114910844559503)) (node (lf 67623924949019) (lf 9076689871766028861448) (lf 67623924949019) (lf 67623924949019)) (node (lf 16779010258) (lf 82466727870486) (lf 16779010258) (lf 16779010258)) (lf 3457359)) (node (node (lf 50031738740763) (lf 7822230218754297856024) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 76970780409868) (lf 1548473) (lf 1548473)) (node (lf 138554572898476) (lf 84667361804314) (lf 138554572898476) (lf 138554572898476)) (lf 878294295977984016)) (node (node (lf 161631833538599) (lf 10805133332) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027432133) (lf 945833992576647182) (lf 14027432133) (lf 14027432133)) (node (lf 139105067032763) (lf 9224317882944665042980) (lf 139105067032763) (lf 139105067032763)) (lf 774708756708950046))) (node (node (node (lf 352283) (lf 927848737836482614) (lf 352283) (lf 352283)) (node (lf 64324987412517) (lf 7231799291609604079624) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907479) (lf 1098986069003108372) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260711) (lf 1071965570347876402) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 1080983768276009050) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 639588117866725388) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 7305793441184017317910) (lf 6376087631) (lf 6376087631)) (lf 3375457)) (node (node (lf 51129237020685) (lf 7822194193255813709854) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747322053) (lf 1098955282677579788) (lf 117111747322053) (lf 117111747322053)) (node (lf 1657395039200722992) (lf 1107970178647932954) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 981874338628845584)) (node (node (lf 3154485291) (lf 891802890870751265) (lf 3154485291) (lf 3154485291)) (node (lf 131405666967751) (lf 8781541969884674048014) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827243729007) (lf 4966465574) (lf 69827243729007) (lf 69827243729007)) (lf 981874339568369694))) (node (node (node (lf 112711552966797) (lf 954865386523361338) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 738665108498317320) (lf 65424633258023) (lf 65424633258023)) (node (lf 972895731106496662) (lf 1108016358136594452) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326259) (lf 7748524331441874059332) (lf 3326259) (lf 3326259))) (node (node (lf 100615582834835) (lf 6346391609265000529936) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341815) (lf 7231799293808627335180) (lf 4228341815) (lf 4228341815)) (node (lf 663585) (lf 9003083047152732979222) (lf 663585) (lf 663585)) (lf 3539313)) (node (node (lf 87421577519247) (lf 9297996769550045495326) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 8781325797102559870990) (lf 1646665) (lf 1646665)) (node (lf 139104664330421) (lf 882795691481841700) (lf 139104664330421) (lf 139104664330421)) (lf 837759151089598488)) (node (node (lf 1433647) (lf 115454224187425) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 82466727706644) (lf 5436448785) (lf 5436448785)) (node (lf 3219847) (lf 130849266286630) (lf 3219847) (lf 3219847)) (lf 1135014319756378152)))) (node (node (node (node (lf 22541666230281) (lf 927848737299611694) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703087) (lf 9076428662987640897544) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 1071946878649925652) (lf 120410953392339) (lf 120410953392339)) (node (lf 3195157) (lf 945863679390810154) (lf 3195157) (lf 3195157))) (node (node (lf 113261375897743) (lf 963882483530252364) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515703) (lf 1107960283043020808) (lf 1515703) (lf 1515703)) (node (lf 1777817) (lf 9002749780780306956310) (lf 1777817) (lf 1777817)) (node (lf 3342663) (lf 1108000964973576266) (lf 3342663) (lf 3342663))) (node (node (lf 828750302635278472) (lf 6641539518842936737816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9371806279240076607646) (lf 1098955282677284876) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16175161549) (lf 1125984577425555482) (lf 16175161549) (lf 16175161549)) (lf 3408255)) (node (node (lf 29140078370853) (lf 88520215838734) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 78068681326606) (lf 14027399305) (lf 14027399305)) (node (lf 1777849) (lf 8781541981979301953572) (lf 1777849) (lf 1777849)) (lf 878304192388087836))) (node (node (node (lf 756688309946753156) (lf 927840490224205876) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686353) (lf 74769340989448) (lf 16174686353) (lf 16174686353)) (node (lf 118761551708356) (lf 130849266024468) (lf 118761551708356) (lf 118761551708356)) (node (lf 3391773) (lf 1108000964973576234) (lf 3391773) (lf 3391773))) (node (node (lf 114910844559497) (lf 1135023665269669972) (lf 114910844559497) (lf 114910844559497)) (node (lf 138001528610971) (lf 1098953083654324232) (lf 138001528610971) (lf 138001528610971)) (node (lf 137453652033690) (lf 945838390623158294) (lf 137453652033690) (lf 137453652033690)) (lf 3227987)) (node (node (lf 120407194837147) (lf 9298077833243826683932) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1125976880844259340) (lf 1515681) (lf 1515681)) (node (lf 62129856700463) (lf 1107970178647736346) (lf 62129856700463) (lf 62129856700463)) (lf 810737552788455440)) (node (node (lf 26940786663433) (lf 88520752971798) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968211596) (lf 1125977980355821582) (lf 114362968211596) (lf 114362968211596)) (node (lf 1135045110511911098) (lf 9076897052742051069988) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 810737553727979550))) (node (node (node (lf 1155085) (lf 981884785264377910) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 9002686722688942260232) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 1098987168514752532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3457321) (lf 115454224449586) (lf 3457321) (lf 3457321))) (node (node (lf 1243039680132481045) (lf 1144052854756982908) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107381) (lf 675616911396077580) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 9076680872263355498518) (lf 8523604055) (lf 8523604055)) (lf 3490145)) (node (node (lf 85837127663781805736230924) (lf 6862972508620426952734) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 918844288368394372) (lf 9224479999337111142412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194321) (lf 9076870025646728658970) (lf 16175194321) (lf 16175194321)) (lf 1144003925214478352)) (node (node (lf 1417261) (lf 2818883617) (lf 1417261) (lf 1417261)) (node (lf 130855844044998) (lf 1071934784022331406) (lf 130855844044998) (lf 130855844044998)) (node (lf 115457138711701987074490430) (lf 107757106135078) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1135014319085289502))) (node (node (node (lf 918828892453707908) (lf 981891933633462330) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669463) (lf 9002749773083725561864) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 693636808805924886) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 1071964470836281412) (lf 3350935) (lf 3350935))) (node (node (lf 118209782161559) (lf 7379409277394614468624) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 9076473701182937939980) (lf 4228309039) (lf 4228309039)) (node (lf 14497218720) (lf 9224470997635414523926) (lf 14497218720) (lf 14497218720)) (lf 3309943)) (node (node (lf 7010483411371519295630) (lf 7822320309438543102010) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 48933166964745) (lf 693632410490978318) (lf 48933166964745) (lf 48933166964745)) (node (lf 205617131085910) (lf 1071946878649974820) (lf 205617131085910) (lf 205617131085910)) (lf 927831143637172248)) (node (node (lf 34637770743847) (lf 10805133362) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448525) (lf 945838390622994452) (lf 14027448525) (lf 14027448525)) (node (lf 3514795) (lf 1098993765584617510) (lf 3514795) (lf 3514795)) (lf 819749701120606252))))) (node (node (node (node (node (lf 1597573) (lf 954857689941966892) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 1071965570347876385) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948557) (lf 882790193923571732) (lf 16174948557) (lf 16174948557)) (node (lf 3293449) (lf 1108019656671526950) (lf 3293449) (lf 3293449))) (node (node (lf 3154370575) (lf 927851485340483656) (lf 3154370575) (lf 3154370575)) (node (lf 135252682399894) (lf 74771757056008) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385241) (lf 8781343815899115896854) (lf 5973385241) (lf 5973385241)) (node (lf 3506497) (lf 9224317900536851087428) (lf 3506497) (lf 3506497))) (node (node (lf 963870386017198226) (lf 9297870661063897497616) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341855) (lf 9002704739286475030540) (lf 8523341855) (lf 8523341855)) (node (lf 958533) (lf 738675006250450970) (lf 958533) (lf 958533)) (lf 3244411)) (node (node (lf 1318945) (lf 74771757015048) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 7748326143371455447054) (lf 13490512069) (lf 13490512069)) (node (lf 17114783927) (lf 891802890870865956) (lf 17114783927) (lf 17114783927)) (lf 1134996726496591896))) (node (node (node (lf 1188989885655154697) (lf 981880387217866798) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7583703081) (lf 639585916427550728) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 107756703236116) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 108856617779242) (lf 3162391) (lf 3162391))) (node (node (lf 82209907429036952849072140) (lf 963883580894396494) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515689) (lf 1107960283043086344) (lf 1515689) (lf 1515689)) (node (lf 67626072694859) (lf 891795194289373206) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195211) (lf 1108019656671526986) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 7822131139562495524888) (lf 1269787) (lf 1269787)) (node (lf 401441) (lf 76970780344332) (lf 401441) (lf 401441)) (node (lf 16980517037) (lf 945840589646413850) (lf 16980517037) (lf 16980517037)) (lf 734170311808974864)) (node (node (lf 810742502202319010) (lf 1071945231530573838) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6107537483) (lf 1098956382188912654) (lf 6107537483) (lf 6107537483)) (node (lf 68727731871803) (lf 1071946878650236964) (lf 68727731871803) (lf 68727731871803)) (lf 963859940924637212))) (node (node (node (lf 122893) (lf 1080962877555081268) (lf 122893) (lf 122893)) (node (lf 168229171789875) (lf 1107960283042840584) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 108856349179924) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 1108019656671526954) (lf 3440927) (lf 3440927))) (node (node (lf 10403111059) (lf 981902379597906006) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 9076870015751124008968) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 882787994900512790) (lf 6241820749) (lf 6241820749)) (lf 3359063)) (node (node (lf 837756402579759250) (lf 7600815249972386922526) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1728707) (lf 9076680866765797359628) (lf 1728707) (lf 1728707)) (node (lf 132507191861423) (lf 9224254827052323602458) (lf 132507191861423) (lf 132507191861423)) (lf 900827137522073616)) (node (node (lf 101716168319113) (lf 891797393312587802) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 882783597256802318) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792889672658288700) (lf 115454224187430) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 918823944785068062))) (node (node (node (lf 42334217707533) (lf 1144014371850010678) (lf 42334217707533) (lf 42334217707533)) (node (lf 134152768102564) (lf 693629112761401352) (lf 134152768102564) (lf 134152768102564)) (node (lf 119311441649815) (lf 134148203823124) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457327) (lf 1108000964973576242) (lf 3457327) (lf 3457327))) (node (node (lf 47832447000599) (lf 6715299469142098378768) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 882782497342128140) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 1071939182068842518) (lf 778333) (lf 778333)) (lf 3285391)) (node (node (lf 103364831715468) (lf 7379508364282998194206) (lf 103364831715468) (lf 103364831715468)) (node (lf 179225630408775) (lf 6051207674188580175886) (lf 179225630408775) (lf 179225630408775)) (node (lf 2007157) (lf 90163309232164) (lf 2007157) (lf 2007157)) (lf 756694357796782104)) (node (node (lf 11879686309) (lf 10804936746) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 9224317870850037137422) (lf 1712209) (lf 1712209)) (node (lf 140204511772910) (lf 108856617779238) (lf 140204511772910) (lf 140204511772910)) (lf 837761900606865448)))) (node (node (node (node (lf 9463472261) (lf 1144008874291871788) (lf 9463472261) (lf 9463472261)) (node (lf 104465417232526) (lf 5682227753418909384712) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948497) (lf 1098962979258581012) (lf 16174948497) (lf 16174948497)) (node (lf 3375377) (lf 115454224252970) (lf 3375377) (lf 3375377))) (node (node (lf 96217938927759) (lf 963880284506996808) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 74770146476040) (lf 3825655833) (lf 3825655833)) (node (lf 1777879) (lf 738672805079711766) (lf 1777879) (lf 1777879)) (node (lf 3195205) (lf 1107994367903744070) (lf 3195205) (lf 3195205))) (node (node (lf 13745439023113) (lf 6420169582758764707864) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 738667308058443788) (lf 17114325179) (lf 17114325179)) (node (lf 1974441) (lf 84665214222362) (lf 1974441) (lf 1974441)) (lf 3391869)) (node (node (lf 270353) (lf 88520081621004) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 738668406764765198) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 1107975676205875236) (lf 2023669) (lf 2023669)) (lf 756694358065217564))) (node (node (node (lf 84122371432581) (lf 1135002774548742190) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702673) (lf 7305550239107557474312) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 134148203528212) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293463) (lf 1126008766681628714) (lf 3293463) (lf 3293463))) (node (node (lf 97316511015053) (lf 1135020366734786638) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638576115755) (lf 9224254817156718952456) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961242) (lf 1098960780235423766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457357) (lf 9224480053213180903534) (lf 3457357) (lf 3457357))) (node (node (lf 50031738724379) (lf 6420223625954293252120) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 1107962482066276364) (lf 1564857) (lf 1564857)) (node (lf 138554573144236) (lf 1125984577425588250) (lf 138554573144236) (lf 138554573144236)) (lf 734173610343907344)) (node (node (lf 30239724216359) (lf 90168610816020) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 882783596853936142) (lf 51132458688525) (lf 51132458688525)) (node (lf 1702429936633724986) (lf 8781596025174830497828) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1144003926019784732))) (node (node (node (lf 221199) (lf 900819991971561526) (lf 221199) (lf 221199)) (node (lf 33538661834789) (lf 675614713446580232) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 137447141163028) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178789) (lf 1107993268392067122) (lf 3178789) (lf 3178789))) (node (node (lf 29139004497941) (lf 1135024766928781398) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 6051171644292049518604) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 1071939182068645910) (lf 6241755165) (lf 6241755165)) (lf 3440987)) (node (node (lf 981886983952621714) (lf 6420241643651337650206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5704851525) (lf 9224263826554996965388) (lf 5704851525) (lf 5704851525)) (node (lf 1080995317913600174) (lf 945840589646675994) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 954870333050617872)) (node (node (lf 12416524425) (lf 90168610865188) (lf 12416524425) (lf 12416524425)) (node (lf 61028197523471) (lf 9076680867865308987406) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980598973) (lf 137447141097510) (lf 16980598973) (lf 16980598973)) (lf 954870333990141982))) (node (node (node (lf 95118293082253) (lf 918841538850160698) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772698647) (lf 9002704737087451774984) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1098993765584617492) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227955) (lf 1108019656671526962) (lf 3227955) (lf 3227955))) (node (node (lf 1252047979033067543) (lf 7379400270195359711248) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091037) (lf 1107962482066096140) (lf 16980091037) (lf 16980091037)) (node (lf 1056861) (lf 9002956946363166375958) (lf 1056861) (lf 1056861)) (lf 3457393)) (node (node (lf 86441664369572614550798358) (lf 7379535385880762466334) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113263121064130) (lf 7305586271203111387150) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980549845) (lf 1107975676205776932) (lf 16980549845) (lf 16980549845)) (lf 878297595049787416)) (node (node (lf 11611185293) (lf 108862456250410) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 738672804676943892) (lf 5436465169) (lf 5436465169)) (node (lf 1056895) (lf 1107994367903711270) (lf 1056895) (lf 1056895)) (lf 927833893154439208)))) (node (node (node (node (lf 13221601413) (lf 900815593925050414) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 630578717978099720) (lf 1450033) (lf 1450033)) (node (lf 185823237144659) (lf 891802890870751252) (lf 185823237144659) (lf 185823237144659)) (node (lf 3490065) (lf 137447141163050) (lf 3490065) (lf 3490065))) (node (node (lf 95668115996815) (lf 1135017070347386952) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416639157) (lf 945830694041763848) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 738672807227195414) (lf 14564368537) (lf 14564368537)) (node (lf 3227975) (lf 9224480031222948347974) (lf 3227975) (lf 3227975))) (node (node (lf 84628054252200188107194376) (lf 6198817661073102192664) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 76968632827916) (lf 12819226783) (lf 12819226783)) (node (lf 1958123) (lf 945840589646381082) (lf 1958123) (lf 1958123)) (lf 3539325)) (node (node (lf 1319057) (lf 693632416597884942) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 738668409180684302) (lf 14564270277) (lf 14564270277)) (node (lf 2007257) (lf 9076680879959936892964) (lf 2007257) (lf 2007257)) (lf 810737553593761820))) (node (node (node (lf 92919001391241) (lf 837768497676632116) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 9224011622776840503304) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319301) (lf 108856349114388) (lf 134704470319301) (lf 134704470319301)) (node (lf 3424537) (lf 135247849668650) (lf 3424537) (lf 3424537))) (node (node (lf 97316510998665) (lf 981901280086278228) (lf 97316510998665) (lf 97316510998665)) (node (lf 67623924883483) (lf 9224263824355973709832) (lf 67623924883483) (lf 67623924883483)) (node (lf 14698561690) (lf 882787994900447254) (lf 14698561690) (lf 14698561690)) (lf 3539279)) (node (node (lf 6107389979) (lf 7896026202248525037592) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 1071933684510507020) (lf 1548465) (lf 1548465)) (node (lf 1957999) (lf 945840589646479386) (lf 1957999) (lf 1957999)) (lf 774708755769425936)) (node (node (lf 1384489) (lf 82466190925846) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1071934784022069262) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204578660539) (lf 9003083054849314373668) (lf 140204578660539) (lf 140204578660539)) (lf 878296495940796446))) (node (node (node (lf 614427) (lf 954863187500105782) (lf 614427) (lf 614427)) (node (lf 64324987412501) (lf 7305586267904576503816) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1126007667169984532) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309863) (lf 1098987168514752562) (lf 3309863) (lf 3309863))) (node (node (lf 1243022086335823893) (lf 1144034163059310682) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094009373) (lf 8781289767206029213708) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 882787995303313430) (lf 8523604059) (lf 8523604059)) (lf 3408225)) (node (node (lf 85835946946058649289785356) (lf 7895981169550786134046) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117111747289221) (lf 1107962482066538508) (lf 117111747289221) (lf 117111747289221)) (node (lf 13577380161132323012656) (lf 1125984577425850394) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 1080953530431176720)) (node (node (lf 3959791659) (lf 90170758610980) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 9076689875064563744782) (lf 114912858267791) (lf 114912858267791)) (node (lf 115457138711704186634747998) (lf 115454224252966) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 981891931754414110))) (node (node (node (lf 774704907479523460) (lf 963872585778118714) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633258007) (lf 738665109035188232) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108004270019068054) (lf 1126030756914511892) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3391797) (lf 8781541999571487998020) (lf 3391797) (lf 3391797))) (node (node (lf 118207768879251) (lf 6420178585559972954128) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 7305586270103599759372) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 9076870023447705403414) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211639)) (node (node (lf 105014032031895) (lf 7379481348182792060968) (lf 105014032031895) (lf 105014032031895)) (node (lf 48933166964805) (lf 9076473702282449567758) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554908508340) (lf 891802890870800420) (lf 138554908508340) (lf 138554908508340)) (lf 878304192119652376)) (node (node (lf 26941189349415) (lf 115459526115370) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 882787994900283412) (lf 7583965257) (lf 7583965257)) (node (lf 3285391) (lf 134148203823142) (lf 3285391) (lf 3285391)) (lf 1144006675268616232)))) (node (node (node (node (lf 40133852274697) (lf 954858789453594670) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703017) (lf 9224002615577585745928) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739748034) (lf 1098968476816801812) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3227925) (lf 1071964470836232234) (lf 3227925) (lf 3227925))) (node (node (lf 1187857) (lf 981896879892283468) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 1125974681820938248) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 9076536757075279380502) (lf 1794139) (lf 1794139)) (node (lf 3375433) (lf 1126015363751493706) (lf 3375433) (lf 3375433))) (node (node (lf 972865490711134344) (lf 6862900447727854010392) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516129) (lf 1125976880844161036) (lf 516129) (lf 516129)) (node (lf 16175161517) (lf 84665751126042) (lf 16175161517) (lf 16175161517)) (lf 3441023)) (node (node (lf 3557105701) (lf 78073983025166) (lf 3557105701) (lf 3557105701)) (node (lf 14564270217) (lf 882783596853903374) (lf 14564270217) (lf 14564270217)) (node (lf 135256306548920) (lf 9002902910864219226148) (lf 135256306548920) (lf 135256306548920)) (lf 900809546141335580))) (node (node (node (lf 900803498022609028) (lf 954862087988478004) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8855234388183685070992) (lf 74769609424904) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154915848402) (lf 134148203560980) (lf 134154915848402) (lf 134154915848402)) (node (lf 3473693) (lf 1126015363751493674) (lf 3473693) (lf 3473693))) (node (node (lf 7674566190327676371080) (lf 1135023667417153620) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 104466222637210) (lf 1107960283043282952) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869909) (lf 1071939182068580374) (lf 6241869909) (lf 6241869909)) (lf 3277139)) (node (node (lf 102814874558611) (lf 9298113862040845713436) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450145) (lf 7305793435686459179020) (lf 1450145) (lf 1450145)) (node (lf 69826438094895) (lf 1125984577425653786) (lf 69826438094895) (lf 69826438094895)) (lf 819744752043212816)) (node (node (lf 31338833174537) (lf 1107967979624341526) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 882783596854001678) (lf 1695823) (lf 1695823)) (node (lf 1144052309766652090) (lf 3355787302) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 819744752982736926))) (node (node (node (lf 1946296333) (lf 981891933365026870) (lf 1946296333) (lf 1946296333)) (node (lf 134702859460773) (lf 9076473698983914684424) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 1107994367903711252) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522857) (lf 130849266286642) (lf 3522857) (lf 3522857))) (node (node (lf 1243039680132513813) (lf 5756068777307456864272) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107373) (lf 738667307118788620) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 891795194558070806) (lf 6376054815) (lf 6376054815)) (lf 3514795)) (node (node (lf 103914386186381) (lf 7379481342685233922078) (lf 103914386186381) (lf 103914386186381)) (node (lf 954873085387358340) (lf 78068144308238) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175194289) (lf 9224443978236673507354) (lf 16175194289) (lf 16175194289)) (lf 734172511369134104)) (node (node (lf 26941055131685) (lf 10804871206) (lf 26941055131685) (lf 26941055131685)) (node (lf 114363102445710) (lf 1098956382189207566) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204578889967) (lf 945863679390810150) (lf 140204578889967) (lf 140204578889967)) (lf 1144003926154002462))) (node (node (node (lf 1171471) (lf 1080966176089964602) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 9076536749378697986056) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 693636809342795798) (lf 5973401685) (lf 5973401685)) (node (lf 3375425) (lf 1098986069003157572) (lf 3375425) (lf 3375425))) (node (node (lf 100615985488019) (lf 7526983229984559317008) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 693631311247785996) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 9224480004834669281302) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 720663361889681550) (lf 8043735281518988918842) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12101460473106039095304) (lf 693632410759413774) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 205617131085878) (lf 1098968476816850980) (lf 205617131085878) (lf 205617131085878)) (lf 954852741401444376)) (node (node (lf 25841409253391) (lf 135247849472033) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 1071939182068416532) (lf 14027448521) (lf 14027448521)) (node (lf 3547567) (lf 1108000964973576230) (lf 3547567) (lf 3547567)) (lf 837764099630121004))))) (node (node (node (node (node (lf 1335443) (lf 963864889196724268) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 115459526115402) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 891797393312530452) (lf 14027432081) (lf 14027432081)) (node (lf 3326217) (lf 107756703334442) (lf 3326217) (lf 3326217))) (node (node (lf 5301854223) (lf 927851487487967304) (lf 5301854223) (lf 5301854223)) (node (lf 1515577) (lf 1071931485487153160) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 9076491721079005593622) (lf 5973286937) (lf 5973286937)) (node (lf 3522881) (lf 9003083072441500418116) (lf 3522881) (lf 3522881))) (node (node (lf 963870386419859607) (lf 6420223621556246741008) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 9224065668171392303116) (lf 12819325111) (lf 12819325111)) (node (lf 958501) (lf 7748371185964799000602) (lf 958501) (lf 958501)) (lf 3277179)) (node (node (lf 270367) (lf 76974471151628) (lf 270367) (lf 270367)) (node (lf 14027399367) (lf 8781343811501069385742) (lf 14027399367) (lf 14027399367)) (node (lf 16577650871) (lf 90164919943204) (lf 16577650871) (lf 16577650871)) (lf 1135014318682636312))) (node (node (node (lf 1188989886728896521) (lf 981891932828155950) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703057) (lf 639585916695986184) (lf 7583703057) (lf 7583703057)) (node (lf 51132995624981) (lf 4966367252) (lf 51132995624981) (lf 51132995624981)) (node (lf 3211543) (lf 945864778902454314) (lf 3211543) (lf 3211543))) (node (node (lf 82209907429036952849072136) (lf 963883583041880142) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515673) (lf 882780298721918984) (lf 1515673) (lf 1515673)) (node (lf 50033349713947) (lf 82468338450454) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244363) (lf 1126034055449444426) (lf 3244363) (lf 3244363))) (node (node (lf 2080612379) (lf 7895918115857467949080) (lf 2080612379) (lf 2080612379)) (node (lf 1056817) (lf 945832893065019404) (lf 1056817) (lf 1056817)) (node (lf 16174915757) (lf 1071941381091835930) (lf 16174915757) (lf 16174915757)) (lf 878285499884830736)) (node (node (lf 774711505958748292) (lf 1071934785297694734) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1486237360290627659) (lf 1107963581577871374) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69827243499579) (lf 1098968476817113124) (lf 69827243499579) (lf 69827243499579)) (lf 963877533110681628))) (node (node (node (lf 221197) (lf 1135006073083625524) (lf 221197) (lf 221197)) (node (lf 168229171806259) (lf 1125974681820758024) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426915254295) (lf 4966465556) (lf 65426915254295) (lf 65426915254295)) (node (lf 3473695) (lf 107757106135090) (lf 3473695) (lf 3473695))) (node (node (lf 14161207443) (lf 1080981569252753494) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 9224443968341068857352) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 891795194289471510) (lf 8389369941) (lf 8389369941)) (lf 3424599)) (node (node (lf 981871590655615122) (lf 7895963155152276619294) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 9224254819355742208012) (lf 1613893) (lf 1613893)) (node (lf 140203773255855) (lf 891797393581326362) (lf 140203773255855) (lf 140203773255855)) (lf 918823943845543952)) (node (node (lf 12416524453) (lf 88521021407258) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 7748515294555805351950) (lf 43435743043599) (lf 43435743043599)) (node (lf 14020102025499227422780) (lf 130849266024486) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 927831144039825438))) (node (node (node (lf 42334217805837) (lf 900822190994817082) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036538020) (lf 7305604282303086018568) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804250415255) (lf 135247849668628) (lf 135804250415255) (lf 135804250415255)) (node (lf 3506479) (lf 1126015363751493682) (lf 3506479) (lf 3506479))) (node (node (lf 47832447049751) (lf 6862873421732043227152) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 76970780164108) (lf 16980091061) (lf 16980091061)) (node (lf 778321) (lf 1098960780235718678) (lf 778321) (lf 778321)) (lf 3375473)) (node (node (lf 1302559) (lf 7600869293167915466782) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 675618011981463566) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389566517) (lf 90164919844900) (lf 8389566517) (lf 8389566517)) (lf 774708756306296856)) (node (node (lf 11879686285) (lf 107756703268897) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 9003083042754686468110) (lf 5436465229) (lf 5436465229)) (node (lf 140204511772862) (lf 945864778902454310) (lf 140204511772862) (lf 140204511772862)) (lf 900812295390167080)))) (node (node (node (node (lf 11074084997) (lf 810743601377476654) (lf 11074084997) (lf 11074084997)) (node (lf 130854635831471) (lf 6051162634893771505672) (lf 130854635831471) (lf 130854635831471)) (node (lf 8855378520966094717072) (lf 1125984577425457172) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3408145) (lf 130849266090026) (lf 3408145) (lf 3408145))) (node (node (lf 113810124972175) (lf 981894680869027912) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 882780298319052808) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 738672805616582678) (lf 14564384921) (lf 14564384921)) (node (lf 3293509) (lf 1126008766681661510) (lf 3293509) (lf 3293509))) (node (node (lf 31337759301653) (lf 7379400274593406222360) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 7231862344203410636812) (lf 12819292335) (lf 12819292335)) (node (lf 16174882985) (lf 84665751093274) (lf 16174882985) (lf 16174882985)) (lf 3416479)) (node (node (lf 1319071) (lf 882782497342234636) (lf 1319071) (lf 1319071)) (node (lf 13490512009) (lf 738668407033200654) (lf 13490512009) (lf 13490512009)) (node (lf 16577896665) (lf 1125990074983792676) (lf 16577896665) (lf 16577896665)) (lf 774708756574732316))) (node (node (node (lf 92918464454789) (lf 1135014320159031342) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686383) (lf 639585918843469832) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 135247849373716) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326231) (lf 115454224449578) (lf 3326231) (lf 3326231))) (node (node (lf 114908697059469) (lf 1144027565989544014) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439015923739) (lf 891787497976676360) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 1107967979624382486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490125)) (node (node (lf 3959676955) (lf 7822194189957278826520) (lf 3959676955) (lf 3959676955)) (node (lf 1564849) (lf 1125976880844193804) (lf 1564849) (lf 1564849)) (node (lf 131957100478636) (lf 882790193923768346) (lf 131957100478636) (lf 131957100478636)) (lf 878288798419763216)) (node (node (lf 161631296618535) (lf 2818842644) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249052440094493458500) (lf 891790796242894862) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140204713140443) (lf 9002956954059747770404) (lf 140204713140443) (lf 140204713140443)) (lf 756694358199435294))) (node (node (node (lf 352271) (lf 918834390481076278) (lf 352271) (lf 352271)) (node (lf 33538661834773) (lf 675614713715015688) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003799) (lf 107757106135060) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162407) (lf 1126007667169984562) (lf 3162407) (lf 3162407))) (node (node (lf 46731190542357) (lf 1144031964036055126) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 639588115450806284) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1098960780235522070) (lf 8389369885) (lf 8389369885)) (lf 3490139)) (node (node (lf 1286173) (lf 7379472335485979164702) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 945832893065281548) (lf 5704884293) (lf 5704884293)) (node (lf 1144045712696787118) (lf 1071941381092098074) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 963859940119330832)) (node (node (lf 828759099802157192) (lf 90163309215777) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100949364644900102929465358) (lf 9224254820455253835790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139105000128700) (lf 107756703334438) (lf 139105000128700) (lf 139105000128700)) (lf 963859941058854942))) (node (node (node (lf 112710479126669) (lf 927843788759089210) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 9224065665972369047560) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 1126015363751493652) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277107) (lf 1126034055449444402) (lf 3277107) (lf 3277107))) (node (node (lf 1252047979033116695) (lf 7600761199080276983824) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9298010295745849426076) (lf 1125976880844013580) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 761889) (lf 9076743922658138800150) (lf 761889) (lf 761889)) (lf 3482023)) (node (node (lf 86441664369572614550798350) (lf 7527109338470707314718) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661167575234) (lf 675618014397382670) (lf 117661167575234) (lf 117661167575234)) (node (lf 16980549813) (lf 1125990074983694372) (lf 16980549813) (lf 16980549813)) (lf 810737553325326360)) (node (node (lf 12684992653) (lf 4966400033) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 82465922400276) (lf 5436448841) (lf 5436448841)) (node (lf 1056893) (lf 1126008766681628710) (lf 1056893) (lf 1056893)) (lf 963862690173468712)))) (node (node (node (node (lf 13221798021) (lf 918829992434565166) (lf 13221798021) (lf 13221798021)) (node (lf 3288719401) (lf 630578719588712456) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 90164919828500) (lf 185823505580115) (lf 185823505580115)) (node (lf 3522833) (lf 891820483057057834) (lf 3522833) (lf 3522833))) (node (node (lf 113260302041231) (lf 1144024267454660680) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416639145) (lf 1071931485487185928) (lf 12416639145) (lf 12416639145)) (node (lf 1777865) (lf 7748371183765775745046) (lf 1777865) (lf 1777865)) (node (lf 3260743) (lf 1071972167417741386) (lf 3260743) (lf 3260743))) (node (node (lf 101715094462601) (lf 6346391613663047041048) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 76969169698828) (lf 17114325167) (lf 17114325167)) (node (lf 2056427) (lf 1071941381091803162) (lf 2056427) (lf 2056427)) (lf 3359103)) (node (node (lf 1351843) (lf 738668412871671822) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 8781388847497343172622) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007225) (lf 891802891139465252) (lf 2007225) (lf 2007225)) (lf 819744752848519196))) (node (node (node (lf 110511187435657) (lf 900818892459933748) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 693629111150739464) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771141) (lf 4966400020) (lf 134704738771141) (lf 134704738771141)) (node (lf 3473689) (lf 137447141359658) (lf 3473689) (lf 3473689))) (node (node (lf 114908697043081) (lf 1080980469741125716) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 945830694042025992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453652033690) (lf 891795194289405974) (lf 137453652033690) (lf 137453652033690)) (lf 3162451)) (node (node (lf 87421711769747) (lf 7822257240352062128152) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548449) (lf 1098955282677383180) (lf 1548449) (lf 1548449)) (node (lf 69826572574799) (lf 1071941381091901466) (lf 69826572574799) (lf 69826572574799)) (lf 783715955024183312)) (node (node (lf 26940786663461) (lf 88520752709654) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432077) (lf 1098956382188945422) (lf 14027432077) (lf 14027432077)) (node (lf 1144052860663447770) (lf 9076870031144286797860) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 783715955963707422))) (node (node (node (lf 614443) (lf 963870386754863158) (lf 614443) (lf 614443)) (node (lf 64324987297813) (lf 675614715862499336) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 108856617779220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326247) (lf 1107994367903711282) (lf 3326247) (lf 3326247))) (node (node (lf 1243039678521868309) (lf 1135039058432458864) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107757) (lf 9002650696090946486284) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 7748515298953851863062) (lf 6376087583) (lf 6376087583)) (lf 3440993)) (node (node (lf 85837127663781805736280084) (lf 8043555122140730982430) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954875284611965122) (lf 1125976880844455948) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1657395039200477232) (lf 8781596019677272358938) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 1134996725959720976)) (node (node (lf 3959808043) (lf 1098968476816801825) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 9224263827654508593166) (lf 131405666967695) (lf 131405666967695)) (node (lf 115457138711704186634616894) (lf 130849266090022) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1080953531370700830))) (node (node (node (lf 918820095555379332) (lf 963877535123947578) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34638307581975) (lf 738665110645800968) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 6051225692985136201750) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3391803) (lf 9076689904751377694788) (lf 3391803) (lf 3391803))) (node (node (lf 100615985504407) (lf 6641539514444890226704) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 675616914885754892) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 9224443976037650251798) (lf 1777873) (lf 1777873)) (lf 3252619)) (node (node (lf 105014032031887) (lf 8043618184630142189620) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 9224047654872394416142) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 90164919877668) (lf 2023543) (lf 2023543)) (lf 900809545872900120)) (node (node (lf 26941189349391) (lf 134148203560993) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436416017) (lf 891795194289242132) (lf 5436416017) (lf 5436416017)) (node (lf 3350935) (lf 135247849668646) (lf 3350935) (lf 3350935)) (lf 783720904101576748)))) (node (node (node (node (lf 40134926016521) (lf 954870335063883822) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702993) (lf 5534662808028219293704) (lf 3288702993) (lf 3288702993)) (node (lf 963886882651390098) (lf 1107975676205760532) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3277077) (lf 1098986069003108394) (lf 3277077) (lf 3277077))) (node (node (lf 9346855575561) (lf 1080976071694614604) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 74771757154312) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978131) (lf 82466190966806) (lf 67626206978131) (lf 67626206978131)) (node (lf 3424585) (lf 1099009158747635786) (lf 3424585) (lf 3424585))) (node (node (lf 972878685320454294) (lf 7379409281792660979736) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 499745) (lf 76969169731596) (lf 499745) (lf 499745)) (node (lf 16980467885) (lf 882790193923702810) (lf 16980467885) (lf 16980467885)) (lf 3473791)) (node (node (lf 1315079681447624741) (lf 882783596853862414) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7969930299079227113608) (lf 891790796242862094) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056315) (lf 9076689887159191650340) (lf 2056315) (lf 2056315)) (lf 918823944650850332))) (node (node (node (lf 900812294115631236) (lf 963869287243235380) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 74770146295816) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098997070630109380) (lf 135247849406484) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3490077) (lf 1099009158747635754) (lf 3490077) (lf 3490077))) (node (node (lf 7674638256168252850316) (lf 1144030864524427348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 1125974681821200392) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 1098960780235456534) (lf 6241869901) (lf 6241869901)) (lf 3293523)) (node (node (lf 120407060603027) (lf 6420223629252828135454) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295642878112) (lf 882782497745174540) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1648386740299874350) (lf 882790194326568986) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 878301992559493136)) (node (node (lf 10920724719606218145800) (lf 1107967980363235350) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535523139655) (lf 891790796242960398) (lf 44535523139655) (lf 44535523139655)) (node (lf 2072701) (lf 107756703268902) (lf 2072701) (lf 2072701)) (lf 837759151492251678))) (node (node (node (lf 3020038157) (lf 1080963977066709046) (lf 3020038157) (lf 3020038157)) (node (lf 103366442524836) (lf 9224047651573859532808) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804250415315) (lf 1126008766681628692) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195179) (lf 134148203823154) (lf 3195179) (lf 3195179))) (node (node (lf 1237015) (lf 5829855753602429288464) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 76968364245004) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 7748524306153106620438) (lf 8523604047) (lf 8523604047)) (lf 3539297)) (node (node (lf 87971467575436) (lf 7527055295275178770462) (lf 87971467575436) (lf 87971467575436)) (node (lf 954875284410613892) (lf 78070291791886) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194321) (lf 9224470999834437779482) (lf 16175194321) (lf 16175194321)) (lf 878287699444989976)) (node (node (lf 33538124898341) (lf 10805133350) (lf 33538124898341) (lf 33538124898341)) (node (lf 130855844044942) (lf 1107963581578166286) (lf 130855844044942) (lf 130855844044942)) (node (lf 140204578889919) (lf 1071964470836232230) (lf 140204578889919) (lf 140204578889919)) (lf 783718705078321192))) (node (node (node (lf 25840603766799) (lf 1135009371618508858) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 9224110701968642834440) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401673) (lf 7305604289999667413014) (lf 5973401673) (lf 5973401673)) (node (lf 3408193) (lf 1107993268392116292) (lf 3408193) (lf 3408193))) (node (node (lf 118209782210711) (lf 7822131135164449013776) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 693631311784656908) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 738675004102967322) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 855771900802187414) (lf 9298113888429124780108) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12101460473106039078920) (lf 693632411296284686) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 205616661053494) (lf 1107975676205809700) (lf 205616661053494) (lf 205616661053494)) (lf 963859940656201752)) (node (node (lf 61026049810471) (lf 891820483057057825) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 1098960780235292692) (lf 16174948559) (lf 16174948559)) (node (lf 3178761) (lf 1126015363751493670) (lf 3178761) (lf 3178761)) (lf 900814494413422636))))))
set_option maxRecDepth 524288 in
private def p29577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7e0c58f6a8dbb13147b646d98bde3dda36bc5f11ea91b4614e8f0a8d9f0a5c13f4159831205620abc18902ad175e2f685d68bb317b42ec45d58bda1752050c18d0141028e0c680a28b8717bc2e140a9831a02a2052c18d0149154e2f885528aaf17c42ab411583160452088c18b0221044e0c581128b8b17bc2e245c18bde17022e3c5ef0b8d19ee36e86ce8c931b7432446738cf619ca317c67b0c5d188e33d86228c0f19ec303462d8da218b2310c6d10c41181636886048d671bbc35946ad8dde1ab2332c6ef0cc91b1e37e86c68d3f1bf434f40598e1e0162365c70f0d951aa638786a88cef1c3c33b46c98e321b2230fc6e50c3d182e37b860a8c031c0c30044f58dbe13d236ac6d909e91b4e36b84f48d0b1b5427a46838da613d2194c68506511826341832880b3182402c4ec786823b1a0b6c18702d905be0c3816e82d7061c0b540a7831a029a0b8c18702e13cf61fa8f3c9f0306447c04f7b832a3e1a7b4c1951ef5064e0c98f6886bb005c1ae4f63831a3d8a7a0c5f11e81030e0ca80c2817b065405e40c1832a03021adc34106b502fe0ca80be82bf06440af41638322058a0c1c18f030505fe0c7817e86b30d041ac441f868a107a20ec34508393abe2f88eae86af0d041ab436f86860dba1b6c34306d910861a2842088470d1421141238326048a08ec1930239047e0c9811e834f065c0d341a3832e068a0d2c197034906ae0cb81aa82fb063c0be4181831e06027b9c1951f093d161a08f448db7064c7b9468985d21b6a33ec67d06511a1e19486890d0d3e860b980969f3f0f641b84f9d815601e2109c0ab01290846108832f0425198e38c86629f370dcc1b34f9983e63e2a7cbc4a9082d3e5622a83689f2712a420c46f98dca1be2383c6e50e0d3e4677481b28dc31bdc3704f8f818a05cc0844f8d818a05cc0a6453f8ba614fa7c5c17301351a8e77281b28c731a8c31c4f59803a087c0308f589f130ba40b24f3d8be23cf27c3c233017d3ade75b81d89f0b103411d80c09f070fec1ee4f81801a057a7bfc40309f515562f885549efb064c07c81829ef7102c05f4f798ae6173a0b2c19102c93dde16c85c69eeb13bc27280e31ed605b4318c6410c613d160088f449ee703ec14c8f689ee3122c1fe84fa9edf142c286803e9edb0d241f783b08c2713d430981709ed71204071811082b7062416a806102b53116129825718893da6247811e9ecf195c0d846a38d121a8a7a7c0cf09923d3a7b2c6f10c2b1b7430a4f63844e0fe40524f61818e002a7afc7130c7f1b7431f4eb98686140a325c343018e3ae22fec5fd0c953bc677885568c6f18dc32dc6ef0cb53d3e0c58f4e9ebb031400546358dfa18d2340c68106513d6e28a85489eb3062c08a80a90c6a1bf43084f579e0e05627aac21b0aad048607d81209ea713d405285f90db1184e32086d28bf317e43094f518dce190638c86409e9f045431d815a9e9b19ac37ac7030de93d2e20a8f499d92090a7a3c6530cde090a0d4c19703513d161cc835a8c2f17f430b463b8c761c3c31946ed8bf21bb2350c6ef0d413d0e009800a8dd71a7c37e86ea8cbb17f432e4f41844e0fe42ab470d8e1e1c32347c6d10d1d3cfe2fe86389e7b08942ab4ee382e6051a013c0270dff193c2ffc6ff0bfd195e32b8ee306cd3cee13885f29e7311ac1b84f378192002a79ac4a5082d0dc61a18370827b04f40054f3385ca05860c881609e5f13d479785d69e6313d477c8f2f8e2e1b4a796c34508e53cae0c882df060e0cfa794c41f09693c9e19c8f25865a0832791c0830102246258bc27504f22c5a498c92300fe24c233fc67f06513c761fe8f1d09f53c861a0835c9b6736cc1944f1f832e073a1afc34106bd3c761c183dc9e370d0c0054c2f84e230ba78cc2b1048d3c1e27a863b0e1e1b520aacf0702a91b6e0c8807302c51b0e38786c28bf717ec36d84f48d5f1b743574f17851215e478ac3291df236ce33e87178e321c5a313c7030c4d19d66d984a71b55096612c83290cea1c3c33f4f138566381a788c5170a613c3e28b852e9e1b08c417181a103e13c2e1718231067d046e0c9811a82f7063c0bd4f098a2e140a783c63f065217ec3424f0593ba0cfa781c30705793c0620c8ed79dae189a090c19302413bfe1a085028ca33b5c3284ed9889a3b641b345db8bda136c2ed4efd8bba162a1b5c34306d53bee2f684df0bb53be62f685da9def1c3c31d4ef58be23bce2aa8ef186521bb437786828c5709c431547058dee1c12315c0e90beb18ac2fa865303611b1638c86c49ddf1b9c358c7190d613bb63298eeb8dca18aa774cee106c91a6636886989dcf193432745f78bee195a772c65706d23b8e2fb869a8be717cc0d94ec384e63b0c76a4ee18d321b4432a4edf8d260da276ec44b1db70da476cc4190d271a4c76bc7030d711a9e37b86a69dab09cc1234ed38d161ada30cc6ff0c313b46139844b1d953b3e1228ec9082d1afe36886be8d7b1b9435e4ecd836a06c2765c419048e3b2635f86d10ce13b1e00a800a9d8b06c42f9c6510be619ac1234ec383663b0675a866a9d7f090c33585f30ca206c2326c6ff0c9919be372866e9d7b02ac04c46a59d761a92345c6ff0d153aee38186928cc31bdc3304eb988d6108a75bc65f1d6b1c0c3284eb3878a0da2758c1ff03653abe1fa82250aa9) (q (ReplayFast.packedGroup 6 0x83287cc01303da069a2aac21b0aa943de16382890c1143d629d85548d8708ac319c30f041910c619c833504bd045608a84310d8618ca0a8c01d07ee054427a4ef1844e0fe477850f38446006c14986090cb60702878c51521df15642a550ed88d2108a875c2270aa943a62e985808293063c0c88149138518f631e80a8a1cf07240d34f859f0a0da2825c44b209543960f980948b8f1c342e341519e7e185c0a850e3a0da1762835c4e320d5054608a815101511b4e36990e18d8e116286fc5f90c11437614f90db892a048a86cc5e7203e17aa86bc0ff02fd3f9e05f8fe7018143560398164a1a708cc0614437886e13ea868c36f07fa0dc2851c2e304bd3b8e175822903e1281e28b85c90b7528060008ee293d30d7420190a293ab0a842ba49cb88663c824d8c42b082d0d761a0835c932712744c98411096a26340c88195136200541dc807693670e1428949b1832a063c0c88a0700ea00040098145055226c402b89fb13aa280486889b2936327a44e589e521a226c2503c1ed140d4346128842b1d9d433e2ee8548a123113c76549a1832a063c04b499b9342015c028899a934327c402789a0940f433c02b90d09327063c0c883370662270c5038057132627d2503c18f03220cdc1988a07132703248339090931b264c4c650d1940214244ea50cf93d214244e549c784a209124e1c9c313e2014c4e349c380aa015c4e150cd866e0cc415f499380ae01244c9498d931a012c4f846818c6a1a02865c4e3060a05ba864c2d90b89431e1de8096a14f100485350c5802607b40d5505986ee4162861c173018a4142860c38f06d942fe020803b0916102c27d50bd844e0fe42aa50bb868615041ff83daa1730d141a183dd09ee11c285bc4e109be1f4418c88d0a16b0d141a1848b08e142ce1a183fd07b942c6185818083d31244244836e83cb07ac0f2833e83c7078c0f4833e9ef30b9c7bc50af889a1052856c40b0a252efe5df90ad07920f3472850ad9cba0f1c72950ab86320602854c29f03492efe5e18bbf078a2f02853c22d012202fa81bc317206d429618985e6a14713ec245848906b942860d5829d034d071600781c50351427e0d382e3035142762528418a1370fec1ef4029821a00a284cc48b1efd425e16f814102c1425611882dd067d188e31186c0a127113476d5091857e0512847c0ef06d218be317869aa11b02ac0068f9d00ee422e17481609fcb161c7f25089818e11b420f5087819a1204088467f85e60a2433f508581ee047a2c4c3130b12179a841c49b054e048a840c23b018541fe2458499020941f624d811ea0f700340b2507982463d14221463b8c7604427e9c3b91fa541de2ac856f0a5941d62ac82c320e70c5c2a442c38ab21532160c5590a5d099e160832b05850996133833304c941c6006811920c13e967d281d8a0df0f3c0b785fd0d6941b681d85549e5f138c1828f2ea0d70c142ec50698e2e1762833c0c90962051a832c41b0969418e27f85b7028616e2830c0ab0079417e0ac8f630c7b17e431e505d802e069a82dc5551eca029a82cc45504f23d9a82bc16100ed3e760068f9ca0ab059c0f9809aa0a70b647abc0631ead41460b28144a09f05b42fe84f4a0930864824504d80220d6a825c2730d4541260b780a70bf2191a823c3bd0d45411620d84b2a00b06d480250438a2a140a820c3a906ad40fe4188537105140f638686849e833d047b28f6280d7051403580948c0f181c34d503b8dda1c7a38cc5170e3140e6359871ea06f151c2f55035802e0d6a819c315030140c601c82a3024540be25880c9084140b61878299050140ae11680c2a053123c09150278e1a19fa812c1fd0be5408e18582bca043109420f501f8a32140a80ec3450e31406e25880c90845406613a8246a02f09e45b54fa583b63e9280ac2db05793cde1a28f36a0270b8c114833ea0230f447778554a01f15cc2dd500d84e6090a805c4291859402614f9007892a047a802c2490351400e37c8652a0032ef41bb8a289fff3aec7cd4ffd889e09e40774ffb88960d9a7fcc01303920e3c7d34db39b6617627fbc1c704b606a27fac44508293fce0e4838f0a253fc6222836e9fdf00340054fc387323f0a7f6c46b1e720dbc1fe836f071613ea7f5c41f08ba13ea7f4c5b9062617aa7f3c00d00813f9614d859c9fc70f4c7f0c38706d93f7e7cd8f20850b215c141c285065a0a0a7eec2af1da93f6e1c2835a9fb310d41af4fd784e629427eac513054a1672350c37f0d421b5250cc015002228627e9c01506b53f4621a841f00020d7a056c0ad00e93f3e75d8eb29f9b17442c04fcb8a323bfa7e4c22d041d3f1e1c0836c9f8b0e141b64fc380223c827e0c27903653efe31380ee9f7b19241944fbb8d661b527dcc38506dd3ede00a8fb59e423ece24484fa9f6312342ce4faf85023eb614c81029f570dcc7d4c4251e413c5e78b85d89f4f02ac01f4fa5836a069a7d1c35b06be0dcc2128f8786ce3e1634984149eef05cc04a4f5585723d527b6c5190b7a16ec2f085cb067d3dae12180d108293d6620380c09eab0aec19f4f4f85da0592791c34100153c5e2fd87209e17005c1af470f8686065c3874931802e06aa38cc1970a051c3e0098f5c8af717442bd4703878e0da237ec2ff1e2d05560c481548def0fdc7ac46ef890a3d3a372cf231261) (ReplayFast.packedGroup 6 0x24be68980c5194d1946328917100a630da328c05523cd10fe00480070a2a156421f40f5a36a448c0e480f5228910fe1ec907521b2152208ec43f01be032c092811d125e1944284917a925f047421f91fb0012001c32891d91d3a38bc6f88271240a3fe474b4651823a015c2c6920a823b10fc8ec811d0ca214246d58d67242a36949028d768ca3142421f80df023a015c028804b0ca22e3c58591b314e519468c591fb085610fc1a3858d0882099432882551af9194606f8019021a24ca08ed1d9087e037c8fd811d0ca248548da8a85157e2ae49028a928ca3037c02b804b236a2a041388a9d1426129432890f8823b47648fd842b087e037c1a38019021a486490a918b0b1a0474220921d0002012490f81ed218a4284497826303aa0b6c49b521f96a22c649028b56a43b1414719521b80922b4a90cc43f23f6043402b804b0b1a10ac90b80db0c4219c4121850504e2372290bc24904aa431459546238c46105290ac009000e410a908c2492421484e8b582428c9f036c30c864e8ca326c40da8650a423090c8b580daa41f14246d1520d8a1235e2905c5051c7147168e290c4a3f7001c00491fb0a05481613891fca3f748148fd5209982e015c6085205887e14549008271240a47f4282858d1879481e0da90f8a40b318c901c0571875480661391ff80ae308a8fec2b1231d47ee28b91f998d2015c62051f58d8a116a88cc429223147a6128842b222d10fe8f480c5087e47d42c680550a0a3a628fad17723e7015c692443f8012001c28191e90a2e447c0628347097647cc133849723ea10ac02a91f7056612a44be858d087d47de0298e36a3eb01542c6850518c947ce8f9858d0a0a34a28f9c05723e316348f7c5051aa147b66aa80571a5947ae02b8c02a3d347a4282858d19cd47a602b858d0a0a32fa8f3c05722fd47968ef80c523c7344c8f0c0571a19477e65391dd80ae327a8edc4a71bf1476600480071e11194632881b0a3af327c13a8dcaa3ab19cc80651ab84ea46aa8e9c27104ea37f28e8c0572305473e63183d916bd401635c86c11d6a19cc0d890052019342668480c51939473637c90e8a3970ac453f51c99972031469151c799ca03146a751c58492445a8e1c44f228240628e0c05700a22e62567c05100962b3a8dfccff018a32328decd27018a32f28ddcef902e246e62fe8722a36f06c48028242a36b072483e9144a24309cc8744ff99c5e407c02780491d3a2f645a782b11f3e3fe41238445156e19ac0869120a367448c1c79196a3630ac468d51af861a17aa8d6cd25018a32ea5d9c05700a22eca8cbd19720c146ae64382711a31469e2df91a6a3530abc1598d80a34f09242ba4d9d84aa36728d2c3170a8e17a28d1c3b709f546862178c38a33f01540298e0aa33b01540298e32a33711a41b8519987aa13ea8cbc48f22b52c060248b00a32b012459951938d7e1bea1c6c463071a0dba8c8c2b31c59463e0ff85f2a31b09d4874518b8716118c1b75189896a16f28c3ccc9018a34ca8c2c30b02fd460e65980c51a39340e0008b33153e3e9c5e04c779a0603240638c769a07341c0628c96992332440628d02a30332540628d04a2ff2fc40628c028d570dfc34f86aaa2fb3a5c0648d4e9f7f3efc123517b9b46032468251798cc6081a8bbd1770192031c64051779a9a031467151758312062c06a517398c203246045171981203145fc516f8bba16f28b6d1510d2642ba8b5c6190cd1441e11b91069ed300ec7b480409e7f10ac8b5467b8cf61c4a575cf3f0e291bce1288aea837f06fc32ec65d0de545ae2148c3ca2d3124424a90609c9f388c6a282af1c9d459e76484189f7f3efc3355165815601d2377c2cb0ddd458e1398f66a2c3042c06d515f86ee0d92765c6b91d96189c09780ee8e1319cc384515d837619f28adc0ab00024184884d109007d45668a7803aa2af08b419f5155889a0da276fc44d1dbe42ba8a9c31502fd45462268366a29f046c08f8499007d4536244843aa297058403a514980ae01545be514788d60dba7acc0751eb201ea8a2c001071e010289dc2e505c644ec19a82e505c6030403a514385b609828a0cec9082944fe1db80b700f144f61cd803ea27701ec2038074a2730ddc1b35137a11601e289ac2df02c144ce27b8442a2632e0c5c383c517012dae5b58b69055e2d8a897c07705d201e2499c11d126544b618a8182a25708b4060512988ba449e1c5836e83df0c5c2f441e783de079c19f5125871611941b75123871e0dba890c62701d90e961d28416a23f11bc1b7511d8d260d9288dc2b309523b2a88cc253222f0acc2548ecea22b123c1b55113845e083237ec5ed0df93bc60c68ef0a1e7063487950778a2a41da83cc49520f13cbe0c38f2ea1ef0bcc87b49e9868227a233fc2c70cfd3db60a48f6c8def121c37b510587f64412875c22721d543d610d90f4a22300347ae50878522421a830c00d20c1432626790c8a16f136485b50cf8a32433a4e5c3951395443e28a82c2a10b0a6484250758a2a41d236cc4cf0db11b3e18786cea1af0c4486b50d585d24352886c3190bcd442e18c81829fcb12347f25081881a420283ec2a720f940c624c9030a2130a8c08f5107880202fa882c3fd06b5440e21a841f2203000479050ff865e0ce413f50eb87f202947b290eaa1fb11541b350fb8452))) (q (q (ReplayFast.packedGroup 6 0x10ac8b6837706e6128c06f810f000214246b74f97821e47e26b7cd6f1516072483e80408cb7043c07a85091b4238b46f78271183e01245a6410fa22e043c32d918300ae461a32dc10f222e00048e8865b056214248c080570a2a471c497866183fe198275bc1891d6d196e32d91d1021e45c488b91c9094a26c435c86bb1d761a9c7d283c51f2d3e9628a91bc9f2f0d941a583a68ca3092411f86509d6f062c06b465b821e445c07a86098cb61822681c44b22823b52330cd0304920914335866d1d6a19847d281ae9a0706a40d581b503b63adc0d7465b80ae33740628d468c1334840628cb6821f45c4215810f0c12196c027804900ae45b41b983770a12361c6818a2383922a7a32dd1710856182485786b91d761134087865b1d66382a32dc10f23a2196628a8e0e8c13043c07a8e0901ea16ae02b8e50821f47448b8842b021e42bc3608673094614242d582b10092015c12282491ace431458c45ab885642bc35c8ebb089a370c75985151b8d128e21590af0d8219cc35c8eb50c4e3aec226800104e20d9c0d981b101da090c0778edf06e60ddc0f98089036a042c124825102ce0ef402081a90136288a087c10f094603d402b8de4894703d46e0410f8a1245c4215911701ea002400380011f2e09c48e282b1240a091c2f9866b0ce219b40fa81fb0c4e3ad431086bf0e0a45fc0d889b123f606d425191d50352092406d80dd021e04340e086590cb61c5c3048ef905b216aa8ead0431b35471613880f51aea307c8dfce2500962c8a8bfc187031603a28b8d11722fe46fc02b9170a37f46fc0048007238a410c62591d5188d47168df91c50ce245fc158824704e248028fdc5ed0bde16aa8bfd1bf222e45fc8e88515187630dc8eac4a5078a424a8e9c271236d474600480070a05471634c86bf22a20d3485751bfa37e03d402b8c56a37f03d461a511780a6445c88cc0551c6d445e8cf80530a124464611842b222e09240238b15218a358a88cc0530a1246fc25482b31da244648e2842b222e0924023858d1afe431459651c580aa30da88cc053223214146be8c3d0856445c0239216a23347a488c8c3ca37f03d48e291bea12309d484851c581ea011c215850900a638246ba91c5164546fe0298c34a35b072487c517d894e38da747c4a91d1d401602a8e8c81eb104407a4fdd8b9214aa2d4c5d30b5139762278fdc8e13014c02b8d548c9f145c73140f5823a40147059005242a1c2408e8509188e10ac0248e5d1b0e2ccc6e980f521f243140ff8a9f036a0924086864f035d401608e80570e120024618842b0a1235c407a8719151a385408684a513621adc30c80db009609248628b1e9fbb09e48bd4ed79dae105274cc4a513611c2608e87091c16014c08e91870e13047402a91d0887f1c242d6411d887e3a649068fdd023a10fc74c900523a6307c8bbcb2721b3012c7174e999d323f7421f900501be032c092805722fa48148ec8e9c9d33401406f8505087e047402b804f1d322f647cf859508e9401621f9005241a3f7408e843f200a38ec13991ad23b238f41598ed50cd63ad402381b1240e2c9a802c053087e015c8bb4fdd887e34266e280571be1307e86290f9183709240da8ebe887f306c21590d9087e047460f80df019604947cb85091a113e5e138844f082a1ae436086271d6a1bd43398ffd01da3f040d88581201a40640c382f7021e021410b85ed2196093c7de4d09a37e35fa60fc5091a12401402a8c1f0ce23f7476a82b323a9307e21586bf1f2e307a684cd7f00a634228eec44f23b9479e14b8280a3c30c642f551dd8c5a1afc7fe81310831475600480071e1236028a2c275089e446a86cc43f023a436460d91b5085614246b6844f082a1b048ec8673228a35ba8e7cb8f00a235da6ddc5051b7546fe02b8da8a36b14246b14c218a1235b260fd1d91b55306e86c843f023a142460f8c1104ea113c90a8c1b23b2308415890e91e9a406286cc43f21b1460602b9180a1b3436428491b380a6462e02a8d76a1b31424802d18100ae46fa766c5c90ae9194676681a8887f10fc08e80010ca209c48c5842b200a436407a8abd1c6a043402491b316a94366000843f0ca2462c215900504e2047402b90d9021a012c59691b3a4224312802c44f200a10528c5c43f0ca204748c58c67001230dc38c8c69056248140278ec318c6473c8c9c1f3221d462e328843f023a0024000918b089e401420c8057094a1c64620500584e240128c5c057187d45ee25290e923261062328c43f023a00243288df7089e370c613842b082a1b0438c86731bf24516158901892fb04340764651a3fe10ac08e843f0ca209d422784150d8219cc1218249218a24ce02b804b1629194602b8dca887f24cc328842b023a00244be843f00a638d438c8e3705663e5c7648ed4887f00248e49145018a354c13987191aaa013c8fe8b83087e353a8a2c00919d209cc38c8ceb009e0ac48fe8b6f1d8633940f983d9221d25f621583470012329c6e1892f018a0abc89287191bf212ec13384a9087625f2499c0551265436607a8a9a9ff3143c29949338ca2047400489331ff2436406280570e3234b402584a515fa26c486286c10492475286cc2730012015c38c8cc3094a012c4d88af10d7243e475a8ecc9ff324dc0628d2b80ae34aa49bc057198124ce8ee80c523c1) (ReplayFast.packedGroup 6 0xcd447c81d1041a23d2781c18b031a061c46f8f0305d201b40b14f03831a061c0c588df072e245c781891d03a2484c48c521f845a083290ec2df057948660368f7aa42f074448c5213845a18ca906c0ab2419484601d829723f148361888180838b0a540e251c9881a4722905c3490826280a8dbc2e504bd17d6397800a872f17d44f991b7084a06144d7842b13ce0044790835f072e3dfa8edc0fd001546de8ed826913c6276c8db89aea3f30ba419f823123f146de90589c91d6e186c3108eb50ce246da905c25124263ada900c50713ed47fe1d9835aa3fb04e4781c2df1e0547e6119803aa3b7004400789e722c714244e44fa99f5242ba7d5d0af22a23eac4f34fbf8096262a2fac26913c6476c8b18fbf136a26bc12889c9001e06a44ed81b50bea45fa7dfd16313c60d1406389af04a23efc4e4516393c609a48b151db93c609a41249163935e062c0c4921301a9402e17281649d0b012c4f74dff831606240c68187121200b44754121853204826fdc30102dd37860ff81ae8b5b14fc2e985ac8a3b0d0c0cb851d0a0535162259162808702ec0e5839b008535065c28bd909562f92683cd071a2f345c25384a91d01345e74284ab1cf1341e6a28d41094a34fa33ac6751a16341c2528d048ceb19d425584a91b45345600b81a88e0f380c68b84ab1be51b8e3718dff1a2a12ac6f846e38dc612a42528d128dc7476c68d45ad8b5a1c1c3714ddd9bf637746f0842d184937ee6fd900b185137ee217842b1bf547760bf8094a3af0b1c8eac28f0cf9472611d80bea38b090c3358ebb21f93fce187822f067d14760078ff3039214740d351bd821a036a0a7c14f0289468623281230201403e2ac89dd8a5e14ac17585ce8b7f10d420f434da392277427b85bf237a000c21a9105069a3f1c8ee8470869b47546de85bf237a10d46e28c23069a127421284170d8219cc12182690d6e186406d810b000e04142c691d693bb16fc8de89dd032e403c6b145bf93ba16fc27d81971ac6000c8d081971ac60e448e251c39e1a144a8c3d1871e41468679091c48b7f46f4003848d0b1e166420f91d71b890d361a681971ac6000c2df835f238916fe1a691bd1b7a065c6b185710b7e470c41c45bfa37a15c42df8c231b8646f44ee8dbd032e358c1288843074220ec1fe900f886e47122dfc1971ac6000c1a6835b23890d368de89dd000e000c80784231b8a16fc8ee8dcb23f213ec20190d1234237042b6844b1e4222c4445834d1b7d47e62ca91bc8b33166424d8105020647b61888280a3ab36f40cb91c31ac54686465840307f6434444991ed115916fe80791bd13ba36f400384ff0b7e475415491a10b76230c6e682b30b46343446a814d221a163c27d840307f6434444788a923db0d8c6e051d58b7e001c80784231b8a13fc8ea85bb10f237342528dc2a3ab47b42df91d51b9a13fc2db830d201e47748fc829b050147e61868007020a277427f849b054e13ec20184050a26425429651ed800e403c2118dc523ae47762c691bca3af327c6de8dcb0506475c8ee51d5800e403c2118dc51b7a167c13391d5028e0b7c15f830d060e162c0848dcb23ae327c8eec44f10ad47562cf91bd13ba13fc18582bf05b60b742ba84930a5a101427d51d184ce0afc1858146a39347246df51c785b6097a807cdbd032e358c80791c384a2308a807cdbd2386471c6e28445237a001c00184ff239236fc7908c23084a105435b86c10c3219cc06e8245029e0aa40a58d0d056604b46e6900f108547260cb91b4a38f46f40cb8d63000e108421a91c58a1236fa8e1c9dd213146f60cb8d630a0e37228d0c2a909fe16fc2d285bb1b99461e84c835ea3070acc6e65181906e20ec1b1883ea2e3041424a84fa9c3b38741018dbea29310a48d0514583fa080c7075141856229ba318c63102dd44fe1bb81b91ecd1bf626d86fc9de317c47784f2f8bda3cba035c00100d5446e006913e93d327a478550f580a245227d3c3eb21e909660068fa682a306340a841bd837a06ec12c51158932445288bc29f04c142462848d74983706ac60d81a69e7707f479d500585ba0af27fec5c90b6d128e0cb8f42825f04bc2518f4d80aa37be0298dc28cb3307c592412f8a12460432c83431bde3d340979117055e42448e184a70856309a6f7c50900aa37bc0cb8ffd1bee45146fc4ffd8a1203d409791409bdf36a40978d668cb346048b88505200a113c13a812f223637bc2e48ffd0cb146062c691718a0a467260fc271183d3efe0cb800f0015128e2268271094604d40988fbe9e03129c754412f889e47743389019025e04d478051418686011c02a8b551e8636a27fec425021d3d360298f4c825f04bc7fe51178e32358a838c1c9001e06a23eac1690fa93c462e48f10873b0e748384fcd80aa382a7d2c05519293e5e2838e109e9b015471a4ecb80aa38926f5c34d1ff535be34b869b0cde19462fb900d0ca23b52349c69306cd340e02b8c30989b394432dc0571c1119666f68deb089e09d48e185170b92105415486b90b721bd47e640f5a3b203d2251c44d1d961062087c5750492090c7a6857e81eb445c08780f5094603148f644a39986015c251464f8896340c20a86b90d823ad433986512019128e67580c51aa903d608780f509463964626842b23a23b7c3278057078a1962251c65b1f2e)) (q (ReplayFast.packedGroup 6 0x1da603e899a8ebf0e647e946db839e144a367d0cd029118be31783668beb124c20f4533891e125420f44f397422e8c1e28b9e89df06842ba4397856a0df61588d0086d70cb4195825e86b30c44082817c864b137c2f682270a6e3c5218ec10502fd07162d8910c8347068c6a38e8f1d11068e0d18e91095635220d1c4a7094a352a017c3a1097e1a1436584ae805b00bc14c802d06220d620c2c36306f903ce1b183d0805b00b40178dff0312061c3c4878b001603cc83e413d89e60c9418e84e90a6e438a09bd03b0bb103f62ac851280630c4407b8182805f00b40c58189030e242418880fd030600b407e81890316061c484802f0eba1d7c8ed402f8312062c0c688dd001a00bc01891c90a2503f60c4818b005a1d740c688dd030e24243af8397011e244409b80fd01fe05cc00589130062243c1b5836300a6271209bc189031600b409b890b031a23740c38909011a24340e98396826f06240c5818d005a237405581370666071209bc189031600b40c38909062209fa016c02d062204dc09e802d06221b3c0c281a302c605cc13f41a3830a1b3c299802d0622062c0c682df04fe05cc0d187270e4a3e0400541a38bea14cc0168397031602347c0831e830b17d4299813d072e062c0c68185066a0b7c176863309de19720c2c02d0d9e17d4299813d06220e5c0c581850db60cfc83d813f034608b43b1c22b00751b3e2fa8533027a00b41cb833906660a5c367907b1ed11b3e36786db8272058a367c6cf011a062c83d831f827e068e0d1831f00151b3e0c5818d11c20754473465d91c623840e888e68beb14cc09e802d0622061417481c523f20ba483d41c5867207140f84533805a0c44299413d805a0c4409e853385320d6607b827e827b003401683110316063409e80ab0e4e1c94005813781fa04dc0bf413d805a0c440c2813d016a0d6419f815d24190d661cb802d027a02d48fe806d001a0c440c5920d026e04fc1ac800b041a068a1accf27063f1d9c0e8876a83471da40e8876c827f1dcc3ba800a827b00340168311072e062c0c2818d242200ec47086c311c607448fe88e6805b062c0168187031a237c09f806d122e02d405585f5001a1d8c3b08397027a24740e88633123104fe0c3818b005a04fc7c48916827f04fc0078187031600b43b187610bea0e5c0d1813d123a14cc90b41a383b604fc00781a6827f061c0c5802d0ec61d842fa839706b2107448b81a302ca0b7c17682e5123a24ac48d81d1123214cc48a819b135604fc18f89cf13b2095450389d68a673d74367441d85d207c20d1c1870316063446f802f122a00c448f8011030a00644b0907b05be0b9448e891b03a2066c48c81a3214e24a4491840d083a24947d9892706d60d8c4e9441d831a061c0c588df06921ec44904359831a061c0c5802d11be0e5c19a8233045a245c48c81d1123a41ec2fa8187031600b43b1876102790c8611881f083470c941908f3d0cba0702019c30f22ad00b61ac8f4f006600b41ac81a3083a0a640c38495023e059407982e9244513be05f91c9080e14ca20ec1a3006600dc01683590bea3c8436d818702ca0ba43d987b5027e107427787b1880e0eea33dc23303e113be0c38955129e25444ab920b12a5068e0198035005a0a640ed81a305ca069c12f41a383b600cc01b8035005a0d6436d82990bea0e5c0c381a30f620b7c33d896512d2258c0e88959214e259c1b584ee8f630d640b2467b83b6068c0c382df0cf61f643ed894b12e604fc0cd89ab139e095415889d7140e276233dc2df03b6068c0c3867b1282066c02489888cf70b7c19581db0346074418f867b0336276428b82810b0a16e233dc187128624fc4a390a706d62514277c363132207844e9431f83b6068c0c382b10b4a273c0cd87af0f6204fc4a4403386b21b6c14c85f5072e06340c3890102ca0ba416f82ed05ca23cc47c88f7063e125408f84ef0022003c019843b11e2406c0cd89d90562273a277c187031a1cbc3968f5c863f061c0c688f7120a1cbc396812509de0c7c47f856911ea04fc48185a50f8219ec2e2413f827e002a47ac187031a23dc48288ff0ad2003c01988f1033615d44eb47c189de13a42d287b9882612b21acc5f505321b6c47d88fd001a0e5c0c6818706b21cb43978f5d027a453c47c86cf03a223d21acc5f505321b6c47d88fd02ba0e5c0c28187015600dc05a806f1e560cfc18783590f8207443dc4359830e0e5c4ae895b001a0a641ac895f092a047c0799111244207443db4359884a0d241ac804f133d23f6006818d030e23cc3d987b512aa00dc03791111e6e002c4a78951027e401c4ab895306b2482a47dc5f5001a1b6c14c818d030e01cc03688fd0e5a1cbc4809111023e126424a88fb06b23cdc47f83491372280c226836f13fd17d64a6818b031a061c0af800d0156237c04a85f5053203cc367914e8beb06340c3872d0be91f363e687cb001525764b681d112b925864c781e113a1257e4b881d112c1256e4af81d112dd25367819213005a422c1cb894d12b648961958160a4471ecc3da800aa4431efc3e0800a92b7074c14c81870f661ed400580f304fd2536909815f016a422c0c381610656256c106894c92b7484c0af8f03016a058419582991e560e5c0c3820d03aa256a909c15f031a061c006908b11e60e5c8a591350656) (ReplayFast.packedGroup 6 0x157c2a443ad8b2e000c0cb82a505420a6c1538339065a1f847db8593149641ec3f69095075a419c47c820f0bd61f7c3fa853d14f22b0c5505095949613ea83dca4b054a405680a84fa94973edc15082a50fc2165c001829b054e123424b8041149540561fe8f6987fe144a561c2531585296e398800300761fb43b287e3000e04043d7809701c2020450f4a4b8eca001c0cb81051ed2292c528825314b53ede2c982a5054e1d9482390150fda166c15087e105361f8c2cb8339065a419c10785eb0fbe1fd429e907b0a261f9c2068fb6a0f71f7c3f6840b070e1cc404c8083177e2e8c1398be8a0cf0eb43b2818b0fc6001c27f8333065a14d47f1855f0a9a11dc3f88fd51e4e04042f8840b02e61cc415e8227217a1f9437690f6875b1fb41f2876503161f8c00384ff032e0cb408287ef1ed21364240902d0af21fd42f585350abe15343f88fd51e4e17c4205840300fa1cc43f58227217a1b9c37886b10c2a17ec1e783ad0149411e2cd84faa077331c2258ccaa05b334464e825319f1405620083fd20271cc47fcc01d0fcd2a2613a827115113fce442840b0e913fb600f87769fd7216c421823f10f129f60cb8feb04e6291453e4feb832e29c41288a3a9f6f00743984a4584a209cc5224a9d85660abc54e4fb58fda1f9c1b187ee9f67006c01087429f13297c52b8a4f13762922377c7e1106e1e5441e80210ddd3e060cb8a73239629d27bfc7df03361fda7b8c27104e630027b5c7e3004221327b4c7e301ca1fba7aac80306c6201a79fcf3f10ae03843e74f3f81c603943de4f2b8f3a1e941b187a08f47034406687a29e3b3294657844b19513c163b281ad0ed51bbe3b786ef10690ab615684e31e093c562af84fa9e0b0abc1588f0382da46e42eb4eed8be2089433e4ee589ba138c4674e91832e097a747c00704ce0c244a04e8984e22042722c9ed1939349688985489a17015c66dc1971afe342c66d8d25072213ea692ccdb1a4a0e547104dff84a23afa61fc36f08ca23ea4a3ca9b032e35fc7098c3f04a20d341418cc104e2043441989470ee1363e218819706d6083a6acc251187d352614c83130501345e132918099b7336c68b8e211a4b065c2848d7e9a2f000c8ff4d0b8a12388266dc1971afe000c2848e211e4210dc59dc5071c892a8e42b8363109929ee115820c94070db44ffc3d309f527ee1dc835e93eb001c081902d021127c62838cf893db142466d49e9803a006c41b85110fc127960fe81ff21d5277e1fd807881a7034c068875c93b3001c0018879025648824ebc2311e3d0d661ac818093a7220c29e881293a3443418c846d02fd273e2828d82872f065c1cb89c5832e363c8d48d0a938715042f449bb89560ad443c49b98a12381a4dbd1491c3610b461949ab9e7e387a4d2cc0d04a234e24cfc1970462267a4d0c197133f0b740f8499b87e2155a4c9c3e707420f3a423c84701a622ea4c8c80f01a620724c7c229041d26361c7911e93130b740a549758a12373a4b9c633104925c6129883492df07f40dc87de92db15742a64969832e34b40f08d0a92cf45f471e49659a4612946924963800e0b6c8e8496192be2cec1578b0692bf0ad41588afe92bb065c8db495b80fe1e42489c9131a492566284867492af0184031880092ab13fc0cb852b046a07c24a9c019022525462848d16929f065c132402f89a60f9c0174431832e10c24a6c30b2029252e11380a692930cd419c8262928f0a7c08d49458b12153a0c7c103021212540c7494382e6040a4a0c14705be0afa49fd0d109f524b602b8049163124ae0d98eed01dd24a633586b91ed5249e000838511c23ee2492c2ed02c1248e4918a7514f6095451c492392462a8c12b8a3e9247094c1288a42924314648b7491f87220d6a482c35b07f6241248ec4b90845246e21a890a92330d1478448e186b60ed447049178a0a386248ac5091c35244e6ac82b11a69214e4288853001524361bb916c9217052420f49099dca06ba483c3fd0812433a0a4c149230d00ce0a48032920b05247da490382923fca480c1491f6523fe0a4917091fb05248d148fb829246620f3c14903cd10de0a4843683c705240f141e58292079247cc149217d23de0a4909891eb05244f448f382924252478c1492025239e0a48fec91c305247db47db82923faa3e0c1491ea91ed60a48f7e8f6305247b846d182921b4231bc1491e3913ee0a484fa867f052419f41c18516039400d81110c6e07023c5c07121a51db600b81a7206a1da629385128d9f3de47fc419582e63e3c0c8c103031f0a640914149831e06444e18993028e00040ca81910292263232fc71f0dda42f219bc001066d195e00790e682a3121c0a84149829201d227cc37306b90d560dc802703610cf632b81b2867725d4483801d12590cde1aa8420866311147cd41d9837206ba0a4c76909f2052419d8195031e064419b833d0662264c4e180570d9e051c78289ed20ce03144f289f5012a025c4db8271089a07cc823414989f206540c790e513be1db44dd89f10292197c75a81b304e227ea0a4c1db1326052415481d88edb063c0c88993138603140a344f98ed213e41ee833121f6443c27c876907b626844cd47698ed21db43c5899b032a063c1ec80968f1706540c7833d0662083c04a89a48edb0cf41988535041e06540c780951335)))) (q (q (q (ReplayFast.packedGroup 6 0x3c41fd88fe80e300b486a818b031200d40388407020e24440478f7a81b3076c1d4818b0312063412481a101b200fc30e80710c1601a44c5427b805627dc4f3835d206a0a7c4f589db089a26d4222818b031a260c13d835520ba24c412490dd020e27e417289af2016058492283b500de0d8c7c783dd11d127e60c58189031a23744878407046e0d8c060808f12210d564fb89e706ba40d400b829f13d611344da8445031606240c6878b06aa2374476836311de441424a84fa86ab1a240398f8f131601144cc427b93ee279c00b8197053e27ac22589f9089a26d41a0826904fa09ec4f18c1b03c6262c7ae8047138100ae4ed8373005609a40168355130500ae4fb89e7073200aa37fc25113c50d564fb89e7031a0d544e486ff036a492237fc18b031a1bfc0d8402b86e6276c015898313ee279c0da81b91392492668a8249135e49160c5818d22ea009476bc6010c3500ae4c18373053e27ac0c5818d005617fc348836513de0a7c4f5844d136a11141e389991f1e01544e0429f93ee279c1c289db053e26d476b898313ee279c0c5818d030e49141ae89c90372008c3018eeb1fe203aa922c29f136a3fc4493c4250316061c4934ed793ee48a44f349279dae03aa14fc29f018a27044fb89e7008e249c4c546ff8dfe00aa14fc29f2343270402a89ee853f0a7c0b98ff5933201444f7429f853e27dc4f3818b030e1d847638e859d0a262a791c9f71e46279a14fc9e313ee279c1a081871fea491423780fb13f20a7c008800b13b609cc3de429fa48a11bc4fc80fb135e260c8d0829f054634544e491cb13b54916084802d0532048c1c1836ea48706e46ff46238316062431180d69feb27dc7fa89e6a4830dbc868907f09f53fd607c8fb893ef062c0c689f7130626bc21592430c36186430086b71fea49044f54ff59306062c0c6802506e63fd41b7512b880244aa4fbd24513d626bc21592430c321adc92389f90a0a16344fb524788961052922c9af2486186435b89af085610542229122a48710ac75b5193a32606ca920c377004948fe28c90cf0a9e08bc31946078c0e457a4e6c9cd139213d291ec45d09f548ee203852ea47305cc7c7810108ce048a91bc1c3034d48d61a2901ea46712a42558e2e9603015c0298b00a46313dc1ee522f800211a40f4c41f21a207a427d467f858e08fc33f8677056d0ca610e82cf0651044614680e502213d5e18488f287e70fcc7ab50538bde0f9c829522d87f613ea915c4970b3948a600891231f864304244910509f5489e1c2846906dd45ae121916b2379488e19583350419485e49086e2a427005c49881a7049206d48de802909f3109427c512b812244aa792c22b1e4a073a89fc273227d48461cd803ca41b051c872814aa4170cd419c8260a3ff02c404b4f959f2a115434b86f9231947f618c817e8c772fc45f982af0c75433626d90cc8c7b08e414b833e8c77033c264863b02ad056e0ad80610c7947e638c81f0a093177428c854a89d701fc18084e509d64122889c3f7222503ce1f480f29e7b023c88541bf9e7a007c0df51bb89c6022c29e91baa0230a8c0e74eef87d640421e8c3eb0a763e9c77783d0a3b7133c16c8158985f3dc46178beea3a30c5c2f3495f95fa257c5834ee38a563b8c2974f51a1963d4485e51cb837246e61398dfe936726cc1528fb11f71468e24584faa3330c1c479437d86fa33fa8c3c3450965184685e8f6512950c8e30885f90c6a1b541918112a2fb0a9419f51718312133c81e86d8a2df0e5479051578b2213ea8a7c59509f5452617b816ea23f15b42ce511380fe086405350e781c20a3408946d388261344369411b854e046a872c30b030528065008f5c8f17101c3c54f9d801a3e741748076a1c7126c153859ca19b15e42eb40f389b203ca84ac5831f61252e1fc894aa0f7038c089505b840607fc5dd504785b60c2419f4f5b8ab23d6a80ac27908aa03b27f6c57910413f5e129883e9f67125c2cdc3fd09f507160e282a50b364052782cfb31fda1c92617c275185d380670082531bad36ee4918832954b2a947eb8a5c9b2b20644558539115d362e4548feb177d0c7e0038003063d2a96544827915492b0e42881ad103127a67828770838b071482343ad858e0b4c43f429b8a86083a0e2c3ad05420a9c14d81c50ede27a4010873b081620da14dc2a51b160a6c206851285370a9c15082a50b2e2b0c6c5829b10660eb419c832d1b2a434c1074d8b854e0a84152859715860a6c41983e5075a102c204873b108a088c6c58d958e7620ec4078099035a020c5124d8b86720cb4793820f00fa14d482d4597800600ec2058040838b0eb42cb84ff054a0a6c153909520f6433479390e30816100c20480970a92164c1c881c50372065c4e782731b7636524e7c9cf1b1507160cb81c5047e06746b241c5838a006c87241c589fe001c00181c5027d439627f8741038b071429550e3a0f60a94869c55f0a2543367db907aa17f1dac00d8736a14f2e342838ba4a0f70a9c15283ad06720cb4107829b212a41ec1a690a706e6102c1c38099217e3fcc02784f2a17f006c3bd90990ed5429e289836d081a3ecc04c877b0ed61c9484cc08309e542563b88f6b0036102c39e507b9e0a06b4010801b102a102c39b506790be3d0439e4fb789fe157c2a64ac38b2e065c4914a4b89fe) (ReplayFast.packedGroup 6 0x3c0a3bccd950eeb40fc29e853b11b11d6645287c7115e11fc7974745813a10042058ff30f86225c44488148e7f065c8a147338736420a393c4ff038a16e42c583070e4e14c2397c48308fe22c2395c3d709f51c9e16e81e712a91b464ec812d02521f4a31dc5d920d6136c3e745c1862e0c242dc44ef8a76020c5b0407380e63b3427788e289e306b429d8ba287d70fac2ab44ef85c60a844d543d186c60f42263cfe907e70c1c14043e78632026a1cfc4d90e1a1a12193c05715a10b2e0b384451e7e039c3b841c18f5a1e4444487a0834313dc1dd41518e1a1702039cecd11c60a848518ecd11c60b8c2e482a1034208d419f82f10a1614342ac85270b2a1634039834500120d0c28b85650b3e066487c8163073e16e47f490bb11e211c48f0809b0212472483e84ef0ef205443ba888110e221a43cd886d090e17bc1f3917082a305443ac874d0e7e1c9c39787330e8a1cac16684830516039c067863a82a3131c0a885ef064e13c445e87f310c61eac3c380cf038105460c686d10e1a170444a882f0fe6218c3d588a10f0e11fc10c828b059605441f946d18da21a1416688948ef342dc26e87c88da31a143f490f30ef11a160c6847f0d0913be26387d11136233445988a70ea2223443b87a7030e1384094848320a50e7e47181a100e63b3417182a1046a0cfc1a2830d096a0d520d0c5c911c60d0428b852b034213bc87c851308060eea0d0c5c90a2e14ac2ca834111c63b3415081a1073e144c1cd89c90b92145c2958ecd11c61654171832f11fa07c21cfc8e30b92145c29585951d9a23f478641a18a2e14ac0d085130462073a0d0c3410686100c1cf40739d9a238c17185c90542145c4db852b1382276c03989e3214501ce17186d1034201ca478c31711e1278e00481e521f205941868319028901ce004832f061a0c640f880730289276e1a085170b9216e415d89c983ce0eea4e0c5c90a2e3b3447189b70a56100c1db91c2936f15848a748e98ab217aa471cf110a2e17242968405229d237e227827910ad1b9637288e911be022c47149b58a12334a4d7cc970a12335a4d5c71904bd266664485dd190910fe21f90188c3b187412a825315b9262e2c290a4930702ac8ee497f84560c3c107476d83920e643b6493d84e606c2078c38501e124ee2848b0c9273025c8a9809892630d1482149279b5e09546c444cb97ee132c600442988522ffc66c842b19d910a62148bfb085e335a488cc9b191e09545f6490f8e3a1b1c22d4429885a10a45fa4107820e04140628180875f13141d745db8af2176a342c3f70d09132e2258bfa87df34fc02b8d1e875f0fbc1d744c78996243c26384c91275243e2658939099e25fa265c4c50996133449e43af86920eba47fc2b90b7123be1a1808f07b923b604690328bf706342fd44398ada10e2475c25104ae333a2b7c2e70add2396424883b0f76222440748dd9efe066c3d9880d1006222618091ba8dff0334067883c8de7042c8098a5a8d5b3dc45f9468d8506225c4448837109a1ddc44580d101ca15e4600465d8bda36ca314c4c509061b5435686dc8c4b35e46be84291ae50cee19d8021003e1972311c9b7135638e230fcc1918da094c62445db85fe176a30ecb130de62cda30dc5ed05f241a48eb460b8bda136c2bc8f308adf0a842b782608c070c142eb448589ee11ca23ac40509f50d5628b8ffc86a710d42104337861a17a20adc21f02b50a7e89b807684f707b41db8f10822b121408a413587fa102c04b40f186de24141b640e988ea0dba038c43506ae0cdc790402b831603c44c1818d00e2279c1bb80250bfe1a448af80e9031603c44c1818d00e2279c1bb80250c021a3401589f3083e27bc21283a306a103a60c580f11306063403889e706ee00943018eeb005627cc0c380c7136a278c074827113b503c603889e701e2003c8b140f1826a01c44f3802b13e60d14078800a826b276c016802b13e6062c0c68001000e03240638135138226d44f1898b009a09c44cc80ab20fa2392078c19722c501c60388fc301e227240cb8071005627cc0088345026a002c4c580c91fa627041a9804d211a266209ac02b13e60d14023800b01922702078c02b13e610d4900407180e2260a06cca011f1a0b7c0b24071831606240c68071084a26bc06b861b0c0200941b98fd31d0901c64f7807106be00547df407180960ee44c54069802a242a015c18b00e226d40158187053e27ac0758eeb0d2e189430c85ff0c52182c4fb89e7031206348a8837301b2004400b8015135e260c4e4898b22ea249c011819b208201a206cc18b00e226d40158187053e27ac07586270d723bac34b89f71f5503568a883731f5101c6015829f13d627dc4f389db13c603640388197139226bc0c5818904a2188c06a84250c363ffc79040d9831606240c68011002e26bc4c189c9037209440118ed701a901c679180c5234100ae4d7818b13b600ac4c18071139206e40c680230c06187c37f9174805701c44e4802b053e27ac22689b5088a27dc4f3818b031200b400889af0dfe035431086190ce21adc4f182451e42109420b813513823e3c7fa407180560a7c4f5844d136a11144fb89e7031606240c6801706ba40d4212827b135e195c86a80d91a2a01c41b188ed006a243a038c02d21aa062c0c4818d030e01c446e88eb11de)) (q (ReplayFast.packedGroup 6 0x1f3c01582f90af204f43de42f9832e15bc3dd8007000616cc9108425083e1f3c01582f902121ef411f8cd11cca3cfc22687611cae448c08d42f9800e00ac09ec283020600ce2e490e28057001c001859f0aee162c0e284e7005600cc3e787dd09b617b409e87cb08fa0fd42d9922105f2175c3908591245a13ec3e283e5080213142fd872c87eb11f43ee84db09fe167c2de87d305c20c1c15e84bd082609fc09284ad01be4384366413d8056139c249856d000648b47d984fb06b644ca019c02b09ce07142c585770a02001c2cf8033061e09fc06f81030936116c1fa813d245a134445f8f29024a1e1a268c007020607142b69078827b15dc2c581c509ce00cc003830f04fe040c24d845b07ea037c27f859f0b7a108c17082bd024a1e1c09e445b87ca13ea1fac58b038a00cc187827f01be061c273857709fe167c1fa85bd05c20af448181250f0e233c46a88d908fa12f42f886d287eb001c212841f0b160714019830f04fe040c24d80df1dca061c01584e70aee167c2d9922d09f60ffc25a81250f0e1e6c467888311b2131423e82f70be2413a1f5c401012a0f8a1e8c47d0e5e222a019c02b07a20fac01980950802455a1f5c55920910f4601583299f660dba09ec8bf0ada10f2019c3e30057065c273856f038a162c2bb800709fe167c1b8802b0b7a0b8418382bd04fe049406f8103093613ec019854f013604f447281871dca1e1c4578831177e0c04045816d0c8219241e887f5051e0fac292880d11ba265c19443eb851e22bc418808b060213fc2a781970ef213941268b9687a313fc2a78307067e08540cb91990c7a20343bc82cf134e116c5cb413d813613fc2a7830704fe037c19f8371032e1f4c3e787dd0f8e1eec26887b7027a2efc181853d0f5e466431e82370f661f5c39682cf031a020c192824b172d00ce0198903012e433c108413d8f8e1f741f2821509fe065c2a7809b0f6e0c0c29e85d70e3e17e4376813d0e5a020c0538b97038306e45d1413d84761d1475787d680570dc40cb84e70ade162c2bb8007000613fc2cf85b3027a0bc4197830f0a9e026c0e092210f9e1f743e387bb0f6e136c2eb853d0e3e1bb41e887af042e186c502802b134607f44f043d18a1a3e9c3eb41c189fe153c0e28ee503823c7c00c85110a1a1de41e886030e3a1c7c390869f0dda19241f58819110a22ac1fa855487d70fac410881508fe0fa40c243eb87d63e9c43e43d19dca233c4578831112e236404583d083833b940c384ff0a9e065c2b781c1110622bc42487f51062085c04585c723ae19048a48125025224943d645c7832e06744cb41c1830e065c2f686030e421c5c32481c1044a022c29e83eb172e2e8c5e188350fca09340db845b849619f2112c80f0fbe1c6c112821d105214943fb43eb811614f48a48bb5055e2f0a0e0c86f10761fb440c821723ad04f627385b3032e15bc0e2858b0aee167c13f80df07d604f40c38ee508b6171c2f683050c061c8438b864902e201f491f821103822394176833f042a1c6c444886f23ae1fb238dc81323ae1f7a2e3c577032e220c45788490f5a1fd417b82c705da0a3c272852512062034418809b11ba022c0e88b8e89cb22bc0c390cf11b23bb4320817100fa022c108883088b704f427381c50b16167c2728883115e1eb4176833f0c7a08c411590cf0ef22034418809b0116116a272cee50b16071413f80df0aee0c14301871f0e421bb4324817100fa1b0c0e082ed067e18f410a82370ef2154c3aa8081115504f60cb84e70ade07142c58577000e000c2cf92210f9e1f743c487c70f760be426d82ed0bae0cfc38b813d0f5e18f4118822b046e433c3d9809b0ef21edc396808308b707445da413d842a17b417c91d7031a04f4396823b0fad0fae003858b038a09fc08180df09ce16cc2bb80030b3e116c1f5872709b6171c27285770b3e0c1430181290e4221bc324888902e2204c03e923f0421171e2cf857701be1c9c26d845b000e040c2c580030f0e139691082f90bae1c7c2fc87c7210640c400c80370f5e1cb404b83ed044648fc10880a701061eda1f5c57709ce16cc2c581c504fe037c2cf845b0fba22bc2d9888302520bdc2c581c504fe037c46784dd02da191c37681c50b9a0cfc10a850b07d6236222dc4e5119e1f7444188af112e137417b812906c611fc0b6845b0d8e1912272c4e50e4e171c433871b0f851c9e3e788750e3704a43c345c7800e000c23f85c724421f1c17c8363121e175a2e3c47f0f0e180c094871d10de1b1c1b1845a89cf07142c58577000e13fc2cf85b90b6e0c1c13f80df0206126c393922d0f56139c3da84e50e36171c44988cb0fb222b423f8363121e180a38dc7890f4a1394795879d0c0611fc48744e782824872272c4e509cd171e3d584ff000e162c0e285b9060e09fc081849b0e4e48b42bb859f099e1ed42e384e789ce136c26f87591115171e27f85b90b160c1c00381c504fe040c24d8727245a1ed426782d903121eac2f680df0aee167c3d386030b8e1c6a3d3c7cf0f8e1e9c3e147ab89fe16dc003858b038a16e4183827f0206126c393922d01be15dc46787dd11b622bc26e81870bde1f2415e82df0f551e9e23f836307d21e9a3e4c5ef245a22bc0a087ab8f6a13ec3d6889707ca133c23f83630f4f47d4341479b8f8a228c3c3cee5060a) (ReplayFast.packedGroup 6 0x1304089883f05b60af4092816d0c861b2c02b84ae8227159446585ef030e0b4c2e281c50e161c54320868702e208540fa807d067e488c4104111995e07142c68197191632b439f8fd680670bf40cb8273191600cc656805f84a620fc0e2873e8067001c2da84231952230c26b85b111961304154859f0aca00cc12482d30aea171421284930e16105449f86410d72329465381711d761c0a019c2450ce21afc20a842500e500ae00384ff032e00ac089805f022200cc141885704e609d40e284e5107e15bc2dc85b705521cfc24e8571083e32a48b3824489cb0a0c42b8275032e09cc27244d18a1233fa17cc44b089e32da088c05f02260444015803309a2139c2bc82f90b920a0c27385790aaa092417c8565038a13fc2cf85b70aea2184249811f212e0b2c3b8879721922bac84345558af207140cb91c71065139e14181c5000e2194139827509ce212439f8571083e12b478e44e7832e13962738c8a89a300ac019828300be13fc0cb85b90ade13444328883047e2122268c113005600cc27f84ad032e16e42b78111000e15e417c856d083e41f4141885510660b2c3b880d109950be60e28283000e000c871859d24560b2c2498f21083e10a442a40338056001c0194285850a09441298c5a850b367460a4225832e187c493819704a2187a02fc1130056001c02f8225050a00ce084810305320fcc27f80330b710a1622584551966332c80d8284844b017c088802b044a12b41418cc720fa0b2a112c00702060894626405f822600ac00384ff00be13444fa81090206208414c83f30b7221d41128e091ba207440ff880705f2394a268c28310ae12b4262ccc704f23742256c36f092e24fa142c05318f9017e088802b000e017c14282d78936040a142c003032e0a0c42b84930936125c3bf8f2101c207de6628509191d017e089802b00be07dc4fa828310ae0a1480b8b9a850b07dc01589f5050a01446644285805607dc4fa828310ae017c793811101c2047c3bf41f780be233c08981111dca00ac2cf882103ee0c145d58b9b03fe41ac390864902e2037c13c828483ef044402f882106c2022c45290f107c5017e03e8111119e0c1477284ff032e167c8cf90cb0c86191c32486770bf21c842ec8535036e017c10783090b8221d42b782b7058e20fa02fc22d045208bc3a78807118e017c7b141b78136025420084fa827b10342a44113822600ac2684113822200ac003811303ee12b416b82a9000e107c772859f050604f443288570596180c3908649036e432c262844d044a38ac8128dec898b38ec8128dfc895b001c015826902120ab4138834d08b7015c6fb43f581ce09c443a82af06990ab649b8ce883ef13fc2dc802b032e07dc6d485c90a0e3a920fbc05703ed08961b78499127d084e2848e8283ef00ac66d411382223b94015800709fe167c08982130b720fd4084886510ae180c39087230e2e192466d884b055a0b2c8048833058e0c142f68187055e432c03e9007050e0a8c793868703ee0892156c2ad19810fd627f82130b7200ac003828302060a6424a911e842700ac003821305af116c08442138552044c0888ee5030e00ac0cb859f0506219442b85ed060a180c39087230c9204f416590091066084c86582d7204a35646bf42d780fa065c1a68d6d1a32092c12682bb0d0e08540fb820d1021084e01581b780a6336a09ecee50506219430187210c920c146578cc10f0e05c4092807d03fa04f440841138222061c0158007032e09a417e8109036e233c0738caf04d60fd425681250426203416b902d0226212216bccc1032e32740ee89bf0b3e15942e488db05ae409c2e14213998232bc0cb82dd200a0cb4197830903e220c40d681fd0fea2dd41098f1e895b3b94643816d0c861c3425685650ada13fc2cf85b711b6050486487ac895b065c4f88c9c87eb13fc0cb85b9110608fc2568848836f13fc0cb859f07ea32740db85b90a0e15b467c43f5832e038407382710efe35b480484e7107d06de77286030e42192417e8197195e330464e878702e2049403e81fd022604f4273880e827b0c2491182bc8227065c16d82bd065a097a088c02b032e167c3e787dd07ea0a0c3de82ff0af2433438e8635098a139409e87611e7e12041468111022632bc64e81b904a21ebc3dd829d238d04f601587dd027a1f2c1fa84c509ca1f3c2cf82830f7a0bfc86687230af217b480487bb0aaa0a0c3de8289032e26f46578c9d049a1a1c66081f503ba06dc3db87b30f5e0a8c7ab45558f9e0a0c3de8579032e09c46b684e784a230ba272c7cf05061ef42bc8e1300ae3982268cd0b1cc113163e7859f0fba00ac1fa82830f7a0bfc86687230af204f43e585ed000e000c27f81970b7248842628f3f0ec240243dd82c7051208fc4fe8dd91c263634343821503ba06dc3d987af0a4a404401a87d7044e1cb2262c0070006488414187bd032e334411f87bb095b15cc13243f5827a1f2c015800709fe04240818299092a0fcc88f85b885f314942a5413d8fba1f3c015800709fe109420f82f9027a16f43e9841307ea0a0c22dcfad07e50fd63e7800702121ef42bc8e651bfa09c467742f98fba1f3c015800709fe16e43ec81c507e604243de857905f215942b4873f0f750be6212819705f2471c2ba42f99cda38141418cf904e21ef209ec7dd000e))) (q (q (ReplayFast.packedGroup 6 0x478418c855f0cee13fc34083fb08061534289822b041a05cc01946818056478434f83190abe13fc34086c7067e172c29546c7845208c47db83fd21a51ac6399840e8c73213c44f886b0c7220e2340c02b0d02478234fc4f70b391a062af867989fe14ba33bc4ff080212bc046854c8c7b2144455886f107618e62f885df85e619fa257c4ff0802487c2a6445784de437a1f5c993097e3eea166c0190c210ade1eb84ff013210342a6418587ae0824059809882a3231c3a788cb217a1e94374870d219100ce00181970a26073c83e803c805700cc0a882b700560a0c156907d059500e60cb822b039e47fc106402b838a0adc16690d1006600ac2ef85dd0b0a00e422b84af030a0fac29dc22b041d06162658453030a1f1c40c88ab0be2086c29d874900fe16d65b48b6703fe2dca29dc85110320bec0c38197013a08dc7f981cf067e11fc00c8035058a1dec873828d0d010616265845307ca065c2da861b081608dc0e7833f003200d4162853b0116204440a876b08fe061431c90e68a771ef43db87d70ec20bec10d853b03160a3477a461b8c361edc041872c8b6b2db45b983c516dd12be16690d1056e00ac2ef85dd0b0a00e422b8003095e16d489e461b8116020439b45b5856e0b34868802b0bba161401c85df08ae42b2257c11b215a144c09a83fd042216d430d863d095e006c85f87490a761d52257ca4d14aa12bc52b463d93d21b945b3461b832e32ac64c81b914b116d610887af0e621fc43f687df0a7602045b9445787fe103420484cb00be046c28684571e0a293452a8a5714b212be1e28ac288af1bcc3b2405f881a000c7b74039805616142ee85df056e0b3486880330596046c00c805f095e115c01c80350a1a16d43db87c30e5a1f5c1f187c70a760d8c0418bd28b6b039c408885f109a1cf403f91130c1a1ac42da83e310a116d629d80f288af12bc00c83e50006115c26285b501ce204442f861b007e2134200847f10a206143758fa68c37102c1fe873d10a201fc301c53b0c2116d63de87b7035a144c20583fd0e5a42643e344c580061034204803e88af1f8c07387ae88a70254200809a856f00ac00382b6888f14ec0418bda85f301fc30941518056001c2bb81510212352408141518aee0b3486883e5006600ac003828305f2104480d8423083e16bc2da815105961154229844708ae180c2628d310f7a212c09487968c07167c13a88610bde45c43cb445782c20ccc80341518aee115c30181510699180e0cb8273191e180c1d985091989180e27f85610a5517ee27f83fb07fe14aa22bc2830f7a212c22b8851206e1004408873d012a01fc5b544578f7a0bdc22b8b6b011618f222bc7bd09ba01f409a8171109a191423f83630d8e115a17cc57705060b348688033005613fc0cb855509ce1ef430185fb08960be430d88510cee025c04d8407081a02bc771467796da07f431ec08110221cf418b921e8c370a0c81b8401102202540fe8b6c8bf715541418cbb19be17ec426836310a240dc2008811012a07f45b845fb8f7a04d420583fd0bf62dc2301c7bd059a43440198003032e237c22a8d990a1239cc1d9835b026a102c1fe8bd10bf71cf40408850859b0b342e3c49b09f517166cc85091ce5170e0da8dfe8ae738ac02b8e8c8ad3084c6d845559e3a15546f6844d1bf9155622784551bcd139e139827920751396677827319950b36166915700660b2c0038109098213ea265c20f042208b404b44c1800e000c0cb8497092645bc2ca836f083e132c1328429107a23ac48842cb85963cfc3b042cd838a00ac189816a806700ac0038033056f04241898103053205ae2c28280822304440b582b7173505ae0fe82011bad0446166834c80bf05ac10740338f9e00ac0e281110bbe09fc42b805f006512be0588094859b45145d542b783fe2f0a0b5c0bb000608441158135007d00ce0e2802b0222177c13f88570bba1f3c019887505ee065c0b58cb3191e328466681ff1042083c4c7822b045a08bc40387ef0e9e231c0ef828b1de105ae08881c50056177c13f8857006621d43e7823f107e05ac094895d0f4905ae08881c50056177c13f803310ea215c11f883f000e05ac63d895d028905ae01988750222071401585df04fe215c11f883f0bba001c2cf815112ba05144cc81ff1b1e20820a8c057194d04460e2803310ea001c0cb828310ae04440a8823f107e05ac15782d3236e05120b5c34d04e633020a8c033005605442d7811110ea232c16687cf02d6014c659416b85ee167c15b867919921924028816a82230a0c088405f81c2017a0a8c28310ae21d43e78007118605340a884af026646aa257c28310ae21d43e78007118605340a8813305a731e41398c8682a321d43e78007118605340998d3b18fa09e46874033806600ac18681c504fe044679f805fa0fa1dfa019c02b032e00cc6598c8d0222159402f411182a2044442b4151997e32cc1a682730227163466040338f9e00ac18685b5118605442d888cb022200cc42b856502250546092812b057a0b7c3d2411385fa135c260859f02da0544321403380561f3c08888570066065c6478507199d04462c2828280670bf42da88c30b62232c260830d030e065c2cf8033022209ac089894f107e40b416985dd0ace17bc2e28cf30e2a07fc3438821042a083a089c4d71196) (ReplayFast.packedGroup 6 0x1cc132456385da0542056c02b02d605dc2ea90630b9a000c01784fb092e124c79081c509fe0cfc11980ad0342158c2974233846608a404c46cd89fe149411a87c10b711b262738afb04e22ce219dc4ff041225b20b5c02f09f600ac19d910b02d603dc364416b80560cec8858319038a001c0b581048d97080c100834c8c3f12f4369433b805e13ec2c8833a888f034c37f876e8677187c01585d5203600bc27d81c509fe47b4364818321ca0cac19783150b72126c19d802f0873124c27d433b89f61b240cb825f092e000c27f854f06e23c84223868d0ef21494286914f0a463f9c020843900f601944a38a1b03fe0cea364c0070d59187e01585d5203600bc27d81c509fe15dc36481430b7247b427d849b0aee0dc400384ff032e04140c1856f09260cbc18a80670a9e034c30f877918562ff446f8c6a8c3f13ec24980d30006125c7908197000e0414292850d229e148c7f3861f087201ec03288df15b51b262bb8007029648341f986ad89360412344c5c90b3919fe78287311ff21d9221cc34d1bba21cc40281d110390f461b88555032e139c0728ce1193a33441e886ac81a7034c3d1877c813f23ac5f94067907e20cc2738554805f15840174043832e445a017c50109fe065c0e2802f0816101c0218513046e073c05b852f0b9a47e2021c02f080e13fc2954033866a083a017c02b005e14ec0e290d109ee0f9427f81970b3e019c1fd8403076e19fc344852d0ade17242e6859d0aee162c289831104fe03dc11e833f00861de404c82150872027c3ad875500661d2204fc09f1e561b240308b34813f2ac45a5809f17a51b260cb91811e56018430e443988721cd2344c4ff0a5216e42db830b0286401233fc40307f600bc01585d50cfe0264340d225030119fe015802f0a7608f428944398ef22034403880b10061ffc3fb84db044e3d540418eee80cf00bc0e284f70872162c31e859c80cb01940338800887307140158003062209fc07b867908720ff401e863f93ae144a31ec4ff1fb910e6015802f0a760c4433c898f038a0a042bb83e5000613fc0cb859f0ef202640c0901b0baa14ac2e485cd0ade10e419f835f042a18e631c8bdb009e38c231cc00300ee065c31c863d0cfe0eac31f8d9318a23a1c12b873a8cff228c44f803389be00ca31fc1970756018c6c98c511d0e095c3ca463d8f421d2403188988c732b540278b288bab13fc09d81390b7914ee27f854b0a920f5c18a83fd041a08ac28944e981260842223c1971cd636dc7498c7307a309448c0423d862a14ea019d06d0ba900be0198585005d06264eb852e825b001c2d785b10295041e3c787f9019a1d9a033c06500ce1e3a017c02b063213dc00381c5020e16bc2d8802f029642ac18e812d0162048a096c02b0632001c08385af0b6200bc0a5831d2156065c019856f038a1a042ee84f70006167c11e812d131e0bac04c833f07fa08c401f8122825b0f4433c83fb0f421d24455886f10a222a441d8189043e17c409685de87a3202c3fd878f0ffa1cd43fc88090be2089c1798189025a19fa11ec02b0632001c08385af0b6200bc0a5831d215600cc0e285dd09ee000c1de8099041e08ac89e812280cb0194030863e80cb1ca4032879e805f041c2d780070846065c019856f0b62071434085dd00560c64868859f05da0cfc10a8689042242ac1f181251b1613a42f8823d046610e431e8bbf0a520f44358818d0c7200bc1d08447104211f440e46b18e7a08fc3a043d1907e1cec41c883d08fa0634017423d8b3e1a0408385b1032e00cc2b781c500560c64176833f042a16bc86885dd0d120f8c8558125000e108c1088d8b047a08dc21c851109d20f941e8463d8e92063431e44e987c622ac42f887d108a08fc5df43d18be2155c37386ed0d920f44358883c87a312f41e886cb031a13a43dc874e8d9718f426986d48d631d2c4398855031a43da11ec1c506320bb419f90ad04791a260e2802b0632041c176833f0166059400183b703ce01e221cc4f7000610e488283910766103a342c4f70006057e47e8078820f00cc2ee802b0632041c0a890ab0d0a1a24057815e8d13000c344807902bd1a261fd8099041e0cd40b046858056422c0a8c4ff0276054231fc74700cf255c033873489df08c428941078d0213fc08384030a55041e2fd8106899f1cd400e8766820f1a0427f8107080e14aa21ec197046e00d40e7410780560c6401985dd0d021a2404c90ab024a00ac18c80330bba1a0434480992156406c0e284f707ca065c2cf810700321ac419f82c50b1a099421e84cf09dd180e0548227043220a2277c7290f421ea43c880830c05133e04c84cf11ae1d5c456882d108e13ba267c5ef0db2133c38887130e1a1bb431f815713221b5c463875511561a1444846b18006072c01f468589b21a12344c4ff131e14b2083c1c500560c6427b80992216048c083468180661774015831909ee0ffc20686770132442c0e28585020e017c0914677845e083a1cfc099221500ce0e2803282a304e42dd40338056478429a8319000e167c140855f0cee1a7c2b2803321560c7403e83d7030a0cfc2e586b107ca065c2018513039e00640a8868909fe14b20a8c151073e1d5439487570e921d0c2f88189099e432426c847f20790e7e30887a911ae22ac44884cf219217bc1cf40338056)) (q (ReplayFast.packedGroup 6 0x2b40aa85d5005605440e2909482a315b40a84155815a24940a8c0ad0466000c01e802b09fe065c0a88155091213ec0e291350b720c6485585eb030a073c8694155805613fc2ba8161226a0ccc84a85b8815b08cc00180ad00ee01d4293810789de041a096c1c50c7d033e33b8098815b033c0cb856f005602b4067894d0466000c01e86ad09fe16e418c90ab0a2612342f584fb0a860ada083c003020d033e0678155000608cc083c03d01ff065c0e286da819f000c05682330056033c24484fb080a0d6c221802b09fe122427d83ff20ca15b42dd85b7061642c42f585430131033e039812d020e076c07f8233019e0a3400180d30d9a055401e84ff032e115c196830b0632073c2dc852300ca18743774457815a060417984fb07fe02642ad867685e7123401542e3891a13ea0aac0ad066a408c197817f0672041c0ed81bf005613fc84a86391f61041e119810702aa08c411a8512851713ec1fd85fb0c7a1a22083c23301fe1fec0df819704ca041a0dfc02b09fe17240398f110a5a122423a41078ffe133c001803d032e041c3fc8457147628fc51c858d148905561198003007a00ac28084ff032e47e44d0832b066617340e785b9212a00ac03985eb21a62402096c0ad0466000c01e829b01fe14040cb859f0ee21ddc392875d025a1d9c0aa876f05120b440df91f913420ccc2e68773039e1e1417987650bde1b641119026837f08541188229046a1d944f481bf0f0505560cb82e3086207c2096c7770e4a0fdc3ae8003007a0a6c030812d0d5a1d94782828b02a91ab60cb829d0862073a096c7250eba01840ed8003007a1dbc36a8f050eca04b4192c1c51e3d04b619a822b20460c7c3b9823f163d02b61198003007a03fc0cb81c502ae02b43b887250eba1dbc14482d1025a018436a8f050eca14340e7822b0f061dac17d8ef0825b000c1198157007a04b2056c0030466055c015803d01fe02b4096c12d20c60c942c68689838a000c01e84570a4a18fa22bc003007a065c3ff87f9099e248a192c02b091a0714344412d8056123427d81c5046613fc18c85eb025a434c2af82d593ae14b20abc02b091a07140cb82650ade097c2b89063065640bc066c5830bd6280c23840ad891a13ec1f281c5000600f414d80cd106e20cc3ca873b015a0a34030815593020b52066c1c5024a000c01e8155019a1e740308742819b123427d81db00ca0fec20282cf05220f9414d86c9090e033400e806108ae1ab453e87a10f5209bc1398583064a1eb2066c2cf024a1ca43aa8749019a17c436686b102861d4c26184d31e0e055a0aac2cf0522000c01e81970da61b2436a8021003a1cc439481cf019a08540aa46d5832e115c507825114151b4e1678291109a1e743a180cd043e05564c386cd15be09bc0aa46cd832e2b8c60981e118611b263b8873d0f2e20cc06686f68d5b065c1a68a7103c2284222bc19714ea2a340f08a1485ab0b5410f80610152284422b8a14888f086c1138736846708cc015848b09f6100c2048003088e01e433cc1c5005613fc31e81e71f62425418581750c7311b48c44447838a111c01584ff0f62122c27d840308120f9428081970b3e14ac31e852f1dc617347d8909523f2153404c87790aee0e4419782150302175431c44c99006202c29b880c888f00ac24584fb080610240cb863d04c908ce015848b09f6100c26487b1065e060c11984090cf1034e06984470f2917ae2c185ea8aa70e6c27d44c98056122c27d84c9070e11da264c02b091613ec3d884ff120e130404c817d221643942de84b1070e1212260c315041d03fe01580ff0b0e0a0a1ddc4fb000e17d2142c2851caa31146c240ad8032008400e87e10e7608dc78f402f8632126c2c2831c805700ac0e2802f09f602b4177c591000e47b435640ad805602b48fe84ff230a16f401784fb0a02001c2498f28857336342848e4c83432144408853d10c902b601784fb092e02b2072c4ff0d9a152a056c02f22ae03940e284c1000602b4015836f0d92023c01e89d702ee144c36685410bd5039601784fb0936001c01580e5005e05d427d81c5020a056e2c8828081cb00bc27d9127005e13ec24b802f22ae130400180e5015a00ac364808f00ea406c01784fb038a001c0cb91ed09263c840ad814b0572097c17781a100c90bbe001803d00ea0bbc2a980cf00ce034c6178ae282b7000c01784fb015a00ac07286c9011e124c79081c523da130401e8075077a406c24e83bb00ca0bbc2a986d3162e033e3cb87fb109a215439e83f7019e132400e815a8da72be476e8af48d9302b401783dc8aa70bbc57d8a1b021a2bb2260c02f0b8d039601784fb093600bc27d849701c90bbe3bf87710d92155214dc18d0981039601585d50ac6054409c813b015a065c1b7829b02e615bc0158319005e059402d80e50a820bba072c02b0632071413f808f00fa0cfc10a802f09f6455c2f5853520ce03947a085530983062c39240e5918e1e0c07284c08aa717c42a98f410dda1cec87b874085370714017802b000e0f84885892102d747b408240ad805e0714015816b02ee02b414d833f06760bbe8ab85ea853702b401784fb005605ac0bb81c5066a158c09682ef0006125c2498f21093613fc0f381a10a56143402080c305360262177c02f09f6124c0158563015a04b415c819705de) (ReplayFast.packedGroup 6 0x16cc03d81c5212a0c6c2898237067d01ee015806509fe0cac03d82e70bd616e203dc333066a00ac03280ad016616cc1b681630136001c27f85ef212a03fc2dc87790b7a144c83282ed006a04042d7823f02ad0196056806309fe1754297809b0006065c89a807b239202cc0328ad70a0e2b322eac5d500560b8c20287790c070c342f545d58baa02b404d802b0bbe02cc20382e28bdf203c41d808b0f751756056809b00c6000c27f852f226a01ec8e485d482af064c0ab45df832e02f20abc0d302ad1756059806515a9055e6258c2b18762ff479d8b6080c700ac0ab80630b67122c20584fa82c71ef4428808b1021018e031815702c602dc2d945af977e044440c416380c6055c2d7912b02c602bc2d9c2e30055058e0b182108b5f055c2d780ad0056114c17145af9ee604b22b1c1ff175913365cf81ff175d0a2e2848bc882af00ac2468156846b289c0ff8a2482c713fc87d85c10bc214942a44157815a00ac22281630a4a055c0e0823503e643ec83a85c9077a1ec45018513036a0a2c26689090a02015c2838e288a03141c74544cd869a015c147c5071be90a2e0cb828b12120d340278b8c846b00ac27f854d20921ec427d8fd507f618f20abc0ad032e0a3c0ab823503e61b2c04a8473971e07fc5c6423582ae00ac0b18525046a1ec40cb8513038a275c00c84fb07f60f940da83bd00c6016c22284cd042223ec1458909069a015c6b3428b832e09366cb824b80ae35d20abc28f0056058c29282350f62065c28985c91fca071484a806303ce0bc400189d7003213ec1fd807707ca15bc0da88e100b602b4145850708e613347ab821100fa055c833824b047e09343588ef110f913364148737102e111c4cd8f650c0511ce0f986cb012a10765db81ff17490a2e27f841d051616f220ec02b077a02b422285b3063607cc10888fb12ea2424626428f8056058c29282350f62065c28985c91fca071484a800300c613ec1fd807703ce15bc0da83bd00b602b4222828f00fa114c47d815703e6107470084731212394a239c2531c7e015c74f441d832e0bce6d280571af50a3e056821106360a2e15d9134846b02b404b82110166058c29282350ef22f0c0cb8b9700c6016c2e48be704a609940ab423582c6149427d82350a52103a11ac16309f6149420181c5005618f484a41c18e56025a0b1c4fb0ac2018c27f88fd0a55018e05684ff00c6149c29481c102c60bcc27d85fb012e15342e090fa82c70bcc0b141db88c613ea0e0c2f300c61ed43b4819700c614a401584ff133e08c42dc81f1065617aa0b1c06301cb101c27d4063832e018c292823512aa268420e832b09fe16e42dd80ad000e051401584b511d2117c2b084fa8167186c3e3874900fe2062031c02b05c6065c31e850109fe14ac17591f9241608c410a832f015a3b8c2f7809503b600ac1f284f7016640140b180e50382018c22b847305161cb439b87550e76061c17b86cb0be2158a145c0ad0c36063414582f700fe1e44407882905a20a3c778428b815a00ac2cf87d70f761f1c2f887b10516177c09087bc88e713340c684730fae1edc3dd85f10d960bd42b1c28f058e3bca266c72d02521ca2239c12912b5115e3df874100fe204a031c19709fe14ac1758163065e40142f78ee308ae11cc5668b91171e0abc3cc874100c621aa239c197241608c419c84730372144c3638ba3212a1ec43bc44739452289c51982af12e1115e0cb8b7b144206e45bc41c18f5e1cc43ef87eb0fe21f843f2878d00fe0b1c09484cd00c6417a072c003227902f65f38507172d02e65e48509172d02ce0cb863d0a0213fc29582eb23f2482c1188339015a3b8c2f7802b0b3e02cc07285130f621de405e839b0f6202540cb839101723f94066861b10762b0c70040cd838228c205ec7790f5e1cc43fa87f10cbe41aa05ccdb50a0a364a059c0ad000e16c42d7814c815b00ac00184ff015a02cc05c91c9017a101c06681518bde14aa066c4ff015a000c01580b3017202f420391c90a5d02e60598457015a000c17984fb080e02e403d813b0d0102e605682f309f6101c20680b3017219e40be40b9815a054401582f309f6102c1b680b908ae12c42398175019a0bac0e2833e819b00ac17980ad09f6102c22b84b1019a418a0a8c0b308ae02b4015840109f605440be846109690546001802b015a02cc20080bd09f6115c27f813b07be48c42328f3d02a244b42b1854a88af18e401580ad0166115c20084fb0c3a175479e8465246118e601580ad0166115c20084fb0c3a001c906846507b902f627d848f0179115e0598639015a0c640158f7d0c3a000c3448f73047623e40e684568d1318e405980ad0632487c01584ff0a9a17aa31cc4ff0c3a16f417984fb015a18e431fc1c50f8118e6206840b046e144a05ec0bf017a08dc47c461d816613fc0c090ab061616f22f7c19705d619ea059c02b091a02ca2b1c5250a4601ea059c0ad09f6102c20680b3016203fa22bc007067e1f042b1814a819f0ffc06740ad805602b407c907c8467028c7a0860f112222dc44f86a90db9055e39d8f4110890546831815082ab160c23b415189fe47f48c285b8815b08cc01584ff032e02b40a882e5038a12340ab856f09f625342dc83190bd642ac0c2833e82a302b4119802b02aa17540a8902f019b0c6424680cc82a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc0ab43bf87c616ba169c2e705a506560628194876f145480742e781be46aa168c48120f5077618281dc859f124c88f4289818a250a13bc3d906d906f60dc81bc84db031408142539fa60ee40f690f9218a143c787905d002e0d7c3679034804f009c0d741f9800203c20ddc2751bc5054e75d815306cd03ae283919c80bb162c24282e280471ae422686270046059c07780eb021a01740dd8049186209c461141bb95be09c4571405d81ea1ae422686270046059c07780eb0376043402e8c248377113475d836702b30dcc7e9412781ea30cc02b8c4e8047113435c8ebb1f36008c35c8ebb089a3ad400c80f501860d9c0a9827106d2094c1de90010136025c0f981af036a06e42898d8321f2420206bc0531c31030e07a80c31bb5016602c8d10818703d4052c0571b7d01761388c4280b3014c6df40238d723aec8aa844d0d72189c30083bd00b2012c02b805500a20efc1e180231846043407680eb05fa05bc32186470c823bdc2fc805d06e600a401282230149017608686b70c320004790835b084a035c8de8eb705120b440ac84ed0cfa017404b8b9880bb085400c80c280471ae475d800106ce0dcc0a98f2104e209b413b842518621adc30c86b91d6a189c300810d01ae46f475b80eb05a205bc32186411dee0564276867d037606bc10c802280b3016422686b70c321ae43138ebb000201741b3837306f23c84212815304ee094c0fc810d01ae03ac270812720dd094e75a8627010e02240758021035d07e635c844d1d760d9c0a98271188d054e75a862701da00840d8405d889a309c35c86270c02043407680eb09c2021c02e83cf06f20fb4012405d85fa1adc30c86b91d76000435a85fd02de049c06b84251fbd01661de86b91d76113435b861900023acc1e683cb078245441b98f21084a054c02c8c27237a09446e940598d723ad40dc8de1035e07cc0fc809b16ba1adc30c86b90c4e180408680d701d6008c093805d014a0164307415380021ae475d915106e63c84212844d1d661adc30c8eb50c4e094c0a982cf021a035c8de8eb701da03ac14482d104ee049c0b786430c823bdc02c81591bc213b48ae42cf982e0b3c623415380021ae475d915106e63c84212837b089a01240238153182230c4167c6c10ce61ae475a800123a5054e02486b90d6e18643138601021a035c8de80ed01d601740a9824904ee008c0b781b50bfa34544e64253974200041ad86b70c321ae43008019012e1e2c61392131acd030e2038fd3018506fe18a830f0201066e36581970335018e2e485c0805700ac03181be827b1fe43b380d1100903f60c3818b0ec102b61eb813d038101861848a7a805700ac030848d04a613ea030c02b015a018407e85e10bba0b8c16783390d3d0b3e27b91e7000e13fc34f82a302020b3c5018476859f1ec424585b309f6025c204820d0a9903f601580fd091613ec27f87b10812018448380ad026a1534793869e8593000c01f84c5016212ba143c3ff0a9d094e030806309fe156c2a4823b87f614ba07ec0fd00c10886501846308ca0a0a10fc3b700f101860158fe500c107762718170817b001c08087bb106620f43b780e1085101860158061017a018c17184ff03b908760cb822b039e0cb410741dd87fe14ba0cdcd7b03fa35aa094c4fb08c60f6a05ec02b00c201ee1fd82e280c3018c056802b09fe0184108809705c60196206923a80c3018c056819701360194092807b017a04a43fb87b71032204439b818705fa13841f6821f02de191c32085f9014a01843c8819b03ba203c16782890cfa26a44ce8253132d066e40887b7000e04043b5819b01c207845b4412980f602b404d812883bb0b9402140bd80f60194056809b0056001c05e81450b660db42d781dd025304a40ab41dd832e2044409823f101e0b941508260839b158c5e440bd838a02f2094c5070251066e0cb8b8d1722055c7448b6481ff04441298128817b01ec0328125015a026c031873f0f8208dc11d80bd01fe04a40ab8253108a20ec41984f10fc1055e0cb8473172d04a620e8be681ff1fdc3db88191022203c3ef8829030e0bf42708289059e3bb4320816e817b065c5c881111efe203a03dc0ad013600ac059807b025216ba03dc0ad02c6065c03d823f01fd01ee05681630166019404d806300f61edc40c881305fa066c0e68157017a0a1c144873f0bdd073603187f7042a087411087c10fbe20a40e68f72833702b440c80b30056065c1e683c90b660db42808d9682af1fdc0cb82cf01ff09942f740bd815a1edc27081870056167c32e8603106101ee05681630166019401586cb00f602f43e380ff0f5e06b46f983c71bd204a62d9836c81ff02b405982370c7d02f6056816300ca018c04588030c7e1b2c0598197046e482c3f685ef035a066c6b5407b817a1efa032c0ad005601ec03280b3081a0b8a05ec08b10dd019603d8065015a026c0158007017a04445bf87b7102604cc41285af20ca12d41b684090fb502f603280ad0136018c2ef80bd01fe1fdc3db88191022138411f880f02ae2df40948f330f21055e17e81870592065c1578b7b16f226540b7826b03ba3ef207fc0ff055e07fc5bd40ff832e03fa05ec197102602f40ff80ff976e141c5c740bd832e429a03dc07b015a026c0158197038a42543bc80bc80f70194056802b0166) (ReplayFast.packedGroup 6 0x176477c85a10aee09cc43f86e3059e1082044c0df24460c140158267011204ac0b044a7800e00ac13380030e16488421184a702121c441b5808a8e231c4400384230e16129c2c281088e230394003870b0846129c08482990056099c001922113ea0a04189808a8e1705f401582670daa21e407286d10de642ac441886f01f203dc1b888750b16212c0d185790e221c2c7808eaa8e232e241e38d528e1726ec2548e9a8da3001c0be80f908450396015826709fe039437f870b0a9e1b44437881313a61b5443c87070e1a390c71884ab1a4d1c36015826703fa2e1c5ed89bb17d51c2e00384ff042206fc69246d181ca1bfc27f86d10a9e0e8237fc02b000e42ac08186ed8b120402368c25700561bb41a686ff056638dc5dd905b0da11bfe6918b7d0d961b42376c25700560abc1588d551a362e2c0ff86d1879220621d0c25700561bfc15782b11ab90dae27f821124463c9c4818548811700ac133886f09fe204c2a789d301162e1c5ed8beb13762ed2072c02b04ce001c00186ed01ca04fc1b584b910f10dae003802b04ce05f4001922110de0dac409808b07422eec5be84ab17610e86015826710de001c0be800324420dac409808b093a108c368870b109603841d089bb16dd1c2e015826710de001c0be80032442204c045842309fe0a0c2c490ed0a9e274c89889bb17b51b464378813011600ac27f8b77175203840ff884b128a2faa1b5c49d000e00ac133817d0006488491186fb109603841b583a184ae001c64082d316c60f1c8768c7e86d71b440b0c1610f31058e0158cb918f612ac66140e58dda05f412b802b000e0dac24e86f702c61bec040834d04e221443de81331a462df469683c70b4e1a0443290ed23a10206003849d08461084244825700560abc1588d551716346c13888510f7a0e84040884f01ca1cf20b1c6f7093a05f412b802b000e1c3415782b11aaa2e2c68d827103fa058c40c870b05051c3637b8007093a108c0be8257005613fc1a682710e1a0acc2d38b7d02c616242a788310d96349a386c6f704ae0d34138849d02fa00ac0038e37177634b40b1813305061f1c385d0ed078e1a0237bc25700561bdc15782b319851bde12b802b18f60ac4644436b82fa1bdc5b586d511521f4c040875306d6022c412436b89fe08441b59073243d0dae793922304ae00ac1338197045e240c106836b1fd51c0e0158cf7056232f237bc02b09721bda37fc2570056349c1598e428df743fc31946f78dda05f412b802b000e13fc21188a90f021f4c070885b050643fc2c490ed0c6623542a78825011614f489882af17691bb60be84a78dd200ac25d825704ce001c00186ed10f2488437986f7094e12ac2548ce30c022f62253c6fb094e2f940b48cf08df72f840b48cea8def00ac13384bb10f21bcc37482570dee322479d8b8a8def1bdc5c2860119051bde2528c811e762e0a379c02b0dde259469646efa46600ac4b346ed805612ec12b86eb0dda0acc71b8e3d19862eec25381690fa51bb637586e9005612ec12b89131a5a31ec6918b7d094a09c445487d310b6022c87f89728dd7095c01582af0562013c5c546e9805612ec12b82670dc60d3443c86e5855e46c236ccf3f04e20b2c49a46d78ef202cc51846cf8cfe287a366caa310a104f609e81f303a20c7c43980d110691b1e4678363112d168e40b881d06922052231c81910420d8c40a42578daa1b342848256856b21bc45785a31159095e12b86c70056099c6978e471c0e12e44dd41498006052212bc6cf0daa095c8cf80571a39095e363802b04ce001c0cb8d331c160ad443c846306a6311c13282571cbd1b5601584b884af095c41a46d38a0e34e2367c197233e3402366c6c70056099c0cb8d011ae226ec6c346c989fe153c1df435986b2040a363c02b1a7a014c70a46b59f163f247d04203886a3f443d8835684031ad410182011b851ad65d081ff17611ab620680988d533b54760893c8d3f00ac91a419183220422344c0c7031d17d627d848d0be91a063408e0923223482340c6810cba0ad472c46819a620ac46a54679811e00f2086cab3021a317232fc27122d5197615982af1c59190e37d863f8c5a25f21c0c38106ae0fec7e3463d870a01c22c0c1ff0b0118e6015891887270ecc1c9904c88cb119427d461f886a01ca30ec39306b5186e1d9891e810f1454043910f0ab241d40f28ee28c1f442c02e4417882e3b4c1a846058c0a00a2305c5e7041a153a301ce4f0c060ad41588d2e8c073c4c68f460185623cea2c0c2791f82400c2c045fd84ae249a2fcd237067d17be3da836c8bd7097419f45df870a09da2eac0ab1f39170636c8f5f23b516762ce90e3091a04122dec50918a516e6118917c8b6706cc1de8f988b5f11147c74563821604022adc44d01dd1406015901e89e303e40bf44ed88fe182a262c3431e590b0614e904682db13840b7408989c205b2043c51505810216042892b0112423a042c0850d36021c1b440858bee02140d944afa21a122e259814c890b112c7c3447d8c5a11ce49480ec87070e0c22e836e88c7118c73384ab1cb5118e25384a91cc5107663680c9181906ee13881ba839b10740e68b9c883b38740fe82011bbd0f3e0158343203d0f364b0895f163e0acc5974137826e42f21e5c229045a452a191c18b06450f0623e861e81ff)) (q (ReplayFast.packedGroup 6 0x6b443c87e509aa058c23686f30cea07fc0fa8ef90e461a1c16281df0b721ff20b1c02b02c6336c0ff8ead0956356a0b1ce3503fe3a820a4c02b04ce212c12b80070006065c0b180e104e209d491091fd0dd20dac27d848908be05246108de286d700ac133888303e612e443c870713a614e443783ff10f9058e22282570056065c0728c791962322c1b582450ce2142428386bf194632b47c9816319510dae0cb8c8b04ae09445f740e5832e03940ff8c8d0a0e32fc1b581630a1232d21b5c02b198631ec1338cbb059712a4110c4b710f1058e00380031235039664280531979038e12b802b12260abc1598e3c8113001c00180e3027d0206249858f085221ca026cf3f05961dfa018c031000e0134819808102c6040a040c0810daa00c404483fd0006100401e804d032e3c9433f82212066095c37d837501ca111436c42218056099c1a68a8b14c226ec54241639e4e001c0df81010b0e0a02072c081009a084404483d307fa10040f986d500620ef412b802b04ce1bec1ba827110961a8c340408985c6020419483dc809b00c40408007009a0394374808906b211941ee40e5810200ac003891d247a0f72044c04d01021b5412b802b04ce0394138836b02c61ec41ee84fb07be1174110808882c700ac1338081009a039412b827106d61b54003891d0dd61bcc0b1885a86d7212c0b1c1630505038e43a80e32441058e1ee81db0651039636a802b04ce1bdc409887902c607f45b78b6309562dda044c36b10b5013604086d50062095c015800709ee10041fe80e5009a1bfc04489ff13160dd40aa891d0db21ba21bac003007a00ac13380070dee3e240c0c13f10ce00743a04089809a020436a802b000e0f8c1d590ed0bc90136072808107fa000c1fd835b07fe100436a82570056099c00384ff0a960f8c1d5864b21da0a0c026818105a6212c408837507e1013604084ff07fe152c1f180070daa0eac876864b0506039420082570056099c1a683b10dee01341388d2d0112216a1d8c4ff0a96204c22b888310fa14e45da43ab81ca00c4040840100060ff401e86d504ae00ac13383ab0de6162443c8781111e1d4c00e8a9c87571ba4072808107fa000c1fd835b07fe100436a802b04ce0604299881303fe1c320c0c6d504ae00ac13382af10fa21e41d5886a81cb00c4040840100060ff401e83ff032e0604196832f0db500c6040800709fe0394855903302fa00c407c9241094e0f8c1ff854a86f7205440b82cf8696180a072c0e5010200ac133800700061b5416784d1244221e4409818709ae0c042d284e117062e2c0b78b7b132a1294250864103fe35045c3891d0762129c3d88b8107ca10041ff88670d061d0443e837b0c211386167802b04ce134427080808b4b00ac133808109a20b3c0728b7d09c3138422b44d1810203940158003032e129c1fe83fb06b6180c268802b0b43095c15887088a6700ac001835b0c0614cc2c4c6d516fa1bcc3e9882500fe1d4a299c509072d0dd615881fd17150b3e072808104220b3c1d884a707e200ac1088535010215148d286d508020fec1ba8747113a1f14451889f01120bdc26b813687e3095c01591b106990dd601583a9000602041fe835b0c060f9434082110a6a46940f983bd04ae001c1f8837504e21bdc0848445121206d486943758f7a219442d8f91030e0bdc26b85ed0b4e12fc1ba8f1687e302041fe82110d86434a1d8c3d3094d022612b802b000e065c15885a70b4a33fc37988db08423de40448848859f084429a80810a8a00ac36a826709fe065c43c887d059e14cc1d484bf07e213843a090bd0de21abc1d8853d80b63b8a299c02b04ce14cc04042cf8056099c040800700064884167853390d60fec25342cf8056099c04084e1059e1d02270c401094d0b3e0158267042202042a2887d0daa21e41d491a511060c1426b85351e4e001c2708421026e168443f83b70b1a0b3a270c02b04ce1b5443c819712b10eae3a0802b0422204c22b81cd02c20eac25589e51751039602982570056099c07286d50dde21e41599118894f13ec1ee848f09320dba099c5090c05039601584b901c9013612b802b056601345dd40e58102001c29984fb0056099c21086d1094e03940998f790bf504ce41a87bb0266210a253c2570056099c0cb91a91b0235dc255887881cb095c015826704a203941598879095630da072c02b188102261288c028103022407282570056020427082af056638dc5dd83c7079219741d09115094d138627090f51a4513863758088894f3f8c27d4081805612e404488a901020dae37586f2810300ac25c836b115202240728257000e1084211853309f6129c6968b8b1a3607f440c82111496039401584b90da2001c21180890b124744040846d0ded129e01580070006169c2d288af115a16247bc8853047e20ea1b5c8a90112039412b82af02661bcc36887c684031b1c29e84628257095c0158267000e162c08486f70256215c16983f50f9d04ae12b802b089a115448982af1c75022e0158007096e14cc27d4089805612e401580e5094e0224045812b0b0617920b0c20117b504ae2478fb709f5022e015858323a1022607284a7091e00ac133887910de001c001870b24421384441808b060a0844793836b0a6a212c09587210c92022408f412b8056099c43c8257000e) (ReplayFast.packedGroup 6 0x26c8fe8467005d02b60158267015a0224018801f056e13ec249847b1096204c12b8007000613fc2a8821b0a9a1b5443c84210dd209c40d687e501ca1d0404782372442135c0e2812881cb00ac13380ad1096095c0448031003e022c07082b709f6124c00386d508421ba413888790be221cc2f18577013a06341fc91dd0782119c43a401f8056099c04480310412022c07080e5038a150c43e80e7011a1d0403e853501e61f94003802f09f613fc0cb90bd0c221bc400f861510ce3d8c201853c81e70b3478f40e78056099c04480e10a8e21bc072887509b202b44258535006201f4003800324420bf407381710c8e1acc0798867092e04fe09a84fa81cb03842c1808a81c300ac13380ad1096022c2bb80890a6a00c4003800309fe220c2c585ed01c20bfc0e288130412082c19f82c501ca023427880930e8204fc43785491df614343f2829b051a1c8c111868681cb02b4045858b091a022401884ff01c902b6045802b04ce02b42c2888282c713740c381710c8a190431a867d049e1b7a056c2690116161c0158007123a00c40448f9f0056099c43a80e10ba213fc25b887903461b8c0d986530cde058c27d83d7015a14ec437840906c6219a0b1c08b04ae00ac13384930b1e21cc2098225048103860458089006207cc15b9156811700ac133808b03de00ac133808b221a022427f80e11026152c0b181ad0a1a1f920b1c08901c200c415b80070bea1ba2070c08b01c207148f640e18056099c0458031012621bc046910d1106022429a807d000e212c49c80e109f641fc433848d10ea176c81c80f281c300ac133808b221a220c17f8031012621bc046874107da063426f808909fe15242f6853500fa1024202886710d61b5443c84bf07d613b4243887501f21dca045c02b04ce022c44191d10056099c0458883000e000c91080890062095c409809b012a114c2a084fb0daa42942f3887d08f621e4425832d065e086c26b812905ce03841fa848f0ee504a601582671096204c18080890a6a00c403e8257000e000c0cb81710c8a191c31a8665040e09ac0d687e5087a073c4a9813e8117001c01582670062022c0b1884b050604a422984fb05c60b5a094c02b04ce022c0b1884b061e04a20b1c02b04ce1744044803109fe15e443a848d01cb02b427d408b800e00ac133800324420c1427180890a6a00c403e82571df21c8432481dd02de037c141884b04e2014c1a64089806200ac133800701ca21d4044808b10de0dc40b185e51106062c0c9884b021215e467a8ce1078a33a20c5c02b04ce058c2f2888301ca21d40c5857903df07148f6884a8317058c01585e50116099c4378031031605e40f78d5b00a639020f7c88313a614dc33b887c8317058c01585e504ce022c437808919ea05fc18a89d282c715dc0158267011621bc072803100fa001c00180a71106162c0c9831106d603dc09f816311da25fc33b874103161f920b1c02b04ce00c404580a71106039443a886f09b201f4409809913a60c0c77c871f0d6603cc433840b0293125c27d40a7805617a40f783e681170394018802b0116029c2c591a50bd20c642299156814f00ac13380e510ea022c42585e5110615e426d85ed006201f47d9886708fe058c27d86d5014e0f9420083ff07f621e4409874110fa21ac0a4818d044e12fc7a941638056099c425808901ca095c003849b0926041420f82d319fa0b2c67740a781ca00ac13380070daa2474374816310f1022e0458311014e04a60e28280814f00ac13380e510ea000c003808b06d603dc09f84810062024c40983110bd2220c18184db011e1d0410c808900fa15dc7d9886707ee0074053860d06461c5c36285d708b2104424f8220811709a4044802b04ce039443a803100fa095c00380032442137404585e911060c140ee86490e4204a42bb8ef90daa24743748879231e1bca094c0071f5e0a0a045c02b04ce039443a80070006488426e8089006201f4178832b065a0c4c18781711106204c22986410c921c8409482830206022c2118879093600c401588fb0dd21bcc0d1816303fe112c31d8d5709563a5a094c8830bda21d426e81870056065c2bb8ef90a7221f4286858d0fca09842e78217106a0eb48ea40898056099c07288750062095c00380df025209c4425836b0112064c14c86d5123a09fc43c849b061e1bcc47d8813034607fc22680571d2d0dae18881df838a09fa0c9c09b061e132a094c02b01ca001c48e86e881cb00ac13380e5102600c424684fb0252103420580b1043a144a094c02b04ce04a443780e5102607bc441803100fa001c0018939012e1d040bc823d01f219dc3f2813f031721f400d85370c2104a624684fb07ca00ac13380e5102607bc44185ed006201f400380030f6210041ff83fb09d212e4433874110fa21ac9108879097e138c094877302923d8c3068641038a077406f8192829313fc0cb853c82530634243801d09ea185c4a540e5806207cc07290d70136114c3d88129050630fc1ed412981ca00c40f990d70136114c09440e583e600c4015826702921dcc24780e5036e13c427d831906d50396015826702921dcc42581f30062095c13881ad01ca1f9407c82a3087a02520a4c02b04ce212c17d803104ae001c0cb810b03160a340a4810102f217a444185ed091a13ec1b584b904e6))) (q (q (ReplayFast.packedGroup 6 0x22c442a8579117d038600f84ff0636152c0bb83e0815b0074045801f0056001c79e848a811f00ac8ab85e6803b0714045802f0206007c0158007000600f40448f1f065e0cd487f82bf003a162c8ab85e9056e060c245401d838a00bc001803d1e3e0cbc0158335057e43fc11c821513ae022404581030bce023c218801c811f000c01e8007011e02c408f8181000600f4058829b047e0b1c05684cf03a20d347068e1311be32ca056c8971116224429c86fc811f0a6c408884d0ee2212c432873d10be0fdc14882f5058e14e477a401d800600f441988370ede1cec00e80b0811700bc081800309fe071428683bb07f6100401e8188805f022c01780ad0206023c0e283bb04fe0c3c229408f805e02b4047801e811700bc04580ad003e001c070814d011f05dc0ef402f820602b4017808f009a03f4048840100fa000c020836f003e0494015819722ae04ac07983bb004215544f484e509ce0a3424089bf19c233046688cfd193a112413782b103721f9c3ef87af06f207d430981631eea127c2138ece80431fbc3bf8021111504ae0268a55149a27a45268a4f003e04940588a5d0fc6204442b87bd08a20a4c0fd863105a100be05680030082040c1de802b0cfe144c0958095009a07cc8d2802f0a8a29445278a5f0b16127452c82b10b5a2972095c3ff003e00ac0cb8177138604f2056c003008202b433f81030a260ffc095813f009a293c0278a1e827f065c885813d89f6162c2ca80b104ca36ea095c51307fe455c14141298b16442c02640ad82060dbc01584ff080244ac0608f73065e13ec1f080ad0a95034609e831f103a034440740e3803e001c0a2831b01c5047e40a876b003a1cda081c2e30206071400184f70802047c01e4103838a13fc24684fb07fe0fec0c4851281e73dac3b840b1954a02c454140e382ba0cfa070c02b0965033e33c848a81632a945448a4c811700c4183827e8113065c11581c5039d01ee22e88fa805f024c00f8007005e0532018c02b065a0ccc15f402f8056024c747401f8056000c12b8031003e022401781f300f60ef404880b10dee09c407080cf088a1a8c34088fb07aa076c2478283007a1cf44268771003a022a067c0e10112095c00f80b10dee09c4017807b077a07cc015800706de1a0406786a281c33ecc03d40b1805e00c403d8093077a07cc044801f0056001c05883730f620424081826909323e4447d8680816300c4017807b01220ef405881f30112007c0158003187e1a040708445121206d40dc803f01150386018802f00f6024404980070212040c24d84fb038225fc7b440b1803e095c015819723520df44e2408b803e095c0158a9d2282298a03dc02f006201ec105801f04ae00ac0cb808b016213ec5258fe30bce1a042c285110b1a160c366823f1a2d02c6017803100f6082c2ac802b09fe1524056c5910bcd022e0e2802f006201ec1058209000613fc0cb833f0116023405684fb0abe434c201912f1dc502b601780310416001c246859109360a0418e408b805e00c403d820b012e029c27d815b0115029e20590d2811700bc044801f04ae12342c8849b13ea1b6437b407b805e00c403d822f0982025c20680ac80f700bc00f8031000e038c0c984cb012e0cb403d821d087a040405886f709f61234026407b811600c4053801f0742038403d408b8056007c01780e30062025c045821d015601241e6408b8062144c045813e81c700c4053801f074200bc0448257005613fc18a823d131e05fc264807b01c20abc158839712d206e41e6852f14de0e7447e40e18112007c12b802b01c206e4289849709f60e6c54e8a6280f71fc43fa85370fd900be00f803109fe00bc03d854d0742029c3bc407b805604ac03d80e3096e1bcc41240e38056168400f407b803e04ac07183bd025200c403e802b05ea086c03d853507b21a0425b80f3040a1bcc333866321263b6c32486e7089205c43e9808f217a1d4a03dc01f025602241d081ff00f63ecc070802b003e05ac09940e1803e095c015819701c105ae001835b07f60dbc1ed407b803e00ac00187b100f62414301407b805612dc3d8807b0de6223c1a5889c825704a400f80310056001c00186d5123a10843d8848909f606dc1eb83fb13a20e841ad8603025614e4451834b112d04ae00f802b00060d6c1bd4129803e00ac0958129005e001c00186d5123a10843d88489112213ec1fd889f06b60b3a094c02f105203cc0158128825700bc00f803109fe153445583a1014e1dd2094c4b70de6234a079c1d7003d03868d48cfe819f113448e80e28113007c12b834d055e0fc2017c0e1003e0224286803101ce00ac003800309f6124c246849b092e00bc790841f06de010430180e3096e1a04079844d019e1bda079c01f00560dbc34082571186233c44585a706ee2a7453740e787fe1ab2067c1c5000e05e406784fb091a126c072c59102d5033e20680ce81c302240188453015b13ec045c01f0056001c249848d093616442f284ad083e040c340828302550226286801f006200ac00382b70112026c1ec85410bea1a0427d848d093604ac08185910505022601882b7003e00ac00184ff09f6124c24d849700823c84301802f0a9e023c33f85091f0100be246802b000e00bc886401f806200ac13380070112022c070801f056e13ec056887d0a82) (ReplayFast.packedGroup 6 0x13fc2f4805f0a9a083487d822b059201b6201852e8043171c0104067803a007c01584ff02ea182a030ce8f029900b6017801d061213042654021805a13fc0cb81c500ce0084286802f039e14440309061134214b2030c2e300da0074010850d09fe019c030854d01a2007c186830b060e1de4136804d09f61654679406d80ce0714010850d09fe00b4479852c805f00ac067402180ce0344016801d029213ec2468493005e01b404d8591004101b601780030082007c01583091d1e023c0a0809e805f000c020801f005604e40a18963013d008600384fb091a019c0e283f3020a124c07180030292010400e836d21ca0134017867f004203cc0608555045a27a421883d080cf0344037806709f6001c00f814d02960074015800309fe125c2468493007a01042118f2100da16542c8850d221a152411e808b0205019e27d8007003e01bc0a6814b01a200b42468423010207140cb91b70006125c2498f21003a0db4246802b032e15d42c8910d05061a34033828512461b3404883770376392a033c28300063c8400e836d107a1dbc0339181021a10a2040c007091a007c0a681c501c901be0e282e300de13ec177801f00de04ec00184fb0926125c068802d017e02f4896808d1b1e08f401e867f010102f601680d100de007c09d84fb017e000c2498497003a00ac0cb80bd008216542c8850d04ca443406981038ef231c205ec02d01a20b8c037801f027613ec27f81c5017a143416a40bd8926125c0cb80bd013f065c2ba80d30102027c61681b9183902fe00e802b09fe02fc2a78591221902fe0018493092e071400e8197225a023419d803d039e19fc04080bd8b2a0992040c57501a6290a037c2e3003e09b40e2806f04fe0134068802b09f6125c24980e30102179c05e406f803e001c0a2801d005a13fc19580bf012e01b40378164817f0cbc00f82e304da034400e802b000613fc05f8313062e13ec02684970926038c04085e50a9a14347f3804101661b3a040c003092e124c790802b0b1e020467d8cbf0562333a05fc32f003e0b8c136801d06e213fc05f830f0422152428680030b1601342858fe7008219fc01740bf865e001c00f8145005a007427f81030166486405f806f80de14c2081c01d0d920c6c00e84ff0a9e0cbc178849d005a007c092802b000e000c0818bb517462fac5e98bdb05620ad41e19221110605b432487211df215dc768828317c609b420d80e282070074016802b00061de4286850b00823f9c33f8a35145a28bc1e282b481fb00740cb8b9702ae2e545c983c5103103460cb80d10a0e4822068c565005a065c132843901a222ec2b3883c81a3159421c80e3032e0994217842d0bfa0344071c00705c6107a068c4fb003a000c24b848d06da3c848c08e7280db065c174806d0cf5022e0cb826501c6034404540fb8a12392a058c04b186d02b602b8bf0813f065c132801d06e21f847da8284812300740cb86cd2302244404f88eb185d01fe89f8bc8805f00741b680b10d9a2952016d14f003e00ac00385cf05da0b840a584fb091a124c20f84b2803b007c0158007003a0714048802d005e02b427d848d00fe0dbc144826d020a173c1f0922323da161487840ad815a13fc1ff823a815b02440168003005e00ac29282eb0b9e01fc27d8401007a04b203fc01d000e12342c78598805f17ec048802d038a007400f800709f61234072826c805b126c00e801f0056001c00184ff005a03e427d83ff07f610040178077028a17ec29782e1015900be24d84fb07f60ffc27f802f05d214ba017c1c51d22126c27d83fb07fe13fc0cb852f005e13bc0f8402f893600b427d83ff07f603f400e80f9020610041f280fb000624140e2805b0246006403f87430e961d1c39d86b109060d2401780a980ae381a03fc02b031a01fc8d2812b044e155c7b280a8825722dc46c88910fae227c2f684e30c5101fe119812b0fae01fc4144103893600b427d840107f60ffc1f2801d01f2000c48280df003e00ac27f819705be050415f8e8f05e20cbc186854b08a60f8c2358513202200648a6816500b604ac45b88d91122234c3eb88290eaa120c25e85ed09aa061c17c402d893613ec08180032106100401f83fb07fe0f9400e801901be007c092802b000e13fc2fd852f01fa0bb47a785cf0b72016c2c682f102ea27d40848313005a04ac46388d911221f5c414875508fe17b426d807f09d6184a095c4470aae1bc430a86af01521d0c3a586dd0e8d040e0019083080200fc1fd83ff09fe065c03b85fb0a5e0bac19040fd87f60ffc01584ff0bf615b44ee40e3907a20d440787f903a2188a070c9410299033e1978335057d02b64d0832f057d02461fe84fb003e00743d88499051212b4918408f80560b6c15f408b832e30f470882511af900767d9801c805f0ebc1a486aa803b41f400e8401012200bc186808e805f0244081802f003a10041b784ff09f6022c1f0806121dd022e08181c5005e065c00e8237039e022c0018679017902460e2802f032e007411b81cf0802022c00f802b000e000c27d80ad0b220a0c04880cf01c102f62c88283009a000c0cb84930b2a3c8413280bc81c308dc0c19107041a038a048c283065602b400e840109f6071401781970116040c1b780030a1a124c2ca8f2104c20384048912d009a02f605e8429205a)) (q (ReplayFast.packedGroup 6 0x6e24a84910079001e20d914c8007006c010801d0806000c203803d000e13dc884401d8062007427f801b00420e6c016840e8037008400d855f0036007427f854d0112006c01080a7003a13fc00d85490a9a0c5c00f90fb004201b4289401f8042144c20180210036061400e84ff0a9a152418b8003038a0cfc89780868037008400e801f09fe00c401c85130816100c00d8211012e05dc4c7852e8037007401080310072144c205806100ce006c00384f700561f7c04c90bf077e00d43bc802f0bca05544c580b30252287a01cc03100c2087403f801b1052001c00e801f024a00ac02f87370132060c2f487b701661de47a88830805f001c00e839f0ef1006e00d802103e6007404c80e7005d006e0f98007004200740158fb70222010c030804d006a019c01c819b00de102c00d80b3037243941a68e0305620192037c061000e0074037807f0166017c0c1407f846e0c92037c0210a26103433f401b800e008400e840b0166060c02f801a80730134021801d03e600847db8157019a00e2033c021003a3f82026c04300c200740f980211f6e001c01586cb0b6a019c3bc910b0bca17a418985830099019e3658043003a07cc0108fb700061024202835b00cd0186003811a808700842b0802f00420e6c28981b5003a43040f98fb7000e13dc0158003007a042c03087790d9613342f285e902aa1634195804301fe4602030c01d03e600847db8111000e00ac01c80b302ce4394032870300c20d341588e0280cb007443780830e81018600e81f300423edc3158110807300740f980211f6e0444003802b0b6a2e8c5f58bb504e200de1588ec4806b001c0158a31150e2a5c563860114b1001e0108561000d006e00d8730800f001c017c4ff0042102c0cb8513046e07140e7802d816e0194010840709fe0542003c007006a00b401083e5003a007c015829b1f4208443bc802f020e0e1c1c8839b077e00dc01c80b3003605d43a487310e6e1d6c39287551f4e085c26f830305261b9c77a8717058a176415f82ab0e8100e60cb80b88037007400d88190fbe42fc55883c71571006e00e80830ef61fb400d8a8703fa2a5a01bc02d005e1444083402f803a001c00f8fa1042200d43bc802d006e00e4108802b0006065c030803d14622a1c5508a97158e07140fe82b1039e00bc4094061804213fc036405f8042000c196832f24223c7a01ac02b0bd20c6401a4039832e001c00e801f1f42084401680210ef200e45da8b9700be2b540f08509099e1ffc1c881cd0fed017e342802080730074003801f1f4208443bc8197006e00640168021000607140e78335043e00e401584ff032e14b42b785cf0ada059404680d303fa30ea01cc211004213fc036811e806f00b401084ff006e01b433f4037805a00842cb8007003a007c7d08211006e05d401a86d6806f084400e802b032e17a43bc8a31150e29e45508a97158e0ac40fe88131efe023c4074007805a0074015800709fe15242a691d1006e160c08240378056262a01ac02d003e00ac00386ed04d900b6010801d000613fc02f802d022e00d42018405080e00fc01b85490a9a0c5c01c4037804200d4203805f003a025c10880b3006e13dc2f7840500dd00de0108393005900d601680210006187402f802d006200740108035026a00dc1c48061042202cc037c0fd00de1de4145406f80be007c01580070bca17a419b827d029a042423684b280c3007400f802b000e000c27f85490a9a488c18b82bf21f6051403c8164806b0074010840f006a144a018c561004100b602f802109ee007c015800700de00b4030846d096600c2030c021080a0184206840909ee04842af801d012e000c1ad836d088a00ac10883bf0bca02cc07e807f003a0db410883bf00060d6c0d080671032168c27982731799019e00e836d02c2020411a808b039901860159045004213dc00f8007006100b602f802109ee007c003802d006305340188122805b0184016821100de111402f801d0056001c00184b31e72106c23683bf121617943bc8067016603f403fcba314622f4c03f8be880cf008420581c500cd00b602f8021003a007c7c58fa1099600b4057832b21850186037805f003a007c015800709fe15242a683170bce11b4259806081170f141bb8884810313345e9406f800e017c01084f70321019e21e851280bf008427b805f00ce0ce40914067803a03e400f817501ee05cc010802b041a019c2c58fb70bd1019e00f817502e6083402f81972022007407c837101ee0084015910d00ce01bc0408ba717462ea45cf85d30ef222bc20482008103007c0b980f701f2017c0cb901102ea0834015910d00ce01bc040808c80df01bc040808b012245140fe819b04e62a5c0dc87e2812320c47f688108117065c5628e4112de36da040c01d06e200843bc81a10d96102441888191042118c1e485791d1901be00e8371004201bc3bc81a108121b241398bd5177207fc231406f832e28c45f48b97178606e413987e280bf007407c8371003e05d407b8173004201bc2c58081041a019c045805f07361de428981b5011a02445e98bc304e61b32048c01d06e2065c0488d9b18b246e47294091803a1b342318273228902361a6804f1745022e00e8021011615843bc408b97d2013c7204081804202ec00181cb227901be00e80210056) (ReplayFast.packedGroup 6 0x14c0344181835e3b9c0cf417f80922cfa0bcc507197d006e31c801a82e309c46ff416f80922d4a00dc08b003505ae02b8e5a82c7012c58f401b803614240b1816b02ca06e40b68dff04e6015c71085070b1a387a0b6c057186505ae00d85090152058a0b2c057151d058e5538c4f0372391c6ff827302c339fc283858d1cf9055e2378f8e825b06740d8401b82ae04b4025850900ae2c8400685070036387a0adcb3d15e626345a2415781fe04b40248509167e00342838e7d003701cc00d843a82ab0154034415380a638ba0a8c049169d035e02a80d6827f014c09f411b878a046c6f0414980aa39e2069c50901a5050600a80f0827f011c592413d80ae2f02096c08b025a04f402b8102827b0364096c04f0a12014470c412b8a1230ca07dc50701f504a602b8baa81070d040414123940e46bc1aa40638a2e018a090c57100e5047e28385091cf9046e770915e8223063c20f410f8a3217741439048821b142473c4107868602e2081c509178903fe2848e1881fb142473840f98686007a07bc5091c2d03ce222828881cf03d464840e584e2113435140e3884a01cc312401b8156006a06cc5091759034e2838e1e81a314242838bca819f142473b40cd818e01b204dc01513f50246025805715f9020e008800a8103156429640719d76457a010c3bd004101be27d8387007101a6041806f00d20204045858d0056033413384110976026c25282650da60ac428389a512ed01be040802b23e6020c045809100e20e541c891a300dd03362838d28818309441214003800624c205fc00301b102f60018fca8177000c7f740b98006410a059c003222102be0018f36814f000c77f409f80063d72047c0031e3501b60018ec68017000c0054069a3c601a4695802a80d3023c040808300d200ac057806d014e000c0da80b3033a027c1cc8f450a26146c77f409f94ca027c764900c816706e4053c0a7089601ec059909c814f34c48dc8c0680db34f46a582730896029c5378fc3084a01b460740afa4520e1405780b914ca28dc128900d0ce21afc7f8909c817312941c281b91fa63ee4222841901671ae40258eb5127a2bfa057c0a714dd027e533844b21390246015850700ae34a2034c083011e020404f8069005602bc2838a6d0ebe0242034c02b23e60d0401584351f8601c41b980b314ca299c51b827304a24714524804b018e01a450640b38372000c82180b304e637fc8f540b39a6e34c468e83c51dd23782038c4b900e1029e0dc8d3d2372303a04fd229013e029c057c507037230348dc8d38813f48a404f8d3514d6472c60540a78a0e29b204fc4b90c79026e2838d5e8133000c1a090428123012c582408f81160202046c6f50afd022e1a0801e810302041f740898ba61602043c1f321e217442be408180561424040403980720dba041c02b0103015c67f407f889a01ee00a83b91f4501968e68696805b190c874402b80ca00b4129802a809b11341388f66806b11341388f4a805b341401a858d005a01343b68064805b354c6898d3304e600b4682804d00ca3f0c91484251a8e112c604806d84a23d2a026c02d1aa6344c032804d1a66019c0368d4680cf005c6b7806680db00bc0324067802e193c27c8ffa809b344c5348d53009a3412032cd3f23e2354c0168d131a7e01b4032807b1a8e003c69980670c9d01ee0018343001e00b407a800a80db34fc8f7858d00d901960328d3e80db34fc6a98a6900da351c2848d05005a03d4691834300063d0c580406d805a112c1bb8f8700cf10ac604405f80063ae2016c02d00be1db4036405f94d2344c01680811902000c699827100da3534604801700be3bfc4e5806f1aa2095460d916b084a14841af402d9a7e47c401640318006140a016cd131aa600b46a3807b190234cc036803104ea003c83881c90492019c12183730cd60104313810b202901ee0018d4d068a01b4018800f1ec100c6689806d00fe005c5348d331aa600b46a3827300f6320422a81530cd6474c32a862d006101ee001806d00fe005c03d407f9aa634fc534802d1a8e0ddc6998081190209d403f408180da3534063805f068a108c38c84b880ff115487e86971dd600c203dcd4d018e0d14005406d9a0a353402f806d0002019469f89cb006a01be88187b51fa101b66a68d0500be142469f85bf0069019e13a91c480cb1424682405f9a26019c69f8d330006017c6a880650a0e341400b8eff183614840368f0a80cb35340328d3280db24041c883b32069019e689805f23dd019613982711aa611b4640404d809a3022030c8f706b9017e02f858d1aa5017e02f8d051a9a11140308d3f086a23d2030c0031a6635341a28503005a351c030806514d215c4838406584e600b46a3837722720cf434b866f048e075c691406184e6018453486570a3e043a030d1390d2e1be42bf405f9a9a017c6a9846d190234cc13885091a7e10d47e18c09248629a202fcd4d0a1234fc21a8fc3181229a4026c1b9237234ca021c6050ca900e603d836c805b00b469940358a0e3542017c01701e100b66a6802d1a0a18e480e85151aaa353c69188e719024814689402d9a9a00b422e802e806325f4604402f8a0e14246a88d3f086a0e147e2922d06ad00b62838d4d1aa2142469f81f90b7d00ae5808d22804315ec7ad401f80063c2200ed1090079)))) (q (q (q (ReplayFast.packedGroup 6 0x129479a834f074d06466bb818780ae086c03d8d911b4629dc0278b95032232540c3890c832301ec6c88a7706ee368c1308a7706ee0642130c44508963e3c6d48d6704d209f40ff8f91077a1ad20c8c3670d2e1af420a81878856305a035c2690b5d00960b9809500d6027415480250322091a09ac4fb026a0d5c203922d1f4101ee179807b030e35c2016c4550059095602b8d86848311b4211418780ae361c03dc2411aee01ec0c382411aee012c0368b0a8483015c03d8241015e086a03dc07b049f093c6bc407b80f635dc6b1826104aa3232130c3c5089a09c48aa8197182109566bb805519fe0d0404f8d77002a02ca127c0571b4501ee02b807b0682090404f8216848300540ad4233809e2e5203dcc95089a01ec0ad419b84e245442268196811311540444165a0563e82037c06f02ca07e4036823280df066c139801b02ca058403781b9127a37fc32a804b0d7e07e47dc806d088a4274577406f82c2066c028827302ca006c037804b03f23ee4078806d088a2874504917b0bbe28620cdc16501e200547dc8fc5077a11141c280f902c20904252909d0a0e1aec0258acf0d4e2c6c0cd83a7086e4102120c0f1047b00540258b1c846f012c02b8ae082cb142411b823d04e605940dc8dff02d908f628480a484771b0484e416580de0592102c04b00ae284a0b0c0390476015c0b0418d817231aa0b0c03902c205040c6416180722452074c51d01d204c46c3813101d214249148e46826348a428e80e9047a01a40b080c5026203d4891838f009601445989197177904c6074813082c303a40258343017624ec59841318072081472440e98a3a48a40378039068604c40748d91023a02ec0adc049162103a6284806f01d2058208fc58d023d04c60378d770a1201bc70c40e980de313c12880e904e6403433591230dea11142bf40e980de08746ed406fa452015c28e806f068600e408e80bb0a1202ce0258b0a80df147407c824f04aa03a405981310aee0d84037804b168e2b940ad9123094a094413884451e921062059c343017602cc1c6838f22b607a2098c38d00720d0c891838f08de01440258bc704822d02074c1310686093c059803922460e3c24680e884af094480642558072029408e83430176002c007804b0a122c22127c23d0a3a01a2120d15b017508f6914824100a6015411e42418a12035a11ec51d1aed08ee02b8d78847319cc32842058a1236220dbc2051c8d021e28285091b4d00e60db86390072031c23580870c96107c25c8173031d06de0db8039807211a4194919a846f015c7104235825238d4119c05700962cb2116c04b165504fe048813f0055089e4998225963201246e1422382622cfc0248e188263015c09842218672083a016c279005908762848d6680df2c3c0258d90807300e410e806f042d087602b80398072467c0378d1c81b314246b24039810e00e41ec8639221e47447ad403984420ab411080d9007218e4037821d00a6356a01cce35007238840258509165a307c6bf422180de086c11080d904e60a0c65e86390bca330c2e9806f1986088c63d422180de086c06c828300de09cc31c85e504ce08947188e370056174c110422580aa024460f806881b3036422d8dca81b303640378ca700aa31e206cc06f01b100e601c808681b3036431c85e504ea0a0c372826712f2015c6f985d31bf1036614180d88447099c110c2b312f103666e386391b9a01bc686826701b1087e107800d03c1087602992051ac1086e02b821780a600aa01cc3850071085602b919483e3015c72341cf839e381a0ddcb5900963a9a0d8c0571d0106b670c813180962c82037c0c900de021a094c05700922d52081c9b91ae103fe28285091af90366159859f0ba60364098843e81b309d42e9896b221a25e2043c0d90206021c0948bde810f040c06c8bc10aee021c0f88b6f04ea040c06c80ff002e06b45d081bb1835021e08180d9010e239c5b74087820603645e08275176206c45f08f190cd63ad437a821517b6021c5d04215820603649028ba083631a7c06c810317622f142bb80530a0a00ac5ee81238962048a0d4c04f1c6504a607f922f0b1a04a40d4909f0b26098a081c0d90206013c0d842078a0a339a0d8c8e71971040e06c80ff0206013c0d842058a0a397a0d8ce0b008a1962081c0d9020503fe07f9227070606c2081c04f1b8503fe07f810301b22e52081c0ff01b2040a07fc0ff01b207ea07fc0d9009e03fa101c251184d08065e2804f1c3107f65ca81fb809e35da0dbc46b224506b60d681b683773f6c29389b281b3015c06c805116d2041c0dd41f584e6306a094c4690a220dba06cd1c100a203640948c1f03dd06b61c181ac81f703ec4e7408784f2021c7e041f19e7218dc8a341ef8096014419341e980a2015c5d641e1866a0f2a073c0e718ed024602a809080630d1401841df84560b020eec40111dd076e14a84c680df07a422e806e81b3015c06c41d192ea359206cd12901b2489c0d8c1ad0361073e2828e1081b303640e2c051171d036602880d8837711ac86883df1e7106de7e2843507020f7a0d8cfc521360f7c1ff8203136506b64ff8fc48343063c039419b87aa3f1a0cbc6971d763bac2394193884a45820c8c2690ac506360258b26831710d47e1418980ae38320c3c0c902a9061602b8e168307) (ReplayFast.packedGroup 6 0xac4330805701322d42022c02d0092012c02283451c32005c00580c9027d011670c8341002e38bc09f8e25186e027c65c8271089a18fc17a402d82ae011401680f9237d055e02280f9005a024602480be808b00b40228091048202fc08382b50562013c02b8ad316a2014c0ff9205005617cc7618af704d2055c5aa40bf80ae2d22048c049008b00b40228b23165e2c7c5708039023a2c9c2158b2500aa3cd42828afd0d721b041168eb50ce607bc2c68b2d064609cc49e8ed5049206cc0da82a903e6069425781eb21e2430c5948e5d15e10116058802d008a00e40258e24808b00b402240659c4e30d47168e991c4901160258045027e38bc7128c370856019471a8091088a113c1b78cb907160652048c273082a023604686b880cb14142c6822c805b00b431c818e805b00b40d08049065500b60c7802d00ca04fc120834500ae0b7c5ab82b101722d440ff92050be63b0c57b8269030e2d52032c02d031e0d145928b2f163e14140288b2b15a202e459483c522be024434b86f900ca2bc4142832480cb03240b98111088a11b4596827300c900b6024818f005a02c60258e0a805b04fc28280b101920d141a3804b008a38dc71980b91c62163411a8273005a32e419780bf02e619ac380849d0222090c2d48007234d063e0c782eb01ea0542175c18f01ea45da0c7c18f05320baa0d0c205142d063e1758151031e0bac1bb8335065210ac282890d03410cd61bb828d085614140cd81a19f0e1114024805704360b7c57b8b5302e60682156c32b1425063e0c7815105d5063e0c7821505d505960b284071f41063e09f82eb031e0a660248057142d063e1bb828d085614147c38049056a1214158804f00ae063c2c68b52831f11141568ad902e606541448f8f031e0a6424c8281060e25ea175c2eb22ed0cbe75d8eb50b66457a175c23708560bac50983770a0a121459583258b1a2cb2175c23708560c94175832b80962a4a175c56506ee121402582ea86530124571432795e2012c65c43258a0a08b2191cb1f201a2cb2044cccf011239b20bfc05702fd05be02b816e86430f1c1e48e74863f09c4762431d9cfe3a3418dc0f5011d0c662f184ae860b1c3c02a8d1e834f078c0d342df85be0112087c10f07b90c0e690809f196d019e71780671c690c060f285f885fb086c8c542f9878a0d9435283a6808b07bc0228bb085eb195433891d2859f005416742f3868202fa0a2c0c5028904c601c813085bf013c16f406f833201ba08ec039023905d60ba833e85df1afc06a42ed868a02e4012429b85363642175ce330b1a38d2174c3b9076d008637a802085cf141c5ee8057176d06a60288507035108b61168e3285c7141c02a8e5e85c3015463242d5957e0ddc74041fb83f60b545c741fb80a207ea16fc057243501160228b2485af005448d42c58a2e0b1216ac05717290b4e064821a8167015c059414582e60512168c0251b2d0b3e4e584fa859b03fc6bd42cb81fe369211bc237186d0b2602b816281ef015c07b42c58b9a23fa160c0ff1b590ade07f8db881af035c03442b580ae2d5a156c44b089a2bea155c0251b310a6e02b8d72852b1424012429380962cba146c05700922b9a0a8c05702a1043602b810c851702ac0069158807702ac006803a850f015c0248af68483015c59941fd8c5e25f207fc53501fd056e02b815a838b031c12040ff81fe03e40b0c025049904c60b08da281ff03fc8d9806881ff00940fe80ff0262092a07fc1fd038a0a1c0fe828b051a058414984a500ae30446b18d7313621ae437a80ff052a323472e858d1afd0a56892858d032a35fc22291208527015c6c041c580ae0712146c0571ae10a2e14381fd0516012c0a08b0a8517015c0fe428783fa009412541fd83fa00946cb8d771b0e36ac6b380e9056207fc9028c95224a17cc0ca827308de36a20b2c1651f150a1622a918c84df0d14063800a817703241a280bb08da42240b9868884db0054064890b086613ec135c3b5123d04d6230813480cb01947594191884a0dcc88e8f3481cb04642338288804b009407280c900f6462c67f407b80a60324034402585e6039431c807b032200946c08d71191a35dc1e28f951afe09961368d72804b06448e7819100f635cc072826d1aee0d146bf805500d2099404f8d711b0235cc0128a7284cb02ec0594025878a0ddc8af804b0d221a5434b8b0b0bfe1b84337853f03e600920c8c05701ca064464a86391b0e36ac9028d6684670d1405f41918466039403d8d671b0e07fc0298069032236ac258901b205e09042308123088506460298069056217cc76182691b52061e2368f8e82cf07fc76140e581ca35ec02b8da501cb093c0c8807b01ca3234226826f1aed03960c8818700ae361c0278049192a11346b38b95162207fc138892b015603940b390c68323093c0c8807b04d60992137cd73078a14147c28edb1afa109425280731b0109966b98c11085609946bf826d8b1a03fa132c44b04c909ae02b819084cb10547e786b8832335dc0c8821a84c311147c341918322061c6c382611b5216340434261809e01245ca8b1102e602ac04b8095077a07cc8258d66832301ec6c84187830e35ec02b8da5030f01ec0c38d7314e635e40c88377078a457c348868b0a0a35f434b86bd0d2a1a9c1308d8100e610941d2835084c3)) (q (ReplayFast.packedGroup 6 0x1fa016c02d02d5022604481f080ff015c10a807f1991022603682148103003c0344071894a02fa033c09902c100b6169802d00e207c4007818305ae16fc033848d08ed01c600780fb005a01ac00d8215019a141c1748e6f1cd2022472a406b801e0952033c083046605cc088841b026900b60f8858d0059010e1c891a2805b000c016826d043500b600781610057141c0b74029a11211b40e2868902e612e2013caad14a62aa49028a8e803f0d541868a06801f007c0148c47001e063c0098253023a313a007c01f0052311c62b8c37001e004c12990c521f207b48508c4f049206d40e48a4106ee009c63080f51d7e01346a2804f00a609a45fc8c6716be48e40154027803e00a462b8c47001e094c62790f9039229041bb81b503da004c61b8411068a02e463181ff1bc2014c013865522e6027434c868f00f244e41d4844520420d42014c195005a007c014801304a604740b6402d828a0654862825b03da094c00f86570052010c01685170b9201cc03590db229a47642c681db183e0414056402d8086007c0ca81ed0cae43e40da825300ce00b40b6920300ca015c61c8a3d094a01c41bb834f05f1019e0f6814520ee4312021c01f0052065460f804280cb015c61a404382fe02b2016cc5f18aa310463a811b148d00a6681801f803e00b4014801304a6010c032802903da004c0fa40658052007c0168253002600e41b081450b1a0c7474d404380720684047402d8052094c009801f005a307c08e8057060a32d2016c02904a6004c00f802d063602a2016c039031100a600f80e90059007e0a2818f0026007c0f680291ca207d42c68e8c8053063c87c81ed04a6007c009806503ea010c0e4808100ce00a473f8e9b157a013c0298c1b08560ddc5ef802b04d20482040c18f002607b403281f5003e019c60f8ce88087063c00981ed00ca07d400f8145068a02e40338e35043605fc091804280cf16340a2404380ca063c00f8043183e32e2021c3450172063c87c81c900ca06d4129801f0026010c1588c1f0cc23392021c2d5157e3a8c67580431bc101960c790f904a6007c723806500ce396c225842b1f0e0ddc511406784a6391c87c81b503922a7c82c817f199101960a2801f0b1a3982014c01f031e004c7178e3500ce193c2158e18803f063c009814500ca00a4040805704a6145c2e490f903da09ec29681c90a1e007c0fa858d1c5638847208a9b07b60f141bb8886813f004c7fb81e302a206ac0e185ea81030514032806b031d00a632d818f235a05140c7806504a6015c7038a8d06ee00a4706842b090a16347094029951a0ddc34f817f1c1e32cc1e283650d2217fc903802880d714642e481ed01010196032809f00ae01445d74065813e029c0c78013028a3fdc035809f034a044c862825d0602092402b8e271c2e129421580f500ca3b3c35b82a90d0218640bb814f01b9044e0bf8057183e32da053c0571c59027e0c791ad00d6063c08981a7013e015c12980a700a22eea053cbb300a22eb42158070813f063c0358113034e004c02b809f06ee029c215819b1f0e11140388cc303da306c13480551f1e34b2038c377094a3cd420b86b9074601c2053c013028a07b40fa858d1c75027e089818f00d6015c00981ad1c7a388c05380550682330c04f8d2c835b044c0c7806b00ae004c0a281a51c3606b40dbc58d1c4106b622582390475069e009814500ae2a541298a8f0856193c2c68a9a822701ac0c7814502fe015c0098c1f03da07d4089406b8cb6063c8d681a7035a015c70a8a8d1c1a01542158051121a347479a8bab19661ae475d832f00d644e20d6c1a7031e015c0d6817f196506b65468377068a43e405c81b51c1e00a41e28606834f02a40d2c253031f003c0c78195801e0b220c7c2151c15029e00b80a6830f071c8544145832a05147198187122d05fe1a2818e828b05fc0098195030e431487c81a5183e0a7413182e505b605140e4913a828b069c2828cbf00aa051469441a7996a01540a28d1e834b061c0ca81ce8343391c07a8e5a832b05fc0098057030e431487c81ed12920a7413182e5032a07247ac4195a18a43e414e826305b60b940db8c1f032a014c0158145040d065666a8145042d063e06384a2830f094c0bf411d823a023a0bfc17f001e3844016876d0a0a381a0bfc057001e00b472f876d0a0a391a0a8c013034d051e0248b40817f12a4015400f827e00b43b6800e816302540b99158801f00b40078157017e00b40588b21164a2c9c28280f51656051c0288ad081630b7c05f802d0162051c0d680f521b1051e00781c90cae41c47fb909f03ca05dc82882bb0966402c0a340bf817e1db401640bf805a147405f412184c23e3a05fc0bf005a41c409080b0817f012405f802d001e054402980af160d055e057813e82a300b400782b10cc2014c00180af160502fe0bf8049017e015c5ab802d20e2092402b800f056209143358ebb02a2061c0ab8b54830f37ac32741578b1a02c600781c920e2427c1508262805b00b4156802d053101165ff809f181900b60168045016200bc0d640b1805e05fa053c271089a065c17782f4808b01140538241163d029e02280490161011601680450a2e029c1114045805a01140ab8b2316420d0400b813f013e2bc417a86990d7e03540578b2682af05fc00b805716ae) (ReplayFast.packedGroup 6 0x1dc91883dd21660fec01f803d003a01e4151823102e901de004809300ea052c0ae80630112053405b873900660d141a0800d00b601f41eb817709f645a440f8ddd00ee01e4091833f046202c203bc53521d620ac291855d13aa0cfa03ac0b7024a02241a2800d00b6033c04a84b30276167c3c9807500ee14a42e0882e819f0224019834506820d0c918843b0966044c40f40b786860272049c033012602ac05f40938112003403180b7068613f404a9231012601e4067854b061a166c01f803d054623ca067d0bb21e1024e1a18092816f04941a184fd00b60774185814302721ce403a8077104e1e4c16e83fb09860afc1ee807d016e152c41585b120be0b6441740b789fa42ec29185b6812702547c14089801a02241a1831503ba024c87d89df07b902261a18089013b02dc05583dc8113018c2a285470a6a00cc1a2800906820d0c27e800d011248c4859922307ba00fc01e801d07f60a8c11586c3021210ec19f90b90a560bc42c68ddd0b9e1f343a688b91182167c2718136811302240318547068a0824105809d09660b14091833e813b00240a680e102461f02044c063001a0d0c1a280330112082c2a284fd038212d48469169013a01d4492852c813b0d1427e852903ce40142dd89d50dc6033a044d22307ba0fec82b4063868602241f1809d06860224031911b07b5018e1a1808907c60d041a280fb0126038c055807d0066002402d81e70612053425983db0226018c1ff84410e9a3d0445c40fb86860f8c055800d07b613dc1fd83fd211a3ddc00e4089806603ec081800d01563af404b8315041e07847d0808882071424108834307c604b41a08ddb039a0c8440d40e58406374a067c3450682377422088b4814f04b48ef817b0fa901c62aa87d0806700cc0358341020500ce09980cf068604740388033014e002410f81bf023223f484640e3865a0882019c0ab068a3ddc25980331f1901c608e81050266033c1a284b301c601a413380e500aa048443d807123ed03960678133020a038c03480e50a120d141a0814881cb033c099810502aa038e07280e282ab0d1409ac1551b45047609a811c82d7015c05441358036041409980cf068603940718160823b01a400d82fc820b04cc05580cf068a0d0c01d8117023204d4082817308e204740b5801b0222365c6d4844b04e621620b5c16b068a483c0b5806902da319c75491e91b5105b61a284bb068609cc42c885d0896068a0b5c34506820d0c6c88e711cf239fc00d844b0976341c462411d82e60552082c34500120d0c2388108807702ac004803b20c242d4082811d026b04d4140413383f60d04284820103f614241a081e8823b002408b82970209033e08e8593019d048e15282a70075033e1a2834308f20a0c0678123019e0d141418341135e0d141a18479068205aa067c3411c8a0d14141834308f204cc0c18e571b3e09c4067885882670d141a08568823b0d141a08343023a11e4141813302da15a41a1857303070d04226885904e20ae20b6c3411c8904ce1a2811d05060d0c23c8341024604cc0b5c16b136a324a0b5c3410896216413981f682670d141a089ae82470d141a0834304f2216422a844f0b89033e1a283410246084c1a08343089a033a091c34113d904761a28343023a048c09981fb01563af404a817704fe01740a785dd07b6079c88d414f801200348c3814e8267048c08e834500120d0c006801b026602ac75e809502ee09fc8c3805d029f053c2f483d7138613f419f828b046213ec296858f0b9d04ce00d8123068a0024099827f060e0c4424541338036048c1a280090686183c099918701c104ce1a283430c1e006c091800909160c3402e4123823a05440fd8123026505461a283430156260c04a813523fa0172099c345097601a4133813302d621ea099c341026505161a2800902a205120b5c3450682254208ec11d028b08440068145041a02d41159158828b0d141a1830f0bc6017208ec345001204740a2815182a200cc0b58177091505ae044820e80670c2401982be82a30d14004800d0412082c259833f029f05744c49164828b0d141a1801b028a00942ee820b04fe01720a2c3430499047610d8069068a0d0402a811c827b424470b4135861e0c4404a412f88aa09d40fe412da3822e82091c00f003607ea090c2af056638da08eccb91c1638640978e2e82370abc8c14113884a01cc6ee41119be2003c00d8da2820304040848187205103ee07f8d6a81c702ac0b981c0819b003c13881fb025a090a05fd1c11b86013c5d040bd81920b5a018c00f006235fc13280ad801e0264012408d8d264272018c00f004a14540188d7904e602a40078d81094a112c04684188153003c00d80a9004a02fc05e800f003600940668d7f1af2038c05640cd8a020d0413240bf8036003c17680a98b3e02a400d800f079e0b32056c00f00420092037c385015a02fc2c69229019a3f4c07d806f00d60a4a07dcabf01bb3aa48e5806b1c6d033605f858d070a02b4066806f18d103360358c40817f0e147e981bb070a141c056c00f00fe09dc0fd40a9801e35d400d8e2c814f3af404ec3db07f64232044c33904560a2a035c06b0a1207c40168141042901fe00782b6805b00b4284806a8043112c9238f8500421ae2016c04f027a07c42d58053005a02240078069018a))) (q (q (ReplayFast.packedGroup 6 0x16602382711bfe06e40da825104863d1c3388eb10c422a54020c00107323f0c0c98040808f011c03080c5018e0164039800f0269016603080c5033201a402a804700c20314063819902a601a2023c001008e03c407a8061018a016400780d680b3018407a80c500b1011e0238073812a0062023c08b01123f3404480730126006c04580f5012a386461b8e370242094425480471d9e2c94212809a812b01540454093801e35dc0188d7081170184062808123c9022603080c5043501ce03980530c1101ce765860880c301cc044800f1946022400780f500c20224007805500190226039808919aa015c65a40898a1201cc7d280e680ef0a1c193407380ee01cc03b81f900fb015c65b407780ee4854012800100fa32e4024850715ee186c673807f886e026a03ec077242a00940458057197a330c1e28507197e010c65d8327013606447e94073800203c466e406198f20324654405f808600fa02dc0610031001e00380218042016c34f816b0221016e007801b004204c431c82aa807b003c03e40218042022c007801b02d63642010c00f003605ac28b805f1b2e0b4404380730b1a10940108da8803f375407a8dce800f00641138089007a001c00f8057013e46d2003c03d011612c4089807f06c201cc003843b092a015c8e091690512016a044c0190116029203fc0f900bb017400c407d805a35c203bc00f00c7094c113405d80ae3702021c04300ba003c006806180ae36f202ec04300ba467c034405d808602f403a4043886a3f0c0218063086a0184021805d076a0b3a02ec07700ba089c11b832704e201e46bb9243152501e613880b32486081202ec04300c601742cf807880ef010c031805d0b3e01dc03cc0c708c20d4c91684b902ca0b7a03bc05d0562019c024822700ae2bdc50b81b9063d019e01c80668087018c21a804306ad01d6113821502c601c60358e0a80c716fc0648435013604fa02ec05d0032017430f823d00ba187c48d80c900aa346a02ec039001e017400d869f02c1017601c805d1cb200e4007805d1b42317c21a8fc3156a16348e58e9480bb10d402e806300ba003c21a8fc300aa012c03480bd1439018e7e18abe80bb018c007858d00ba0054057806900aa0374634405d886a017434d80711fa20cc41ab40718b2a0ecc27d4063813201fa02ec00f0ce6062c2c6805d00c601c40ad8d8080e317dc0dc893d16b6012c7544063801e291c565825714fd01760358b2f009638da02dcdc11b7e2a0464f890d1b8900fe2838032807b1414019c01900ae372200ec057003300346b3828f0032376c00e8dc280330874006c22504a6376c2828df5003237c407a8013033200340478de4803308940198ddb007200646f2403b80b6089a00ec92d00da07e400e4033886a026a00ecde5002a3f4c1dc809b06e63f642128df122da37bc49740198a1200366b385051bea370c05f82270436004c00680af1be1003604f81771ba6094c6ed80f5001a002c542400d984e10ac07a8019121a329c86281ed04920404134827d1e96112c6fb400b801a002c8d684fd00c6007401d803300fa00f42a78549045e18cc2c5848d1e2900f603184fd003a0b0c031803b0bc600cc03e800d041a08ac1148071016a00fc03c84990f6900ce01d801d00c600cc09680ab007a3e8404a84fd00c600742a480ab001a3dba01ec063003a3af410580ab012e00ec1a28343024609fc02e85dd028a47f201dc01d00c614d4019834506820d0c02d8019007a01f40558ebd0076477c23c82830aaa229c42c875107da028c306871700ea23442a18611119101d617f8efb04ea074201dc063003a00f475e820b041213f401d8119022e0cfc2ea807508ea152203ac03d00c6007475e803b022e04640558097210a3e84004910d0b3a13ec1058209067e172c2ea83450682100c25a843b04b23db40ef8574807b003401e80b5039600fc24b8552807b00f400e806309fa01d42a68317041901d62ac806280e3003418b820d016a1d8a01ec033003a018c27e854f0a92488c1178633041a0c241968345025a07ec1a1825f007a11e42aa88a710b221dc420823f01ca0f1c6e8403d862a0d140048343037e042408c8470803b007403a8071003a01dc01e81190e56018a03bc01d0112018c01980770126025603483450682177425d82670dc621ec301811b01b1024e05584fd001a3dbc2a54077803a01d61a1800d07ba10041fd829e80e301c400e80690112018c019834300ee05449188075098a024a03ac34309fa09fc189807481270d1477e858b09761b8c2f180a680ef0074034808900c614d401983450686016c00c847905061554411809300fa02ac03b409386860d142aa847923be04b40b4817d0fa101c600e80690112018c019834506860cb419982bd0126477c4c1812d02f605a404a847900e102561a28343012a043c25d4095868a485c0534093803a045c2c9803d801200ec85c8358803b0d0c04e801d0112018c29a8033068a0d0c02d8019007a01f404a8f7702ee048c13f807700ba17740a74077868a0d0c23c85550ea2216410c80a105f645e4306403d8112018c1a28009007a01dc18685e1063101de1a184fd00eb152c1ff83dc807b0d0c918800d00ea166c01f82a3007901d61a19231001a079c0af401d80120d0c0068093016e01d40a6814b02ba) (ReplayFast.packedGroup 6 0x340168c3500aa00041818a91037205c4704400d804a00341254029801a00a46ba802d80ae0092014c0f7004b00346cb802701f9006600785090165004622586990d7e3fec1b492470832120c1f484d3097a1a82004c1fb07b23f146b94003800600e4004800d801e01cc6e040098006003401c813d005a000e0018009007200f400e8009007200f46de4009801a0044001806b1371000e0018008802300344ba8509068a02e4008400d8002003400c8199008606a4027400d808600640068025007d003600c8347001a009c0148031008208d402b80490046472c50b403180be0062015c091237d00a631c8028803300e400c805d001e019a00cc0ad00c6013400c402580d63e5a004c01100f6004414a8009001a05fc499401180220094015801d00c100ae01880170022009401580350083003400d80290082141c044404180862cec8e5850700b100ae00880250082010c013802a80830044012801b036200440068031002e00940298507009201042c68d4301762d0a020c2b10a0e010455481670115010615881b900ae1aa473f403180220094018801b0082014402781cd179e0ac476180d10b1a2f32028cbad009f010c03440418022009400b8031009e00d42838043009e01447194035951e30cc28391cb036e387a018c011004a006402f80a4802f002c00082228023003c0398dbf002e09bc006c00d003a0042006c011001a003c016c0570069004600680391b8200e40078d750a0e01b4714400d801a0044016803100162a02016c227002300c400680110086024c2848a8f0016088a008c0930a0e2a6406980110ebe055a006c031003a003400782ed0a0e012402b8041157500360078003004a010c016850900ae0032018c02d00b601c402b8043010609c401881b91bfe04aa041c0431b7e0ddc611812f00fb16346e5407180b600b4038800f006601f428280631b7d01f602b805a80e301c40198507009b015c026407180e2015c049407184e206e42838dff00ae0164069405b805a002400c827100b601c40dc85071bfe3192038c08700720b446c880930d3e0ba40ad405b805a010c00180250a12003670c805b001a39ea016c02d00123254283850900e2339a03dc00f052901c60218cd4805b01c41a2802d00ed01c602b804d00e232d4021817880e301c428482ec80e300e403e406d8a12010c70b406985ce07ea032c507017231c2030c50900be36fa02dcd9100363a02026c0391ac6024c6ba404780162d1a020c00b16a500d601c8d970a0e142474580431ce100060008082805b0004251400b8002002a013c00100d9008e1468236803f0054135400da40a01aa004c00f0019001e0478001a3b2002400f8dcd008e001c000844d003e009c0048019213a008c499875f15010006000802701e2002402e4027800e0024061401f803a002600f8009024e001a004c009008e09c40038027089a00b432a8eb508f900b60078027005a00940238007001209c4226819706d20ef48c9402d8012001c023819b04e211340cb836907d2104406f80cb005a120c042812501ea0304020866b0ce20dfc3138eb50d7e1a742ad81b30832190426b8dfa804f007c004804704e2003c00380f501be00d400d80c10ce2010402d80e9009a14d4013405b800e007c07a8e71000e03d40c2404d8d7e001c07a80e9155a2a9c554909d00a211147cf8a2a808300240238271248500d600380f50535007e0048007003e011c01a819b000203c4138804d018209446ff8671036a06e43108041155e015c548404d801e00040788009000e007c02380350336093201ac01f000e011c0048271001e03d401a844d005a01341b38ed90d2e12f4775866f22fe156c0768243048e0bdc148856b033a0b1c08a89ad037900d600080f100ca315a00fc373008e4404212802d000203c40048271001e007c62b8d9701820944338865f0c422abc2e18040803f4404212802d000203c400f8064805b00240238271000e11348578edf0d721b041de86271d6a19cc07781b320aa033200fc0572202109400080f1008e003c0038009003e00b401a8251016500b6054800122021094078800f1aea00240238271000e030433886bf00963cd45a6401f81521094007801f1aea00240238271000e0304128867100a2197c31086bf01b63cd40858ab520c22f5a00fc425000e0024023803504a2024a004c007008e0004004805b001e01ac6b8801b01e23854704844d00e201d40ac808c8013001c07a84111c0e01ac00f4007805a01840358007007200f40048c3080c3018403d802d001e001c01c8d75006235da030c061000e14242838069012a010c17040958a1201a40308055189d018600380c90a0e1424034806080f700b4003800f00f5022e56480431555022654c8043151d018620e8043180901660218c3c805b001c7a680c923c50026284802c800f0184045804701be032c003805918de002463592051871002602c80090a6a063202cc0590012022405c82c0811702246148d6900b3142402c4089801e3422039c00f003901a602c807301920664034804301d501ce064819901ad00b602c80730072373c0168e0680e703240cc804305c601a202cc05900c337540358e0c80b3342402c8e7900ae386a02cc04704e237fc0dc81b504a2090c33880590c42002402080b91581)) (q (ReplayFast.packedGroup 5 0x4c001800f00020ac40038ed50cda1c148fd867104e600a40dc800b002e015c55b8985003a00440064007800a001c0058057004e39fa005c005000e005c0948013000a003c024805704e6007a000c0050032000402b8c68800300240028019000e015c284800100163aa2000c005003201240008046801700140098009001e00648e58057157d001e00280030032001c02b8e9d000a000c0248015000e002c0138ae88017004c0078009000a0ac400581b904a2271c33586691d6a193401081d8802b00240018005000e0432005c0050006002c0038057156d002e0008009000a000c0058509028e001e00380150016002428480050092000459f4015802a006a00fc0190012003c50b8b57037200a200dc009000a141c2c6816e802b004c002800f0012001c2848015004a06e400d8251005609140eb81d50301006e00c802718a9005600980050012003c003801b001a0ac400f8271063e3c640dc866b0ce2008c75d86bf002a035200fc00500260024158850700a600ac4e3802d0682005400f8044805b001400980090562271c2c680090a0e16f2015c00f000a00240038025037219ac3348eb50c9a07646f081d3033e047c015801f803e01fa015c01300120d0412880648053004c0028037001d0096013802380121424553401b80460024284801a8047002400985090046094400485090282313a011c013001e002400282b1048a19ac3348eb50c9a00740d7802183a6067a00ec1410012003c0dc8aa680370064740800f00de0066010800e8027003c0358004801f00a4004c00500e60024013815b00090026004807300090026002801d0012000c1274009800e364400382cb000a0024005815a8013001c0048107001a001453b837700d607ec8418c170856066c7c380f31929002604080530009001e02b80058026003c611802300260064002800d000e003c540800906ee10ac242807c803300242828013001e00ca009c01b1ac60014049800c800f002400d80071ac6002c00c8d76800f003c0058226800b001c002801b002603fc05c8d7a8027004c007803b1629008e001801b1af2003c6e24009803600246df800f1ae5002600d80090046018c6b14023801a006c04940098036009400780230011009600d802f1ac5008e00d80fe801300246bd401b8036142401582228037000401580750052008c09f802d003600c454981b902e2009403b4031833200ac03a8029004604fc016801b009601e40128af0805b0b7c015c029004e034c284800b151e06e42c68e21186646e47034029803a14246df8027044d0096001802709660bca006c02b004a01740148341002a) (ReplayFast.packedGroup 0 0x242848009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29577 : (runProg 6 (evenMask 217) (s29577,get4 s29577 0) p29577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h101 h110 h111 h115 h116 h118 h121 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s29577 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4334,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,(R Z6538 u101 101),Z1164,Z1164⟩,⟨(R u112 Z2065 112),(R Z7186 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3352,(R Z7627 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z309,Z4548,Z309,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z6806 u83 83) u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R Z7299 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3616,(R Z7747 u101 101),Z3616,Z3616⟩⟩,⟨⟨(R Z559 u67 67),Z4778,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6938 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2520 113),(R Z7400 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3867⟩,⟨⟨(R Z774 u111 111),Z5955,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1845,Z7073,Z1845,Z1845⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7511 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4102⟩⟩,⟨⟨⟨Z161,Z4398,Z161,Z161⟩,⟨(R u32 Z1216 32),Z6733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2134 u121 121),(R Z7214 u74 74),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3418,(R Z7650 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z374,Z4616,Z374,Z374⟩,⟨(R u124 (R u96 Z1452 96) 124),(R Z6835 u89 89),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2303,(R (R Z7321 u83 83) u89 89),Z2303,Z2303⟩,⟨Z3656,(R Z7813 u101 101),Z3656,Z3656⟩⟩,⟨⟨Z616,Z4928,Z616,Z616⟩,⟨(R u32 Z1637 32),(R Z6972 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u118 Z2770 118),(R Z7425 u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3885⟩,⟨⟨Z920,(R Z6138 u101 101),Z920,Z920⟩,⟨Z1873,(R (R Z7099 u83 83) u101 101),Z1873,Z1873⟩,⟨Z3108,Z7538,Z3108,Z3108⟩,Z4158⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4448,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1276 u17 17) u57 57),(R (R Z6756 u74 74) u101 101),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7237 u74 74) u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3460,(R Z7683 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z404,Z4672,Z404,Z404⟩,⟨(R (R Z1517 u85 85) u89 89),Z6865,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7341 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3706⟩,⟨⟨Z654,Z5197,Z654,Z654⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6994,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2821,Z7446,Z2821,Z2821⟩,Z4006⟩,⟨⟨(R Z1015 u52 52),(R Z6301 u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1983,(R (R Z7120 u89 89) u101 101),Z1983,Z1983⟩,⟨(R Z3179 u54 54),(R (R Z7569 u83 83) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4212⟩⟩,⟨⟨⟨Z261,Z4506,Z261,Z261⟩,⟨(R Z1355 u89 89),(R Z6780 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2219,(R (R Z7265 u74 74) u101 101),Z2219,Z2219⟩,⟨Z3521,(R (R Z7710 u89 89) u101 101),Z3521,Z3521⟩⟩,⟨⟨Z518,Z4736,Z518,Z518⟩,⟨(R u96 Z1549 96),(R (R Z6905 u74 74) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),Z7368,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3821⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5228,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1765,(R Z7049 u74 74),Z1765,Z1765⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7488,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z4054⟩,⟨⟨Z1101,(R Z6433 u83 83),Z1101,Z1101⟩,⟨(R Z2028 u111 111),(R Z7151 u101 101),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3252,(R Z7594 u83 83),Z3252,Z3252⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4350,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1184,Z6713,Z1184,Z1184⟩,⟨(R u112 Z2073 112),(R (R Z7194 u74 74) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3363,(R (R Z7634 u85 85) u89 89),Z3363,Z3363⟩⟩,⟨⟨(R u5 Z316 5),Z4562,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u32 Z1414 32),(R Z6816 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),Z7306,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3620,(R Z7769 u101 101),Z3620,Z3620⟩⟩,⟨⟨(R Z564 u67 67),Z4904,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1600 96),(R Z6946 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7409,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3872⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6045,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,Z7080,Z1851,Z1851⟩,⟨Z3044,(R Z7515 u89 89),Z3044,Z3044⟩,Z4122⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4406,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),(R Z6737 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,(R (R Z7220 u74 74) u83 83),Z2144,Z2144⟩,⟨Z3425,(R Z7657 u85 85),Z3425,Z3425⟩⟩,⟨⟨Z379,Z4630,Z379,Z379⟩,⟨Z1466,Z6844,Z1466,Z1466⟩,⟨Z2314,(R Z7325 u83 83),Z2314,Z2314⟩,⟨Z3672,(R Z7817 u101 101),Z3672,Z3672⟩⟩,⟨⟨Z621,Z4933,Z621,Z621⟩,⟨(R u32 Z1642 32),(R Z6978 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u118 Z2780 118),(R Z7431 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3978⟩,⟨⟨(R Z933 u114 114),Z6159,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1924,(R Z7106 u83 83),Z1924,Z1924⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7544 u101 101),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4174⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4466,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1307,Z6764,Z1307,Z1307⟩,⟨Z2200,(R (R Z7241 u74 74) u89 89),Z2200,Z2200⟩,⟨Z3465,(R Z7690 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1521 32),Z6881,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R (R Z7345 u89 89) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3733⟩,⟨⟨(R Z668 u69 69),Z5203,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1723,(R Z7001 u101 101),Z1723,Z1723⟩,⟨(R Z2834 u115 115),Z7454,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4018⟩,⟨⟨(R u116 Z1031 116),(R Z6353 u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1993,Z7133,Z1993,Z1993⟩,⟨(R u118 Z3189 118),(R (R Z7575 u83 83) u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4224⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4516,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨Z1360,(R Z6785 u101 101),Z1360,Z1360⟩,⟨Z2229,(R (R Z7271 u74 74) u101 101),Z2229,Z2229⟩,⟨Z3553,(R Z7727 u89 89),Z3553,Z3553⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4743,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6910 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2460 48),(R Z7375 u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3827⟩,⟨⟨Z735,Z5241,Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7056 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2965,(R Z7494 u83 83),Z2965,Z2965⟩,Z4064⟩,⟨⟨Z1138,(R Z6454 u85 85),Z1138,Z1138⟩,⟨(R u48 Z2035 48),Z7168,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7601 u83 83),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4374,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z6718 u83 83),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2083,(R (R Z7203 u74 74) u85 85),Z2083,Z2083⟩,⟨Z3394,(R (R Z7640 u85 85) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z336,Z4574,Z336,Z336⟩,⟨(R u32 Z1425 32),(R Z6820 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z7310,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3642,Z7781,Z3642,Z3642⟩⟩,⟨⟨Z588,Z4913,Z588,Z588⟩,⟨(R u96 Z1604 96),(R Z6951 u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z7413 u83 83),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,Z3877⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6065,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1856 116),(R Z7084 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7523 u101 101),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩,Z4134⟩⟩,⟨⟨⟨Z180,Z4418,Z180,Z180⟩,⟨(R u96 Z1238 96),Z6744,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2162,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2162,Z2162⟩,⟨Z3432,(R (R Z7663 u85 85) u101 101),Z3432,Z3432⟩⟩,⟨⟨Z386,Z4650,Z386,Z386⟩,⟨Z1484,Z6852,Z1484,Z1484⟩,⟨Z2340,(R Z7331 u83 83),Z2340,Z2340⟩,Z3680⟩,⟨⟨(R u5 Z633 5),Z4971,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1646 96),(R Z6982 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7435 u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3986⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6186 u74 74) u85 85),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u54 54),(R (R Z7110 u85 85) u101 101),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3135,Z7550,Z3135,Z3135⟩,Z4192⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4482,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1315,(R Z6768 u89 89),Z1315,Z1315⟩,⟨Z2206,(R Z7253 u74 74),Z2206,Z2206⟩,⟨Z3500,(R (R Z7697 u89 89) u101 101),Z3500,Z3500⟩⟩,⟨⟨Z475,Z4692,Z475,Z475⟩,⟨(R u32 Z1531 32),(R Z6889 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),(R Z7351 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3756⟩,⟨⟨Z676,Z5213,Z676,Z676⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7012 u101 101),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2840,(R Z7465 u101 101),Z2840,Z2840⟩,Z4028⟩,⟨⟨Z1044,Z6361,Z1044,Z1044⟩,⟨Z2002,Z7138,Z2002,Z2002⟩,⟨Z3211,(R (R Z7579 u83 83) u89 89),Z3211,Z3211⟩,Z4232⟩⟩,⟨⟨⟨Z289,Z4524,Z289,Z289⟩,⟨Z1374,(R Z6793 u83 83),Z1374,Z1374⟩,⟨(R Z2236 u111 111),(R Z7287 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3560,(R Z7733 u101 101),Z3560,Z3560⟩⟩,⟨⟨Z539,Z4768,Z539,Z539⟩,⟨Z1572,(R Z6920 u85 85),Z1572,Z1572⟩,⟨(R u48 Z2466 48),Z7382,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3831⟩,⟨⟨Z749,Z5261,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),Z7061,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u124 Z2988 124),(R (R Z7501 u85 85) u89 89),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4074⟩,⟨⟨(R Z1142 u85 85),(R (R Z6462 u85 85) u101 101),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z7176 u74 74) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7605 u83 83) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨(R u32 Z1209 32),Z6727,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7208 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3412,(R (R Z7644 u85 85) u101 101),Z3412,Z3412⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4590,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),(R Z6826 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z7316,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3649,(R Z7800 u101 101),Z3649,Z3649⟩⟩,⟨⟨Z600,Z4923,Z600,Z600⟩,⟨(R u96 Z1608 96),(R (R Z6963 u83 83) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2718 113),(R Z7421 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3881⟩,⟨⟨Z883,(R Z6121 u85 85),Z883,Z883⟩,⟨(R u116 Z1860 116),(R (R Z7095 u83 83) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u124 Z3094 124),Z7532,(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4146⟩⟩,⟨⟨⟨Z187,Z4434,Z187,Z187⟩,⟨(R u96 Z1245 96),(R Z6750 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2183 u110 110),(R (R Z7231 u74 74) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3439,(R Z7670 u85 85),Z3439,Z3439⟩⟩,⟨⟨Z395,Z4660,Z395,Z395⟩,⟨Z1502,(R Z6859 u101 101),Z1502,Z1502⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z7335 u85 85) u101 101),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,Z3699⟩,⟨⟨Z647,Z5158,Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z6990 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2796,(R Z7441 u89 89),Z2796,Z2796⟩,Z3996⟩,⟨⟨Z992,Z6253,Z992,Z992⟩,⟨(R u118 Z1969 118),(R Z7116 u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z3153 u121 121),Z7563,(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u5 Z218 5),Z4492,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨Z1333,Z6775,Z1333,Z1333⟩,⟨Z2212,(R Z7261 u74 74),Z2212,Z2212⟩,⟨Z3508,(R Z7704 u89 89),Z3508,Z3508⟩⟩,⟨⟨(R Z482 u9 9),Z4718,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1535 32),Z6899,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z7359,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3761⟩,⟨⟨Z695,Z5222,Z695,Z695⟩,⟨Z1760,Z7035,Z1760,Z1760⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7473,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4044⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6397,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2022,(R Z7145 u101 101),Z2022,Z2022⟩,⟨Z3235,(R (R Z7586 u83 83) u89 89),Z3235,Z3235⟩,Z4246⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4534,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1380,Z6802,Z1380,Z1380⟩,⟨(R Z2241 u111 111),(R Z7294 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3595,(R Z7741 u101 101),Z3595,Z3595⟩⟩,⟨⟨Z545,Z4773,Z545,Z545⟩,⟨(R u32 Z1576 32),Z6925,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2485 112),Z7395,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3855⟩,⟨⟨Z767,Z5662,Z767,Z767⟩,⟨Z1825,Z7068,Z1825,Z1825⟩,⟨Z3018,(R Z7505 u85 85),Z3018,Z3018⟩,Z4084⟩,⟨⟨Z1155,(R Z6485 u85 85),Z1155,Z1155⟩,⟨(R u48 Z2050 48),(R (R Z7180 u74 74) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3335,(R (R Z7611 u83 83) u101 101),Z3335,Z3335⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4338,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z6541,Z1167,Z1167⟩,⟨(R u112 Z2067 112),(R (R Z7190 u74 74) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3355,(R Z7629 u83 83),Z3355,Z3355⟩⟩,⟨⟨Z310,Z4550,Z310,Z310⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6807 u83 83) u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2253 48),Z7300,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3617,Z7752,Z3617,Z3617⟩⟩,⟨⟨(R Z560 u67 67),Z4779,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1581 32),Z6942,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7401,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3868⟩,⟨⟨(R Z775 u111 111),(R Z5981 u85 85),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1846,(R Z7074 u101 101),Z1846,Z1846⟩,⟨(R u124 Z3031 124),(R Z7512 u89 89),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4106⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4400,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z6734,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u121 121),(R (R (R Z7215 u74 74) u83 83) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3420,(R Z7651 u85 85),Z3420,Z3420⟩⟩,⟨⟨Z375,Z4618,Z375,Z375⟩,⟨(R u96 Z1456 96),(R Z6836 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,(R Z7322 u83 83),Z2307,Z2307⟩,⟨Z3660,(R Z7814 u101 101),Z3660,Z3660⟩⟩,⟨⟨(R Z617 u74 74),Z4929,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1638 32),(R Z6973 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u118 Z2774 118),(R (R Z7426 u85 85) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3886⟩,⟨⟨Z930,Z6153,Z930,Z930⟩,⟨(R u5 Z1875 5),(R Z7103 u83 83),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z3109,(R Z7539 u101 101),Z3109,Z3109⟩,Z4162⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4450,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6761 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z7238 u74 74) u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3462,(R Z7684 u85 85),Z3462,Z3462⟩⟩,⟨⟨Z405,Z4674,Z405,Z405⟩,⟨(R (R Z1518 u85 85) u89 89),Z6878,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R Z7342 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3708⟩,⟨⟨Z660,Z5198,Z660,Z660⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6998,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2822,Z7450,Z2822,Z2822⟩,Z4010⟩,⟨⟨(R u116 Z1028 116),(R Z6302 u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1988,(R Z7124 u89 89),Z1988,Z1988⟩,⟨(R Z3180 u54 54),(R (R (R Z7570 u83 83) u85 85) u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4214⟩⟩,⟨⟨⟨Z262,Z4508,Z262,Z262⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6781 u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2223,(R (R Z7268 u74 74) u101 101),Z2223,Z2223⟩,⟨Z3536,(R (R Z7711 u89 89) u101 101),Z3536,Z3536⟩⟩,⟨⟨Z519,Z4737,Z519,Z519⟩,⟨(R u96 Z1556 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R Z7370 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3822⟩,⟨⟨(R Z721 u110 110),Z5236,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1770,Z7053,Z1770,Z1770⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7489 u83 83) u85 85),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4056⟩,⟨⟨Z1133,(R (R Z6449 u85 85) u89 89),Z1133,Z1133⟩,⟨(R (R Z2029 u101 101) u111 111),Z7154,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3255,(R Z7595 u83 83),Z3255,Z3255⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4354,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1194,(R Z6714 u74 74),Z1194,Z1194⟩,⟨(R u112 Z2074 112),(R Z7195 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3375,(R (R (R Z7635 u85 85) u89 89) u101 101),Z3375,Z3375⟩⟩,⟨⟨Z320,Z4566,Z320,Z320⟩,⟨(R u32 Z1418 32),(R Z6817 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),(R Z7307 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3632,(R Z7773 u101 101),Z3632,Z3632⟩⟩,⟨⟨Z565,Z4906,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z6947 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u124 (R u116 Z2671 116) 124),Z7410,(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,Z3873⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6053 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1852 116),Z7081,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7519 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4124⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4408,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1232 96),Z6738,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2145,(R (R Z7223 u74 74) u83 83),Z2145,Z2145⟩,⟨Z3427,(R Z7658 u85 85),Z3427,Z3427⟩⟩,⟨⟨Z380,Z4634,Z380,Z380⟩,⟨Z1473,Z6846,Z1473,Z1473⟩,⟨Z2315,(R Z7328 u83 83),Z2315,Z2315⟩,⟨Z3674,Z7832,Z3674,Z3674⟩⟩,⟨⟨Z622,Z4935,Z622,Z622⟩,⟨(R u96 Z1643 96),(R Z6979 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z7432 u85 85),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3980⟩,⟨⟨(R Z934 u114 114),(R Z6177 u74 74),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1931,(R (R Z7107 u85 85) u89 89),Z1931,Z1931⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7545 u101 101),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4470,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1309,Z6765,Z1309,Z1309⟩,⟨Z2203,(R (R Z7244 u74 74) u89 89),Z2203,Z2203⟩,⟨Z3467,(R Z7694 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4686,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1522 32),Z6883,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z7346 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3735⟩,⟨⟨(R Z669 u69 69),Z5206,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u50 Z1724 50),Z7005,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R Z2835 u115 115),Z7460,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4022⟩,⟨⟨(R u116 Z1034 116),(R Z6354 u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1994,Z7134,Z1994,Z1994⟩,⟨Z3191,(R (R Z7576 u83 83) u85 85),Z3191,Z3191⟩,Z4226⟩⟩,⟨⟨⟨Z284,Z4518,Z284,Z284⟩,⟨Z1362,Z6786,Z1362,Z1362⟩,⟨Z2230,(R Z7274 u74 74),Z2230,Z2230⟩,⟨Z3555,(R Z7728 u89 89),Z3555,Z3555⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4751,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6914 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2462 48),(R Z7376 u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3828⟩,⟨⟨Z745,Z5247,Z745,Z745⟩,⟨(R Z1812 u115 115),(R Z7057 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u50 Z2966 50),(R Z7497 u83 83),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4066⟩,⟨⟨(R u118 Z1139 118),(R Z6457 u85 85),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2038 48),Z7169,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7602 u83 83),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z6719 u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2084,(R (R Z7204 u74 74) u89 89),Z2084,Z2084⟩,⟨Z3395,(R (R Z7641 u85 85) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z346,Z4582,Z346,Z346⟩,⟨(R u32 Z1430 32),(R (R Z6821 u85 85) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z7311,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3644,Z7792,Z3644,Z3644⟩⟩,⟨⟨Z590,Z4915,Z590,Z590⟩,⟨(R u96 Z1605 96),Z6956,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7415 u83 83) u101 101),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3878⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6070 u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z7086,Z1857,Z1857⟩,⟨(R u124 (R u116 Z3087 116) 124),Z7527,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩,Z4136⟩⟩,⟨⟨⟨Z181,Z4422,Z181,Z181⟩,⟨(R u96 Z1241 96),Z6745,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,(R (R Z7228 u74 74) u85 85),Z2164,Z2164⟩,⟨Z3433,(R (R Z7664 u85 85) u101 101),Z3433,Z3433⟩⟩,⟨⟨Z389,Z4652,Z389,Z389⟩,⟨Z1485,Z6854,Z1485,Z1485⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R Z7332 u85 85) u89 89),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,Z3684⟩,⟨⟨Z634,Z4984,Z634,Z634⟩,⟨(R u96 Z1648 96),(R (R Z6984 u89 89) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7436 u89 89) u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3988⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6202 u74 74) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1962 118),(R Z7111 u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3141,Z7551,Z3141,Z3141⟩,Z4194⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4484,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1316,Z6769,Z1316,Z1316⟩,⟨Z2208,(R Z7254 u74 74),Z2208,Z2208⟩,⟨Z3503,(R Z7701 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z478,Z4694,Z478,Z478⟩,⟨(R u32 Z1532 32),(R Z6893 u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),Z7353,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3758⟩,⟨⟨Z689,Z5215,Z689,Z689⟩,⟨Z1749,(R Z7013 u101 101),Z1749,Z1749⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z7466 u101 101),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩,Z4030⟩,⟨⟨(R u5 Z1045 5),Z6365,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z2009,Z7141,Z2009,Z2009⟩,⟨Z3222,(R (R (R Z7580 u83 83) u89 89) u101 101),Z3222,Z3222⟩,Z4234⟩⟩,⟨⟨⟨Z293,Z4526,Z293,Z293⟩,⟨Z1375,(R Z6794 u85 85),Z1375,Z1375⟩,⟨(R Z2237 u111 111),(R Z7288 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3561,Z7734,Z3561,Z3561⟩⟩,⟨⟨Z541,Z4769,Z541,Z541⟩,⟨(R u32 Z1573 32),Z6922,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2469 48),Z7392,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3832⟩,⟨⟨Z761,Z5266,Z761,Z761⟩,⟨Z1818,Z7064,Z1818,Z1818⟩,⟨Z2991,(R Z7502 u85 85),Z2991,Z2991⟩,Z4078⟩,⟨⟨Z1148,(R Z6465 u85 85),Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3320,(R (R Z7608 u83 83) u101 101),Z3320,Z3320⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨Z158,Z4392,Z158,Z158⟩,⟨(R u32 Z1210 32),Z6729,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R Z7211 u74 74),Z2110,Z2110⟩,⟨Z3413,(R Z7645 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4600,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u124 (R u96 Z1446 96) 124),(R Z6827 u85 85),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z7317,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3651,(R Z7801 u101 101),Z3651,Z3651⟩⟩,⟨⟨(R Z612 u74 74),Z4924,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1624,(R Z6968 u83 83),Z1624,Z1624⟩,⟨(R u118 Z2763 118),(R Z7422 u83 83),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3882⟩,⟨⟨Z894,(R Z6122 u85 85),Z894,Z894⟩,⟨(R u116 Z1863 116),(R (R Z7096 u83 83) u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z7535,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩,Z4148⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4438,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1247 96),(R (R Z6751 u74 74) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z7234 u74 74) u85 85),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3452,(R Z7671 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z398,Z4666,Z398,Z398⟩,⟨Z1508,(R Z6860 u101 101),Z1508,Z1508⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7336 u85 85),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3701⟩,⟨⟨Z648,Z5163,Z648,Z648⟩,⟨(R u96 Z1653 96),(R Z6991 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2797,(R Z7442 u89 89),Z2797,Z2797⟩,Z3998⟩,⟨⟨Z995,(R Z6262 u101 101),Z995,Z995⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z7117 u85 85),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨(R Z3156 u121 121),Z7564,(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4202⟩⟩,⟨⟨⟨Z247,Z4494,Z247,Z247⟩,⟨Z1348,Z6776,Z1348,Z1348⟩,⟨Z2214,(R Z7262 u74 74),Z2214,Z2214⟩,⟨Z3512,(R (R Z7705 u89 89) u101 101),Z3512,Z3512⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4730,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),(R Z6901 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z7360,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3762⟩,⟨⟨Z697,Z5224,Z697,Z697⟩,⟨(R Z1761 u114 114),Z7036,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u118 Z2869 118),Z7484,(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4046⟩,⟨⟨Z1095,(R (R Z6401 u83 83) u85 85),Z1095,Z1095⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z7148 u101 101),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3236,(R (R Z7589 u83 83) u101 101),Z3236,Z3236⟩,Z4248⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4536,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1396,Z6803,Z1396,Z1396⟩,⟨Z2242,(R Z7295 u85 85),Z2242,Z2242⟩,⟨Z3613,(R Z7744 u101 101),Z3613,Z3613⟩⟩,⟨⟨Z548,Z4774,Z548,Z548⟩,⟨(R u32 Z1577 32),Z6930,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),Z7396,(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3856⟩,⟨⟨Z771,Z5710,Z771,Z771⟩,⟨Z1827,(R Z7069 u83 83),Z1827,Z1827⟩,⟨(R (R (R Z3020 u51 51) u57 57) u60 60),(R Z7508 u85 85),(R (R (R Z3020 u51 51) u57 57) u60 60),(R (R (R Z3020 u51 51) u57 57) u60 60)⟩,Z4090⟩,⟨⟨Z1159,(R (R Z6502 u89 89) u101 101),Z1159,Z1159⟩,⟨(R u112 Z2058 112),(R Z7181 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3337,(R Z7615 u83 83),Z3337,Z3337⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4342,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,Z6585,Z1172,Z1172⟩,⟨(R u112 Z2070 112),(R Z7192 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3357,(R Z7630 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u5 Z314 5),Z4558,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6810 u83 83) u101 101),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),Z7303,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3618,Z7753,Z3618,Z3618⟩⟩,⟨⟨(R Z562 u67 67),Z4782,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1582 32),Z6943,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7403 u101 101),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3869⟩,⟨⟨Z777,(R Z5997 u101 101),Z777,Z777⟩,⟨(R u116 Z1847 116),Z7075,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u124 Z3032 124),(R Z7513 u89 89),(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4402,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),(R Z6735 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R (R Z7217 u74 74) u83 83),Z2136,Z2136⟩,⟨Z3422,(R (R Z7652 u85 85) u101 101),Z3422,Z3422⟩⟩,⟨⟨Z377,Z4626,Z377,Z377⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z6837 u89 89),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2312,(R Z7323 u83 83),Z2312,Z2312⟩,⟨Z3663,(R Z7815 u101 101),Z3663,Z3663⟩⟩,⟨⟨Z618,Z4930,Z618,Z618⟩,⟨(R u32 Z1639 32),(R (R Z6974 u85 85) u101 101),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u118 Z2775 118),(R Z7427 u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3974⟩,⟨⟨(R Z931 u114 114),Z6154,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u5 Z1880 5),(R Z7104 u83 83),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z3115,(R Z7542 u101 101),Z3115,Z3115⟩,Z4166⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4454,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6762 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z7239 u74 74) u89 89),Z2189,Z2189⟩,⟨Z3463,(R Z7685 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z443 65),Z4676,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,Z6879,Z1519,Z1519⟩,⟨(R u48 Z2359 48),(R Z7343 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3716⟩,⟨⟨(R Z665 u69 69),Z5200,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6999,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2823,Z7452,Z2823,Z2823⟩,Z4012⟩,⟨⟨Z1029,Z6313,Z1029,Z1029⟩,⟨Z1989,(R Z7129 u101 101),Z1989,Z1989⟩,⟨Z3181,(R (R Z7571 u83 83) u85 85),Z3181,Z3181⟩,Z4218⟩⟩,⟨⟨⟨Z263,Z4510,Z263,Z263⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6782 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2224,(R (R Z7269 u74 74) u101 101),Z2224,Z2224⟩,⟨Z3540,(R Z7716 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z522,Z4739,Z522,Z522⟩,⟨(R u96 Z1557 96),(R Z6907 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2456 48),(R Z7373 u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3823⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5237,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7054,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2946,(R (R Z7490 u83 83) u89 89),Z2946,Z2946⟩,Z4058⟩,⟨⟨(R u118 Z1134 118),(R (R Z6450 u85 85) u89 89),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2030,Z7157,Z2030,Z2030⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7597 u83 83) u101 101),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z6716,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2076 112),(R Z7199 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3392,(R (R Z7636 u85 85) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨(R u32 Z1419 32),(R (R Z6818 u85 85) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z7308 u85 85),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3633,(R Z7774 u101 101),Z3633,Z3633⟩⟩,⟨⟨Z567,Z4907,Z567,Z567⟩,⟨(R u96 Z1602 96),(R Z6948 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u124 (R u116 Z2672 116) 124),(R (R Z7411 u83 83) u85 85),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,Z3874⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6054 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,(R Z7082 u83 83),Z1853,Z1853⟩,⟨(R u124 (R u116 Z3080 116) 124),(R Z7520 u89 89),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩,Z4126⟩⟩,⟨⟨⟨Z178,Z4414,Z178,Z178⟩,⟨(R u96 Z1235 96),Z6739,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,(R (R Z7224 u74 74) u83 83),Z2146,Z2146⟩,⟨Z3428,(R Z7659 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z382,Z4642,Z382,Z382⟩,⟨Z1477,Z6847,Z1477,Z1477⟩,⟨Z2318,(R Z7329 u83 83),Z2318,Z2318⟩,⟨Z3675,Z7851,Z3675,Z3675⟩⟩,⟨⟨Z628,Z4938,Z628,Z628⟩,⟨(R u96 Z1644 96),(R Z6980 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7433 u85 85),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3982⟩,⟨⟨Z941,(R Z6179 u74 74),Z941,Z941⟩,⟨Z1933,(R Z7108 u85 85),Z1933,Z1933⟩,⟨(R (R Z3131 u53 53) u57 57),Z7548,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4474,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1312,(R Z6766 u83 83),Z1312,Z1312⟩,⟨Z2204,(R (R Z7247 u74 74) u89 89),Z2204,Z2204⟩,⟨Z3488,(R Z7695 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z471,Z4688,Z471,Z471⟩,⟨(R u32 Z1523 32),Z6887,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z7349 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3737⟩,⟨⟨(R Z670 u69 69),Z5208,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u50 Z1726 50),Z7008,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2836 u115 115),(R Z7461 u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4024⟩,⟨⟨(R u116 Z1035 116),(R Z6355 u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1996,Z7135,Z1996,Z1996⟩,⟨(R u118 Z3193 118),(R (R Z7577 u83 83) u85 85),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4228⟩⟩,⟨⟨⟨Z287,Z4520,Z287,Z287⟩,⟨Z1368,Z6790,Z1368,Z1368⟩,⟨Z2231,(R Z7275 u74 74),Z2231,Z2231⟩,⟨Z3557,(R Z7730 u89 89),Z3557,Z3557⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4758,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6915 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2463 48),Z7380,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3829⟩,⟨⟨Z747,Z5258,Z747,Z747⟩,⟨(R (R Z1814 u67 67) u115 115),Z7059,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u124 Z2984 124),(R Z7499 u83 83),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4068⟩,⟨⟨(R u118 Z1140 118),(R Z6458 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2039 48),(R Z7174 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7603 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4382,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R Z6720 u89 89),Z1201,Z1201⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7206 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3397,(R (R Z7642 u85 85) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4584,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),(R Z6822 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R Z7312 u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3645,Z7796,Z3645,Z3645⟩⟩,⟨⟨Z591,Z4921,Z591,Z591⟩,⟨(R u96 Z1606 96),(R (R Z6959 u83 83) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7416 u83 83),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3879⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6111,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1858 116),(R Z7087 u101 101),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7529,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩,Z4138⟩⟩,⟨⟨⟨Z184,Z4426,Z184,Z184⟩,⟨(R u96 Z1242 96),Z6747,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2170,(R (R Z7229 u74 74) u85 85),Z2170,Z2170⟩,⟨Z3434,(R (R Z7665 u85 85) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z391,Z4656,Z391,Z391⟩,⟨Z1486,Z6855,Z1486,Z1486⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R Z7333 u85 85),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,Z3688⟩,⟨⟨(R u5 Z638 5),Z4996,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1649 96),(R Z6988 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2787,(R Z7437 u89 89),Z2787,Z2787⟩,Z3990⟩,⟨⟨Z989,(R Z6245 u85 85),Z989,Z989⟩,⟨Z1963,(R Z7114 u85 85),Z1963,Z1963⟩,⟨Z3147,Z7561,Z3147,Z3147⟩,Z4196⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4486,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1317,Z6770,Z1317,Z1317⟩,⟨Z2209,(R Z7256 u74 74),Z2209,Z2209⟩,⟨Z3505,(R Z7702 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4706,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z6897,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R Z7354 u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3759⟩,⟨⟨Z692,Z5216,Z692,Z692⟩,⟨Z1756,(R Z7014 u101 101),Z1756,Z1756⟩,⟨(R Z2865 u52 52),(R Z7467 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4034⟩,⟨⟨(R u5 Z1050 5),(R Z6370 u101 101),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z2010,Z7143,Z2010,Z2010⟩,⟨Z3232,(R (R Z7581 u83 83) u89 89),Z3232,Z3232⟩,Z4236⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4530,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1376,(R Z6795 u89 89),Z1376,Z1376⟩,⟨(R Z2238 u111 111),(R Z7289 u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3564,Z7737,Z3564,Z3564⟩⟩,⟨⟨Z542,Z4770,Z542,Z542⟩,⟨(R u32 Z1574 32),Z6923,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),Z7393,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3852⟩,⟨⟨Z762,Z5330,Z762,Z762⟩,⟨Z1820,Z7066,Z1820,Z1820⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7503 u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4080⟩,⟨⟨Z1149,(R Z6466 u85 85),Z1149,Z1149⟩,⟨(R u48 Z2047 48),(R Z7178 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3324,(R (R Z7609 u83 83) u101 101),Z3324,Z3324⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨Z159,Z4394,Z159,Z159⟩,⟨(R u32 Z1212 32),Z6730,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2130 u121 121),(R Z7212 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3415,(R Z7648 u85 85),Z3415,Z3415⟩⟩,⟨⟨Z353,Z4602,Z353,Z353⟩,⟨(R u96 Z1450 96),(R Z6828 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z7318,Z2295,Z2295⟩,⟨Z3652,(R Z7802 u101 101),Z3652,Z3652⟩⟩,⟨⟨(R Z613 u74 74),Z4926,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1630 32),(R Z6970 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u118 Z2764 118),(R (R Z7423 u85 85) u89 89),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3883⟩,⟨⟨(R u50 Z898 50),(R Z6127 u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1864 116),(R Z7097 u83 83),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7536,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,Z4150⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4442,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1250,(R (R Z6752 u74 74) u85 85),Z1250,Z1250⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7235 u74 74) u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3455,(R Z7672 u85 85),Z3455,Z3455⟩⟩,⟨⟨Z401,Z4668,Z401,Z401⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6861 u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z7339 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3703⟩,⟨⟨Z650,Z5176,Z650,Z650⟩,⟨(R u96 Z1655 96),Z6992,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2807,(R Z7443 u89 89),Z2807,Z2807⟩,Z4002⟩,⟨⟨Z997,Z6285,Z997,Z997⟩,⟨Z1977,(R Z7118 u89 89),Z1977,Z1977⟩,⟨(R Z3157 u121 121),(R (R (R Z7567 u83 83) u85 85) u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4496,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1351,Z6777,Z1351,Z1351⟩,⟨Z2217,(R Z7263 u74 74),Z2217,Z2217⟩,⟨Z3515,(R (R Z7708 u89 89) u101 101),Z3515,Z3515⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4733,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6903 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R Z7362 u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3763⟩,⟨⟨Z705,Z5225,Z705,Z705⟩,⟨(R Z1762 u114 114),(R (R Z7041 u74 74) u85 85),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u118 Z2870 118),Z7485,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4050⟩,⟨⟨Z1096,(R (R Z6402 u83 83) u85 85),Z1096,Z1096⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z7149 u101 101),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3248,(R Z7590 u83 83),Z3248,Z3248⟩,Z4250⟩⟩,⟨⟨⟨Z300,Z4538,Z300,Z300⟩,⟨Z1405,Z6804,Z1405,Z1405⟩,⟨(R u48 Z2243 48),(R Z7296 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3614,(R Z7745 u101 101),Z3614,Z3614⟩⟩,⟨⟨Z550,Z4775,Z550,Z550⟩,⟨(R u32 Z1578 32),(R Z6934 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2516 113),Z7397,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3861⟩,⟨⟨(R Z772 u111 111),Z5733,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1843 u52 52),(R Z7070 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u60 60),(R Z7509 u85 85),(R (R (R Z3021 u51 51) u57 57) u60 60),(R (R (R Z3021 u51 51) u57 57) u60 60)⟩,Z4094⟩,⟨⟨Z1160,(R Z6525 u89 89),Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z7184 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3339,(R Z7616 u83 83),Z3339,Z3339⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4346,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1173,(R Z6602 u101 101),Z1173,Z1173⟩,⟨(R u112 Z2071 112),(R Z7193 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3359,(R (R Z7633 u85 85) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u5 Z315 5),Z4560,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1413,(R Z6814 u83 83),Z1413,Z1413⟩,⟨(R u48 Z2260 48),Z7305,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3619,Z7763,Z3619,Z3619⟩⟩,⟨⟨(R Z563 u67 67),Z4785,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1599 96),Z6945,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7404,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3870⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6035 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1850 116),Z7078,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u124 Z3035 124),(R (R Z7514 u89 89) u101 101),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4116⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4404,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),(R Z6736 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2143,(R (R (R Z7219 u74 74) u83 83) u101 101),Z2143,Z2143⟩,⟨Z3424,(R Z7653 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z378,Z4628,Z378,Z378⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z6840 u101 101),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨Z2313,(R (R Z7324 u83 83) u101 101),Z2313,Z2313⟩,⟨Z3665,(R Z7816 u101 101),Z3665,Z3665⟩⟩,⟨⟨(R u5 Z620 5),Z4931,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1640 32),(R Z6975 u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u118 Z2776 118),(R Z7430 u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3976⟩,⟨⟨(R Z932 u114 114),Z6155,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7105 u83 83),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3121,(R Z7543 u101 101),Z3121,Z3121⟩,Z4168⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4462,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6763 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2199,(R (R (R Z7240 u74 74) u89 89) u101 101),Z2199,Z2199⟩,⟨Z3464,(R (R Z7689 u89 89) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z447 65),Z4678,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1520 32),Z6880,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R Z7344 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3719⟩,⟨⟨(R Z666 u69 69),Z5202,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1712,Z7000,Z1712,Z1712⟩,⟨Z2833,(R Z7453 u101 101),Z2833,Z2833⟩,Z4014⟩,⟨⟨(R u116 Z1030 116),(R Z6318 u101 101),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1990,Z7130,Z1990,Z1990⟩,⟨(R Z3182 u54 54),(R (R Z7574 u83 83) u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4222⟩⟩,⟨⟨⟨Z267,Z4514,Z267,Z267⟩,⟨(R (R Z1358 u74 74) u89 89),Z6784,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2225,(R (R Z7270 u74 74) u101 101),Z2225,Z2225⟩,⟨Z3542,(R Z7717 u89 89),Z3542,Z3542⟩⟩,⟨⟨Z531,Z4740,Z531,Z531⟩,⟨(R u96 Z1558 96),(R (R Z6909 u74 74) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2458 48),(R Z7374 u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3826⟩,⟨⟨Z724,Z5239,Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7055 u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2964 50),(R (R Z7493 u83 83) u101 101),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4062⟩,⟨⟨(R u118 Z1137 118),(R Z6453 u85 85),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2032 48),Z7167,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7598 u83 83),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4370,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z6717,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2079,(R Z7201 u74 74),Z2079,Z2079⟩,⟨Z3393,(R (R Z7639 u85 85) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z335,Z4570,Z335,Z335⟩,⟨(R u32 Z1424 32),(R Z6819 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R Z7309 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3639,(R Z7775 u101 101),Z3639,Z3639⟩⟩,⟨⟨Z568,Z4911,Z568,Z568⟩,⟨(R u96 Z1603 96),Z6949,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 Z2673 116),(R (R Z7412 u83 83) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3875⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6061,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1854 116),(R Z7083 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u124 Z3081 124),(R Z7521 u89 89),(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4130⟩⟩,⟨⟨⟨Z179,Z4416,Z179,Z179⟩,⟨(R u96 Z1236 96),(R Z6740 u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2156,(R (R Z7225 u74 74) u83 83),Z2156,Z2156⟩,⟨Z3430,(R (R Z7660 u85 85) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z383,Z4646,Z383,Z383⟩,⟨Z1483,(R Z6848 u101 101),Z1483,Z1483⟩,⟨Z2319,(R Z7330 u83 83),Z2319,Z2319⟩,Z3677⟩,⟨⟨(R u5 Z632 5),Z4959,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1645 96),(R Z6981 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7434 u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3984⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6185 u74 74) u85 85),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1945 u54 54),(R Z7109 u85 85),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3134,Z7549,Z3134,Z3134⟩,Z4190⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4478,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1313,(R Z6767 u85 85),Z1313,Z1313⟩,⟨Z2205,(R (R Z7249 u74 74) u101 101),Z2205,Z2205⟩,⟨Z3498,(R Z7696 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z472,Z4690,Z472,Z472⟩,⟨(R u32 Z1530 32),(R Z6888 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R Z7350 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3739⟩,⟨⟨Z671,Z5212,Z671,Z671⟩,⟨(R u50 Z1729 50),(R Z7009 u101 101),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2839 u115 115),(R Z7464 u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4026⟩,⟨⟨(R Z1036 u83 83),(R Z6357 u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2001,Z7136,Z2001,Z2001⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7578 u83 83) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4230⟩⟩,⟨⟨⟨Z288,Z4522,Z288,Z288⟩,⟨Z1371,Z6792,Z1371,Z1371⟩,⟨Z2235,(R Z7277 u74 74),Z2235,Z2235⟩,⟨Z3559,(R Z7731 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4760,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1570,(R Z6916 u74 74),Z1570,Z1570⟩,⟨(R u48 Z2464 48),Z7381,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3830⟩,⟨⟨Z748,Z5259,Z748,Z748⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7060 u101 101),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u124 Z2985 124),(R Z7500 u83 83),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4070⟩,⟨⟨(R u118 Z1141 118),(R (R Z6461 u85 85) u101 101),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2041 48),(R (R Z7175 u74 74) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7604 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1206 32),(R Z6723 u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7207 u74 74) u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3399,(R Z7643 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4586,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),(R Z6825 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z7313,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3647,(R Z7799 u101 101),Z3647,Z3647⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨(R u96 Z1607 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7419 u83 83),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6115,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z7091,Z1859,Z1859⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7531 u101 101),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩,Z4142⟩⟩,⟨⟨⟨Z185,Z4430,Z185,Z185⟩,⟨(R u96 Z1244 96),(R Z6749 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2176,(R (R (R Z7230 u74 74) u85 85) u101 101),Z2176,Z2176⟩,⟨Z3436,(R (R Z7666 u85 85) u101 101),Z3436,Z3436⟩⟩,⟨⟨Z392,Z4658,Z392,Z392⟩,⟨Z1489,(R Z6856 u101 101),Z1489,Z1489⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7334 u85 85),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3697⟩,⟨⟨Z645,Z5005,Z645,Z645⟩,⟨(R u96 Z1650 96),(R Z6989 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2795,(R Z7440 u89 89),Z2795,Z2795⟩,Z3994⟩,⟨⟨Z990,(R Z6246 u85 85),Z990,Z990⟩,⟨(R u118 Z1966 118),(R Z7115 u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z3152 u121 121),Z7562,(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4490,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1327,(R Z6771 u101 101),Z1327,Z1327⟩,⟨Z2211,(R (R Z7257 u74 74) u101 101),Z2211,Z2211⟩,⟨Z3506,(R Z7703 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4714,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),Z6898,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z7355,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3760⟩,⟨⟨Z694,Z5217,Z694,Z694⟩,⟨(R Z1759 u114 114),(R Z7015 u101 101),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7470,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4042⟩,⟨⟨(R u5 Z1056 5),Z6389,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z2013,Z7144,Z2013,Z2013⟩,⟨Z3234,(R (R Z7584 u83 83) u89 89),Z3234,Z3234⟩,Z4238⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4532,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1377,(R Z6798 u101 101),Z1377,Z1377⟩,⟨(R Z2240 u111 111),Z7293,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3591,Z7739,Z3591,Z3591⟩⟩,⟨⟨Z544,Z4771,Z544,Z544⟩,⟨(R u32 Z1575 32),(R Z6924 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2481 112),Z7394,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3854⟩,⟨⟨Z764,Z5603,Z764,Z764⟩,⟨Z1822,Z7067,Z1822,Z1822⟩,⟨Z2999,(R (R Z7504 u85 85) u101 101),Z2999,Z2999⟩,Z4082⟩,⟨⟨Z1151,(R Z6481 u85 85),Z1151,Z1151⟩,⟨(R u48 Z2048 48),(R Z7179 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3328,(R (R Z7610 u83 83) u101 101),Z3328,Z3328⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨Z160,Z4396,Z160,Z160⟩,⟨(R u32 Z1215 32),Z6732,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u121 121),(R Z7213 u74 74),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3417,(R Z7649 u85 85),Z3417,Z3417⟩⟩,⟨⟨Z354,Z4606,Z354,Z354⟩,⟨(R u96 Z1451 96),(R (R Z6831 u89 89) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2301,(R (R Z7320 u83 83) u85 85),Z2301,Z2301⟩,⟨Z3654,(R Z7812 u101 101),Z3654,Z3654⟩⟩,⟨⟨(R Z614 u74 74),Z4927,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1634 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u118 Z2769 118),(R Z7424 u85 85),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3884⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6129,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1866,(R Z7098 u83 83),Z1866,Z1866⟩,⟨Z3105,Z7537,Z3105,Z3105⟩,Z4154⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4446,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,(R (R Z6753 u74 74) u89 89),Z1255,Z1255⟩,⟨(R Z2186 u74 74),(R (R Z7236 u74 74) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3456,(R Z7682 u85 85),Z3456,Z3456⟩⟩,⟨⟨Z403,Z4670,Z403,Z403⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6862 u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7340 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3704⟩,⟨⟨Z651,Z5194,Z651,Z651⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6993 u101 101),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7445 u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4004⟩,⟨⟨(R Z1014 u52 52),Z6287,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1978,(R Z7119 u89 89),Z1978,Z1978⟩,⟨Z3158,(R (R Z7568 u83 83) u85 85),Z3158,Z3158⟩,Z4210⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4498,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6778,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2218,(R Z7264 u74 74),Z2218,Z2218⟩,⟨Z3519,(R (R Z7709 u89 89) u101 101),Z3519,Z3519⟩⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨(R u96 Z1548 96),(R (R Z6904 u74 74) u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z7363,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3764⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5226,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R Z1763 u114 114),(R (R Z7045 u74 74) u101 101),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 Z2872 116),Z7487,(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z4052⟩,⟨⟨Z1100,(R (R Z6418 u83 83) u101 101),Z1100,Z1100⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z7150 u101 101),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3250,(R Z7593 u83 83),Z3250,Z3250⟩,Z4258⟩⟩,⟨⟨⟨Z308,Z4546,Z308,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),Z6805,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2247 48),Z7298,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3615,(R Z7746 u101 101),Z3615,Z3615⟩⟩,⟨⟨Z557,Z4777,Z557,Z557⟩,⟨(R u32 Z1579 32),(R Z6935 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2517 113),(R Z7399 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3866⟩,⟨⟨(R Z773 u111 111),Z5800,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1844 u52 52),(R Z7071 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u60 60),(R Z7510 u85 85),(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R (R Z3023 u51 51) u57 57) u60 60)⟩,Z4098⟩,⟨⟨Z1161,Z6533,Z1161,Z1161⟩,⟨(R u112 Z2064 112),(R Z7185 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3351,(R Z7617 u83 83),Z3351,Z3351⟩,Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29577 ok29577)
