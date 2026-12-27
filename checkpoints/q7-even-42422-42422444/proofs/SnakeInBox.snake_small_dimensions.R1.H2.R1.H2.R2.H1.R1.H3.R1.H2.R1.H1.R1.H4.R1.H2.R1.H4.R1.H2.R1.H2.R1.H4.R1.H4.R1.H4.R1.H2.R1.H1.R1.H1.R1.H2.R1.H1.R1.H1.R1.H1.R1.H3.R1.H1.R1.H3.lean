import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s16837 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17247928358) (lf 286725) (lf 286725)) (lf 17114325151) (lf 69826438094895) (lf 1080958476085649452)) (node (node (lf 1237015) (lf 882795691481792524) (lf 1237015) (lf 1237015)) (lf 8560262142083443769480) (lf 69827243729007) (lf 6346391615862070296604)) (node (node (lf 11544101029) (lf 11006165028) (lf 11544101029) (lf 11544101029)) (lf 122060287959238) (lf 3309861) (lf 8855274911780210950174)) (node (lf 1387141674337476644) (lf 14966972575) (lf 3195235) (lf 9372081008709192351820))) (node (node (node (lf 9740205152083120300036) (lf 1157554859760517188) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 2105533) (lf 111225898279994892218925104) (lf 1135019264605519907)) (node (node (lf 48929945346057) (lf 129749620506636) (lf 48929945346057) (lf 48929945346057)) (lf 15906611405) (lf 2105593) (lf 6862963500321660567580)) (node (node (lf 128104447385737) (lf 15972810790) (lf 128104447385737) (lf 128104447385737)) (lf 16711885015) (lf 3391797) (lf 9371765736944066543656)) (node (lf 8120639529) (lf 2105561) (lf 3506545) (lf 141303082745889))) (node (node (node (lf 42334217805837) (lf 9126903816) (lf 42334217805837) (lf 42334217805837)) (lf 117111747322053) (lf 1684412239320891446) (lf 7600761199080276983824)) (node (node (lf 10478164998020239958042) (lf 950286) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5436465169) (lf 3178761) (lf 7600896313666168111132)) (node (node (lf 1062952877965025444) (lf 13288505414) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 8389369947) (lf 3342661) (lf 8855419035764380090414)) (node (lf 8389107771) (lf 132506789159081) (lf 3277179) (lf 1056780))) (node (node (node (lf 82209907429036952849072140) (lf 127552476479496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 48933166964805) (lf 69827377979451) (lf 9372080975723843518480)) (node (node (lf 1318945) (lf 127553416003606) (lf 1318945) (lf 1318945)) (lf 1522266157712302146) (lf 3375385) (lf 9372026939125384740892)) (node (node (lf 7583703081) (lf 15972860014) (lf 7583703081) (lf 7583703081)) (lf 1826911) (lf 3195219) (lf 8043699252721969889338)) (node (lf 4228341815) (lf 13429788191944845393964) (lf 1080943082922860560) (lf 10067386390)))) (node (node (node (node (lf 4630585349) (lf 13288611910) (lf 4630585349) (lf 4630585349)) (lf 499761) (lf 140203907735727) (lf 819754091852234787)) (node (node (lf 1252047977422454807) (lf 5503238156) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1794255) (lf 115457138711704186097745982) (lf 7379409283991684235292)) (node (node (lf 1324083581899038754) (lf 127554355527716) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 122060220711062) (lf 3227943) (lf 8043681222930297585694)) (node (lf 12416622757) (lf 778321) (lf 3211625) (lf 9372081009808703979598))) (node (node (node (lf 110511187435657) (lf 1157554859894734918) (lf 110511187435657) (lf 110511187435657)) (lf 2105521) (lf 9445818464107209818288) (lf 1135024762163740707)) (node (node (lf 10330573028833030774792) (lf 10066509838) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 52232104501263) (lf 3195139) (lf 7527055294175667142684)) (node (node (lf 1417261) (lf 108864805060676) (lf 1417261) (lf 1417261)) (lf 14564368537) (lf 3350935) (lf 9372080988917983051816)) (node (lf 12416639129) (lf 9445732885817342951584) (lf 3277175) (lf 17248092168))) (node (node (node (lf 43433863553039) (lf 74772293730312) (lf 43433863553039) (lf 43433863553039)) (lf 14228750533) (lf 66528306077785) (lf 7526983229984559317008)) (node (node (lf 34636696870935) (lf 127550328815630) (lf 34636696870935) (lf 34636696870935)) (lf 5436416017) (lf 3326217) (lf 9297996768450533867548)) (node (node (lf 91277957943850287122137102) (lf 15838576722) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241820701) (lf 3260743) (lf 9371864822732938641460)) (node (lf 4094009373) (lf 131957033337000) (lf 3473789) (lf 17247928332))) (node (node (node (lf 114359947894920) (lf 9127772168) (lf 114359947894920) (lf 114359947894920)) (lf 57729259986953) (lf 13946306041455445884986) (lf 9150287705672744402968)) (node (node (lf 270353) (lf 10067329046) (lf 270353) (lf 270353)) (lf 12544308438262711230532) (lf 3490073) (lf 6862963501421172195358)) (node (node (lf 16174686383) (lf 999540) (lf 16174686383) (lf 16174686383)) (lf 6376087583) (lf 3342675) (lf 8043744288718243676218)) (node (lf 4228309039) (lf 139104127393965) (lf 783709902542848024) (lf 1318938)))) (node (node (node (node (lf 1122313) (lf 15972810785) (lf 1122313) (lf 1122313)) (lf 1564861) (lf 139654084812974) (lf 1144014369366392867)) (node (node (lf 100615985504407) (lf 15570108428) (lf 100615985504407) (lf 100615985504407)) (lf 51132458639373) (lf 1153061708313116862) (lf 7895918118056491204636)) (node (node (lf 22542605918217) (lf 11006820388) (lf 22542605918217) (lf 22542605918217)) (lf 5973401625) (lf 3424553) (lf 8043735266125826129950)) (node (lf 12819292311) (lf 1827033) (lf 3244397) (lf 9372081014206750490710))) (node (node (node (lf 109961364504713) (lf 141302814376040) (lf 109961364504713) (lf 109961364504713)) (lf 581699) (lf 68727597867061) (lf 1144046255204073539)) (node (node (lf 7969822190145161576584) (lf 311310) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100949364644900102929432590) (lf 3318163) (lf 9371729701549977747484)) (node (node (lf 11068532865974057410572) (lf 130855037943876) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 1794139) (lf 3473729) (lf 9371864818334892130348)) (node (lf 16711622837) (lf 66528037642313) (lf 3424633) (lf 88519813840904))) (node (node (node (lf 1216014783430770703) (lf 7231862342004387381256) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1468220762355195970) (lf 113643749955257345633878072) (lf 7600833256674315042832)) (node (node (lf 52231030431771) (lf 8187953166) (lf 52231030431771) (lf 52231030431771)) (lf 14027448465) (lf 3244303) (lf 9371864809538799108124)) (node (node (lf 130854635831471) (lf 999506) (lf 130854635831471) (lf 130854635831471)) (lf 14832853205) (lf 3457353) (lf 9371846809433940754486)) (node (lf 16980091067) (lf 8255299691) (lf 3383707) (lf 2105358))) (node (node (node (lf 12147990681) (lf 1071931485487513608) (lf 12147990681) (lf 12147990681)) (lf 119310502125765) (lf 68727329366109) (lf 9371765728147973521432)) (node (node (lf 1319057) (lf 13288128538) (lf 1319057) (lf 1319057)) (lf 1761367) (lf 3440925) (lf 8043591150937750011934)) (node (node (lf 11879653521) (lf 1071986461069115474) (lf 11879653521) (lf 11879653521)) (lf 6375989279) (lf 3375457) (lf 9371927876426256826426)) (node (lf 8523341871) (lf 1135039063399170220) (lf 981870486714081308) (lf 11006148641)))) (node (node (node (node (lf 40134926016521) (lf 966689) (lf 40134926016521) (lf 40134926016521)) (lf 2105535) (lf 1974385) (lf 1080973869248479299)) (node (node (lf 100066162573463) (lf 966668) (lf 100066162573463) (lf 100066162573463)) (lf 100344827939109294114897932) (lf 1056889) (lf 9297870667660967264284)) (node (node (lf 89464347826477860678565896) (lf 13288128550) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5973286937) (lf 3506477) (lf 9298140884738121613342)) (node (lf 8120639543) (lf 1810641) (lf 3408241) (lf 9372081032898448162936))) (node (node (node (lf 900812294652559497) (lf 130852689231982) (lf 900812294652559497) (lf 900812294652559497)) (lf 11953868503918762827842) (lf 69827109511223) (lf 1144052852273938499)) (node (node (lf 50031738740763) (lf 671758) (lf 50031738740763) (lf 50031738740763)) (lf 16040714439) (lf 3449251) (lf 8043600157037493141532)) (node (node (lf 1062952877965025444) (lf 13288226886) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 67626072694811) (lf 3178821) (lf 8043618181331607306286)) (node (lf 67624193450011) (lf 1621357445551554600) (lf 3539321) (lf 141298250317836))) (node (node (node (lf 44531361898509) (lf 74772293926920) (lf 44531361898509) (lf 44531361898509)) (lf 13826064583) (lf 1153058409375531192) (lf 8043618164838932889616)) (node (node (lf 86441664369572614550765582) (lf 10066640918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027399313) (lf 3522833) (lf 8855419025868775440412)) (node (node (lf 3288719377) (lf 130857722298476) (lf 3288719377) (lf 3288719377)) (lf 16980353237) (lf 3490125) (lf 9372026953419035902006)) (node (lf 12684992669) (lf 68727060930605) (lf 3539327) (lf 141303216979982))) (node (node (node (lf 12080873624) (lf 10066509836) (lf 12080873624) (lf 12080873624)) (lf 128106595147913) (lf 114852675792886373586534460) (lf 9150566928849641881624)) (node (node (lf 10773096719422698307588) (lf 15972810778) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 65426780905495) (lf 3408159) (lf 7379535385880762466334)) (node (lf 1499317) (lf 14967038159) (lf 3490145) (lf 9372081006510169096264)) (node (lf 12819292335) (lf 69826572574799) (lf 900812289283219496) (lf 1318950))))) (node (node (node (node (node (lf 141841429446660) (lf 10805526566) (lf 141841429446660) (lf 141841429446660)) (lf 516157) (lf 13503521126143666798638) (lf 1144008871808360492)) (node (node (lf 30238650343447) (lf 90165456699404) (lf 30238650343447) (lf 30238650343447)) (lf 8560262142083443753096) (lf 69827243663423) (lf 6420178592157042720796)) (node (node (lf 12080971941) (lf 107763145932836) (lf 12080971941) (lf 12080971941)) (lf 122060287959190) (lf 3326245) (lf 9150422816960100646942)) (node (lf 11363716799950966136868) (lf 17114587295) (lf 3260771) (lf 9298140911126400680014))) (node (node (node (lf 9740205152083657170948) (lf 107762945048644) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1515681) (lf 132507192107241) (lf 1144026463994478659)) (node (node (lf 10330428900450345598984) (lf 130849266352140) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 130306960629957) (lf 2105585) (lf 8043555121041219354652)) (node (node (lf 1044936280432255140) (lf 950310) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 14564384921) (lf 3424565) (lf 8043618178033072422952)) (node (lf 8120639513) (lf 1777825) (lf 3539313) (lf 10805583994))) (node (node (node (lf 9887797121270329483268) (lf 882780298318807048) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 116561924391109) (lf 1684415537855774774) (lf 8043483056850111528976)) (node (node (lf 10478164998020239958028) (lf 966670) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 7583965261) (lf 3211529) (lf 8043618171436002656284)) (node (node (lf 1433647) (lf 13288521798) (lf 1433647) (lf 1433647)) (lf 6241869853) (lf 3162439) (lf 9371927869829187059758)) (node (lf 4094074925) (lf 136904835670185) (lf 3391869) (lf 141300398063628))) (node (node (node (lf 82209907429036952849072136) (lf 129751499767816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 57729259987013) (lf 68727731871803) (lf 5829873772398985314328)) (node (node (lf 270367) (lf 130851950936086) (lf 270367) (lf 270367)) (lf 1522266157846519874) (lf 3408153) (lf 9372080982320913285148)) (node (node (lf 7583703057) (lf 15972876398) (lf 7583703057) (lf 7583703057)) (lf 6376087639) (lf 3227987) (lf 8043708259921224646714)) (node (lf 4228341807) (lf 139104396091597) (lf 1116971880478433296) (lf 1157552657650221078)))) (node (node (node (node (lf 2483134469) (lf 671777) (lf 2483134469) (lf 2483134469)) (lf 466993) (lf 132507191861423) (lf 1116991671687872547)) (node (node (lf 10256777044239291973655) (lf 13153894412) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 14631420108) (lf 115457138711701987074490430) (lf 7526983236581629083676)) (node (node (lf 1324087979945549858) (lf 129753378816036) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1777753) (lf 3260711) (lf 7600977379558972555294)) (node (lf 1499191) (lf 761937) (lf 3309929) (lf 9372026969911710318676))) (node (node (node (lf 110512261177481) (lf 17247928402) (lf 110512261177481) (lf 110512261177481)) (lf 2105505) (lf 9445818464106941382832) (lf 1144031961552699427)) (node (node (lf 10268893321) (lf 213006) (lf 10268893321) (lf 10268893321)) (lf 61028197523471) (lf 3227907) (lf 7600842270470639566876)) (node (node (lf 33538124849165) (lf 13154009156) (lf 33538124849165) (lf 33538124849165)) (lf 16711885001) (lf 3375425) (lf 7527055302971760164908)) (node (lf 16711622839) (lf 876579) (lf 3309943) (lf 1157552656710696968))) (node (node (node (lf 43433863667727) (lf 7231799291609604079624) (lf 43433863667727) (lf 43433863667727)) (lf 1630279) (lf 66528306077753) (lf 7895918111459421437968)) (node (node (lf 52228882915351) (lf 129749620506638) (lf 52228882915351) (lf 52228882915351)) (lf 7583965201) (lf 3244301) (lf 9371783744745506291740)) (node (node (lf 12752126127) (lf 15972810834) (lf 12752126127) (lf 12752126127)) (lf 8389369933) (lf 3293511) (lf 9372026952319524274228)) (node (lf 8389107757) (lf 1117024664621220008) (lf 3506557) (lf 17247191054))) (node (node (node (lf 114361021759633) (lf 9127804936) (lf 114361021759633) (lf 114361021759633)) (lf 57729259970569) (lf 13946297033705294348346) (lf 6862900447727854010392)) (node (node (lf 1319071) (lf 11006148634) (lf 1319071) (lf 1319071)) (lf 14564368581) (lf 3522841) (lf 8043555122140730982430)) (node (node (lf 11879686313) (lf 999542) (lf 11879686313) (lf 11879686313)) (lf 8523604055) (lf 3391829) (lf 8855419042361449857082)) (node (lf 4228309023) (lf 138554573168844) (lf 1116976278524944408) (lf 141302814277658)))) (node (node (node (node (lf 13745036271621) (lf 17248927854) (lf 13745036271621) (lf 13745036271621)) (lf 1564857) (lf 131957436039342) (lf 1144014369366499382)) (node (node (lf 118208171548823) (lf 15838576652) (lf 118208171548823) (lf 118208171548823)) (lf 59928551661581) (lf 2105473) (lf 8043492070646436053020)) (node (node (lf 57727112241189) (lf 11006853156) (lf 57727112241189) (lf 57727112241189)) (lf 8120901717) (lf 3457321) (lf 8043744273325080887326)) (node (lf 104465954168982) (lf 1827025) (lf 3211631) (lf 9372026973210245202010))) (node (node (node (lf 109962438246537) (lf 127554154348648) (lf 109962438246537) (lf 109962438246537)) (lf 680003) (lf 66528305913909) (lf 1135043453861691427)) (node (node (lf 32437673631771) (lf 5503238158) (lf 32437673631771) (lf 32437673631771)) (lf 14027448519) (lf 3326211) (lf 6862999529118679597084)) (node (node (lf 130304007577765) (lf 13154287684) (lf 130304007577765) (lf 130304007577765)) (lf 67626206978131) (lf 3506497) (lf 9298140892434703007788)) (node (lf 12416524441) (lf 66528037642281) (lf 3449251) (lf 141297310679052))) (node (node (node (lf 1187857) (lf 738665111182671880) (lf 1187857) (lf 1187857)) (lf 1468220762757849154) (lf 140754200363224) (lf 7527055287578597376016)) (node (node (lf 34636696838159) (lf 8188248078) (lf 34636696838159) (lf 34636696838159)) (lf 14027432137) (lf 3440913) (lf 8043708243428550230044)) (node (node (lf 130854635831471) (lf 15570206824) (lf 130854635831471) (lf 130854635831471)) (lf 14832853197) (lf 3490121) (lf 9371864823832450269238)) (node (lf 12685058221) (lf 1630370142700273771) (lf 3441023) (lf 141300398063630))) (node (node (node (lf 14295474329) (lf 74774710206472) (lf 14295474329) (lf 14295474329)) (lf 128106595147973) (lf 68727329366077) (lf 8043618169236979400728)) (node (node (lf 303139) (lf 671770) (lf 303139) (lf 303139)) (lf 65426781003847) (lf 3473693) (lf 6863008537417445982238)) (node (node (lf 16174686377) (lf 129750291808338) (lf 16174686377) (lf 16174686377)) (lf 8523603999) (lf 3408225) (lf 9372026955618059157562)) (node (lf 8523341855) (lf 138554371571884) (lf 1116978477548199964) (lf 11007172644)))) (node (node (node (node (lf 40134926082057) (lf 2105462) (lf 40134926082057) (lf 40134926082057)) (lf 1548473) (lf 62129856946281) (lf 1117002666804314147)) (node (node (lf 117658348617879) (lf 999436) (lf 117658348617879) (lf 117658348617879)) (lf 14027432133) (lf 1056881) (lf 9371657643955939688476)) (node (node (lf 97318121808009) (lf 671782) (lf 97318121808009) (lf 97318121808009)) (lf 8120901657) (lf 3522861) (lf 9371927861033094037534)) (node (lf 3825639449) (lf 2105565) (lf 3441009) (lf 10805583884))) (node (node (node (lf 24740957921293) (lf 675614712372756488) (lf 24740957921293) (lf 24740957921293)) (lf 11953832472922519257092) (lf 66528440148023) (lf 5829873768000938803216)) (node (node (lf 1270064574955225115) (lf 15570108430) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 16040845519) (lf 3482023) (lf 9371765730346996776988)) (node (node (lf 129754184655012) (lf 127556637229126) (lf 129754184655012) (lf 129754184655012)) (lf 14899970267) (lf 3195205) (lf 8855274920576303972398)) (node (lf 12752224443) (lf 1621361843598065704) (lf 3187075) (lf 17247289356))) (node (node (node (lf 26939175854089) (lf 107761266884616) (lf 26939175854089) (lf 26939175854089)) (lf 14362935495) (lf 1153058409375531192) (lf 7600977371862391160848)) (node (node (lf 999903581619609750) (lf 107762206408726) (lf 999903581619609750) (lf 999903581619609750)) (lf 16174948497) (lf 3211543) (lf 9150566931048665137180)) (node (node (lf 3288702993) (lf 15838642284) (lf 3288702993) (lf 3288702993)) (lf 14832803997) (lf 3359055) (lf 9372062982216054931510)) (node (lf 16980091053) (lf 62129722466349) (lf 774698305241579536) (lf 17247928334))) (node (node (node (lf 14228357272) (lf 882787994900283404) (lf 14228357272) (lf 14228357272)) (lf 128106595131529) (lf 140754468700348) (lf 9372026936926361485336)) (node (node (lf 10773132748219717271556) (lf 950298) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 103367511432038939215052822) (lf 3490079) (lf 7527109338470707314718)) (node (lf 12483739828) (lf 17114587351) (lf 3514795) (lf 9371900864724097204300)) (node (lf 17114325175) (lf 69826572574767) (lf 1080956277062393896) (lf 1056806))))) (node (node (node (node (node (lf 872488965) (lf 13153894433) (lf 872488965) (lf 872488965)) (lf 516153) (lf 13503584176538449985582) (lf 1080959575597277230)) (node (node (lf 47830836387863) (lf 311308) (lf 47830836387863) (lf 47830836387863)) (lf 1695949) (lf 115457138711704186634747998) (lf 6715326497336932417564)) (node (node (lf 12081004709) (lf 108862657576996) (lf 12081004709) (lf 12081004709)) (lf 118761685827734) (lf 3162407) (lf 9297996769550045495326)) (node (lf 11363716799950966136868) (lf 778333) (lf 3309923) (lf 9371927887421373104206))) (node (node (node (lf 9740205152083657228297) (lf 1157552660871446598) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 2105529) (lf 9445818464107210014928) (lf 1117009263874179107)) (node (node (lf 10330573028833030774806) (lf 7919517708) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1062970472298815684) (lf 3162371) (lf 9297933718055750565916)) (node (node (lf 1044936280432255112) (lf 966694) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 14564368585) (lf 3506485) (lf 9371864816135868874792)) (node (lf 12416639157) (lf 2105553) (lf 3211639) (lf 141296371073032))) (node (node (node (lf 25840603766799) (lf 891787497707765768) (lf 25840603766799) (lf 25840603766799)) (lf 13691846853) (lf 2039929) (lf 6346391609265000529936)) (node (node (lf 120958896832669) (lf 999438) (lf 120958896832669) (lf 120958896832669)) (lf 5436448785) (lf 3260681) (lf 8855274910680699322396)) (node (node (lf 26941189316623) (lf 13288554566) (lf 26941189316623) (lf 26941189316623)) (lf 6241820749) (lf 3211591) (lf 9372080992216517935150)) (node (lf 4094074909) (lf 136355549880520) (lf 3416479) (lf 141302814277644))) (node (node (node (lf 82209907429036952849055752) (lf 130851011411976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 40136939708425) (lf 69827243630683) (lf 6862891440528599253016)) (node (node (lf 270365) (lf 10067279894) (lf 270365) (lf 270365)) (lf 1744981) (lf 3424537) (lf 6862945487022662680606)) (node (node (lf 11879702701) (lf 15972909166) (lf 11879702701) (lf 11879702701)) (lf 6376087631) (lf 3277139) (lf 9298086856935755857978)) (node (lf 4228341791) (lf 139104396091565) (lf 1134986279256612880) (lf 141297311449110)))) (node (node (node (node (lf 4630618117) (lf 15570108449) (lf 4630618117) (lf 4630618117)) (lf 1056817) (lf 140203773255855) (lf 963870381587218467)) (node (node (lf 1252047979033067543) (lf 13288128524) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1679437) (lf 140754603065566) (lf 7600770212876601507868)) (node (node (lf 1324087980348203042) (lf 130852890460196) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5973401685) (lf 3309863) (lf 8043699237328807100446)) (node (lf 65424633159703) (lf 1056849) (lf 3457387) (lf 9372081013107238862932))) (node (node (node (lf 110512261243017) (lf 1157554862176436328) (lf 110512261243017) (lf 110512261243017)) (lf 9445588753034933305504) (lf 9445818463007429755056) (lf 1117012562409111587)) (node (node (lf 14563877015) (lf 7919058958) (lf 14563877015) (lf 14563877015)) (lf 61029271330831) (lf 3260675) (lf 8043564128240474112028)) (node (node (lf 59927477723173) (lf 127556503011396) (lf 59927477723173) (lf 59927477723173)) (lf 14564270233) (lf 3408193) (lf 9371765739143089799212)) (node (lf 12416622761) (lf 194620672196642) (lf 3342711) (lf 1157554855733985288))) (node (node (node (lf 1216014782356914191) (lf 9127018504) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12027664488512367419458) (lf 113643749955258445950812216) (lf 8043492064049366286352)) (node (node (lf 34636696870927) (lf 130849266352142) (lf 34636696870927) (lf 34636696870927)) (lf 14027448525) (lf 3293453) (lf 8043681221830785957916)) (node (node (lf 130854635831471) (lf 950354) (lf 130854635831471) (lf 130854635831471)) (lf 6241755165) (lf 3342663) (lf 9372080995515052818484)) (node (lf 8389107741) (lf 7449976939) (lf 3539325) (lf 270350))) (node (node (node (lf 936845490254913672) (lf 1044909887320637448) (lf 936845490254913672) (lf 936845490254913672)) (lf 99135754527527676485877768) (lf 13946306040904549089338) (lf 8043492068447412797464)) (node (node (lf 1319069) (lf 311322) (lf 1319069) (lf 1319069)) (lf 14832804037) (lf 3244315) (lf 6862972508620426952734)) (node (node (lf 11879686289) (lf 127551268520018) (lf 11879686289) (lf 11879686289)) (lf 6376054815) (lf 3359063) (lf 9150566947541339553850)) (node (lf 8523341879) (lf 138554573168812) (lf 711654507528044572) (lf 17247928346)))) (node (node (node (node (lf 22541666230281) (lf 950305) (lf 22541666230281) (lf 22541666230281)) (lf 1564849) (lf 1144046262788145326) (lf 963872580610506787)) (node (node (lf 118209782161559) (lf 15972810764) (lf 118209782161559) (lf 118209782161559)) (lf 12249052440094493409292) (lf 1056895) (lf 8855148809891132719132)) (node (node (lf 57727112241161) (lf 891802894360690724) (lf 57727112241161) (lf 57727112241161)) (lf 5973385241) (lf 3522857) (lf 8855419026968287068190)) (node (lf 3825655861) (lf 2105567) (lf 3244399) (lf 9372063014101892137072))) (node (node (node (lf 109962438312073) (lf 141303082811500) (lf 109962438312073) (lf 109962438312073)) (lf 1613893) (lf 68727329169461) (lf 1144050653250650147)) (node (node (lf 50029859676187) (lf 13153894414) (lf 50029859676187) (lf 50029859676187)) (lf 16040730831) (lf 3350935) (lf 8043591149838238384156)) (node (node (lf 130304812884133) (lf 13154304068) (lf 130304812884133) (lf 130304812884133)) (lf 52232909905947) (lf 3522881) (lf 9372026947921477763116)) (node (lf 16711622825) (lf 62129453998121) (lf 3473785) (lf 17247191052))) (node (node (node (lf 9346855575561) (lf 9127116808) (lf 9346855575561) (lf 9346855575561)) (lf 118211393167559) (lf 140754200363192) (lf 7895990169053459496976)) (node (node (lf 52228882882575) (lf 10066542614) (lf 52228882882575) (lf 52228882882575)) (lf 14027432081) (lf 3457297) (lf 8043735265026314502172)) (node (node (lf 15973466287) (lf 15570223208) (lf 15973466287) (lf 15973466287)) (lf 14832853149) (lf 3391821) (lf 9371900852629469298742)) (node (lf 12685058205) (lf 1941613) (lf 3473791) (lf 17247649806))) (node (node (node (lf 14295670937) (lf 74774978641928) (lf 14295670937) (lf 14295670937)) (lf 110514274869385) (lf 114852675792889672658288700) (lf 9150539907251877609496)) (node (node (lf 319523) (lf 15570108442) (lf 319523) (lf 319523)) (lf 47834326425623) (lf 3490077) (lf 8043600158137004769310)) (node (node (lf 16174686353) (lf 129750560243794) (lf 16174686353) (lf 16174686353)) (lf 14967070935) (lf 3440993) (lf 9371864833728054919240)) (node (lf 12819325111) (lf 1957999) (lf 837756396606275614) (lf 1157552658589745188)))) (node (node (node (node (lf 9740061028098951421956) (lf 999457) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1548465) (lf 111225898279995991998988336) (lf 1117002666804314179)) (node (node (lf 117659959230615) (lf 891820483057057804) (lf 117659959230615) (lf 117659959230615)) (lf 14832738501) (lf 2105599) (lf 6862945485923151052828)) (node (node (lf 128104984289445) (lf 15570108454) (lf 128104984289445) (lf 128104984289445)) (lf 14564384981) (lf 3506479) (lf 9372026940224896368670)) (node (lf 8120639541) (lf 1810593) (lf 3457393) (lf 10805583886))) (node (node (node (lf 42333143965709) (lf 738665108095467528) (lf 42333143965709) (lf 42333143965709)) (lf 11953868501719538221060) (lf 69826975031351) (lf 6420169578360718196752)) (node (node (lf 1270064576834289691) (lf 15838576654) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1071978771065200838) (lf 3514795) (lf 7379535384781250838556)) (node (node (lf 129754989985965) (lf 129755660517446) (lf 129754989985965) (lf 129754989985965)) (lf 6241869909) (lf 3227973) (lf 9297996778346138517550)) (node (lf 4094124077) (lf 136905372803273) (lf 3219847) (lf 270348))) (node (node (node (lf 44531361898505) (lf 108860778528776) (lf 44531361898505) (lf 44531361898505)) (lf 14362984647) (lf 69827377979499) (lf 9371864802941729341456)) (node (node (lf 122058542678175) (lf 108861718052886) (lf 122058542678175) (lf 122058542678175)) (lf 50033618231379) (lf 3277079) (lf 9298140883638609985564)) (node (node (lf 7583703085) (lf 15838658668) (lf 7583703085) (lf 7583703085)) (lf 16980353229) (lf 3457359) (lf 9372080996614564446262)) (node (lf 16980091037) (lf 68726792233005) (lf 783705504496336912) (lf 10805526542))) (node (node (node (lf 14228553880) (lf 213004) (lf 14228553880) (lf 14228553880)) (lf 8560262142083443769540) (lf 1153060608667254972) (lf 9372080980121890029592)) (node (node (lf 99517413531813) (lf 966682) (lf 99517413531813) (lf 99517413531813)) (lf 119311441649815) (lf 3178789) (lf 7600896314765679738910)) (node (lf 1482805) (lf 14967038111) (lf 3539297) (lf 9372026965513663807564)) (node (lf 12819226783) (lf 62129856700463) (lf 1116985074618007587) (lf 2105382))))) (node (node (node (node (node (lf 2483101701) (lf 13288128545) (lf 2483101701) (lf 2483101701)) (lf 516145) (lf 140203907735759) (lf 1116988373153112110)) (node (node (lf 1252030385236410391) (lf 107756703236108) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1794253) (lf 115457138711704186634616894) (lf 6862900449926877265948)) (node (node (lf 10846928735012546469922) (lf 11006525476) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 999917878962077846) (lf 3211559) (lf 9371783745845017919518)) (node (lf 1482917) (lf 778329) (lf 3342691) (lf 9372026966613175435342))) (node (node (node (lf 92919001391241) (lf 1062958374515998790) (lf 92919001391241) (lf 92919001391241)) (lf 1450145) (lf 9445818464107210014896) (lf 1117010363385823267)) (node (node (lf 84628054252200188107210760) (lf 8187953164) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1695823) (lf 3187075) (lf 6862972507520915324956)) (node (node (lf 8560118009301034107016) (lf 999462) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 16711885013) (lf 3359031) (lf 9372026945722454507560)) (node (lf 12416639145) (lf 1712289) (lf 3252619) (lf 9127075848))) (node (node (node (lf 43432789811215) (lf 9126920200) (lf 43432789811215) (lf 43432789811215)) (lf 14228717765) (lf 66528440393833) (lf 6862900443329807499280)) (node (node (lf 17044242358287) (lf 108859839004686) (lf 17044242358287) (lf 17044242358287)) (lf 7583965257) (lf 3293449) (lf 9150422815860589019164)) (node (node (lf 61026049777679) (lf 15570108498) (lf 61026049777679) (lf 61026049777679)) (lf 8389369941) (lf 3227975) (lf 9371765743541136310324)) (node (lf 8389107765) (lf 136355549880488) (lf 3441021) (lf 141303082745868))) (node (node (node (lf 96767761850504) (lf 9127755784) (lf 96767761850504) (lf 96767761850504)) (lf 48933166964745) (lf 69827243499579) (lf 8043483061248158040088)) (node (node (lf 270361) (lf 10067296278) (lf 270361) (lf 270361)) (lf 64327135158341) (lf 3473689) (lf 8043537107742221467678)) (node (node (lf 11879702697) (lf 966772) (lf 11879702697) (lf 11879702697)) (lf 8523604059) (lf 3293523) (lf 9371873833230728282170)) (node (lf 8523341883) (lf 132507057627309) (lf 1143993478645571600) (lf 270362)))) (node (node (node (node (lf 4630814725) (lf 17248911468) (lf 4630814725) (lf 4630814725)) (lf 96718788214909369626001440) (lf 139654084813006) (lf 1116992771199516707)) (node (node (lf 1252047979033116695) (lf 671756) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 44535388872717) (lf 140754602934462) (lf 7822131141761518780444)) (node (node (lf 1384489) (lf 11006804004) (lf 1384489) (lf 1384489)) (lf 8120901719) (lf 3326247) (lf 8043708244528061857822)) (node (lf 11437260579666835849238) (lf 106390194915959185433296928) (lf 3178861) (lf 9372026971011221946454))) (node (node (node (lf 92369178460297) (lf 1157555961688080488) (lf 92369178460297) (lf 92369178460297)) (lf 565315) (lf 68727597867093) (lf 1117024657037197379)) (node (node (lf 14563877001) (lf 11006148622) (lf 14563877001) (lf 14563877001)) (lf 12322848423588720590862) (lf 3293443) (lf 8855220867485170778140)) (node (node (lf 59926403915789) (lf 129755526299716) (lf 59926403915789) (lf 59926403915789)) (lf 16711884953) (lf 3440961) (lf 8043618180232095678508)) (node (lf 12416622745) (lf 1908841) (lf 3408249) (lf 141296371925000))) (node (node (node (lf 1216014783430656015) (lf 90169080578056) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1468216364308684866) (lf 113643749955258445145505848) (lf 6420241635954756255760)) (node (node (lf 52228882915343) (lf 7919517710) (lf 52228882915343) (lf 52228882915343)) (lf 16174948559) (lf 3211535) (lf 8043699236229295472668)) (node (node (lf 15973351599) (lf 966738) (lf 15973351599) (lf 15973351599)) (lf 8389369885) (lf 3424585) (lf 8043618185729653817398)) (node (lf 12685107373) (lf 8255283307) (lf 3359103) (lf 1318926))) (node (node (node (lf 936845490254913672) (lf 1062924286098554888) (lf 936845490254913672) (lf 936845490254913672)) (lf 114912455614661) (lf 68727732084845) (lf 9150296712871999160344)) (node (node (lf 1319065) (lf 13153894426) (lf 1319065) (lf 1319065)) (lf 120960776315076) (lf 3391773) (lf 8043564129339985739806)) (node (node (lf 16174686381) (lf 127551536955474) (lf 16174686381) (lf 16174686381)) (lf 8523604047) (lf 3318163) (lf 9298140900131284402234)) (node (lf 4228243487) (lf 131957301805228) (lf 837755297094647836) (lf 17247977498)))) (node (node (node (node (lf 40133852274697) (lf 2105460) (lf 40133852274697) (lf 40133852274697)) (lf 1564833) (lf 139654017433774) (lf 981886979388497978)) (node (node (lf 118209782210711) (lf 950284) (lf 118209782210711) (lf 118209782210711)) (lf 12249124504285802504204) (lf 1056893) (lf 9150296715071022415900)) (node (node (lf 57727112224777) (lf 13153894438) (lf 57727112224777) (lf 57727112224777)) (lf 8120901705) (lf 3391789) (lf 9150566932148176764958)) (node (lf 3825655833) (lf 1826977) (lf 3285391) (lf 9372081028500401651824))) (node (node (node (lf 900812294652559497) (lf 129753177604204) (lf 900812294652559497) (lf 900812294652559497)) (lf 46734412161093) (lf 69827109511255) (lf 1144050653250650179)) (node (node (lf 50031738724379) (lf 13288128526) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 3416479) (lf 6863008536317934354460)) (node (node (lf 103365905588388) (lf 13154336836) (lf 103365905588388) (lf 103365905588388)) (lf 67626341195803) (lf 3547567) (lf 9372080991117006307372)) (node (lf 1531963) (lf 66527500509225) (lf 3506553) (lf 90170758299660))) (node (node (node (lf 26939175854093) (lf 882780298319020040) (lf 26939175854093) (lf 26939175854093)) (lf 117661570236615) (lf 140754200232120) (lf 9371765723749927010320)) (node (node (lf 52231030431767) (lf 90170020102166) (lf 52231030431767) (lf 52231030431767)) (lf 16174948553) (lf 3490065) (lf 8043744272225569259548)) (node (node (lf 3288719405) (lf 15570255976) (lf 3288719405) (lf 3288719405)) (lf 14832804045) (lf 3457357) (lf 9371909859828724056118)) (node (lf 16980091061) (lf 68727060930637) (lf 3506559) (lf 141302814277646))) (node (node (node (lf 14295670941) (lf 114700) (lf 14295670941) (lf 14295670941)) (lf 114912455614601) (lf 114852675792889672121417788) (lf 9150548914451132366872)) (node (node (lf 1351717) (lf 15838576666) (lf 1351717) (lf 1351717)) (lf 65426781003799) (lf 3359007) (lf 9371765731446508404766)) (node (node (lf 12550856885) (lf 130849803452498) (lf 12550856885) (lf 12550856885)) (lf 14967070879) (lf 3473761) (lf 9372026963314640552008)) (node (lf 17114325179) (lf 69826572574827) (lf 783718698635870248) (lf 311329)))) (node (node (node (node (lf 9740205143287027277828) (lf 2105466) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1548449) (lf 111225898279995991730552880) (lf 1117004865827602467)) (node (node (lf 1253401) (lf 127550328815628) (lf 1253401) (lf 1253401)) (lf 15906480325) (lf 2105597) (lf 8043537106642709839900)) (node (node (lf 128105521160357) (lf 15838576678) (lf 128105521160357) (lf 128105521160357)) (lf 14564384969) (lf 3375413) (lf 9372080983420424912926)) (node (lf 3825541145) (lf 1777873) (lf 3482023) (lf 141302814277665))) (node (node (node (lf 42334217707533) (lf 74769340923912) (lf 42334217707533) (lf 42334217707533)) (lf 11953868503918561476612) (lf 1684415537923154006) (lf 6862891436130552741904)) (node (node (lf 51129237069837) (lf 15972810766) (lf 51129237069837) (lf 51129237069837)) (lf 5436465225) (lf 3547567) (lf 7527109337371195686940)) (node (node (lf 129754989961380) (lf 130855172161606) (lf 129754989961380) (lf 129754989961380)) (lf 6241869901) (lf 3293509) (lf 9371783754641110941742)) (node (lf 4094124061) (lf 136905372803241) (lf 3244411) (lf 1318924))) (node (node (node (lf 44531361882121) (lf 9127477256) (lf 44531361882121) (lf 44531361882121)) (lf 1646665) (lf 69827377979483) (lf 9372026932528314974224)) (node (node (lf 999903581619609750) (lf 10067001366) (lf 999903581619609750) (lf 999903581619609750)) (lf 1522263958689046594) (lf 3326231) (lf 9371927859933582409756)) (node (node (lf 3288670225) (lf 15838691436) (lf 3288670225) (lf 3288670225)) (lf 16980353181) (lf 3162451) (lf 8043681238323460374586)) (node (lf 1564735) (lf 13429734148749316948012) (lf 918813493921603600) (lf 10066599958))) (node (node (node (lf 14228553884) (lf 11006148620) (lf 14228553884) (lf 14228553884)) (lf 7969930299079227113608) (lf 2089087) (lf 6198817663272125448220)) (node (node (lf 98967590600869) (lf 999450) (lf 98967590600869) (lf 98967590600869)) (lf 122609976533143) (lf 3195173) (lf 8043618172535514284062)) (node (lf 64325524299813) (lf 17114587343) (lf 3162467) (lf 9372062994310682837068)) (node (lf 17114325167) (lf 69826438324303) (lf 1116985074618228776) (lf 141302814277670))))))
set_option maxRecDepth 524288 in
private def p16837 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bc0ae865c8b77060c250849d0efe127c3c08431106a127424f87810306128c3be8229044216ea2e2c221030608a424e84a30efa127c3c0882d0b770f6409e87308aff15fc1d6459b80ee1b4225cc4ef0b8a138a161c4bb0b39060e24f84a307d504e61148221027105761ec803b0f8d035e24e84a30eb20b0c3a882c709421d6c1d8849f0eba16ec39683d909260574210859d097615dc298859b097213940c1883508621d1c37b86710346039c309831700ee029406b86ba8def184c24e84a30eb212843ad82c30ea20ec418b8183093e1d74249822904421c8437b80750e8e071c0ce84510b5e050425b80f713791bde309849d09421d6c24f86f70eb91c86309849d09461d64250875b0306127c3ae872d07b220d437bc43100ea1d1a309c2c3048e12743aa839b074a060c24e849f0eba128c3ac82c30ea2184c4e24657894612841e2461387ae08dc41042c3893a1bdc3a982c300220e94115822900de184c32b46f783061bdc41a8183093a12843ad849f0eba0e941cd842f0eaa090415246f7893e12743ae84a30eb20f6439685bb830608a4110813c8587060c24e84a10eb6128c3ac849f0eba08a411282c3075e0ecc39085bb0f5a049c1ec872d01fa1d1c21887ae8b771274251875909421d6c16183b30e4200ac32b85bb0ea6184e24e84a30eb2127c3ae83d7030608a411087c7007e04f439645bb893a128c3ac84a10eb60b0c1d987210056195c0c183a5073608ac11082a5048216ec4c9872d0076031435d45bb893e12743ae84a10eb61d5421787c88a23019426984b909ca02a206bc081093e12743ae8493072a08ac10c834f039a0e3c10780d701b61bda161c183093a128c3ac849f0eba0e941cd82c307ae1d4c28885bb054916c607e81408a231274250875b0eaa127c3ae842f0f5e1274250875b0eaa127c3ae842f09461d6416183d70ea6060c1d2839b054a09ec41842c383061274250875b09461d6424f875d09261eb4416827b13860b0c2cd84b90b621e842888755085e0c4c2284511893a12843ad81830f5a1e84416827904f6128c3ac89c30586166c25c8511104220a412f861305ca1d5c187831b0ce200b43908119001e094411e89a99302150a3d0c1a103461c8401686708eaf060c3d6882d04f61274251875913860b0c2cd84b90b6213943d084a10eb6127c3ae849308a2113c21887570e8e029c4d442c383061274251875909260e941cd8421058627161528752938705840b187210056195a3abc081030612741d08395105a09e4414830705f21d5a2ddc183093a128c3ac849f0eba09043a983d70f5a09ec4164183893a12843ad84a3093e0e841cd83eb03060c4c18b87550ea2090417741838946127c1f5849d09421d6c3ae83a10736060c2178755053e0bba0c1c18307aa1274250875b09461d6424f875d09260e9411582290b761aec1a781cd138611e410581a10346170c3908671096e166421082c705961d4432b802d00dd16ee251818307aa1274250875b0eb2124c4e284510b5e16c42db84b7097212f42e1859b09d2272433880e7015200442dd86571397058c16584209393127c24e875d092601cc03887550e8e0d1c4e3c1c708f127160d1819d0ce201c43a349c3839a0d3c22884790b5e27062e285c2935301d433845bb874a08ac114806e8a7f128425183c68a4715bc29f4183893a128c3ac84a10eb60ec43a883b30e420ebc1ea849f0eba124c114822507da0fac2dd82410eaa10bc1a38993024e03dc07e8747038e06740c184790a4616cc2e34993893a12843ad84a30eb20ec43a883b30e4200b44d4807c8b771274250875b093e1d741d0839b05de16ea275c4bf09d51a9605b84630fdd16ee3aa842f102d14160108505098316ec260450f8a1e264c128445b86aa0312169c3bf08b5072e0e581c1037a1a920e5c6a103961b2213fc2d304fd26b64d680c293670e5424e89b2937f08641ca80dc937b14840c241f983f2059c0a5416582ca04f213fc24104fd26ee1928248885b128c16b842c9373128c216435386a20d4c12449b78a5a083a295c52b041d26d607e81269367104415e49b1897e15f24d7c4b90b6126b61c784ef0b8a15ca28bc5c50a2d15e625e8579071d15662bd85588a5714ac2e7c5d10b9d136e2de84da817b02f42b184ed8b4e13b24d5c31305d11ee61e1845a8f6f05ac0e980fd0f721edc11649a982d6074c07e8136934f030c0c284f10b66148a4d2c24105051fe63fc87fd04590ca603c807f065214e24d1c18700f10cb6077832d016114e607780b08a0f14e428349a19342151a4cfc1cd133d142628489a18b4e1342245c4950915267e24b834f041e030c296899d8b8a13ba4cdc49b083e2666107859d0b3e14c24cbc5630b7f169c2df455b8ba2156a2c7c5bb0b1d26564c381088b0316041d644dd8b2e13722a5c56f0a9512ae25580028963000c257c4b1095d12d625a850e932712d42a644cf8b7a133a4c8c54b0ade14324c7c23305e6094c171898d8a8a14e62de8560847f08fc253c539094e129625280028a0712d428142e184660b824c5c9810abd159e2b785668acb165c2b2498984e60f124c3c3ad0a0e16f42c04985853e0faa2c1c583075913f62dd84fc9307169c25549818b7614e24bfc58112fb16f42a2497b8b7a141a086c0f5021925e611482250245) (q (ReplayFast.packedGroup 6 0x1e242518745082a01243ec42378af6135a0c2c163059601820bbc3070f2104e633081390e51036e0d081a30e5200b433e4077815619f202bc4a3093e015c03b40d780a6127c24e83d900761b8a060c2750489024e2bd84f480bf017c36f86cb01721a6a02fc05f0e0e02d43b8406f93321082019c2750065017e05b80b30e35017624e86b1093e12743a287430d4a1cfa02dc0b70fdd014e110839b045612742518053018a1b8202bc3f107ba1f1a029c0530102128c24e83950456086406d871d00ae1e4c05a83690f6a016c33d849d0942128c3ca81a30636127c3cb81cd069e039424983a5045608a406084ef096e138c2b980a9071e004402f865c80b712742518219072a014c040822b01b61c7405a87470fd9015e1ca839b0675014e24e84a3045208840298057026e1cd202bc49f093a128c3cb834f01ca015c25b84ef0e420e94115822900760172029c49f0946014c39883ea80a7014c02b84b70ad6127c24e84a30f2e0d3c2508795074a0e6c02d82a5046a09043c5842f1355016e24e84a3093e1e5c02b84b700ee13bc1a780e5045208843908041027a1cd2029c057096e170c2b5849f093a128c3cb81cd069e12843ca8493074a0e6c3bb831700a61e2c217847907aa091c1528077046e0ba2029c05b01ee015c25b852109de127c24e84a30f2e07341a780e509421e541d2822b04521c84037874b00a60176035865e80a7128c24e80530076017439a406f886206740c2405d81fa00e603a803880b7015c25b84ef093e12742518797069e03942508795074a08ac114806f0cbe01743c5809308621d2c390803b0e6a03f402d80750b75016e24e84a3074a08a4115806f0cbe127c3cb834f01ca015c25b84ef0e4200f403b805d0f160e8402d89a48127128c24e8057096e170c277849f0f2e07341a7849308ea1274251849f0f2e07341a780e507360e54060833b10560ce43c9405d893a128c1d28229045601bc32f85c30ad613bc24f8797039a0d3c07284a10f2a124c1cd842f062611e41ea872105d200f411a82a500ed016e24e84a3074a08a4115806f0cbe015c25b8555093e1e5c1a7805b046a090403b803d058a0a5202dc49d09460e94114822b00de197c02b84b70b8613bc24f8797039a0d3c250879509260e6c1e38059007600f439a807701fa0a943a583d50ded016607280c280af127425180e509421e5427180570cf60c6c0d180a480af015c3a387e480af127425183a5045608a402b865f015601ba02bc49d0942128c3ca80930f1e0c3c2b984f9093e1e5c1a780e50926015c102819901ae0244055871d06da0e3c06c805d00b21e9202bc5af093a128c02b874b09421e54049878f061e016c296849f0f2e07340728493041e1d1c226843b01ae024438e81e502ee1dca02dc4a3093a082c0af815b0e4e1cd424e84a109461e5424987470156016c2284093893a128c02b874b0b5e14b424f8797039a0394250879509260e9411582290126025438e80d7033207ac1078747015601d4037878b0cbe0c4c0af815b08a21c9c39a805b875e1b4202bc52d09f2138c24f849d09461e5c0e680e509421e5424983a5045608a4218819d0eae19ec2cd8387061e0c5c3c787770fca024c04a871d01ae07ac107806b0cbe016c251849d07420894103815f00ae1c9c06c802d0e3a024c29c405b893a128c25087950b360c5c3bb830f0f1e0e1c27187570cf6067429684f9093e1e5c0e680e509261ecc04980950e3a035c0f5820f01b2057c02d8727005a1e922cdc49d0942128c3ca819d093e1e5c21884930b5e114427187570cf6166c24f849d09461e5c250879508621f9424e84a3074a08ac11480ab00de197c01e873100ed166e1d7849d0942128c3ca819d093e1e5c21881cd069e08a411287b30b3602ac07b87a5024e045c3934757833a039418d80a48eab139c289c59f0a25171607385c48ea716cc272452f8a5e083a3a8c4a3093a0e944d984148a23039c288474989ca16cc2694747893e1274251879709421e5421784310f1601d43a545278ba2149a398c4a3093a0e941cd822b0452088414382850f2601ac06289bf0f0e197c370871d008e02d43e5472d8af613a2392c0950a711c860e680c28def10c44e344bd897a039c27480a88da308a411289b482730ecc09c46bb873608ac11080c500f519c61c784d589ca16cc2ba44bb8976135227bc5d109ed171605484b9018516962de85a4895b12b4001409d815602721eec4a3093e12741ee85c50f2d1976037865e8c27128424f849d0f3210ec3c845c587b61cda1eec4a3093a0f722ddc4a309420f2c24e87950cf61c9c3bb83b700361eaa1eec3d707ba1cd226cc27b048912fe25f84d8830704443ff4139802a1eaa03bc0770b76060c09c45bb8306127424f878109461df439883d9101d0936126897f0759166e07289a680ef060c1148221027a01da0aec31b015101de03b849d09461df40c1849f0f021cc41ec883480ef1274250877f09461df403b83b10eea0ecc39285bb0cba060c24f8781086210bc3a4877b01fa1cc40ae859a8b770e941158229005601ba03bc183094212743bf849f0f02128c3be85bb0e92184c07e85c50e621b441ec883500ee10bc3bd4613830608a4110813d0201171624e85bb0e9217140c1849f0f02128c3be83a5045608a407e81210e62) (ReplayFast.packedGroup 6 0x1d8c3b3845f0ec9054e1fc874082731cbc230873280b7016c029c40107fa014a02dc4a300ba0fe439d86af08ce016a06fc6530cb6012c32440db81ea265206bc04700921bba06ac18700fd014606380510006260c26840d382da01aa061c49b083d02c61ac847a80ef073423b407181d200f41a680c280af03940e4803b018500ae0d1831b00530e3c26a80a4804f143c08540198fa208ac1ca821901ba009c00c802904f208ac24e849f074a08a4036866104320572014c029093e1274250879900a600ac1d989790e5100ae00c8029093e127411482250fea00ac33e80570f56049c0c187288057127c24e84a10f320c6c0154057893e12741158395043202ac06f87e306261c7a015c057002205dc01540578052127c24e84a10f32014c11583a5045208940368127027100ae24f849d09421e640d1879f00a6124c3d580a900ee13a42bd85a1083e0fd406b4019804e092c24f849d09421e640298779058e0ec418b801904da15442cf84e70cae1e7c015867d034602a2015c49d093e00ac3a6805309421e643bc83b10032195c3cf87ab058e0c5c013824b04da153c2d98575092608ac1ca8219015601d403880df0fc61e34371871f01aa0d241c7402b8032014c24f849d09421e643bc83b10cae1eac014879f10621fd41638317004e092c13685510b3e139c2a9857b0a66124c11583a5072a08a410c819d02fe02a433e80ab01be1f8c38f80d300d6083c0b186608033127c24e877900521284251822b074a08a4112801100da198400c8729078a049a014c49f093a12843cc805304560e94114802900da198401580570ef2195c1d880da80af02c404f802b004e127c24e84a10c72128c12f815304e60f1c08780570fb61f4c0048023099214a42a0823d05ce1f5202bc4a302a6128401383c704e6097c058809f093e127401583a5045208ac014806d0cc203dc02a805682bb0fc438f4057821e127c24e84a10f3218e411282190f861f240048023099214a42a0823b047a0a3421980570f6e1d320a9c49f093a00ac1d28229045600a4036866109421e640298225024a1ca41d980db8fae01543e240b1893e127433e849d093e0e94114822b005201b433080e90162020425087990636068c05284e50b66134c274857b0b4200ac00a8729002e1de402982cb02c6009c2498225043204941d782730842107c0b083f5030a054c3a281470f7502c6015849d093e0e94114822b005201b433080e9004e092c1d08395044a086405880df0cfa1c7c00b877901b609540a5829481b7127c24e84a10f320c6c0d1822504321e44042836d014a13842e8856d05f6184c0c9875c80571ea4014c0f7093e1274250879900a60044174807701b600ac01487290cfa0ecc0d0811901ce0c6c3aa80a881b70ba4013827502ee01dc008849f093a12843cc8053092608a410c866101d205741d98729005a19f4152880103460c6c05485110fb613a40b0857b0b42036c20e42a5893a127c17484a10f32014c0ae83b30e5200b433e866101d2009c13a817700ee004424982290432112c22480a90a2213a4272857b0b661684269806302c210741fa81530e8a051c3fe4161893e12741d2839b07aa058415286e3007a1e020aec49d093e198407482e902ee01dc00880f709421e640298493060e0fd420f859d0b46167c29b84e70a2a0464394802d0cfa068c0ae411983420462183c02705d209e406bc82f0fae127c24e82290432035c3ff42e98022009c125849f093a12843cc8053092608a410c8779058e0ec418b826d0aa615ec2d086570fae0c3c3308163083e1ffc06dc3f501af051c1744027893a127c1d282290456009c036866104320c1c0a58750804f127c24e84a10f32014c008802707620ecc3bc872900ee00b4015867d0cc2068c18d82cb0a22127424f805309421e6401383b10ef20ecc394802b0cc200b41d283a1075e09f403b801101b60c1c1fa80530596127c24e84a10f3219f418d81a301ce124c05484e90af6168420e81610dc6035c01e87370f0203f4120807c82c308ac1cd82210189036e029849d093e12843cc802707621de41d987290056198401683a507420ebc13e86bb093e1274114822104821e0401f81370e6d009e24f849d09421e6401380db004e058424e849f061e19840748011079615ec27484a10f320f74394802d02ba19f21eec10f0a7d0f2e24e849f061e1984013817700ee014c24985a1083e0fd4183430f84560e94114806a82ef127c24e805304560e94114817682c3009c03b8053093e1274249822b074a08a43eb88250796058420f8177859601ac33041618022127c24e859d0b3e058433e80ab07b9058627385b50f3e209424f849d09421e6424983a1072a068c18d844f014e0be4040817680ef014c24f849d02c2058c394802b0cc1009e24f849d004e0c3c03b43cb893e12741d2839507ea0aac15e8788860f0e941ca822904320c1a187c09f04560e94114806b0061009e24f849d04560e5410c80df0e3e009c33e8657061e1f8a013c49f093a0e5410c822b01be1c7c25184a107ba0f2c01386610fa2127c24e822904320fc6022814b0e890f7624f849d072a086411580df0e3e1f5c3f18313818e1faa187c49f093a0e841ca808502ed0c1e15e815305290ba60a98744852b127c24e878900a61d141fe849f093a))) (q (q (ReplayFast.packedGroup 6 0x88c070819f03461c8c3b686d10ed60b2c1ee83af0786030c3af85a1063215e2368c3a7044e0efc4dc43fb873a087c18980eb01da017c35886af074e089c1fa84010ed60fec2cd86cb844e085c0a646bb80c612ec21345158106065c28a80d88d6303ac076846708c2167a357c0eb01da117c2cec59d0e091a9633e854d049d13b607380e305ea022205dc4ed017506c60d883dc8d3705b4036467d81ea000a05ec635067202f233dc27504b51986170899708d5197e1ac835d0491197613983c88cb704bc264465781e203bc018465388de08a2325c0a50ea614ba116c203040a08b402c42218442150a324c1870205009e1178265004d18d619c82e2827f09e412c413b8276087409f4613834a040a1c8c1630596030a184c1a30636029c3a48062860b0c241c883048c0301140f780d882cf069c0b381248ba30ce41704133826a04cc029455585be262c11e442d885a15544dc45c386420e822e0c4c100410e0e17a82de840308041c180dc8b7b0b9403e4199832a0664305437f86fe07ec1b64169881e105c0b489b88b77112429d823c8b6b015401045b385ae10122d7c3570031074e08081d3020510f63078627087a18d224ec447093a0eea2d4c263047909c614e82710031073e0b581cf00a5169e07987f3097303b407789a2894708c401341d787da0fbc0eb835d061d0b3e167840b02d2101224ec54b0b15123618e830288f306d424643a98a2e04c2116c4b90149054e211841280b7108c1f7401980320ea2029c22d0033128c24e801902a6104200cc817103e016c00c805308f1167e24f87188b3b02d4364459b8e7a1cfc22f87388b2f0a9c127459583e61222299c581089a14ca2c9c6cf0e1a02cc3b0458f8d021bac05b86e8833b03d40ce4537822a0422013c0f505f20634013449f8ede02cc36e447988de203a229c2e704790f7e22983de87c3106c300439b88be1c1a126c437049908a629b83e080b7016c4094221930208f210cc58f08390576269825280a7014c0a9c2290432052a02ec1470211014e029849f09460a141f5405b903e120440d40538736127c25183eb08f2088410c8287018a06ec0ae84a300a6016c0a9805c87ef0fdc1d6459189fe25ec085415d82ba207a2c7c2c30ba916363a980a8897b12f4107447988f2204a241c9a9049d11e6251849d0821112e0b182cb039a0d3c07285cb0b4211dc23c841d0842112c241820e835706ac1ee458981d210cc21584bb0ea6018c10580a88b0f01ac0348171006916160ec813c83fb07f406e457d84be0f222bdc2f304a515de4e089b68aeb06340854573888e0eea2b8c16f080115be09081028adb0bec285456b821e062c085455d815600c22abc2f304a1155616782588a5714ac244455385aa034a2a8c2df04be153e178825a8a8f097c123454583560f2a29fc273048914de2c7857e894f129c11d4535859e1002299c41b077114c613d82468a5b09d4123452984de0962290c27304b103e608880f88a370634086451588f6083a287c27304b513ee0da84f986420f2a27ac25f09df0b9412344e98222036a272c26304a11386055803489bf09a412844af895e0eb226bc2450492097c17284d584a2134e4c682de89a31374256432f865e01f211cc2e70471010e02a8042899b097c12844cb84ca094207cc00701f112ae0a184190825113e02a80050956113c02144c9801603e2263c1cf0279130e17382de896f02ac03d44b38af2175a257c56705bd11fe23f843e89531074250c2c308650896119822480b70cc402d449381ca26b2015c0e700551246072899e80ef125c03b448f89321bda169c4a105a5123625087b8847308bc11c445189321142243c495090d122624a8488890b1254242423d845e08f211dc22f047503e607980f884a308c412840fb81e603ea032c0e900c9018607480608843126c21040a981ce02a2052c0e70149028e07380a2814f039c0534475892e11d223cc49708f111de24b8476883b126c20e447d8a6e146a23dc57b09f5000e294800288db14a426f445b8ade133222cc56f098d0f4e2cf83d288af167c2ae44558b3e155a229c5a70b21113e2d384ca889b16f42c444498b7a130a1e9c58d07a50eb62c283ac871f15f41c744338aee0e3a215c575071d10a62b8838e841f14cc10744278a62083a001c4b300051096254800285bf08cc16f42e384660b8a031c0e900c5042e07a810a820f03d4083410981ea0422129c23104a5036607180d882ab0f440aa40b1893e02c2069c0f101a5107e24d89ca84ff0c9413f441581da116a034c0f100d1019e078806680db03c4036406b81e201aa062c0ed01891016251842a8803128c21443fd8946109a1f8c4a308490f7625084588797128422b43a5894211521d0c4a108a5037607580dc872b1274248436d893a123a18bc49d09190c4e24f847c861f127c23d4185841e0e3c4d8853482ef083c29b853482ab0f344af414f829e08540aa416187a206120aec15d02ee127c24e8160860f111c22042fb8b2e16a2174c5970b810b1e024804b0c95093e118824e854b151c2d38594852b25ec29d426d800612bc286422b875a000c2578584844b11b44cb82e28343000c2a285bd095106764c3810a830b120420241838b7a164a0bfc587075905de2338463003105860ae878508c21e0a0aec49f093a) (ReplayFast.packedGroup 6 0x12c40f5814907ea122424283130406111c23a858883d70fdc1c8414981d603c4017864701a2122c076868707b2166c18d803706860384332805f06ce1c042bc8139043e0e7418980eb01da017c2c4844b083620e208cc4eb0151041e1d38227080e100201bc0eb005e087c1ce8497006d03361d38227077a26e201bc3130e0900be1ce821f0626046407880ed01a202d431f80370d8a0b2c0b180eb020e017c24a80cd06d2122c09c80e10b120d0441b8839083620cc017859b03460c6c0c2857908e616dc228402f81e203b431f802f0f62005c00a86bd07861a7208cc0f101da034405a863f006e1b14165816301d6041c02f8495019a0da424581390746088c070821f073a0fd424485d50bae0b0c06183af062616241a0857906360f742cd403781d603b4083805f092a033407880d1016a18fc1b4848b02720e9c11380ef080226e41fa83af0b7212242c485d30bae17641a08837135e04642cd86d1077a00dc34e411981e203b431f80e103460c6c228857908e60b040bb86c102b2102c353410781e203b406880b50c7e04e408386c508f21a9c02287dc820f03340688107061207ac1fa80f101da02d431f86a7008a0b2c0b1849b0bde0da424585a701c20c6c08c857908520e3c28e85a109ee12fc0a480c30c02018c1d980830216004c1364309872e085c1ca410781a20e5c10b839501e203b405a863f06d2122c1fa840d0d82011c08c810703d70f642cd41078636041a08cc0ed043e0e741a083130d91041e07880ed0c7e0b2c0b1849b074603841d3857908520e3c2d0855b097e030c1588063075e0ec4125801105021af2066c0f101da034405a863f0bde122c09c85a701d6081c0f980cd019207bc0f5805f0d4e1adc23c84b30d8a166c1658309002a004c258850d020e200a068c0eb01da046437f80d10ed60dc40f981ef00be11e439c437181da046436180eb0dfe0e9c11380d10ed610042dc849f039a0d3c1fa80ef0ce60f643b6831b0346144c0788659027203841b8805f06e612242eb85d90af205dc16081590ec6102c39c4371874e089c20080f10cb203ac37f80e108f2101c39c876302b20dc4160818489cf0dcc2ca40d181de046433983d90eda144c07686c301e2196407586ff01c2087c1ce84e70057058c18d81a3039a00ac06880cb0c9500ae0e6834f0596058c18d81a3030a0324015451382721e8a288c0eb0dfe07ac259874e89cf0c4c24f44718e5a0c64358411981d6093423880b302320c6c38b83d98746088c1e5414181d6078425986f4823303ac23880b301e219340df824d01c203b41ec86e7002a057c0cf852f00be16c438a849b059612f40f086f509661c5c1d98511033e057c00a80eb01da087c113803b0b1e02a40a084e701ee144c08c44bd833e12f22d8c0f101d6193407083a7044e100420384790e1e1bbc16080d703c61e7435d452f849a067c07880eb016619340df80e1092a079c25e43d981d611c4059824d07b2065c0d186f50e2e12ce1d1854487b303ac07683d903ce199402f4479874e089c204840087b311c4059866d01e203ac326813901c203b410f83a7073a089c1ec815902c61bbc38a84010d8e0fd420584090e121c3c02f82c906de0c4c24483fb09650f6623880b30cda03c4075864d037e09341d180e10a5e1d4c358870907b211e438b43d988e202cc075824d01e21934070866d037e14bc3a986b10e121b1c38a81770b9a087c1ce831308e206fc059813901d603b410f822707f61c6403b847508620f6437885b10b1d1b1e1d38227078226e2358c017015119b6075849b09321c5436887168cd7090441144bd802a057c25e447181da11c42dc86dc8caf004414045b9873a087c189447181d603b434981e5049a070432b86db03460c6c24b80ed01e2190c075869302720e5c07083a7044e085c41b836d00be0dcc23883af13721b640b1841b0a5511c607580ed0d260dcc24b80f10c86038433586d902c60b2c0bb81850b7211c4228466b81d603b43498373092e03c432180e1074e089c20083f50912174c2eb85d9135e05dc228815908e21ab42bc840b05821b4a32bc24d0746088c1ee813901da03c4321802f0f62005c00a86cd07861a7a017c0f101de195c1e1802e806f00dc00a87b08ccb0e5c10b836c82730e5c10b836d0271185e07580ed017202dc23186988b3b03c4075864702c61c022cdc0eb01da1c0c05a86c68b1303ac076859c8ae303c4075864705960b0438084070df9122e07580ed01de199405a866a88bb1b6c059871687f702cc1a78718849b03ac07680ef0cda02cc3334139873a087c18980f101d603b41d3822701de017c24a86b10d5e1bfc32c876f0d8619cc1b9834f07f609340ad816302be056409c876b0e46166c2b889b9077e0f04205876d0ebe1d8c18d80170592011c2c4424d81da1b0c1ce821f06261dbc1a781cd01d61bfc1b981f301de19cc0788659092a03841d382270dbe083c0bb85d90b72122c370876b13720ebc126876d077a1d7c16483190309093607686c3073a087c189876f069e117407586ff06e603bc33980f10cb2185c24a85a701c210dc18d87690af2114416482c108de1d7c126876304aa209a370c0e102ee168c077867301e219641d1822305960e440c283af06360f743b646df81d61bfc1b980ef0ce603c432c84950746)) (q (ReplayFast.packedGroup 6 0x1860d183cb0611015e076802b0d8603ac34981e501de199c07886430fd200bc1ea83a301c20e341c582c505960b042c983710da60f9c1f183630396015c23b85cd02ee067c0cb81a30d3e1ae418483bf0355015e3f4839701d603b410b8461006f017c203839480571fa401783d501d600ac12680b3006e018402b820503720504184831b00e20d8c1fd80770b8e1d4c05487e9005602cc07580f10c9a093401b806100ae081401783d5037201c41fd836300ee172c23887090b920b0c0f186ef03c21bd400880150dce059c1d783c1083e0dc2038c7e900560934059803700c2015c07580ed03c61bbc0f086f501e219340df802f07aa01c41b882cb0126163c1f4870d007a0d3406b85a10ab20a5a06bc0f101d619341658227042e041c05fc3f50299024e165803b0262146428b82370b3201942108011002a0ebc0b386e680e303ac078864d07c61c3401e87be80c303c407587e9005602cc326802f0936125c1b8871907c61c3401e879a806f03c407587e9005602cc3268397042e05640b186ef06e2016407880eb0fd200ac059864d02c60dc401780ed02b6163c1f3870d07ca0fec1b181bf07aa00dc03b85cb012601c202bc7e90056093402b831b07b20c2202bc0eb0fd200ac059824d00ae065c0d186f509660c2202bc0f101d61fa401580b30c9a06fc126802f07aa0e8c07080ed074e109c0bb89b7041e0b0c2e6899d0e5a11c438481cd097a018402b818507f60d341a4859301521c441f1801104820dc414183af00dd015e3f4802b016603ac373870901e219340df802f07aa0e9c1138385017e10741b883c1080a015c1b18477006e101c20480d70e1d015e07880eb0fd200ac059864d005e03b41f280570b1d02fe07587e9005602cc1cb80ed074e085c1fa82ad0e1e0af412a871306d60e5402f406181c200ac0df89b7039a05dc2e68427058612ec07880eb0fd202cc326802f07aa0e5c0768217017e01841c2803b007a163c2c983e907ce0d8c1b88477020e00dc116c3f50729073607880eb0fd200ac059864d037e00bc1ea80ed058a0b2c2c9837107ce163c01d83a8817f109c0c284bb017e018202cc409072900ae10f839d072203c432c80590e5e00ec0ad80ef0ce603ac37f87e9069e00ac184831b03461244064822c805703c432c80590e5e056c015876b092e073407786730746088c07083dd0a220b4c1de87230ebe067c238820e80b30734078865901de19cc07586ff0fd200bc1d1822307860d8c24b834f04da082c0af81630e461dac16983e706121d8418d82c5007a016424984f101961d4c052426d87860d8c1a780f10cb200bc1ea802b0ed60f9c3b082c5007a0e6c0788659005e0f0c1b1802b0ed60f9c3b081cd09e601c2015c497039a03c432c80ef0ce603ac37f87e9005e0f541d1822301c200ac18483dd0a220ebc20f85a302ee065c259826c878707340788659005e0f941f4876b0ec200f41a683c309e601621e1c0f10cb20b2c01783d50737115414b41cd843e0e740e68391861e1dba037c163059601ba1c3c0ed01e2190c36187e9005e056c0b186a307ca0dc21b9c2cb0942107a1b8c0eb01da1b64059871486131fa4184876c86c71fa407580ed0b3d0c2607580ed08b909b63f480eb01da1d3c37980b50d6d07ae17984d68273108c208410782c61072068c163059612a2017c02f0fd10336090810081870f3c3294037806e118c230871a806f0e6c37f402f8746088c07880eb01c203b410f839d01de04e4068802f017202dc331863b006e1a5424d81630596033408383f50cca017c0f3831309121a642ea85cf06820b0c21480c306360ebc1ee8696829316342154107819a03b4068802f017203c407580b70c7600dc34a82cb02c6126c07786630746088c10f839d06261a641a081c10612017c0f38107063607aa083c0eb01de03b433183a301c206140cb81a30d0a151434b40cd81a203b40758397042e0d9c02f839501da034401780b7017203ac10f839d019a07041898698819b00bc06880b9016e03ac076836700be0d94346840d0d06078c1fa80ef0cc60d8c34883d90d2e068c1c380f10c7600dc34a82cb02c6126c1d180e1074e266c10783af07621cb4344825505020044054403781a200bc05b80b901d603b41d38227080200dc1b3836500be101c346403781a200bc05c80b7020e00dc07580ed0b721a641a0849701e218ec07786630746088c070838f09d603343448017029207ae1e58696829303ac07780ed0cc6068c05440cd820e03ac07680f10c7603bc33180cd0d8e1a5c33f81a3002a02a2083c0eb01de03b4331831906361a240668696806f00bc07580d1017202dc07683a7044e10042dc86990382125c1fa80f10c7603bc331813901c20e2416082c90d1a1a24083840b019a017c341869703ce05640d1852a805f034409c80f101d60384076821f074e0e74113848b005e1a1c323803707b2166c0d1814907120b2c16087010dfa1004083840b06260fd402f86ed0b1207c40ac81cd0a550526068848b07b2166c18d81a3006e03ac076802f0d0e0d0c078864701c2199402f8367071e13ac0a486b102321be400a86c70dc90526068848b07b2166c18d80e101d603b40178687068600dc332805f06ce15e42d085cb0bae0e3c0d180f10c8e17d409c85a7043e0e7438081190026) (ReplayFast.packedGroup 6 0x3ac07780ed0172198c0d180f10c76126401783d5074603841d38013067e0cf4345868f07c60fa434a858f02c606f40378177075e0ec42ec86890912121c12083f9086e09f434682550d21004e01787e9005600dc05b80b900c6079c1b3846700ae03ac07780ed0cc6068c18d849901c201843448429071e173c2758489090e10dc34880eb01de03b433185ed01e218ec2d383a3072e0c04181825501021a3405383ff0025018e07680f101d618ec16282cb0d160f8c34a4061806e079c015836708ce015c3f480b701d603bc07680b90cc6068c18d80f10c7612641d1839701c2005c1648429071e173c2758487014e10dc04083030d2100de01587e9043e0e7401b834100c100de07880ed00561fa403b80b50c7e00dc36282cb02c60da402b848b03460c6c24c802f07aa03840428373071e1a741d784bf00ca02cc03140658446089c0088124806f03c4076802b0fd201dc05a863f06d2015c24581a30636126401783d5072e03ac0708217019e00dc34e8083071e10cc2bc84bf09d611542e580c90d42056c03286bf07c6024c2c481cb08be061402f81ef072a102435340c9819e03c4076863f0916068c18d83d50446089c1f28589091e1acc07e80a90022005c09383c10d79019607880ed0c7e0e8c1d3815b007e019414c8011002e08d435e83c10505024e06783d501da0f9c1f181cb08ee1622041c02b0fd201dc05a80ed006e1a74078863f00ae122c0d18499005e03ac16282c105921afc36086bd07ce0f04350809302b6017c0f980d9010500de01787e9005602d406780f101da18fc1b480570916068c18d8499072e03ac0708217010a0b1416086bf0d820f8c2c480c908be00da064c0b501da03c431f80e109160da40678085058a1afc1f1858907ce072c00a815f07aa020c23b80c90b8e1d4c05340cf81da0d0419f858907c61afa042c01502be02cc1c784bf00c5020e07880ed0c7e0f54070838b058a1afc1f383e3039616240bb85cd08ed01de02b87e90056122c0d1831b005e03c407580ed0c8e1a1c1a180830dca005403b8141058a0b2c37d870107ce163c0e4803b0b8901de07580830dca015c01587e9005e0e5c10b80770ae20e5203bc48b01d603c4323801501da1a1c1a181a3063612641ea80e1043e0e7408c85cd071e0cdc03b408381d603c432387e9005e03b41d38227010616740ad81590b1e1bb41f386fb058a050404284090809020e01580eb01da1a1c1a180f10c8e015c3f4848b03460c6c24c802f07aa0384041805f06ce033c37c80d701b2050416282cb05821bec38086fd07ce0f8c167858f0b121bb40e4847703e215da0a0c7e9005603ac076805f01b20d9c343834300ae122c18d8499005e0f54070821f073a15e42e5807681b3087c1ce830f0d5d035e07580f10c8e03841d783c101ad033e00b82c90291020e01580eb01da1a1c1a180f10c8e015c3f4848b03460c6c24c802f07aa038404180cf075e021406bc3730e0102161cb82170109033e07580f10c8e0e8c07083a7044e033c380840501260fd42b884090dfa10a41c786ed0ab613ac08c804905621ac4008824b05021be2067c3d5072e038410b80cb845a0342041c0eb0fd200ac2458057005e0f541cb821707120d9437e808301261c041ca80eb01e2191c0d1831b07460e9c1fa82b9020e16842d184710232195c37c4093874e089c2038404810703ac1c483d5072e085c1d7808308421c04042c4230729020e075833701da1a1c1a183d5043e0e742cc89c100ef01dc030c30f0b11015e3f4802b00ae02dc07580b507b21c0a02bc02b0fd20f6407580ed0b3602e434b402b8fd20e8c11180f101da00ac361864300ae057c0b1869f06e20184169830880c300bc01580570fd203b436180f10c86058c1b88085070e0d8c0ad86a307ce1b3c1a582c504160834075869301de199c1ea80e10636024c053808301961ae42bc85cb091e0182049c02b00ae0e1c1b180ed01e2190c0ad86a3005e1fa4361816306e20f9c367834b04120f5427189c1012611da059c0c7019e19c4053408581da03c4321815f0d3e03bc3338223044e004400b86cd07820492009c0130455015e02b8071843e0e74187406182f21ad202bc05701da00ac3f480eb01e2190c1b1807106960d1c2c986d501260214059806100c502ce07780ed0cce03c432185f10b4e005c00986cd094e19aa030c0ed00561b0c1b181c1092e03ac34981e501de199c1d1822301c208dc030820e810b03ac076802b0d2603c43218227042e01143568151005603b4075869301e2190c02386d3008a1ab43f4808500be024c02b86c3005e0f541fa840b09ce08641b8408581da03ac015869301e2190c05986d3010a0114356840d0d95021601580ed01661b4c1b18071068e1b5407587e90696164c1c286c30382125c02b869303ca03bc33380f10c86038428a86b909660c240d18427041e12ec23d806301b2004400b80850d9a1b5c12a827e816703b4015836300e20d1c36a80eb0fd20d2c2c983850d86070424b80570d260794077866701e2190c07080470a2a1ae425983090346109c25d845700c6004400b86cd04fe092c157407186c601c4049c397042e03ac07687e906c600ac361846106da017a038c0ed00561b0c0e0849701d61a4c0f280ef0cce00bc1ea83a30446038423b85cd02ee)))) (q (q (q (ReplayFast.packedGroup 6 0x182c0c3801b81e603d448040018b4e03cc07a817d000217cc0e2890100fe01e4491801b0352014c0c881050266247c01b81d5124d014e0c582e5039a03d40d2892505ee0b7c0bc8440803703d4079890102fa06942d3817b0c1e249c0cc8103020a24940c081b3039e147c0ef81f70a4e063c21e88ed0102017c19c862c802f169c029400182fa069407980f5124605b43198251038e1894039835b0bd6066c0c0851f0a4a149c39680a300020294188892505be15842d28441087e07b40c7400181ea248c079890102da18cc128862506b61fdc3fd85a70002028400d8919002e186c19282ef020609bc1398241021e006448e861f07760d841a5858b0af211641628020802f00441ad825f002e178c04580a905de0e7c03640a9848a041416a869a8037004407a81a50002053406c825f0036005c48b82450bfa178c16a80fe814718940d280f510aa028c054830b06320bbc30d814d04ea246214bc263016905d60ba810283bb0cac2a241d98c4e183421c862a83ab11bc31941a581ea246a0bac1cf020905b61af81dd061d03fe0b8806c81770b6c0ba409782d61612043c815010e1f7c40580bb05ca0b9c40280ab00fa01ec0d281d50a62203440c80ab01ce038c1d284470cde025c33b841505ba19e205dc80b01ca038c3f3881d0ba20ce405d856280a70764029408b82da05c407f40879016062c0458805010e0a5600687bc810f08cc04380f50fed021e26880868117022c40384ed05ea13742a484cd09da136c2b0827f89de0e0a045c0e701c609d42a7808b09b6158416f82e50487090c142825883b307640824279835209e213ec1d90189081608a82690945008e22c85230046081411e40c580f201f41ad80c484f30c8c3924271887a10dc21d861084db18a431584610c29094621a842f0c1509361a9833a847f0c14181831f04b1026e055809a82eb05d4035423784f20484270422d8846088e1f783eb03b602c2110c351063a0dd400c421985a20962106c247048a0c742d7420b9262051c48b4209824219220b3c0f302cd014607a8050840f08c43524205813e16f2101c1730859045e13581170b690726172817d00f907060e081c883e7108c1e241f185ce098c26a41c992fa25ec12781c9021107be17384d483cf003c2aa415f84c608840af408781c6039c04341e585e60b7a068c3cf01a1078e1e7893c83c325141e8893e817f0bdc05f41d186f60c5a0e6c0f511b1072e21183c88393043c2be41ab845e06aa0e0c419080506fe49383d1124106f61e8886a837325441e8894a82ef0b9c0bb41b187a223a20d1c0c7034612b20d5c00d0961068e26e808e834300344414197845e08fa0bcc5670b5505de2b485410aa208f20b3c12f089d058e173807682bf098c06b415b8462068406b415988b614020a8c2e70705053606b898d0705052643f800d1205050617385a88263133c026405184620aac0a38050821b143408641278b2203ea08cc2310005041e0c5808e81fb0b9c48140d984ca0b9c06c40ef84ca093a070c3df0a7902de13280b681b308f44d480d785ea0942068c46f08d5033e13b8030819722fc1e888c481930bcc03b40bf831a042c2b6830681730ae412e40b7890608f205ac23d13520942059c2950479029e031817e812723141e788bc810b14e4196832304ad020e2b485d080ef08cc2574071845e129a037c3cd0a650196137827080c708c433e4061834e184a021c0050085017e1ba848c80b30c9c0d840578aae0bcc269403783b60d64189402f88460f1a015c1d1061d004e1cb80eb01da085c01783d50fd200ac01b80b70172004c02f805900ae0e141c483650d1a01c434c81c108ee1724161839501da03c4075863b07ea101c083869480b3087c1ce830f0c2d015e07580ed0fd2004c02f8057005600dc05b80ef0172198c18d80f10c76126401783d5072e038410b80610406078c341807700c61a6423b85cb0af20b2c02c869480c700bc02b84990fd200ac01b80b7017203ac07780ed0cc60c6c030820303c61a0c03b806f08fa081c078863b07aa0384113821700c610cc16180650d16020c2c783e50d2a02fc0684083807e04c2032c06307aa03ac07683e300ca1a5203bc0eb01da087c1ce8341061e1a62032c227042e02fc20e406181d603b43f4801300be015c0158037016e03bc05c8663063603c431d8499005e0f541cb821700c2168c032858f037a056c037838b06820cfc34c868b07c61a54116841c80df17341ea80eb01c203b41c7847700c61a62032c0ed01e203ac31d80e100ca0e3c16282cb0d160f9c34a406581d603b4037406180ae1fa40158037016e03ac07780ed0172198c0d180f10c76126401780e100ca163c030806f86820cfc34c83e90d1501863f480ed01d600ac01b80b901c2015c24c80b701e218ec0778663034601942c7801300be0c6c01783d5072e085c030869907ca032c34a4065837a056c0bb406180ae1fa40158037016e03ac07780ed0172198c0d1831b01e218ec24c802f07aa03840e0847702ee172c0b1815b0af21a542c782c507ce1a2a009c0570fd200ac01b80b701d603bc07680b90cc6068c18d80f10c76126401783d501c2119c1b381e700261a641a081c108ee172c2e6857902ee0b14165815b0d161a541f3858e802700dc0f3802b06ce119c02b87e9016e) (ReplayFast.packedGroup 6 0x84c06e421784ca07ba0a5c2f30132159c31a40f182960592064c0c901f1029618c80a4811f0a4c09780430cb5012e118804b042e023a025c23100c61534129804b01e107fe17b81fe842b0aec00c420d846624e2105c20b1169056e118815a80e3002403841c7892a071a098c275026106ae00781aa840f003c11e40a78462029a100c5050211010611980408063161c01841fd85b201a20f6c12f01f1079e09788bc83b30de41bd840e824305bc202403984f614c42b781210071073614f89bb02c5049e1c9812682c307b40b041bd856e0acc02981d900ca09220cdc2310159049e15d816881fb0444089886081db241c07e890e81d30c7c19081f281cf0a6c00c40e58226049a071c2330119035e145818f04b90266118808a81130acc294406b837a219200bc25b002e0962026c0ab0131009640580e7009a1f7c07680e3004a201c04484db0ac213742a4806b100a021e06b825f04fd01360768025100e1f3402682ab054e204404387a701d20b940724087810e0274055809906fa08040fe841681cb009440387f701da1ef400280e481d31e9c0cd80050f79013607480e3009a2684129419b80d6201411980e701d202a42248547003d03b6012880705e62062067c00701d90096035880501ce038c06787df033609d43d38025098a13741064131826219ea0cdc06b100a096c098c19b04b1009607380e904be09cc0f38024819f081c03588050262033c0e64207815604c63e687bd0f4e01ac402823301ce03a40718005026202a415384490a4200740f3c80d022a1fda035c81500d61e9c00480e701d20b9c0f3880704ca16ec00f41e780d61e9c00481778466000c0bb406b80d60b9c40a406b840e1f7c043809d01560bc4035880705be15844be81e70fe208542668034842b0484272880c83cf003c10387df010e0274178806b100e1fdc072c2df00c615a2035c2150fe2081c3ef8087102a0b9c10f82f105fa079c12f80ab013200c4072806b027d087e043809c842b081c3ef8087046e027405582fd01cb2064406823501ce039440a83a105ce111c33a866906b60bba103c295042a1fc411982070f4e02a407380e90892007410cc10f0c91081e10a82070fe108560078233042a085e26e80a0842b039c071820d81120bdc40c42078fee1924104810f102a203405f881883ff031c0fdc307011e11b42d641f584c6155a0f6c2a504a504c602a81310151004e1bc80128083010416f414b842208740a540d1879e025417480d083bf143c29082730335019e0b8806683b3091412382cd00a507560ff836c839f08541b641cd84ea19ec17f8012838f0dbc15f8578838b05cc1e085b28377241449e812f111906b6211840e82f308c40bc855683570024006883c809f0aac0a3804e83530df418041a58222001c06f41a3815609f403c419b86f2091416680128333086c0d680c480d70e0416880dd042a01aa0cbc9051222263c48340cf84ee086406741919322094a05bc009016d004e009820c80a7004c029418f80260882099c0130265019600980648033004c00c40d9801203620c0c29f049105fe277807682b3003414b404382b2010a009c21f042e004a0b6c28d00d904de1e7808a802706ec009403b84ca081a009c03b00250436281809e81e301cc08640ed8222141408540eb867200f206fc231021225ec05440458a920bec183403b844e087c01d84b9026d00f6119816c8077089c10b814b050e0a243e787bf01e203ac076803d01be0114395803b0d51011602280490e1505e64be807c82eb003c07d416d80820b8a0b1c29f0489013e02785090211011e0038111019203ea020c0030ad100f607880eb02c600f402380410c8a012c327404781e203ac076863d009618ea01ec0eb01da00fc023803d0d01058e0b6803d02c505b607880ed0ca20104320416381d603b435580450d19056e12780030a99032603985008003000406441258002058a08ec0010355029e00080a6823300040d140ff8002046207ac00102b5030e00080c281e7000411440ad800208aa037c00100dd01de00080768153000421240a380021292050c0010959027e000817e812b00042c1408d800215fa045c001075901f6000858080e7000425840038002000a038c26500db0004038405f8002065a029c2eb05da006200dc16b0249005e1bc83028003000400d8187002e0e841e5811f0205005e193832e8003000407a80f31202061c49181a50b4e0eac4928447123a040c1048105023a047c02f891705ce005c0bd8927036e073c0fb805311da0bc419c82250cc210e42188608802f069407a80f31202061c491891705ce24940c58017032207d40fd81cd06520bdc0b6892704da0b7c2b084db011a027c03e835b063a0bba00bc0f5122e03cc48081871246169c0c987f90266005c0ed8885123e01e403f8927052611bc05682ef06ae188202fc0f501e624040c38923124a111c48e8103023e047408281a50b4e017c03681930ff204cc00b81db123e01e4493846f012a143c31482f3123101b607a80f31202061c081811f023a04141048925034a06440fa81fb039a0ca417b816d124e09b41828273048a0f141f3858480bf03d40798901034a169c1d5817b124e06dc0ba81f700a623b417883390c6a08942b184390b7e1824218846a80a709c40ec40018002)) (q (ReplayFast.packedGroup 6 0xbd402541a985f206340fd41a78a0e15d2026c2ab028e01320d0c2fb00b10676006808880df09a40374191800a01541348115031f17040514043825e010c0f6406f822a01ba0c1c8f100da23e2018c27b0156136414d803082e72414036890c82e321fc002884e82df063417c801481e70be4079416d81420b8209bc137021505a6003811100bb04dc02e4167801e002c4454165927201b44a540f3831a03ca01ec2f30079054e21183ec829f0a9c12f8058805700ac0bd413b92fa01f2050c565014104de039850c80ff000c2a04013802601fa093c01309d1034600980d08233004c09b40f380260462061c013018502b600980f280df004c03740a9802602a2051c0130145028600980a0813f004c04f409580260252046c0130119022e009808a80fb004c03e4073802601ca001c0130005022600980ac809b060c0e04035809a027401a831f035100d60448034824706dc0bd410d851a136201ac04d013a0df401a40478026011a080c15306fe04e206dc18d00e9034e0888074810b0bcc04240bb85e6132a017c1cb03ba00ba000c2e5000102e612f855681670bcc134849d09bd023e009810d03d902262ae84e102e2069c091407580260672034c2f3042d0196132820680b307cc0d6844508fd014e15381ae806f042c13180b28067004c06d40158322042a009c231046624e40478089006601a40098015006e097200ac0130066023c119822f0456019400a814f0bba17dc29080588027023c15b80130112014c1244033811e19ec01b80b900650166093805900aa222408a889e80b32164436811310a500560478033046608bc1158065002609240808089020614fc0a7812100b201d42fb85dd0c0a181c2f483b3002a21b205cc08f011208cc117822b01760594069865d0172040409d416584b619ec0fe413b827608cc4a58949120e251c11d83e0827f0a2c15a821481930b5c0b1406580ca08cc06441279166212408a88c8820f058c1fe40c99236051c45c406580ca0322070c10f0b690196119822f0456252a009c01300ca0974064406581920adc009825b00ca023a009c013011d0376240822680270a6c00980dd04e6032206ec233046224e4119894704660384009831f01ba0dec119894b12a2253c083894c8027032400980b9046603841f88233006e251c2e181268027004c29080c8806f08cc4a880c9046600dc46f80e11296043c178894f090208a448d40e782d6131a01bc0c90172023c17e82ff01ba08cc070813f02ce07440b28169114608cc07080b9011e0bf417f80dd027e059c0e8816502d2039c0b780c1046625c4033816d0bbe0f6c1eb85db0bca00dc124416981ce08cc070813f02d212040b9416f84660304033816f0bc212040b6c8cd00aa21c2073c23301c204fc46780e7114a03040b6887282e708cc4b7841b018205be11988a711a221d40b6c06700aa17820b4c973090225d20b2c23301c204fc311863102ca232c060886f00ce228402a85e682cf13ec4c4413f82e604fa0b2c3db07ae180c31c81db0cbe0c4a09fc1c50a6a0962093c1270c5e18741da85fe824f049c2fc83b10bf5049e1db83b30c31039e4b98977083625b206ec29d01cd02e611980dd0171041e24083af088e0e8431b40dd8192035e0c0829f0112063c145825502c50326118820c817b0dd41bc828a817308bc495408f845e08cc495408580ee13d40bc407f800e0322036c2b901c208cc036825904ba0bfc0b782f105ae01fc0d08169027e059406e80850356023c075886b1226226c462895f0526059a047c2b900da01fc12c816f0342097417f82d702d2059409f80e101ba021443e884d11d623b445588f70222023a042c8ef027e097417889370672021203fc2b900da097417e82ff04b205bc16b801903aa0a8414580d706aa0604120407b801a002441d406d8572038403d80b905e2096412f807f05160a34036800d10fa226c31a855f130208e444b407f85e20cc41ba833b06aa0d4401e800f001a035443f407b857202f4044807f01720dd40c7833b04860d5413a807a817b236c47788b501c224dc06383390172222c17882e3007a02f42b0800b036e136c4818187020e05ea042c85b1116001401e407f857202e412c828b053e049a03dc07f010a01ea070c22b05720384447800d04b2097c0b6828a81c308ac11a82b904b202e41ba831f06760e641aa835101c2075410f828281c3038415c825902de06840b2416982d2073c21641a18782080a0b2c10103a60592070c22b0572096412f823f01c210640b740e1846e06844838949111e08ec14980e0847f08ac05c837506760d441aa83990572096418f823503aa08fc1414241896e0a0a11fc0b9057212dc11f41a1801e068211dc12f111d08de4a483cf12a10386070823a835f14dc25581ae82df0ae4209816f081d08ae11b822b053e24aa11bc2b90456096405c892b024f0374032837b024d08ae49582b9051602e41ba824c844f0634113851a845306342ba82278ada110a112c2250016001442842259102001c42141af822a0ee2042c1af010905d60888174844306ac11d421f80f602ac181421385be25220eac2b902a606b4211816f83aa076405c416582ca04f40b7841281bb0ae4290404f80aa013a022c18d05f20114272404185ce0bdc02040358156157401a81710246) (ReplayFast.packedGroup 6 0xbcc0f88860802b226400a886880df01bc4234077879e000403b806910c604040e980fe80ef0b9c44c800d010601da03ac867118201d400482650a86040c26080e1112d019e0f580cb00d6019c17382ab016d01e600080790412022c043801b0116159c03e897d011a054447381f511c102364b381f512a5021e0c381a3020901e600081d3011101de47e8069109901d643380bb12cd01be03488c280cf21944b0806912c5013e02788dc80a725a41e7895a809f01b4471404d92d223a4020896a808b056443c4043808a253a01cc92d116a24cc49a81ff11dd00ce08a826b004500c60a080630a81006e446811d1251006649688b51116064442d401583222552000c0150002014c0c381050206058c09a801b005a031200ac0d7000203b400a829f039a058c05882490446097c172841901920a0400c80bd006604fc018894f06ee251c4a688b911e624e404d80c711bd00c605e813f06ee026c018811300c20ee40a6858b11ce152c2ab403192ae224401888f4806704842d9821d061d005600080d7053e02c410a824909b20b9400a80390066080c005821e8073252c44788b910be04440274033806601f4026814e806722544b288f90063002c041401591e2251449c81f90105000600080f7002a00e2000c033000224f44a480d712be224c4ae82f3001603ac47b400181ae00cc000803100860f3c112800b0335010e4ab889b0226002c32d80730a0100c64a2893912760f3c071811309fa196c446400181ae01bc000823712a225344478217011e030c086885e8003000426c853100620a341728043079e019c472820710f1010e44d88e9001602841c14001804a010c1e78075025e023c43380c3051a00044344075879e0254174807d12fa038c27e8841112e21dc3e08111000e049c06980f908de03ec0f48145031604b40be81951132083c0bd80cd02f215ec0db833304ce071c234404390d6231444d804303da0a3427f824512fa02e44b5406f81ae00cc4a2893912820f3c071846f09fa01bc0dd84d9051a02b2037c1bb01f22172019c0d703be01b40aa80950aca00cc13a80c10a5a0a3417281bd04ae0bc4109807704762544061894c806703f40aa808d006613f4037865b0992079c4af81d512b101be44a814710ed018646e8941127624e405f894280a70a7c0b182150492088c0e286488073014c0c3809701aa0b944af894910c623dc44980050105005600a803901ad006e00d8102807300e41ea8053830e018201cc07507aa024c01c88c5023201f42a5897b089a014c45d8847116e01bc45f40539176211c02988b680eb0f5403a803991720f5404981df007201e200dc1990035019e03e8067012901e6463808511a5019e2b2897d010d005600a80d707aa061c03380618206046c0c38105012e039c09e807902f60844055806080eb04c4033c187020a040c00d816b043604f200ac0d7002a00e44a8401583be005401cc3cf07aa061c3248105021e01d40c580e702f5005601c83d5020e25ac435894505e6061c3248105021e226c04b80f101ce019c02a832900f205ec0c58279012200541638654819b01d4068818b024500e626c80cd0aa600e208fc00503f9041e08f818881af035c48340dd85ee0372076c2a305da092206bc0ed024a01b40d48171122502c6036818101ae06cc2878107024208740584171813e000c04a856502e209d412182e50ba223aa092c125120903b648980ed0292020c4754125845e05cc483891103b60bcc4818125121d05ce1258173045e24440cb8907020212d4481890f12020bcc0cb806903de097c0f981cb036a13e40878575109e06b446b422f849605cc4838911032e08540ed8084842b0a7c10a415982b22382116c93107a224da115c2810192088a0a7c08b0ace079446985d1115904062a685ad029d00060008248805f00bc0804121930a032409041db83b6244a113c92f079e24da112c88f1132226c0a5887c843f000c2b4854d02c60a7c12f824905ca0b8419885970515085e11d8948842b08b4124413b837204ec4a5414f85e615ec0a78556841b25ac1e7895c8407226c1e88894827704ec1014207825e030a03fc07f08a5080e15580ee8147002c05141fd80aa063a08bc00f00162272051c0a3022d06c60d888e283f725ac1e8896283d725a41e8896082ab05540f541f98016001c42241c18b1615ca0afc2e702bd04860e08121130907760ee88f883d725641e7896483bb0f4447f40838006020a0cbc90d120e24441798901122622bc0b0c2ab028e05820b9c19703ba24541e881728167045405941dd832e244c0ee89071212240c076826309aa0bcc48841dd879e241c485829f03d624420edc3cf121506a648983d11219065e0cb81a907ea05ca029c26900a506a6483891311d6052c48840c7818e06a2029c053049d065e4868905120e23ac457891306720aac0cb41d5828e0f4401941d38012074a0c9c19303a507460e88857000a221a03dc07b10f6001442541d39082003442d41d18012003441f41cf8012064e002888a8037040c00d8104812f040c04b810483130624081406180c2064a0d9c29f044506660d98198822f003408b414982ce0522083c5b3020d070614f83f2835706ac11240238012008a051c4c1014506be26182f104be06b6270856b013900be0fc802e8097))) (q (q (ReplayFast.packedGroup 5 0x8f418a819f005100660078011003224a2017c1cf001d00ae49d803100b6054c1ae8423005e075c015403182aa01b401e8031009a0112018c00f00a608dc034820c80130994004818f0092037a007c04f00860054018823710be25440dc890707a201b4007816511e622e44a780f311be02ac0198947006a062c01b40318086005406b804f006200e201ec1e3128900e60f5800f00da25a447d8941067200f44b34031809e010c025886b079e218c035806d10ba013c173800f008600c4430803910d1012e02b804b001e018c03980588097003c17380630ad20544025405980fe15a428681ae80af003c02b817703c1015e007806d128a0fd41738083030500de007811301ca072401b404f808600540008937045a240c495806d125223bc19c8167007a24d2019c02f00660272026c001044d005e0368016808706fc01288550086011648f83cf124d010e48d806d1232010c48b87fb07ea0f5400688ed110a03fc2a080450106017c11e816d07a60a441478261066a10ca022c2e71245003600688848087246c0368919124e0f3c48f829f02c6092412f888505ca053410f800b11b2021c06b4041802a240a01dc2f70006036c114856908ca0b8a01cc2f303ca015c0ae856104be0a9c2d280588067108c07481d9060100b617c8575094605bc285825f054e0682011c935125a236c102885a8037022c053801a802f0a7c0e6821502c608ac1244009801200ea00ac015000224ac00a8017000201b40168087004500b6105893511b624dc06e89308047005400b806d0002192408788b51262064c02e4017802a000449580150002005c1048087126a236c0c68038802f00540008929002a0004499893510b624dc45a82f30166058449689310046089c00b40238202064c07f4017800224dc0a588ee802b005c12580150432254445c81d502c9005e00a80170412021c49c894d11be010c4a34017802a061c49c894d10be253c45c82650276005c4a381150066070200bc265030e041c3248105021e008c28680990212042c11b8143031604cc09c81f702f500560c38001002a092c036804502aa040c082813500c2010406280af005a005a020c1eb03a601341e8804f0082258a030c06d03d6021c0e98176808b0114045856705ce047444d85d110f9012e47485d111a901160ce8896802b061c00a8209010e0114081810f00c101160c38103021e012c173806f05e601140d3815080df22644aa88e7001a057a025c8c112ce239444b818d001a012a033c2e70105005600a8941128a21741738009010623c200ac07900ce00544b4886b00d225aa00ac18700ea01bc03b801500d2) (ReplayFast.packedGroup 4 0x2374012800f0032007c00088db04ca1f840888007002a004443c8055019e080401081e9028a112426084ff0a76150c07c817500ca088407784cb025606541868345051e0aa40c24009800200a4011800f003e00b400489290146004c094802a8013007c004801c805b008c007801f000e2234445888f04ca03d2004c00f003e04440038008805300a40078023003e001c0f08001045a099407a894a8053003c011801f000e0fd40f0805103b9008e007801f00da032c0b4801f00da00640d881b9001e001c0888965007607ea00fc01501ad00760078111003200c4008802311b608b40168934803300c4007801100320a7c12481cd048a007400f8281042a00040df401f806203240d9401d806202c400cc00f003201b40dc81dd019600bc116801d01ae06fc0b4896500ce07aa00ec01900da00540df40198062003c008802901ae06ac00f801d045a24a40098019034a04a4211805b02860a14209401d81ae003c0888081004a02a40098047026e11244bd81c3032a04240f48157003a09940388009004200fc43b401d916e22344048055023e083c00e872d0149007e0078011005206ac040801f122d00a60078011002a074448b80150102007e01289190ff62214458800f00aa0994054800300e2047c0ad84490a820a3c14882a9003e)) (q (ReplayFast.packedGroup 3 0x42000c001000e003400a800f124900060018001002a2214004800510aa09d40de825705e2004a008c041122d0036001800180022402001c003001a0022001c01100062212003c919002a24140008117000d003600a80010291002e00680088007002c0014007800e006a009c00702fd0046003809e801f001c04240098112001e00381bf0062003c008801700da0064009807b0012237446d88e711ca099417982e70169004e003891b0062003c0088017000e245c03680071232003c00380d91245002600c88de800f001c01188b700020024003800f003e044445a80271185002600380191151001e01180190012) (ReplayFast.packedGroup 0 0xc00a800b0001000e00180d6800300040018907002a246a000c0010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16837 : (runProg 6 (evenMask 217) (s16837,get4 s16837 0) p16837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have good : Claims4 f s16837 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6440 u83 83) u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z1608 96),Z2807,Z4355⟩,⟨⟨Z512,(R Z6949 u70 70),Z512,Z512⟩,Z1869,Z3222,Z5058⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z7489 u21 21) u83 83) u85 85),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R Z2236 u105 105) u123 123),Z3495,Z5264⟩,⟨(R (R Z1328 u10 10) u25 25),(R u112 Z2436 112),Z3767,Z5816⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6552,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1651 96),Z2866,Z4613⟩,⟨⟨Z574,(R (R Z7017 u70 70) u105 105),Z574,Z574⟩,(R u101 Z1958 101),(R u112 (R u96 Z3309 96) 112),Z5091⟩,⟨⟨Z1031,(R (R (R Z7574 u21 21) u83 83) u85 85),Z1031,Z1031⟩,(R u112 Z2274 112),Z3564,Z5362⟩,⟨(R u32 Z1431 32),(R u112 Z2482 112),Z3831,Z5934⟩⟩,⟨⟨⟨Z267,(R (R (R Z6719 u21 21) u70 70) u85 85),Z267,Z267⟩,Z1749,(R (R Z3023 u51 51) u57 57),Z4760⟩,⟨⟨(R Z694 u10 10),(R (R (R (R Z7115 u21 21) u71 71) u85 85) u122 122),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u48 Z2039 48),Z3351,Z5140⟩,⟨⟨(R Z1147 u70 70),(R (R (R Z7657 u21 21) u85 85) u122 122),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R u48 Z2351 48),Z3641,Z5577⟩,⟨(R u32 Z1523 32),Z2673,Z3870,(R (R (R Z6055 u21 21) u70 70) u85 85)⟩⟩,⟨⟨⟨Z377,(R (R Z6823 u21 21) u85 85),Z377,Z377⟩,Z1820,Z3109,Z4903⟩,⟨⟨Z777,(R (R Z7337 u21 21) u85 85),Z777,Z777⟩,(R (R Z2108 u9 9) u57 57),Z3432,Z5189⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7682 u21 21) u85 85) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2401,Z3699,Z5720⟩,⟨(R u32 Z1573 32),(R Z2759 u50 50),Z4035,(R (R Z6247 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6459 u21 21) u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1633 32),Z2822,Z4421⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z6964 u70 70) u83 83) u105 105),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u101 (R u69 Z1912 69) 101),Z3235,Z5063⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7506 u21 21) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R (R Z2241 u105 105) u123 123),Z3501,Z5272⟩,⟨(R u74 Z1347 74),(R u48 Z2458 48),Z3794,Z5837⟩⟩,⟨⟨⟨Z185,Z6584,Z185,Z185⟩,(R u96 Z1656 96),Z2890,Z4685⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7056 u21 21) u71 71) u85 85),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1995,Z3319,Z5106⟩,⟨⟨Z1095,(R (R Z7643 u21 21) u85 85),Z1095,Z1095⟩,(R u112 Z2281 112),Z3613,Z5417⟩,⟨(R u96 Z1445 96),(R u112 Z2487 112),Z3855,(R (R Z5984 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R Z6741 u71 71) u105 105),Z310,Z310⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3066,Z4775⟩,⟨⟨Z736,(R (R Z7152 u71 71) u105 105),Z736,Z736⟩,(R u48 Z2048 48),Z3359,Z5146⟩,⟨⟨Z1173,(R (R (R Z7668 u21 21) u85 85) u105 105),Z1173,Z1173⟩,(R u48 Z2361 48),Z3647,Z5624⟩,⟨(R u32 Z1533 32),(R (R Z2677 u114 114) u115 115),Z3877,(R (R Z6092 u70 70) u122 122)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R (R (R Z6827 u21 21) u85 85) u123 123),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,Z1828,(R Z3127 u57 57),Z4918⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7342 u21 21) u85 85) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2162 u10 10),Z3437,Z5211⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7686 u21 21) u85 85) u122 122) u125 125),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2405 48),Z3706,Z5738⟩,⟨(R u32 Z1577 32),Z2780,Z4067,(R (R (R Z6302 u21 21) u77 77) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6477 u21 21) u85 85),Z141,Z141⟩,(R u96 Z1643 96),(R (R Z2835 u115 115) u117 117),Z4509⟩,⟨⟨Z544,(R (R (R Z6976 u21 21) u70 70) u85 85),Z544,Z544⟩,Z1942,(R Z3261 u125 125),Z5067⟩,⟨⟨Z992,(R (R (R Z7510 u21 21) u85 85) u123 123),Z992,Z992⟩,(R u48 Z2249 48),Z3510,Z5293⟩,⟨(R u89 Z1398 89),(R u112 Z2473 112),Z3813,Z5862⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6664 u122 122),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u49 (R u1 Z1675 1) 49),Z2959,Z4719⟩,⟨⟨Z616,(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),Z616,Z616⟩,Z2002,Z3326,Z5114⟩,⟨⟨(R Z1119 u21 21),(R (R Z7648 u21 21) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2295,Z3617,Z5480⟩,⟨(R u96 Z1452 96),Z2645,Z3860,(R Z6026 u125 125)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6796,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R Z1789 u3 3) u51 51),Z3078,Z4805⟩,⟨⟨Z740,(R (R (R Z7157 u71 71) u105 105) u125 125),Z740,Z740⟩,(R u112 Z2065 112),Z3385,Z5164⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R (R (R Z7672 u21 21) u85 85) u105 105) u125 125),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u112 Z2375 112),Z3656,Z5671⟩,⟨(R u96 Z1549 96),(R u49 Z2692 49),Z3881,(R (R (R Z6124 u21 21) u71 71) u85 85)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6865 u105 105),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1846,Z3175,Z5001⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2189,Z3454,Z5242⟩,⟨⟨(R u96 Z1244 96),(R Z7823 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2410 48),Z3758,Z5746⟩,⟨(R u32 Z1581 32),(R Z2784 u117 117),Z4171,(R (R Z6353 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z6485 u21 21) u85 85) u123 123),Z160,Z160⟩,(R u96 Z1647 96),Z2840,Z4575⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R (R Z6980 u21 21) u70 70) u85 85) u123 123),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1950,(R u48 (R u32 Z3283 32) 48),Z5071⟩,⟨⟨Z1015,(R (R (R Z7569 u21 21) u83 83) u85 85),Z1015,Z1015⟩,(R u48 Z2260 48),Z3533,Z5305⟩,⟨(R u32 Z1420 32),(R u112 Z2478 112),Z3827,Z5872⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6698 u125 125),(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1733 u50 50),Z3006,Z4731⟩,⟨⟨Z634,(R (R (R (R Z7111 u21 21) u71 71) u85 85) u105 105),Z634,Z634⟩,(R u101 Z2015 101),Z3333,Z5133⟩,⟨⟨(R Z1143 u85 85),(R (R (R Z7653 u21 21) u85 85) u105 105),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2314,Z3632,Z5537⟩,⟨Z1482,(R (R Z2651 u50 50) u51 51),Z3864,(R Z6048 u70 70)⟩⟩,⟨⟨⟨Z357,(R (R Z6811 u83 83) u105 105),Z357,Z357⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3103 u123 123),Z4854⟩,⟨⟨Z749,(R (R (R Z7320 u21 21) u83 83) u85 85),Z749,Z749⟩,(R u112 Z2074 112),Z3399,Z5183⟩,⟨⟨(R u32 Z1209 32),(R (R Z7678 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2386 112),Z3677,Z5704⟩,⟨(R u96 Z1559 96),Z2749,Z3886,(R Z6156 u71 71)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R (R Z6920 u21 21) u70 70) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,Z1854,Z3184,Z5048⟩,⟨⟨(R Z906 u50 50),(R (R (R Z7430 u21 21) u77 77) u85 85),(R Z906 u50 50),(R Z906 u50 50)⟩,Z2209,Z3462,Z5258⟩,⟨(R u121 (R u89 Z1284 89) 121),(R u112 Z2432 112),Z3762,Z5788⟩,⟨(R u96 Z1603 96),Z2795,Z4275,(R (R (R Z6402 u21 21) u83 83) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R Z6446 u83 83) u125 125),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u32 Z1627 32),(R Z2810 u51 51),Z4367⟩,⟨⟨Z518,(R (R Z6952 u70 70) u105 105),Z518,Z518⟩,Z1870,Z3226,Z5059⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7502 u21 21) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R (R Z2238 u105 105) u123 123),Z3496,Z5265⟩,⟨(R Z1329 u25 25),(R u112 Z2437 112),Z3771,Z5830⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6566 u125 125),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1653 96),Z2867,Z4619⟩,⟨⟨(R Z586 u10 10),(R (R Z7018 u70 70) u105 105),(R Z586 u10 10),(R Z586 u10 10)⟩,Z1967,(R u112 (R u96 Z3310 96) 112),Z5097⟩,⟨⟨(R Z1037 u83 83),(R (R (R (R Z7575 u21 21) u83 83) u85 85) u122 122),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R u112 Z2275 112),Z3566,Z5368⟩,⟨(R u32 Z1432 32),(R u112 Z2483 112),Z3832,(R Z5951 u125 125)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6721 u70 70),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1760 u66 66) u97 97),(R (R Z3025 u51 51) u57 57),Z4763⟩,⟨⟨(R Z697 u10 10),(R (R (R (R Z7116 u21 21) u71 71) u85 85) u123 123),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2044 48),Z3352,Z5143⟩,⟨⟨Z1148,(R (R (R Z7658 u21 21) u85 85) u123 123),Z1148,Z1148⟩,(R u48 Z2352 48),Z3642,Z5580⟩,⟨(R u32 Z1530 32),Z2674,Z3874,(R Z6064 u70 70)⟩⟩,⟨⟨⟨Z378,(R (R Z6824 u21 21) u85 85),Z378,Z378⟩,Z1821,Z3115,Z4904⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7339 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2109 u9 9) u57 57),Z3433,Z5192⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7683 u21 21) u85 85) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2402 48),Z3701,Z5727⟩,⟨(R u32 Z1574 32),Z2774,Z4037,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1636 32),Z2823,Z4457⟩,⟨⟨(R Z535 u9 9),(R (R (R Z6972 u21 21) u70 70) u85 85),(R Z535 u9 9),(R Z535 u9 9)⟩,(R (R u101 (R Z1918 u97 97) 101) u117 117),Z3236,Z5064⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7507 u21 21) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z2242,Z3503,Z5277⟩,⟨Z1360,(R u48 Z2462 48),Z3799,Z5849⟩⟩,⟨⟨⟨Z186,(R (R Z6644 u105 105) u122 122),Z186,Z186⟩,(R u96 Z1657 96),Z2891,Z4689⟩,⟨⟨(R u74 Z593 74),(R (R (R (R Z7070 u21 21) u71 71) u77 77) u85 85),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1996,Z3321,Z5107⟩,⟨⟨Z1112,(R (R (R Z7645 u21 21) u85 85) u105 105),Z1112,Z1112⟩,(R u112 Z2285 112),Z3614,Z5422⟩,⟨(R u96 Z1446 96),(R u49 Z2501 49),Z3856,Z6008⟩⟩,⟨⟨⟨Z320,Z6769,Z320,Z320⟩,Z1765,Z3067,Z4778⟩,⟨⟨Z737,(R (R Z7153 u71 71) u105 105),Z737,Z737⟩,(R u48 Z2050 48),Z3375,Z5147⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z7669 u21 21) u85 85) u105 105),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u48 Z2362 48),Z3649,Z5649⟩,⟨(R u32 Z1534 32),(R Z2679 u115 115),Z3878,(R (R Z6112 u71 71) u77 77)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R (R (R Z6828 u21 21) u85 85) u125 125),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,Z1834,(R Z3130 u57 57),Z4926⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7399 u21 21) u77 77) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u74 Z2177 74),Z3439,Z5217⟩,⟨⟨(R u96 Z1238 96),(R (R (R (R Z7687 u21 21) u85 85) u123 123) u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2407 48),Z3708,Z5743⟩,⟨(R u32 Z1578 32),(R (R Z2781 u114 114) u117 117),Z4109,(R Z6328 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z6480 u21 21) u85 85),Z152,Z152⟩,(R u96 Z1644 96),(R (R Z2836 u115 115) u117 117),Z4511⟩,⟨⟨Z545,(R (R (R Z6977 u21 21) u70 70) u85 85),Z545,Z545⟩,Z1943,Z3264,Z5068⟩,⟨⟨Z993,(R (R (R Z7511 u21 21) u85 85) u125 125),Z993,Z993⟩,(R u48 Z2254 48),Z3512,Z5298⟩,⟨(R (R Z1411 u83 83) u123 123),(R u112 Z2474 112),Z3820,Z5865⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6670 u125 125),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u49 (R u1 Z1679 1) 49),Z2962,Z4721⟩,⟨⟨Z621,(R (R (R Z7100 u71 71) u83 83) u105 105),Z621,Z621⟩,(R u101 Z2004 101),Z3327,Z5116⟩,⟨⟨Z1134,(R (R (R Z7649 u21 21) u85 85) u122 122),Z1134,Z1134⟩,Z2301,Z3618,Z5501⟩,⟨(R u96 Z1456 96),Z2646,Z3861,(R Z6040 u70 70)⟩⟩,⟨⟨⟨Z353,(R Z6799 u105 105),Z353,Z353⟩,(R (R Z1791 u3 3) u51 51),(R (R Z3099 u122 122) u123 123),Z4817⟩,⟨⟨Z741,(R (R (R Z7172 u71 71) u123 123) u125 125),Z741,Z741⟩,(R u112 Z2067 112),Z3394,Z5167⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R (R Z7675 u21 21) u85 85) u122 122),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,(R u112 Z2376 112),Z3658,Z5679⟩,⟨(R u96 Z1556 96),(R (R Z2705 u21 21) u37 37),Z3883,(R Z6132 u71 71)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z6867 u105 105) u123 123),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1847,Z3176,Z5007⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2203,Z3455,Z5247⟩,⟨⟨(R u96 Z1245 96),(R (R Z7825 u105 105) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2411 48),Z3759,Z5749⟩,⟨(R u32 Z1582 32),(R (R Z2785 u114 114) u117 117),Z4177,(R (R Z6354 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6488 u21 21) u85 85) u123 123),Z161,Z161⟩,(R u96 Z1648 96),Z2841,Z4577⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R (R Z6981 u21 21) u70 70) u85 85) u125 125),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u101 Z1951 101),(R u48 (R u32 Z3284 32) 48),Z5072⟩,⟨⟨Z1027,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z1027,Z1027⟩,(R u48 Z2261 48),Z3534,Z5306⟩,⟨(R u32 Z1425 32),(R u112 Z2479 112),Z3828,(R Z5879 u70 70)⟩⟩,⟨⟨⟨Z261,(R Z6715 u70 70),Z261,Z261⟩,(R Z1735 u50 50),Z3009,Z4751⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7112 u21 21) u71 71) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u101 Z2017 101),Z3335,Z5137⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R (R Z7654 u21 21) u85 85),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,(R (R (R Z2344 u77 77) u105 105) u125 125),Z3633,Z5538⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R Z2652 u50 50) u51 51),Z3866,(R (R Z6052 u70 70) u83 83)⟩⟩,⟨⟨⟨Z359,(R (R Z6819 u21 21) u85 85),Z359,Z359⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z3104 u122 122),Z4868⟩,⟨⟨(R Z773 u77 77),(R (R Z7333 u21 21) u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u112 Z2076 112),Z3424,Z5184⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7679 u21 21) u85 85) u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2387 112),Z3680,Z5706⟩,⟨(R u96 Z1560 96),Z2750,Z3991,(R (R Z6160 u71 71) u122 122)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6922 u70 70),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,Z1860,(R (R Z3207 u122 122) u125 125),Z5053⟩,⟨⟨(R Z907 u50 50),(R (R (R (R Z7431 u21 21) u77 77) u85 85) u122 122),(R Z907 u50 50),(R Z907 u50 50)⟩,Z2214,Z3465,Z5259⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u112 Z2433 112),Z3763,Z5801⟩,⟨(R u96 Z1605 96),Z2796,Z4299,(R (R (R Z6403 u21 21) u83 83) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6453 u21 21) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1628 32),(R Z2813 u51 51),Z4407⟩,⟨⟨Z519,(R (R (R (R Z6959 u21 21) u70 70) u83 83) u85 85),Z519,Z519⟩,(R u101 (R u69 Z1901 69) 101),Z3232,Z5061⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7503 u21 21) u85 85),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R Z2239 u105 105) u123 123),Z3498,Z5266⟩,⟨(R Z1333 u10 10),(R u48 Z2456 48),Z3773,Z5831⟩⟩,⟨⟨⟨(R Z166 u3 3),Z6580,(R Z166 u3 3),(R Z166 u3 3)⟩,(R u96 Z1654 96),Z2887,Z4661⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7020 u70 70) u105 105) u123 123),(R Z588 u10 10),(R Z588 u10 10)⟩,(R Z1976 u70 70),Z3317,Z5100⟩,⟨⟨(R Z1040 u83 83),(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),(R Z1040 u83 83),(R Z1040 u83 83)⟩,(R u112 Z2279 112),Z3569,Z5389⟩,⟨(R u96 Z1440 96),(R u112 Z2484 112),Z3852,(R Z5956 u70 70)⟩⟩,⟨⟨⟨Z308,(R Z6722 u70 70),Z308,Z308⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3052,Z4769⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R (R (R Z7117 u21 21) u71 71) u85 85) u125 125),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R u48 Z2045 48),Z3355,Z5144⟩,⟨⟨Z1154,(R (R (R Z7659 u21 21) u85 85) u125 125),Z1154,Z1154⟩,(R u48 Z2359 48),Z3644,Z5586⟩,⟨(R u32 Z1531 32),(R (R Z2675 u114 114) u115 115),Z3875,(R Z6080 u70 70)⟩⟩,⟨⟨⟨Z379,(R (R Z6825 u21 21) u85 85),Z379,Z379⟩,Z1822,Z3119,Z4910⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2136,Z3434,Z5197⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7684 u21 21) u85 85) u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2403 48),Z3703,Z5730⟩,⟨(R u32 Z1575 32),Z2775,Z4043,(R Z6284 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6469 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1640 32),Z2833,Z4489⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z6973 u21 21) u70 70) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1924,(R (R Z3258 u123 123) u125 125),Z5065⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z7508 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u48 Z2243 48),Z3505,Z5280⟩,⟨Z1380,(R u48 Z2468 48),Z3806,Z5852⟩⟩,⟨⟨⟨Z187,Z6656,Z187,Z187⟩,(R u96 Z1658 96),Z2892,Z4697⟩,⟨⟨(R u74 Z595 74),(R (R (R Z7080 u71 71) u77 77) u123 123),(R u74 Z595 74),(R u74 Z595 74)⟩,Z1997,Z3323,Z5110⟩,⟨⟨Z1113,(R (R Z7646 u21 21) u85 85),Z1113,Z1113⟩,(R u112 Z2286 112),Z3615,Z5453⟩,⟨(R u96 Z1450 96),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3857,Z6012⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z6781 u21 21) u77 77) u85 85),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R Z1786 u51 51),Z3075,Z4779⟩,⟨⟨Z738,(R (R Z7154 u71 71) u105 105),Z738,Z738⟩,(R u112 Z2058 112),Z3378,Z5152⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (R (R Z7670 u21 21) u85 85) u105 105) u122 122),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u48 Z2363 48),Z3651,Z5652⟩,⟨(R u32 Z1535 32),(R u49 Z2682 49),Z3879,(R (R (R Z6121 u21 21) u71 71) u85 85)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z6863 u105 105),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1843,(R Z3131 u57 57),Z4932⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R (R Z7411 u21 21) u77 77) u83 83) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u74 Z2180 74),Z3445,Z5224⟩,⟨⟨(R u96 Z1241 96),(R (R Z7821 u105 105) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2408 48),Z3716,Z5744⟩,⟨(R u32 Z1579 32),(R (R Z2782 u114 114) u117 117),Z4123,(R (R Z6340 u77 77) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z6481 u21 21) u85 85) u122 122),Z158,Z158⟩,(R u96 Z1645 96),(R Z2838 u115 115),Z4529⟩,⟨⟨Z548,(R (R (R Z6978 u21 21) u70 70) u85 85),Z548,Z548⟩,(R Z1946 u37 37),(R u48 (R u32 Z3274 32) 48),Z5069⟩,⟨⟨Z999,(R Z7538 u125 125),Z999,Z999⟩,(R u48 Z2255 48),Z3515,Z5303⟩,⟨(R u32 Z1414 32),(R u112 Z2475 112),Z3821,Z5870⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6680 u122 122),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1712,Z2965,Z4725⟩,⟨⟨Z622,(R (R (R Z7108 u21 21) u71 71) u85 85),Z622,Z622⟩,(R u101 Z2006 101),Z3328,Z5122⟩,⟨⟨Z1139,(R (R (R Z7650 u21 21) u85 85) u123 123),Z1139,Z1139⟩,Z2308,Z3619,Z5505⟩,⟨(R u96 Z1457 96),Z2647,Z3862,(R (R Z6044 u70 70) u77 77)⟩⟩,⟨⟨⟨Z354,(R (R (R Z6806 u21 21) u83 83) u85 85),Z354,Z354⟩,Z1796,(R (R Z3100 u122 122) u123 123),Z4820⟩,⟨⟨Z742,(R (R (R Z7295 u21 21) u77 77) u85 85),Z742,Z742⟩,(R u112 Z2071 112),Z3395,Z5173⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z7676 u21 21) u85 85) u123 123),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,(R u112 Z2378 112),Z3672,Z5692⟩,⟨(R u96 Z1557 96),Z2734,Z3884,(R (R Z6144 u71 71) u105 105)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6868 u105 105) u125 125),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1848,Z3181,Z5039⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2204,Z3456,Z5253⟩,⟨⟨(R u96 Z1247 96),(R (R Z7826 u105 105) u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2428 112),Z3760,Z5760⟩,⟨(R u96 Z1599 96),Z2787,Z4211,Z6380⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R (R (R Z6489 u21 21) u85 85) u125 125),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u96 Z1649 96),Z2864,Z4579⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6992 u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u101 Z1955 101),(R u112 (R u96 Z3300 96) 112),Z5077⟩,⟨⟨Z1028,(R (R (R Z7572 u21 21) u83 83) u85 85),Z1028,Z1028⟩,(R u112 Z2269 112),Z3542,Z5309⟩,⟨(R u32 Z1426 32),(R u112 Z2480 112),Z3829,(R Z5883 u71 71)⟩⟩,⟨⟨⟨Z262,(R Z6717 u70 70),Z262,Z262⟩,(R Z1736 u50 50),Z3018,Z4754⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7113 u21 21) u71 71) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R Z2028 u71 71),Z3337,Z5138⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z7655 u21 21) u85 85),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u48 Z2349 48),Z3635,Z5540⟩,⟨(R u32 Z1521 32),Z2671,Z3868,(R (R (R Z6053 u21 21) u70 70) u85 85)⟩⟩,⟨⟨⟨Z360,(R (R Z6820 u21 21) u85 85),Z360,Z360⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3107,Z4875⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R (R Z7334 u21 21) u85 85),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,Z2084,Z3427,Z5185⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7680 u21 21) u85 85) u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2388 112),Z3684,Z5707⟩,⟨(R u96 Z1561 96),Z2754,Z3995,(R (R Z6166 u71 71) u125 125)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,Z1865,(R Z3208 u125 125),Z5056⟩,⟨⟨Z920,(R (R (R (R Z7432 u21 21) u77 77) u85 85) u123 123),Z920,Z920⟩,Z2224,Z3488,Z5260⟩,⟨Z1307,(R u112 Z2434 112),Z3764,Z5813⟩,⟨(R u96 Z1606 96),Z2797,Z4301,(R (R (R Z6404 u21 21) u83 83) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6457 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1629 32),Z2821,Z4411⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6961 u70 70) u83 83),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u101 (R u69 Z1906 69) 101),Z3234,Z5062⟩,⟨⟨(R Z958 u51 51),(R (R (R Z7505 u21 21) u85 85) u105 105),(R Z958 u51 51),(R Z958 u51 51)⟩,(R Z2240 u123 123),Z3500,Z5267⟩,⟨(R u89 (R u74 Z1341 74) 89),(R u48 Z2457 48),Z3774,Z5834⟩⟩,⟨⟨⟨Z184,Z6582,Z184,Z184⟩,(R u96 Z1655 96),Z2888,Z4681⟩,⟨⟨Z590,(R (R (R Z7021 u70 70) u105 105) u125 125),Z590,Z590⟩,Z1977,Z3318,Z5104⟩,⟨⟨Z1041,(R (R (R (R Z7577 u21 21) u83 83) u85 85) u125 125),Z1041,Z1041⟩,(R u112 Z2280 112),Z3572,Z5414⟩,⟨(R u96 Z1444 96),(R u112 Z2485 112),Z3854,(R (R Z5981 u21 21) u85 85)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6736 u21 21) u71 71) u85 85),Z309,Z309⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3054,Z4773⟩,⟨⟨Z735,(R (R Z7144 u71 71) u125 125),Z735,Z735⟩,(R u48 Z2047 48),Z3357,Z5145⟩,⟨⟨Z1167,(R (R (R Z7667 u21 21) u85 85) u105 105),Z1167,Z1167⟩,(R u48 Z2360 48),Z3645,Z5597⟩,⟨(R u32 Z1532 32),(R (R Z2676 u114 114) u115 115),Z3876,(R Z6084 u70 70)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),(R (R (R Z6826 u21 21) u85 85) u122 122),(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,Z1827,Z3121,Z4916⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2144,Z3436,Z5203⟩,⟨⟨(R u96 Z1232 96),(R (R (R (R Z7685 u21 21) u85 85) u122 122) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2404 48),Z3704,Z5731⟩,⟨(R u32 Z1576 32),Z2776,Z4047,(R (R (R Z6301 u21 21) u77 77) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6476 u21 21) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1642 32),(R (R Z2834 u115 115) u117 117),Z4501⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R (R Z6975 u21 21) u70 70) u85 85) u105 105),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1937,(R (R Z3260 u123 123) u125 125),Z5066⟩,⟨⟨Z989,(R (R (R Z7509 u21 21) u85 85) u122 122),Z989,Z989⟩,(R u48 Z2248 48),Z3506,Z5287⟩,⟨(R Z1381 u25 25),(R u48 Z2471 48),Z3810,Z5859⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6660,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u49 (R u1 Z1669 1) 49),Z2958,Z4711⟩,⟨⟨(R u74 Z606 74),(R (R (R Z7083 u21 21) u71 71) u85 85),(R u74 Z606 74),(R u74 Z606 74)⟩,(R Z1999 u37 37),Z3325,Z5111⟩,⟨⟨Z1114,(R (R Z7647 u21 21) u85 85),Z1114,Z1114⟩,(R u112 Z2287 112),Z3616,Z5459⟩,⟨(R u96 Z1451 96),Z2628,Z3859,(R Z6020 u122 122)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6794 u21 21) u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R (R Z1788 u3 3) u51 51),Z3077,Z4799⟩,⟨⟨Z739,(R (R (R Z7156 u71 71) u105 105) u123 123),Z739,Z739⟩,(R u112 Z2064 112),Z3384,Z5160⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R (R Z7671 u21 21) u85 85) u105 105) u123 123),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,(R u48 Z2364 48),Z3654,Z5658⟩,⟨(R u96 Z1547 96),(R u49 Z2686 49),Z3880,(R (R (R Z6122 u21 21) u71 71) u85 85)⟩⟩,⟨⟨⟨(R Z405 u70 70),(R Z6864 u105 105),(R Z405 u70 70),(R Z405 u70 70)⟩,Z1845,Z3163,Z4934⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2183 u105 105) u122 122),Z3452,Z5230⟩,⟨⟨(R u96 Z1242 96),(R (R Z7822 u105 105) u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2409 48),Z3756,Z5745⟩,⟨(R u32 Z1580 32),(R (R Z2783 u114 114) u117 117),Z4147,(R (R Z6348 u77 77) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z6484 u21 21) u85 85) u122 122),Z159,Z159⟩,(R u96 Z1646 96),(R (R Z2839 u115 115) u117 117),Z4535⟩,⟨⟨Z557,(R (R (R (R Z6979 u21 21) u70 70) u85 85) u122 122),Z557,Z557⟩,(R Z1948 u37 37),(R u48 (R u32 Z3280 32) 48),Z5070⟩,⟨⟨Z1005,(R (R (R Z7568 u21 21) u83 83) u85 85),Z1005,Z1005⟩,(R u48 Z2259 48),Z3528,Z5304⟩,⟨(R u32 Z1419 32),(R u112 Z2476 112),Z3823,Z5871⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6686 u125 125),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1723,Z3005,Z4727⟩,⟨⟨Z628,(R (R (R Z7109 u21 21) u71 71) u85 85),Z628,Z628⟩,(R u101 Z2014 101),Z3331,Z5127⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R (R (R Z7651 u21 21) u85 85) u125 125),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,Z2311,Z3620,Z5508⟩,⟨Z1466,Z2648,Z3863,(R Z6046 u70 70)⟩⟩,⟨⟨⟨Z356,(R Z6808 u83 83),Z356,Z356⟩,(R (R Z1812 u97 97) u115 115),(R (R Z3101 u122 122) u123 123),Z4848⟩,⟨⟨Z743,(R (R Z7308 u21 21) u85 85),Z743,Z743⟩,(R u112 Z2073 112),Z3397,Z5178⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z7677 u21 21) u85 85) u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2385 112),Z3675,Z5697⟩,⟨(R u96 Z1558 96),Z2748,Z3885,(R Z6148 u71 71)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R (R (R Z6889 u21 21) u70 70) u71 71) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1851,Z3182,Z5044⟩,⟨⟨Z883,(R (R (R Z7429 u21 21) u77 77) u85 85),Z883,Z883⟩,Z2205,Z3460,Z5257⟩,⟨⟨(R u89 Z1281 89),(R (R Z7828 u105 105) u123 123),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2431 112),Z3761,Z5785⟩,⟨(R u96 Z1602 96),Z2789,Z4259,(R (R (R Z6401 u21 21) u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R (R (R Z6492 u21 21) u85 85) u125 125),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u96 Z1650 96),Z2865,Z4609⟩,⟨⟨Z565,(R (R Z7016 u70 70) u105 105),Z565,Z565⟩,(R u101 Z1956 101),(R u112 (R u96 Z3306 96) 112),Z5083⟩,⟨⟨Z1030,(R (R (R Z7573 u21 21) u83 83) u85 85),Z1030,Z1030⟩,(R u112 Z2273 112),Z3563,Z5312⟩,⟨(R u32 Z1430 32),(R u112 Z2481 112),Z3830,Z5930⟩⟩,⟨⟨⟨Z263,(R (R Z6718 u70 70) u83 83),Z263,Z263⟩,(R Z1737 u50 50),(R (R Z3020 u51 51) u57 57),Z4757⟩,⟨⟨Z680,(R (R (R Z7114 u21 21) u71 71) u85 85),Z680,Z680⟩,(R u48 Z2035 48),Z3339,Z5139⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R (R Z7656 u21 21) u85 85),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u48 Z2350 48),Z3639,Z5541⟩,⟨(R u32 Z1522 32),Z2672,Z3869,(R (R (R Z6054 u21 21) u70 70) u85 85)⟩⟩,⟨⟨⟨Z366,(R (R (R Z6822 u21 21) u85 85) u105 105),Z366,Z366⟩,Z1818,Z3108,Z4900⟩,⟨⟨(R Z775 u71 71),(R (R (R Z7336 u21 21) u85 85) u105 105),(R Z775 u71 71),(R Z775 u71 71)⟩,(R (R Z2107 u9 9) u57 57),Z3430,Z5186⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7681 u21 21) u85 85) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2390 112),Z3697,Z5712⟩,⟨Z1572,(R Z2757 u50 50),Z4015,(R (R Z6245 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R (R Z6947 u21 21) u70 70) u85 85),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,Z1866,Z3211,Z5057⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R (R Z7433 u21 21) u77 77) u85 85) u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2233,Z3489,Z5263⟩,⟨Z1325,(R u112 Z2435 112),Z3765,Z5815⟩,⟨(R u96 Z1607 96),Z2801,Z4303,(R Z6428 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16837 ok16837)
