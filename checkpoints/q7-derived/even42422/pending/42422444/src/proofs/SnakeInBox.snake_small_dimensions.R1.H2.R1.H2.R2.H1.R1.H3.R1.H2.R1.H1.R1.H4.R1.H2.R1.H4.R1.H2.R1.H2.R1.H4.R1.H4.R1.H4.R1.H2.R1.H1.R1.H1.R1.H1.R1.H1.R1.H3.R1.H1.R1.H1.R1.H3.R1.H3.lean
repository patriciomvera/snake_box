import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s18040 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9371864810638310735902) (lf 548875) (lf 548875)) (node (lf 11879702697) (lf 9529622542) (lf 11879702697) (lf 11879702697)) (lf 14832853205) (lf 3178821)) (node (node (lf 7527046286980976582788) (lf 9298239987019668127816) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8523341883) (lf 738672810448420886) (lf 8523341883) (lf 8523341883)) (lf 8255283307) (lf 3252619)) (node (node (lf 50029859659787) (lf 17248239642) (lf 50029859659787) (lf 50029859659787)) (node (lf 57729259987013) (lf 107759387951172) (lf 57729259987013) (lf 57729259987013)) (lf 140754200363192) (lf 1135019264605519939)) (node (node (lf 12215189671) (lf 675614716399370248) (lf 12215189671) (lf 12215189671)) (lf 16174948553) (lf 3326221) (lf 7379409283991684235292))) (node (node (node (lf 1188989885655154697) (lf 9372080988917983051816) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12416622757) (lf 882783597793673230) (lf 12416622757) (lf 12416622757)) (lf 14967070927) (lf 3162451)) (node (node (lf 927828394321764490) (lf 9372063014101892137072) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 499761) (lf 91269800181786) (lf 499761) (lf 499761)) (lf 1957999) (lf 3473789)) (node (node (lf 8117414157133615939724) (lf 141300398391364) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7969930299079227113608) (lf 999506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 114852675792886373586534460) (lf 8043483056850111528976)) (node (node (lf 128104447402121) (lf 74774039117832) (lf 128104447402121) (lf 128104447402121)) (lf 14765695172) (lf 3424537) (lf 9371720694350722990108))) (node (node (node (lf 1138699) (lf 8043618181331607306286) (lf 1138699) (lf 1138699)) (node (lf 8120639513) (lf 78073513525262) (lf 8120639513) (lf 8120639513)) (lf 2105567) (lf 3490145)) (node (node (lf 29139004497941) (lf 1157503178955145228) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105505) (lf 107763145932836) (lf 2105505) (lf 2105505)) (lf 139654017433774) (lf 1116971880478695440)) (node (node (lf 8191210140627843104918) (lf 1319020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 990906280989720716) (lf 130850071887954) (lf 990906280989720716) (lf 990906280989720716)) (lf 1056895) (lf 7822320286348798918672)) (node (node (lf 59926403915789) (lf 5682272791614206427148) (lf 59926403915789) (lf 59926403915789)) (lf 5973401673) (lf 3309861) (lf 8043681221830785957916))) (node (node (node (lf 9887797121270329483274) (lf 9298239977124063477814) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8389107771) (lf 13288128532) (lf 8389107771) (lf 8389107771)) (lf 66528037642281) (lf 3309933)) (node (node (lf 117659959230615) (lf 1157555955648282638) (lf 117659959230615) (lf 117659959230615)) (node (lf 112163609419908) (lf 1071946879455838244) (lf 112163609419908) (lf 112163609419908)) (lf 1675407239156768820) (lf 927833887450095656)) (node (node (lf 99517413531813) (lf 630578715964833800) (lf 99517413531813) (lf 99517413531813)) (lf 1071978770998018190) (lf 3318163) (lf 7822230218754297856024)) (node (node (lf 105015105872015) (lf 108861046964236) (lf 105015105872015) (lf 105015105872015)) (lf 67626206978131) (lf 3309867) (lf 8043555122140730982430)))) (node (node (node (node (lf 9463472261) (lf 9298140884738121613342) (lf 9463472261) (lf 9463472261)) (node (lf 11879686289) (lf 78073244581902) (lf 11879686289) (lf 11879686289)) (lf 16980353237) (lf 3162439)) (node (node (lf 43433863553039) (lf 9372062994310682837068) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341855) (lf 108861718052886) (lf 8523341855) (lf 8523341855)) (lf 1007723) (lf 3424633)) (node (node (lf 837756402579759242) (lf 17248321572) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 99135754527527676485877768) (lf 13288226886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69827377979499) (lf 1135043453861691459)) (node (node (lf 57727112241189) (lf 91268592222216) (lf 57727112241189) (lf 57727112241189)) (lf 1522266157712302146) (lf 3408145) (lf 7895918118056491204636))) (node (node (node (lf 110510650499205) (lf 9297969755648862617644) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633159703) (lf 108861181181966) (lf 65424633159703) (lf 65424633159703)) (lf 14967038111) (lf 3293523)) (node (node (lf 1187857) (lf 141302814277665) (lf 1187857) (lf 1187857)) (node (lf 1564857) (lf 10335436826) (lf 1564857) (lf 1564857)) (lf 62129856700463) (lf 3383707)) (node (node (lf 52228882915351) (lf 13288611910) (lf 52228882915351) (lf 52228882915351)) (node (lf 8560262142083443753096) (lf 999532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2089087) (lf 7526983229984559317008)) (node (node (lf 128104447385737) (lf 5534662810227242549260) (lf 128104447385737) (lf 128104447385737)) (lf 52232641470535) (lf 3293467) (lf 8043564128240474112028))) (node (node (node (lf 1812062219) (lf 9298239972726016966702) (lf 1812062219) (lf 1812062219)) (node (lf 16711622839) (lf 882787994900283412) (lf 16711622839) (lf 16711622839)) (lf 2105565) (lf 3195235)) (node (node (lf 1243039678521868309) (lf 882794047046451212) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 680003) (lf 11006525476) (lf 680003) (lf 680003)) (lf 111225898279995991730552880) (lf 1116976278525206552)) (node (node (lf 270367) (lf 2105462) (lf 270367) (lf 270367)) (lf 12322920488879407095822) (lf 2105599) (lf 9371864802941729341456)) (node (node (lf 103365905588388) (lf 84671790792716) (lf 103365905588388) (lf 103365905588388)) (lf 5973286937) (lf 3227943) (lf 9371864809538799108124))) (node (node (node (lf 112710479093899) (lf 8043681238323460374586) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107757) (lf 15972810772) (lf 8389107757) (lf 8389107757)) (lf 1621357445551554600) (lf 3342703)) (node (node (lf 84628054252200188107210772) (lf 1318932) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 47834058006599) (lf 127554489745446) (lf 47834058006599) (lf 47834058006599)) (lf 69827109511223) (lf 1134999473396146216)) (node (node (lf 98967590600869) (lf 639585915219591176) (lf 98967590600869) (lf 98967590600869)) (lf 5436448841) (lf 3449251) (lf 8043618169236979400728)) (node (node (lf 1071961176731410598) (lf 130851279847436) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12765570287955625000986) (lf 3457325) (lf 8043600158137004769310)))) (node (node (node (node (lf 13221601413) (lf 9372080983420424912926) (lf 13221601413) (lf 13221601413)) (node (lf 16174686353) (lf 8559964868217642598414) (lf 16174686353) (lf 16174686353)) (lf 6376087631) (lf 3424585)) (node (node (lf 113809185431691) (lf 9372062998708729348180) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292335) (lf 130851950936086) (lf 12819292335) (lf 12819292335)) (lf 59930564993069) (lf 3539321)) (node (node (lf 981886983952621706) (lf 11141390374) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 128106595147973) (lf 13288521798) (lf 128106595147973) (lf 128106595147973)) (lf 69827243499579) (lf 7822104113566684741648)) (node (node (lf 89464347826477860678565896) (lf 9127477256) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734814781461) (lf 3522833) (lf 9297870667660967264284))) (node (node (node (lf 110511187435657) (lf 7600977387255553949740) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282290327) (lf 9530408974) (lf 12282290327) (lf 12282290327)) (lf 778333) (lf 3440987)) (node (node (lf 82209907429036952849072136) (lf 725157614459142152) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548473) (lf 10335715354) (lf 1548473) (lf 1548473)) (lf 140203907735759) (lf 3539327)) (node (node (lf 34636696838159) (lf 141300532674630) (lf 34636696838159) (lf 34636696838159)) (node (lf 100344827939109294114897932) (lf 966772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 115457138711704186634747998) (lf 7379472327789397770256)) (node (node (lf 3959791627) (lf 8559928838321111941132) (lf 3959791627) (lf 3959791627)) (lf 65426780905495) (lf 3522845) (lf 7527109337371195686940))) (node (node (node (lf 10403029131) (lf 9372026952319524274228) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 10334978068) (lf 16711622825) (lf 16711622825)) (lf 1777825) (lf 3342691)) (node (node (lf 47830836387863) (lf 141296640294924) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459212463588810818) (lf 11006804004) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1153054011731607728) (lf 1080949679992627228)) (node (node (lf 1319071) (lf 2105466) (lf 1319071) (lf 1319071)) (lf 131406606491847) (lf 3162371) (lf 6346382606463792283672)) (node (node (lf 846773498580074636) (lf 8781343810401557757964) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711885015) (lf 3424553) (lf 9298140883638609985564))) (node (node (node (lf 112711552868493) (lf 8855419042361449857082) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107357) (lf 127550328815636) (lf 12685107357) (lf 12685107357)) (lf 132506789159081) (lf 3482023)) (node (node (lf 828750302635278472) (lf 17247928340) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1468220762355195970) (lf 13154009156) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1684412239320891446) (lf 918829986596020270)) (node (node (lf 1368103) (lf 639585919380340744) (lf 1368103) (lf 1368103)) (lf 7583965201) (lf 3383707) (lf 9298239960631389061144)) (node (node (lf 1071961176664227982) (lf 1044912086343893004) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14765744282) (lf 3350935) (lf 8043618172535514284062)))) (node (node (node (node (lf 22541666230281) (lf 9371864816135868874792) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864341) (lf 90169483231246) (lf 64325255864341) (lf 64325255864341)) (lf 8523604047) (lf 3391821)) (node (node (lf 113810124955787) (lf 9372081014206750490710) (lf 113810124955787) (lf 113810124955787)) (node (lf 17114325167) (lf 1044917583902031894) (lf 17114325167) (lf 17114325167)) (lf 68726792233005) (lf 3277179)) (node (node (lf 85837127663781805736280076) (lf 13154656324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107668906181) (lf 884818) (lf 128107668906181) (lf 128107668906181)) (lf 68727329366109) (lf 7379400270195359711248)) (node (node (lf 128104447402149) (lf 9127755784) (lf 128104447402149) (lf 128104447402149)) (lf 102762974726248130400632900) (lf 3211543) (lf 6862963500321660567580))) (node (node (node (lf 900803498022609028) (lf 9298140892434703007788) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825639449) (lf 78072574001166) (lf 3825639449) (lf 3825639449)) (lf 106390194915959185433296928) (lf 3375457)) (node (node (lf 7674566190327676371080) (lf 141296371859464) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515681) (lf 7231871364596804927524) (lf 1515681) (lf 1515681)) (lf 139654084813006) (lf 954842291477438480)) (node (node (lf 86441664369572614550798358) (lf 1056850) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 990906280989720716) (lf 1071984262045827154) (lf 990906280989720716) (lf 990906280989720716)) (lf 140754603065534) (lf 7527055287578597376016)) (node (node (lf 1417261) (lf 9395404812) (lf 1417261) (lf 1417261)) (lf 118761685827734) (lf 3178789) (lf 9150422815860589019164))) (node (node (node (lf 42333143965709) (lf 9371864823832450269238) (lf 42333143965709) (lf 42333143965709)) (node (lf 8254873627) (lf 90168141053972) (lf 8254873627) (lf 8254873627)) (lf 876611) (lf 3309929)) (node (node (lf 118209782161559) (lf 10805690382) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111478853765) (lf 1044925281423130660) (lf 117111478853765) (lf 117111478853765)) (lf 68727597867061) (lf 774711499381112872)) (node (node (lf 1351717) (lf 17247928428) (lf 1351717) (lf 1351717)) (lf 999913480378695822) (lf 3227907) (lf 6862900447727854010392)) (node (node (lf 7449468943) (lf 91268860657676) (lf 7449468943) (lf 7449468943)) (lf 16711885001) (lf 3162411) (lf 6862945487022662680606))) (node (node (node (lf 6346382602072256233604) (lf 9372026955618059157562) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16980091053) (lf 84672461881366) (lf 16980091053) (lf 16980091053)) (lf 131957033337000) (lf 3277173)) (node (node (lf 32437673631771) (lf 17248206870) (lf 32437673631771) (lf 32437673631771)) (node (lf 13826064583) (lf 13154287684) (lf 13826064583) (lf 13826064583)) (lf 66528306077753) (lf 1117002666804314179)) (node (node (lf 161631833538599) (lf 74772293779464) (lf 161631833538599) (lf 161631833538599)) (lf 14027448465) (lf 3293449) (lf 6346391615862070296604)) (node (node (lf 3288670225) (lf 1044912087149379596) (lf 3288670225) (lf 3288670225)) (lf 6241869853) (lf 3473729) (lf 9371783745845017919518))))) (node (node (node (node (node (lf 17314627594) (lf 8043708244528061857822) (lf 17314627594) (lf 17314627594)) (node (lf 11879702673) (lf 78070828662798) (lf 11879702673) (lf 11879702673)) (lf 14832853197) (lf 3260741)) (node (node (lf 1171471) (lf 9372081006510169096264) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 107762206408726) (lf 4228309023) (lf 4228309023)) (lf 893035) (lf 3277175)) (node (node (lf 50031738740763) (lf 1157552657918656538) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 1071964470836346948) (lf 40136939708425) (lf 40136939708425)) (lf 140754200232120) (lf 1117024657037197379)) (node (node (lf 12215238823) (lf 84671522357256) (lf 12215238823) (lf 12215238823)) (lf 14027399313) (lf 3162383) (lf 7526983236581629083676))) (node (node (node (lf 1188989886728896521) (lf 7527055302971760164908) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12685058213) (lf 8560172033800502018062) (lf 12685058213) (lf 12685058213)) (lf 17114587355) (lf 3195219)) (node (node (lf 927837190414786698) (lf 9372081028500401651824) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 466993) (lf 107762474844186) (lf 466993) (lf 466993)) (lf 69826572574827) (lf 3506557)) (node (node (lf 990895282853224588) (lf 141300398456900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8560226109437932765320) (lf 130857453863016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17181941980) (lf 9371648630159615164432)) (node (node (lf 97318121808009) (lf 1071931485487513608) (lf 97318121808009) (lf 97318121808009)) (lf 120960776315076) (lf 3473689) (lf 6862972507520915324956))) (node (node (node (lf 1006739467) (lf 9297996778346138517550) (lf 1006739467) (lf 1006739467)) (node (lf 12416639157) (lf 1044913186795225102) (lf 12416639157) (lf 12416639157)) (lf 1826977) (lf 3514795)) (node (node (lf 46731190542357) (lf 141296639574028) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445588753034933305504) (lf 882795694837497892) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 62129856946281) (lf 1143993478645571600)) (node (node (lf 8191210140627843104910) (lf 2105452) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1695823) (lf 127551134335080) (lf 1695823) (lf 1695823)) (lf 1056893) (lf 7600977371862391160848)) (node (node (lf 90673421238059478307602444) (lf 82472767504396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5973401625) (lf 3326245) (lf 7600977378459460927516))) (node (node (node (lf 9887797121271134789642) (lf 9372026953419035902006) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4094074909) (lf 671764) (lf 4094074909) (lf 4094074909)) (lf 62129453998121) (lf 3211631)) (node (node (lf 117659959279767) (lf 88520216494094) (lf 117659959279767) (lf 117659959279767)) (node (lf 116561655931012) (lf 107763280150566) (lf 116561655931012) (lf 116561655931012)) (lf 1675405039931916340) (lf 981877083783847976)) (node (node (lf 95119098552453) (lf 5682227753418909384712) (lf 95119098552453) (lf 95119098552453)) (lf 5436465229) (lf 3326211) (lf 7896026202248525037592)) (node (node (lf 131404458746023) (lf 9395912716) (lf 131404458746023) (lf 131404458746023)) (lf 67626341195859) (lf 3326251) (lf 6862972508620426952734)))) (node (node (node (node (lf 11074084997) (lf 9371927861033094037534) (lf 11074084997) (lf 11074084997)) (node (lf 16174686381) (lf 7231799294908138962958) (lf 16174686381) (lf 16174686381)) (lf 16980353229) (lf 3211591)) (node (node (lf 43433863667727) (lf 9372081008709192351820) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325111) (lf 10067001366) (lf 12819325111) (lf 12819325111)) (lf 68727060930667) (lf 3449251)) (node (node (lf 981871590655615114) (lf 1157552658589745188) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 99135754527527676485861384) (lf 13288439878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69827377979483) (lf 5756068777307456864272)) (node (node (lf 57727112241161) (lf 107761266884616) (lf 57727112241161) (lf 57727112241161)) (lf 1522266157846519874) (lf 3440913) (lf 8043492070646436053020))) (node (node (node (lf 92919001325701) (lf 9371765739143089799212) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416639143) (lf 891790799464349710) (lf 12416639143) (lf 12416639143)) (lf 17114587343) (lf 3342675)) (node (node (lf 9346855575561) (lf 17247862817) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564849) (lf 127553684439066) (lf 1564849) (lf 1564849)) (lf 13503584177088541573166) (lf 3441023)) (node (node (lf 34636696870927) (lf 17248600134) (lf 34636696870927) (lf 34636696870927)) (node (lf 1679437) (lf 15972860014) (lf 1679437) (lf 1679437)) (lf 69827243729007) (lf 8043492064049366286352)) (node (node (lf 8560118009301034123400) (lf 6051171644292049518604) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 65426781003847) (lf 3375389) (lf 6863008536317934354460))) (node (node (node (lf 122891) (lf 9372080992216517935150) (lf 122891) (lf 122891)) (node (lf 12416622761) (lf 10066509844) (lf 12416622761) (lf 12416622761)) (lf 1810593) (lf 3228003)) (node (node (lf 1243039680132481045) (lf 10805673996) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1613893) (lf 127554355527716) (lf 1613893) (lf 1613893)) (lf 111225898279994892218925104) (lf 1143997876692082712)) (node (node (lf 270365) (lf 999457) (lf 270365) (lf 270365)) (lf 100949364644900102929432590) (lf 2105597) (lf 7896161305839299887120)) (node (node (lf 96768634421388) (lf 693631313932140556) (lf 96768634421388) (lf 96768634421388)) (lf 8120901657) (lf 3260711) (lf 8043708243428550230044))) (node (node (node (lf 112711552835723) (lf 8043699252721969889338) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107741) (lf 950292) (lf 8389107741) (lf 8389107741)) (lf 1621361843598065704) (lf 3408241)) (node (node (lf 84628054252200188107210760) (lf 17247649812) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027664488512367419458) (lf 11141021734) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 66528440148023) (lf 918828887084392492)) (node (node (lf 94569275629700) (lf 5534662808028219293704) (lf 94569275629700) (lf 94569275629700)) (lf 7583965261) (lf 3482023) (lf 7822320290746845429784)) (node (node (lf 1071953480082833550) (lf 9396191244) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12765696389844770185242) (lf 3506479) (lf 9371765731446508404766)))) (node (node (node (node (lf 13221798021) (lf 9371765736944066543656) (lf 13221798021) (lf 13221798021)) (node (lf 12550856885) (lf 675618016679084046) (lf 12550856885) (lf 12550856885)) (lf 8523604059) (lf 3457353)) (node (node (lf 96217938927759) (lf 9372081013107238862932) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292319) (lf 10067279894) (lf 12819292319) (lf 12819292319)) (lf 68727060930637) (lf 3187075)) (node (node (lf 1286173) (lf 17248337958) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 13288554566) (lf 110514274869385) (lf 110514274869385)) (lf 13946306041455445884986) (lf 5829873768000938803216)) (node (node (lf 97318121824421) (lf 127552476479496) (lf 97318121824421) (lf 97318121824421)) (lf 64327135158293) (lf 3178773) (lf 9371657643955939688476))) (node (node (node (lf 110512261177481) (lf 9371864818334892130348) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015642742935) (lf 9530425358) (lf 105015642742935) (lf 105015642742935)) (lf 778321) (lf 3490139)) (node (node (lf 82209907429036952849055752) (lf 141296371138568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548465) (lf 10335731738) (lf 1548465) (lf 1548465)) (lf 140203907735727) (lf 684626312694005776)) (node (node (lf 52228882882575) (lf 108862456676422) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912724033677) (lf 999540) (lf 114912724033677) (lf 114912724033677)) (lf 115457138711704186097745982) (lf 7600833256674315042832)) (node (node (lf 1342130966160048138) (lf 639588120148426764) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 119311441649815) (lf 3359007) (lf 7600896313666168111132))) (node (node (node (lf 10403045515) (lf 9372080995515052818484) (lf 10403045515) (lf 10403045515)) (node (lf 16711622809) (lf 747687700647411732) (lf 16711622809) (lf 16711622809)) (lf 2105553) (lf 3178857)) (node (node (lf 1252047977422454807) (lf 141296640360460) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1459212463857246274) (lf 11006820388) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 9445818464106941382832) (lf 837756396606275614)) (node (node (lf 1319069) (lf 141302814310504) (lf 1319069) (lf 1319069)) (lf 122609439662223) (lf 3187075) (lf 6862891440528599253016)) (node (node (lf 1433647) (lf 6125057699778824273932) (lf 1433647) (lf 1433647)) (lf 14564384921) (lf 3457321) (lf 9371927859933582409756))) (node (node (node (lf 95118293049477) (lf 9150566947541339553850) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091067) (lf 7248429076) (lf 16980091067) (lf 16980091067)) (lf 136904835670185) (lf 3506545)) (node (node (lf 972878685320454294) (lf 17247944724) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1468220762757849154) (lf 127556503011396) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1684415537855774774) (lf 1080959575597277230)) (node (node (lf 1324087980348211239) (lf 8559928836122088685576) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 14027448525) (lf 3178761) (lf 9372026936926361485336)) (node (node (lf 3288719377) (lf 76973062373388) (lf 3288719377) (lf 3288719377)) (lf 14899962010) (lf 3375425) (lf 8855274911780210950174)))) (node (node (node (node (lf 40133852274697) (lf 7896161319033439420456) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299797) (lf 738668411462385678) (lf 64325524299797) (lf 64325524299797)) (lf 6375989279) (lf 3457357)) (node (node (lf 113811198697611) (lf 9298239996915272777818) (lf 113811198697611) (lf 113811198697611)) (node (lf 17114325151) (lf 82471157383190) (lf 17114325151) (lf 17114325151)) (lf 13429788193594314408012) (lf 3342715)) (node (node (lf 85837127663781805736230924) (lf 17248583748) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502109321) (lf 15972810834) (lf 119310502109321) (lf 119310502109321)) (lf 68727329366077) (lf 7600761199080276983824)) (node (node (lf 97318121824393) (lf 9127772168) (lf 97318121824393) (lf 97318121824393)) (lf 120960776315076) (lf 3277079) (lf 7379472334386467536924))) (node (node (node (lf 900812294115631236) (lf 9372026947921477763116) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120639541) (lf 1071934784022396942) (lf 8120639541) (lf 8120639541)) (lf 1827037) (lf 3408225)) (node (node (lf 7674638256168252850316) (lf 141296371925000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105529) (lf 91270471270436) (lf 2105529) (lf 2105529)) (lf 139654084812974) (lf 963849490866397200)) (node (node (lf 86441664369572614550765582) (lf 2105426) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114362968211596) (lf 127551134302290) (lf 114362968211596) (lf 114362968211596)) (lf 140754602934462) (lf 9371765723749927010320)) (node (node (lf 3020201997) (lf 1044912086343385100) (lf 3020201997) (lf 3020201997)) (lf 999917878962077846) (lf 3195173) (lf 9297996768450533867548))) (node (node (node (lf 42334217707533) (lf 9371873831031705026614) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107355) (lf 11140382740) (lf 12685107355) (lf 12685107355)) (lf 23757406274) (lf 3342697)) (node (node (lf 118209782210711) (lf 17248141326) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289221) (lf 1044925281691566116) (lf 117111747289221) (lf 117111747289221)) (lf 66528305913909) (lf 783718698635870248)) (node (node (lf 160531650773029) (lf 10805526636) (lf 160531650773029) (lf 160531650773029)) (lf 1071971074416623758) (lf 3252619) (lf 8043492068447412797464)) (node (node (lf 91277957943850287122137102) (lf 107761535320076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14564270233) (lf 3195179) (lf 8043537107742221467678))) (node (node (node (lf 7527046280383705464964) (lf 9371864833728054919240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228341815) (lf 6125057705276382412822) (lf 4228341815) (lf 4228341815)) (lf 136355079848104) (lf 3309941)) (node (node (lf 50029859676187) (lf 1157552657650221078) (lf 50029859676187) (lf 50029859676187)) (node (lf 14362935495) (lf 13154304068) (lf 14362935495) (lf 14362935495)) (lf 113643749955258445145505848) (lf 1135017065582231619)) (node (node (lf 100617059377319) (lf 1044909887320129544) (lf 100617059377319) (lf 100617059377319)) (lf 14027432137) (lf 3326217) (lf 6420178592157042720796)) (node (node (lf 7583703081) (lf 1044912087283597324) (lf 7583703081) (lf 7583703081)) (lf 6241820701) (lf 3506497) (lf 8043681222930297585694))))) (node (node (node (node (node (lf 1138821) (lf 8855419026968287068190) (lf 1138821) (lf 1138821)) (node (lf 16174686383) (lf 1044913185855012878) (lf 16174686383) (lf 16174686383)) (lf 14832853149) (lf 3293509)) (node (node (lf 25840603766799) (lf 9372026965513663807564) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 882787995840184342) (lf 4228243487) (lf 4228243487)) (lf 8255299691) (lf 3309943)) (node (node (lf 50031738707979) (lf 141297579884570) (lf 50031738707979) (lf 50031738707979)) (node (lf 57729259986953) (lf 107760327475268) (lf 57729259986953) (lf 57729259986953)) (lf 1153058409375531192) (lf 1135039055815114819)) (node (node (lf 1384489) (lf 693629114908885000) (lf 1384489) (lf 1384489)) (lf 16174948497) (lf 3211535) (lf 7600770212876601507868))) (node (node (node (lf 1188989886728962057) (lf 7822230229749414133804) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103366442524836) (lf 882783600075374606) (lf 103366442524836) (lf 103366442524836)) (lf 14967038159) (lf 3227987)) (node (node (lf 927837191354318991) (lf 9372081032898448162936) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 96718788214909369626001440) (lf 882790194863439898) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574799) (lf 3539325)) (node (node (lf 1302559) (lf 107762945048644) (lf 1302559) (lf 1302559)) (node (lf 8560262138234951729288) (lf 15570223208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17181941948) (lf 6346391609265000529936)) (node (node (lf 128104984289445) (lf 74774575988744) (lf 128104984289445) (lf 128104984289445)) (lf 1761367) (lf 3490073) (lf 7527055294175667142684))) (node (node (node (lf 1812045835) (lf 9371783754641110941742) (lf 1812045835) (lf 1812045835)) (node (lf 12416639145) (lf 78073245302798) (lf 12416639145) (lf 12416639145)) (lf 1810649) (lf 3539297)) (node (node (lf 46732801155093) (lf 738678858970333196) (lf 46732801155093) (lf 46732801155093)) (node (lf 565315) (lf 882795695105933348) (lf 565315) (lf 565315)) (lf 111225898279995991999184944) (lf 783709902542848024)) (node (node (lf 8191210140627843072142) (lf 17248927854) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 52232104501263) (lf 1071984262851182696) (lf 52232104501263) (lf 52232104501263)) (lf 1056889) (lf 7822338300747308433424)) (node (node (lf 97318390243469) (lf 675616915422625804) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 3162407) (lf 7822338307344378200092))) (node (node (node (lf 112709673787531) (lf 9372062982216054931510) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107765) (lf 15570108436) (lf 8389107765) (lf 8389107765)) (lf 66527500509225) (lf 3244399)) (node (node (lf 1253401) (lf 141297310679060) (lf 1253401) (lf 1253401)) (node (lf 116561924366468) (lf 108862791794726) (lf 116561924366468) (lf 116561924366468)) (lf 1675407238955171892) (lf 1080956277062393896)) (node (node (lf 99517145063557) (lf 76974940848136) (lf 99517145063557) (lf 99517145063557)) (lf 7583965263) (lf 3350935) (lf 9371765728147973521432)) (node (node (lf 131403384938639) (lf 127552744914956) (lf 131403384938639) (lf 131403384938639)) (lf 67626072694811) (lf 3375405) (lf 8043564129339985739806)))) (node (node (node (node (lf 13221568645) (lf 9298239963929923944478) (lf 13221568645) (lf 13221568645)) (node (lf 11879653521) (lf 82472901722126) (lf 11879653521) (lf 11879653521)) (lf 14832738461) (lf 3260743)) (node (node (lf 9961593097067841052682) (lf 9372081009808703979598) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819325103) (lf 127553416003606) (lf 12819325103) (lf 12819325103)) (lf 68726792478797) (lf 3473785)) (node (node (lf 981886983952629915) (lf 141298250907684) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 114912455614661) (lf 130855172161606) (lf 114912455614661) (lf 114912455614661)) (lf 69827377979451) (lf 6346364587667236257808)) (node (node (lf 57727112224777) (lf 882780299258789896) (lf 57727112224777) (lf 57727112224777)) (lf 1744981) (lf 3457297) (lf 8855148809891132719132))) (node (node (node (lf 110512261111941) (lf 8043618180232095678508) (lf 110512261111941) (lf 110512261111941)) (node (lf 101717107859607) (lf 9530130446) (lf 101717107859607) (lf 101717107859607)) (lf 14966972575) (lf 3424597)) (node (node (lf 82209907356971112272592904) (lf 10805583994) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1564833) (lf 10335649818) (lf 1564833) (lf 1564833)) (lf 13503521126143666798638) (lf 3473791)) (node (node (lf 52228882915343) (lf 1157552660871446598) (lf 52228882915343) (lf 52228882915343)) (node (lf 59928551661581) (lf 15972876398) (lf 59928551661581) (lf 59928551661581)) (lf 69827243728959) (lf 7822176171160722800656)) (node (node (lf 8560118009301034107016) (lf 78074720927756) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834326425623) (lf 3391773) (lf 9371765730346996776988))) (node (node (node (lf 221195) (lf 9371765743541136310324) (lf 221195) (lf 221195)) (node (lf 12416622745) (lf 82468875190292) (lf 12416622745) (lf 12416622745)) (lf 1777873) (lf 3260771)) (node (node (lf 1237015) (lf 17248124940) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 11006738468) (lf 46734412161093) (lf 46734412161093)) (lf 132507192074449) (lf 711654507528044572)) (node (node (lf 270361) (lf 1319034) (lf 270361) (lf 270361)) (lf 131405666967751) (lf 2105593) (lf 9372080975723843518480)) (node (node (lf 103365905588364) (lf 8559982881516640485388) (lf 103365905588364) (lf 103365905588364)) (lf 14564384981) (lf 3309863) (lf 8855419025868775440412))) (node (node (node (lf 95118293082253) (lf 8043708259921224646714) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685107381) (lf 966676) (lf 12685107381) (lf 12685107381)) (lf 136905372803273) (lf 3441009)) (node (node (lf 84628054252200188107194376) (lf 141302814277652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027664488512367419458) (lf 11141038118) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 69826975031351) (lf 1080958476085649452)) (node (node (lf 98967322140804) (lf 7231763262812585050120) (lf 98967322140804) (lf 98967322140804)) (lf 7583965257) (lf 3514795) (lf 9371864807339775852568)) (node (node (lf 1071961176731410574) (lf 9396207628) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14899970267) (lf 3391797) (lf 7379535385880762466334)))) (node (node (node (node (lf 882795696314450053) (lf 8043618178033072422952) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12483739828) (lf 675618017350172686) (lf 12483739828) (lf 12483739828)) (lf 6376087583) (lf 3490121)) (node (node (lf 113811198713999) (lf 9298239994716249522262) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325175) (lf 10067296278) (lf 17114325175) (lf 17114325175)) (lf 68727060930605) (lf 3219847)) (node (node (lf 15944730714125) (lf 91270270631974) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595147913) (lf 1044943972181098566) (lf 128106595147913) (lf 128106595147913)) (lf 13946306040904549089338) (lf 6420169578360718196752)) (node (node (lf 101716168335525) (lf 9127690248) (lf 101716168335525) (lf 101716168335525)) (lf 64327672045637) (lf 3277077) (lf 6862945485923151052828))) (node (node (node (lf 110512261243017) (lf 9150539918246993887276) (lf 110512261243017) (lf 110512261243017)) (node (lf 855785096552431766) (lf 9530458126) (lf 855785096552431766) (lf 855785096552431766)) (lf 761937) (lf 3539291)) (node (node (lf 79724190736521) (lf 10805641224) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548449) (lf 10335764506) (lf 1548449) (lf 1548449)) (lf 132507191861423) (lf 756683906732064784)) (node (node (lf 52231030431767) (lf 671777) (lf 52231030431767) (lf 52231030431767)) (node (lf 121509793800333) (lf 999542) (lf 121509793800333) (lf 121509793800333)) (lf 115457138711701987074490430) (lf 7895981161854204739600)) (node (node (lf 1342130966965354506) (lf 639588120819515404) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 122060287959238) (lf 3490079) (lf 8043618171436002656284))) (node (node (node (lf 1155085) (lf 8043618185729653817398) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 11006148628) (lf 1531963) (lf 1531963)) (lf 1712289) (lf 3211625)) (node (node (lf 1252047979033067543) (lf 88520215658510) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 117111747322053) (lf 11006853156) (lf 117111747322053) (lf 117111747322053)) (lf 1153054011328954544) (lf 1080950779504255006)) (node (node (lf 1319065) (lf 141302814376040) (lf 1319065) (lf 1319065)) (lf 131405532684431) (lf 3195139) (lf 7526974227183351070744)) (node (node (lf 3154436111) (lf 90169349013516) (lf 3154436111) (lf 3154436111)) (lf 14564368585) (lf 3506473) (lf 9372026939125384740892))) (node (node (node (lf 112710479093893) (lf 9298140900131284402234) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685058221) (lf 127551134302228) (lf 12685058221) (lf 12685058221)) (lf 136355549880520) (lf 3539313)) (node (node (lf 972878685320454280) (lf 1157515274254319638) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 118211393167559) (lf 13154222148) (lf 118211393167559) (lf 118211393167559)) (lf 2039929) (lf 981886979388497978)) (node (node (lf 161631296618535) (lf 639585921796259848) (lf 161631296618535) (lf 161631296618535)) (lf 14027448521) (lf 3211529) (lf 9372080980121890029592)) (node (node (lf 3288702993) (lf 1071933684510769164) (lf 3288702993) (lf 3288702993)) (lf 6241869901) (lf 3408193) (lf 9150422816960100646942)))) (node (node (node (node (lf 40134926016521) (lf 9298239969427482083368) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 91268994875406) (lf 64324987297813) (lf 64324987297813)) (lf 8523603999) (lf 3359055)) (node (node (lf 113811198828687) (lf 9372026973210245202010) (lf 113811198828687) (lf 113811198828687)) (node (lf 516157) (lf 1044917584841736214) (lf 516157) (lf 516157)) (lf 13429734148749316948012) (lf 3391869)) (node (node (lf 103914386186381) (lf 141300398178372) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595131529) (lf 950354) (lf 128106595131529) (lf 128106595131529)) (lf 114852675792889672658288700) (lf 7822122127965194256400)) (node (node (lf 128104984289447) (lf 9127804936) (lf 128104984289447) (lf 128104984289447)) (lf 14765719765) (lf 3293463) (lf 7600833263271384809500))) (node (node (node (lf 900812294652502148) (lf 9298276000423524368428) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825541145) (lf 78073110872078) (lf 3825541145) (lf 3825541145)) (lf 1827033) (lf 3440993)) (node (node (lf 7674638256168252850312) (lf 88519813840904) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450145) (lf 747687705345048612) (lf 1450145) (lf 1450145)) (lf 131957436039342) (lf 981863889644314640)) (node (node (lf 87421577519247) (lf 15570575464) (lf 87421577519247) (lf 87421577519247)) (node (lf 120960239378572) (lf 127551536955474) (lf 120960239378572) (lf 120960239378572)) (lf 1153061708313116862) (lf 8043618164838932889616)) (node (node (lf 7315234853) (lf 76973598736396) (lf 7315234853) (lf 7315234853)) (lf 122060220711062) (lf 3227941) (lf 9371783744745506291740))) (node (node (node (lf 42334217805837) (lf 7896161326730020814902) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222637210) (lf 13153894420) (lf 104466222637210) (lf 104466222637210)) (lf 1908841) (lf 3178861)) (node (node (lf 100066162573463) (lf 1157552657113350158) (lf 100066162573463) (lf 100066162573463)) (node (lf 116561924391109) (lf 1071946878650515492) (lf 116561924391109) (lf 116561924391109)) (lf 68727329169461) (lf 900812289283219496)) (node (node (lf 160532187643941) (lf 130852689231982) (lf 160532187643941) (lf 160532187643941)) (lf 1071978771065200782) (lf 3260675) (lf 7822176175558769311768)) (node (node (lf 97318524477583) (lf 882782498282045452) (lf 97318524477583) (lf 97318524477583)) (lf 16711884953) (lf 3244331) (lf 6862963501421172195358))) (node (node (node (lf 7527046286980976582794) (lf 9298140907827865796680) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228341807) (lf 90170020102166) (lf 4228341807) (lf 4228341807)) (lf 1117024664621220008) (lf 3342709)) (node (node (lf 50029725442059) (lf 141297311383574) (lf 50029725442059) (lf 50029725442059)) (node (lf 14362984647) (lf 13154336836) (lf 14362984647) (lf 14362984647)) (lf 113643749955257345633878072) (lf 1144024264971190339)) (node (node (lf 100067236446375) (lf 74774038609928) (lf 100067236446375) (lf 100067236446375)) (lf 16174948557) (lf 3195149) (lf 6641539521041959993372)) (node (node (lf 7583703057) (lf 675618010907705358) (lf 7583703057) (lf 7583703057)) (lf 8389369933) (lf 3522881) (lf 7600977379558972555294))))) (node (node (node (node (node (lf 1130628) (lf 9150566932148176764958) (lf 1130628) (lf 1130628)) (node (lf 11879686313) (lf 78073110364174) (lf 11879686313) (lf 11879686313)) (lf 14832804045) (lf 3342661)) (node (node (lf 43432789811215) (lf 9298276018015710412876) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341871) (lf 882787998121885718) (lf 8523341871) (lf 8523341871)) (lf 909419) (lf 3408249)) (node (node (lf 10404369013426366930954) (lf 11007172644) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 57729259970569) (lf 107759925035076) (lf 57729259970569) (lf 57729259970569)) (lf 1153058409375531192) (lf 1144046255204073539)) (node (node (lf 22542605918217) (lf 90169080578056) (lf 22542605918217) (lf 22542605918217)) (lf 1522263958689046594) (lf 3244303) (lf 7822131141761518780444))) (node (node (node (lf 84122371432581) (lf 9150395803058917769260) (lf 84122371432581) (lf 84122371432581)) (node (lf 1499191) (lf 882783600209592334) (lf 1499191) (lf 1499191)) (lf 17114587351) (lf 3277139)) (node (node (lf 927837191354310794) (lf 88520216551438) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564861) (lf 108861986488346) (lf 1564861) (lf 1564861)) (lf 69826572574767) (lf 3359103)) (node (node (lf 34636696870935) (lf 13288128545) (lf 34636696870935) (lf 34636696870935)) (node (lf 8560262142083443769480) (lf 15570255976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140754468700348) (lf 6862900443329807499280)) (node (node (lf 101716168319113) (lf 1044909888260341768) (lf 101716168319113) (lf 101716168319113)) (lf 48934106587207) (lf 3522841) (lf 7600842270470639566876))) (node (node (node (lf 106507) (lf 9298086850338686091310) (lf 106507) (lf 106507)) (node (lf 12416639129) (lf 78073513738254) (lf 12416639129) (lf 12416639129)) (lf 1810641) (lf 3162467)) (node (node (lf 46732801187861) (lf 1157515273583230988) (lf 46732801187861) (lf 46732801187861)) (node (lf 581699) (lf 108862657576996) (lf 581699) (lf 581699)) (lf 111225898279995991998988336) (lf 1080947480969371672)) (node (node (lf 1318945) (lf 2105460) (lf 1318945) (lf 1318945)) (lf 61028197523471) (lf 1056881) (lf 7896125277042280857616)) (node (node (lf 103915460010125) (lf 675616917838544908) (lf 103915460010125) (lf 103915460010125)) (lf 8120901705) (lf 3211559) (lf 8043699236229295472668))) (node (node (node (lf 95118293049483) (lf 9372080996614564446262) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009373) (lf 884756) (lf 4094009373) (lf 4094009373)) (lf 1621361844068098120) (lf 3285391)) (node (node (lf 13745439023113) (lf 141300398063636) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 11140743206) (lf 1630279) (lf 1630279)) (lf 69827109511255) (lf 1116985074618228776)) (node (node (lf 810742502202318980) (lf 630578720125583368) (lf 810742502202318980) (lf 810742502202318980)) (lf 5436465169) (lf 3416479) (lf 7822257240352062128152)) (node (node (lf 855780697969049742) (lf 9396125708) (lf 855780697969049742) (lf 855780697969049742)) (lf 12765696389844770185298) (lf 3391789) (lf 8043591150937750011934)))) (node (node (node (node (lf 11074117765) (lf 9372026940224896368670) (lf 11074117765) (lf 11074117765)) (node (lf 16174686377) (lf 675618014934253582) (lf 16174686377) (lf 16174686377)) (lf 6376087639) (lf 3293511)) (node (node (lf 9961593105863934074890) (lf 9372026969911710318676) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 17114325179) (lf 10067214358) (lf 17114325179) (lf 17114325179)) (lf 68726792478765) (lf 3506553)) (node (node (lf 981886983818403978) (lf 141298250973220) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 119310502125765) (lf 13288505414) (lf 119310502125765) (lf 119310502125765)) (lf 68727731871803) (lf 7526956208386795044880)) (node (node (lf 89464347826477860678582280) (lf 108860778528776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 64327135158341) (lf 3490065) (lf 9150296715071022415900))) (node (node (node (lf 92919001391241) (lf 7527172396562072010796) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819292327) (lf 127552879132686) (lf 12819292327) (lf 12819292327)) (lf 17114587295) (lf 3391835)) (node (node (lf 82209907429036952849072140) (lf 1157502079175065608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105535) (lf 130852219371546) (lf 2105535) (lf 2105535)) (lf 13503584176538449985582) (lf 3506559)) (node (node (lf 52231030431771) (lf 108862456561734) (lf 52231030431771) (lf 52231030431771)) (node (lf 12249124504285802504204) (lf 15972909166) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 69827243663423) (lf 6420241635954756255760)) (node (node (lf 3154485259) (lf 639588118403596300) (lf 3154485259) (lf 3154485259)) (lf 65426781003799) (lf 3440925) (lf 7379535384781250838556))) (node (node (node (lf 9597722763) (lf 9371864822732938641460) (lf 9597722763) (lf 9597722763)) (node (lf 12416524441) (lf 82471156891668) (lf 12416524441) (lf 12416524441)) (lf 2105561) (lf 3309923)) (node (node (lf 30238650343447) (lf 1157552656979132428) (lf 30238650343447) (lf 30238650343447)) (node (lf 1459208065542299714) (lf 130852890460196) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1153054011731804368) (lf 837755297094647836)) (node (node (lf 270353) (lf 1056890) (lf 270353) (lf 270353)) (lf 114912858267791) (lf 2105585) (lf 5829873772398985314328)) (node (node (lf 103365704188044) (lf 693631315676971020) (lf 103365704188044) (lf 103365704188044)) (lf 14564384969) (lf 3326247) (lf 9150566931048665137180))) (node (node (node (lf 112710479126669) (lf 8043744288718243676218) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685107373) (lf 999444) (lf 12685107373) (lf 12685107373)) (lf 136905372803241) (lf 3457393)) (node (node (lf 119307280507017) (lf 17247862804) (lf 119307280507017) (lf 119307280507017)) (node (lf 1468216364308684866) (lf 108864805060676) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1684415537923153974) (lf 1135001672419401772)) (node (node (lf 98967590576260) (lf 78074452492296) (lf 98967590576260) (lf 98967590576260)) (lf 5436416017) (lf 3547567) (lf 7896161310237346398232)) (node (node (lf 8781505959783715618958) (lf 9396240396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122060556427418) (lf 3424565) (lf 7600896314765679738910)))) (node (node (node (node (lf 1122313) (lf 7822320299542938452008) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 84671925010446) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 3539273)) (node (node (lf 96217938911371) (lf 9372026971011221946454) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819226783) (lf 10067329046) (lf 12819226783) (lf 12819226783)) (lf 62129722466349) (lf 3244411)) (node (node (lf 51131384569877) (lf 1157533969039278148) (lf 51131384569877) (lf 51131384569877)) (node (lf 128107132035269) (lf 15570108498) (lf 128107132035269) (lf 128107132035269)) (lf 68727732084845) (lf 6862891436130552741904)) (node (node (lf 92919941079177) (lf 130851011411976) (lf 92919941079177) (lf 92919941079177)) (lf 64327135043605) (lf 3162391) (lf 8043537106642709839900))) (node (node (node (lf 756688309946753156) (lf 9298113870836938735660) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655833) (lf 1044913185855520782) (lf 3825655833) (lf 3825655833)) (lf 729169) (lf 3318163)) (node (node (lf 6493974569610265067656) (lf 1157552656710696968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 2105533) (lf 8781695098869074690074) (lf 2105533) (lf 2105533)) (lf 140203773255855) (lf 774698305241579536)) (node (node (lf 86441664234464075638292494) (lf 1318994) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 120960239378628) (lf 127550597431378) (lf 120960239378628) (lf 120960239378628)) (lf 140754603065566) (lf 9371720687753653223440)) (node (node (lf 1342130966965370890) (lf 675616911396077580) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 122060287959190) (lf 3522847) (lf 8855274910680699322396))) (node (node (node (lf 24740957921293) (lf 9371846809433940754486) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341787) (lf 90167872618516) (lf 4228341787) (lf 4228341787)) (lf 9445732885817342951584) (lf 3228009)) (node (node (lf 1252047979033116695) (lf 141296773791758) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 112713432342661) (lf 90167201906724) (lf 112713432342661) (lf 112713432342661)) (lf 68727597867093) (lf 1144001175226966046)) (node (node (lf 1319057) (lf 127554154348648) (lf 1319057) (lf 1319057)) (lf 1071978771065200838) (lf 3219847) (lf 8043483061248158040088)) (node (node (lf 7449468967) (lf 738667310205927436) (lf 7449468967) (lf 7449468967)) (lf 14564368537) (lf 3522857) (lf 9372080982320913285148))) (node (node (node (lf 112711552966797) (lf 9371927876426256826426) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992669) (lf 7785512980) (lf 12684992669) (lf 12684992669)) (lf 136355549880488) (lf 3178869)) (node (node (lf 1269787) (lf 10805755926) (lf 1269787) (lf 1269787)) (node (lf 117661570236615) (lf 130855037943876) (lf 117661570236615) (lf 117661570236615)) (lf 66528440393833) (lf 1080973869248479299)) (node (node (lf 161631833489447) (lf 9126969352) (lf 161631833489447) (lf 161631833489447)) (lf 16174948559) (lf 3227913) (lf 6198817663272125448220)) (node (node (lf 7583703085) (lf 76973733462028) (lf 7583703085) (lf 7583703085)) (lf 8389369947) (lf 3440961) (lf 9297996769550045495326)))) (node (node (node (node (lf 40134926082057) (lf 9298275998224501112872) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 107761669537806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14967070935) (lf 3408207)) (node (node (lf 783713206245908618) (lf 9298276037806919712880) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516145) (lf 90170288537626) (lf 516145) (lf 516145)) (lf 13429788191944845393964) (lf 3416479)) (node (node (lf 990895282853224602) (lf 107762944933956) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8560262142083443769540) (lf 966738) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 114852675792889672121417788) (lf 7895909104260166680592)) (node (node (lf 128105521160359) (lf 1044909887320637448) (lf 128105521160359) (lf 128105521160359)) (lf 14497259716) (lf 3408153) (lf 8043555121041219354652))) (node (node (node (lf 900812294652559497) (lf 9372080991117006307372) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 78073245089806) (lf 8120639529) (lf 8120639529)) (lf 1827025) (lf 3473761)) (node (node (lf 7674638256168252833928) (lf 725157614727577612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105521) (lf 747687706016137252) (lf 2105521) (lf 2105521)) (lf 1144046262788145326) (lf 1080943082922860560)) (node (node (lf 122606218076303) (lf 17248878696) (lf 122606218076303) (lf 122606218076303)) (node (lf 120960037978252) (lf 7785513042) (lf 120960037978252) (lf 120960037978252)) (lf 2105473) (lf 7527172381168909221904)) (node (node (lf 7315234829) (lf 76973732954124) (lf 7315234829) (lf 7315234829)) (lf 5973401685) (lf 3260709) (lf 7527172387765978988572))) (node (node (node (lf 9887797112474236461066) (lf 9371900852629469298742) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4094124061) (lf 107759387836436) (lf 4094124061) (lf 4094124061)) (lf 66528037642313) (lf 3244397)) (node (node (lf 117658348617879) (lf 141296774512654) (lf 117658348617879) (lf 117658348617879)) (node (lf 954875284611965060) (lf 90168141643812) (lf 954875284611965060) (lf 954875284611965060)) (lf 1675407239156768852) (lf 918826688061136936)) (node (node (lf 160532187676709) (lf 10805526644) (lf 160532187676709) (lf 160532187676709)) (lf 8781650092566125265038) (lf 3293443) (lf 7527046284777389129752)) (node (node (lf 131403519221927) (lf 882782500563746828) (lf 131403519221927) (lf 131403519221927)) (lf 1794139) (lf 3260715) (lf 7527046288075924013086))) (node (node (node (lf 7527046286980775231620) (lf 9371927884122838220872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228341791) (lf 738672810179985430) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3211639)) (node (node (lf 50031738724379) (lf 10805788698) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 1044942872669470788) (lf 1646665) (lf 1646665)) (lf 140754200363224) (lf 1080976068271767619)) (node (node (lf 11678318759) (lf 82472499068936) (lf 11678318759) (lf 11678318759)) (lf 14027432081) (lf 3244301) (lf 6862900449926877265948)) (node (node (lf 11879702701) (lf 882783596853755918) (lf 11879702701) (lf 11879702701)) (lf 8389369885) (lf 3547567) (lf 8043699237328807100446))))))
set_option maxRecDepth 524288 in
private def p18040 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19ac2b385e712b21364426826905760adc0e183c582b20892198c2cb07450a86150806b978601dc2278449057e0adc1d18b91000e0b8403581cc85432f0c2a4854f10c61534432807710ae117c2a58867089e112416082bb056e20ac24a895312b2136442683a3044a03d40068135835205aa04ac161039101de2a4854d10ca153c431854b10ce01dc42c8493078a114c09a8017089e0254193845d10b60b2c2a4854f10c601dc42c836b0a96219c24983fd0a9a219429f82bb056e131402a83310c32186c2b3856b0cd61a8426582a103ee07ec290882b102613645e0409590b60b2c2a4854f10c6152c433807710b2124c455836b07fa04d400b854d10ca14fc15f82bb055e0c444a98461102606ac0c184c500aa0cc434386190ace162431d866b0872025439d81fd178a02ba04ac54908a60b0415f80bd012a024c5de44c58a9201dc42c8135002e114c16082bf017e2f3439d43c590be135c4ac407780ee25642a4854d10ca152c433844f0892135c42f82d5074501de09a80170a92153c431854b10ce114c2278449092a2f644158bc70e7613141a0832900aa01dc22e87ad078a0e8c42f4687826a005c2a4854d10ca113c16082bb07962f221e2c54b0a92219c13583ff0a9e218c1b881fd029e1534432853f0582135c1e284fd0d0e1a242b385690b5a162c31e8119015e10e407b812d01062eac3f544c58a96152443382d70a9e218c24a882b057e0adc5ea81cc826b15242a688650a9e218c2a58867057e0aec262845d08c2204c09a88b9035a12544158161109a136445d41358a92153c431854d10ca131423088130a96219c5e9803500661d9439d814d06e204d442c83fd09262f3402a80b30b12159c30c832e979b15242a788630a96219c24988d100b22f3209ac5490a9e218c2a68865098a118440980330e7600d43b2802d17ae2f4c2298449026a0d0416a8bc2979b2ee43d641358a92153c43183710a9a21941e5814d00aa02cc2c4858b0b1a159c2b4856b0b5a16842fc863f01d604d43d68069000d04d6066854b0a92219c29f844105820abc1ff826b08720464152813501ee05043f544c58a92153c431854b10ce114c22484c5092621645ec8bcd179e0cda5ecc5490a9a219422782c1057609045eb8bc897ab01ac0034bcd8a921534432885f0a96219c26b88bb0a921534432885f078a152c43384d70a7e13f434485690b16153c43184c50926216424a882b08a611245e98bcd06820c744aa4bcd80aa01c439d814f179913162a4854d10ca153c431854b10ce14fc45c8953062a0c745e984c50cda15a43448bd717aa217c26b83c509f918265b6860897af08fc1208813006a1d925eac8b912a60c7442dc44f08920e8a262c5490a9e218c29f84530892110426584c506d60d941b884a110b2216c39d8341016a0d7a5e9c1fb03fa204c019873a97a3113c16082bb01e92f3e2a4854f10c6152c43382d510b2124c45c831d12a52f361b880b2979707f41b884ca8d3b1a7c34e4bc981ea1d925e3c45305820afc03880be8c0b18dc3024bc1978221325e2c4c7010612840f64bc38a961524433854d10ca217c26b8946978305841124bbf8ade169a479c8f309ee23b25dec85b08361faa300c45b0c022eee3498646921b23440dd890c9773112416082b702452ede02981108c4f0e2c2aec0030c4e199c2ae4bb5827a042a5d9c453089e004400483288ae71a4c2b94bb180a6001a5d7c21d02bd10ae2a4842b08ad2e9e1bd8ba6975b11041ac4bab855e11040a14ba983fe07325d3c2d506412e8e2108ba3173913562a7838109a92e962a784d49747100420182e496a7116c5a981b29743130c2564b9d86ea2e7422b45f38be60a925cfc16103592e76187835880f3014403c48c78ade1912320c5690d1115b62b68641087117ce2f986a78d521a9a2ccc6950b3123161ec85048a0f11cc28345ef840e09d40b088c7118a0b0a2d7c11b043e16bc34585ee81e305540784b9b89062b322c3c6810b0d14d62a085349733151c26482a50cde19c42fc4b978d3e19aa312c6250d021a5a30ec6a90c391976349865c8b8f171c0ba46498c92116a5cac5cb0b37199c2cd4b9380120d025c8c2bf056e004c00881d08c1f18dc3074b8f809607540db45c596de17125c6c04f16e92e2e0078b688acb15942f14b898abe17822e7c5650b9d161634a8584970f0b1c2a7854d08ea11dc17f818505de05d430786370b992e162ae80028c17182c34a86228bbb0b4c2a9c6010aa615462a880028ab717740ad855b0b792e0e164838f0c99170e2b285c29703121c5ad438985920e225bfcb6f0bb12d2e2438b4a96fb2db431045938d26164a314c6370c51193622d83890c9a2dee333862696f30c4423a4b7783ae06ca2e3c45b0b8e1a543244b758022001a5b9c0c511e1155e2ab85c702ed2dc6326845a96df1a4c2dc45db8bb6155c2e381748ab315640014b6d8d2618025b0cb610b8d158622d864f0abf15842af800296d7000c2dc86930aa12da6027800696cf01340db4b6585e62d8e3058b618aae15562aa800296bf19245aec6950c152d6e22d8b53036d2d6634085dc96af156c325c64b08b52d560eb894496972d2c22d8b538bba2d46340864a969f176c34a85c6969b01340eb8487036d2d2e02681d7036d2d26163892a968f0db40fd84630991) (q (ReplayFast.packedGroup 6 0xe541cd43318a9615241608441055e051440885e70eea0cc425488fa866315242a585e70eea220c00b854f0a9a11f40d487bd0a9615242a688a5048201ac29f844f08920aec15b822510a61e8419888f1059603141cd47bd8a92152c2f3877508820abc1608145102212a447a47a18a96152422082af05820514408821d11ca12a62a58549089e1104068877283df0d7c0f7854b0a922234035884b0952152c2a4888d0a9e212c25f808911c11e4e321858e815f07f41b880ae8ee70eec44c47658a9a1d9208fc5490a961dd4160844f08920adc132811f0fae1db6061839b8736224a3b2c54f08e91d2609b88208e6f0cb41a0888a8bdb08fc1208821006a1dd2198c36d08be0f1c19844c5898a220a03dc5ed00f51c8e035854b0a92125402b87d68d53003418982e08cff0c4c01e45b78b6e1f4c3de81030f2516de33f87f901f621da2b7c8cf1206045447642eb8ade16da0e1c07b05d6070a350c313007519fe07f80f9101519b612c81b48387152415f82b711a207340e1872300ba1cda0e1c05900b61e82035c54f0a92112416082b700d6070c09187d48c330c4c01c45ed85d623420e1c06b08a611242f6833d038517de04388de8bdb01ac15f82b70bda17dc46845ed80d6153c2a482bf056e01742f645f7839a0baa2fac45308920afc15b81cd067a0bac03d45ed839a20ea035c06b0bea001c2a4854f08920b0415b804f00a2047c33f87d48ba723cc47845a18ce2174a08dc14d023509a634585a080d715242a78011001e01ac3b9854b11461534450844f08920aec15b82688b5f16bc49845e98bee0a92134c3a3044a223c13488508b670d5425f45ab8a9e15242298bad097d15c60a680ed0166105e2d0868b0b1501ae2f685e7019a01542a78549089211041608007009e01442f48bab0faa203c30c806b01b2225c20b866d0a9615242a788a304d60ffc0a582b7055e04642d585710b6604e413f825d10f118662a585490a9e228c13583ff0296112422082830d4204642d585710b6604e420a86188d4315242a78449088219b233fc5490a9e0b045d5880f08921104482866d81f618661f7889c8beb15242a7854b11461534450844f0892135c1ce888e8bdb113c16082bb001203d22f4c44905820adc2fa45e785820aec22780f28bcb190c2d245af91760c0c49144c588c613122d6c2bf05762e7a09bc461026d16262d0868b0c7915ae2b5858c8acf1aa42d9411b81da16b408d44318d2a19fa175c54f0a96152417584311145131600e88b68863125c41f42eb8a9e15242498499107509a626c8b7280f701ec2a4854f110a152c4458269092a1314419426980f619b44ac423b863a0b8210fc56f0b21070e15f807b0a92152c445854f110a0adc0e88833092a243209bc019116d044e175807f96be116a03dc54d0a9222242a7888500f62064230893f0a9a153c23b807b822601540ac85490a9a22242a5888b0a9e221429f807b10f60db422f807f1066058442784d908ea255203fc1f7092a09a40e184cb172e179a03dc11300aa05642a4854b1116153c442807b002e00cc3a4814f03fa0dc405985890ace179c03f884f02c220cc24a8269038501fe2a4807b006a1db401987490a9a22242a5888b09b2087a03dc113001e15242a688890a96222c22482c1056e01ec26c884f02c2167c22982c1057e020403f804f017901ee089800f00aa05642a685491112152c4458453089e0b0415f82bb00f61d2405e804f026e1f2403f83ff04d60584427823b0862030430c4431829616ba09bc453057e0b0405e8083022601540ac85490a96222c2a788850a7e113c22482bb056e01b441981f7092a09a445588b9038617942f485710ad616cc35080f511de047c290876d01ce03dc21888fd026e04f4400407b8226003c22482c1056e02a42f68161010201ec2fac051023d17b62a4844f05820aec4278619043f1524089800f08920b0415b821f01821f242cfc11f04cb0144003421f8a9a152444483cb0476152c44582650a9e22141b881fd029e044c02a81590a7e110416082af043e17b42b385890b3e17d405780e9054a020c0668131028a2002089c2bf056e07342a4854d1112153c442811308be21ec23088190fd61d242a5888b08920b0415b8833092a234402b87648fd7114c16082bf006602fa3b2c1230f911cee2a6854f08ed044e3b285490a9a153c22482c1056e048c3e484770a921cec42787650a96222c2a7888508a60b0415f816102ca06a441980bf02261d223d6c54f0a9a066423b473b8a9a1524444854b111613644ac85490a96222c2a78885057e0adc39d4765856e0afc2a4854f110a152c44589530e7712540e688328d13180416946878c8e116a336c54d0a9222242a5888b05760adc26c8225109d16b62d6869f0b3d19ae2b5866e8c3303d43b6461385760adc112456980120742262c2bf056e0722089c1130372125402b808111a10ff62a7854d12aa243c0d4847c866313f4185868d0ce2184a150c009000d01de00681ac80d7153c2a6854b0a9214fc227844910ce218c432807710ae0db41e3845f178601ac41581f7092a132c33685690c220a84198830a85430ff402a854905421d9403b885708a60b0415f8017003602fc39d43fd8a92153c431807710ae0db42a6886508be152c433806b1056125429f81f70996) (ReplayFast.packedGroup 6 0x1534452806b0582113c22482b700ce002c03981230fae01d41898315074601a4449895511e2234c063846100ae214c4108161107d01d62a5854900ce002c039801700d60dc401882e70a9a229429f888308be0f1c18486150c8617d43398bca80e7005c035837103fa053c01882e70a9615242a688a500aa02cc2c885ff0c2e01cc441845f078e0c22039c0310a9615242a688a500d60c4c18a85d300d225542308821006a047a034c54b0a921534452844f08920e8c44985d307260d1448e40678062152c2a4844f0892019c02a800f00d2220c03988f100de0c441d188e711260e3c47540738a96152402a806911060b0415d844f01ea1dd405480310a9a22940358449022e1f5c061889307460c44098874880d315242a582c10576113c07a87750a9a2294035801b00ea22ec1a288b280cf15242a582c10576113c07a877502b201ac22482b7024601a43eb80c30182224c42983a300ce015c02c883f1116058416a88210e761312033c2cb0a9615242a688a500d60aec15788af00ea0064441882105aa17bc03d40318a9615241608453089e112415f82bb056e00c405e874d00ce03d409187750fae01a4061806d112601cc5d3832711161eb402c81ef00f62ea42d5407380ce15242a58453057e0b0401880bd0e9a1534452806b1106117c3b288dd116e02ac4674069918622cc05588d680cf00c42a585490582110415780671022050c034826480cf152c2a480670fae015422982bf058200c405e874d0a9a2294035844f08820aec07a877500d201cc16580751106046c00c88210262235c04384a8823700c42a4854b08a60afc16080bd0e9a019c3eb8073089e01ac2a688a500aa0aec07a8775059601d4441832700d2153c459813108ed01d61e5837103fa053c22f801b01660c2c2c885ff0c2d01ce2a4854b05820aec22780f50eea114c22483210746220c449801b018622ca034c54b0a92114c2278011001e0c841ca85af1105019e2a5854900e620440338069000d01ce2a5854905821104157814304ca01a6008807500e60db441f40678a92152c22982bf058200c405e874d00d61104033806906b220fc445888d092e17da08bc2c108920adc2cf40318a9615242a688a500d60b04229844f08920adc00b803108ba117c2308883104207ec18f8035006600b43ba874d029a09041e58371023602cc2b8858f0b22163432185ff0ce217ec32285a301d6045c2cf81318a96152415d82b70fae030c060889310a60b5411281610101045e2a5854908820abc16080cd028a204429f8449056e2304091813102661f5c15281170871046e2a4854b00d61534452803108be220c230882100661d3401a877508a6113c22e831f03f6005c1608449056e015408d819703de12840b881230fae015c060883f02c2214a0b8c05500d60dc42a585490a9a22943ba83cb0482053429f80ed0b4a190c33984c717721f5c3918059107e222c0b082d510a6224c26d88f08237015403585490a961534452803108be220c2308821006a1dd422e806d00df152c2a4854d0ba62292036c54b0a920b0422482bb056e048c11287d70182214a018c54b0a92153445283310bda0cc40fd8365063a0dac2a4854b00621d340a7801700da190c2c780b10166046c33a85ff0bae19bc338868d0a9a229429f806f104200d40d4877507960e5427e411b80aa01ac2a585490a7e114c22484c909960d7c39b891680df01542a5854908a6112415f82b7032205641a081d11116016c41f406d8a92152c018874d06620d9418e836b03f6005c2a688a500d614fc2ea8673099212840f781710342208411f818e80630cc41b2831d03f6005c2a585490a9a22941608453057e02ec019803100aa20843ba823f029a0f2c037885b11260db441f806d0fae030c08d80ed04c6169442986430c2617540ac819086db15242a5888b00d6125c4ac8921068a23ba037c54b0a92153445283cb00aa113c224807100de20fc3eb82670736046e06183fb02350dae00b854b0a921534452806b0582114c2278449057e10dc21a837106d61d3444580bb006600c4038806f00aa20843ba883f0fae08fc133876d02350d9619881fb00d6152c2a4853f08a6110446e892d06be0db4264836509510db6198895503f6005c2a585490a9a229415d82b70cde19d433885ff0bae0db43ba8035104208fc0c881590b4f23b4112821d10a50db62d1868d115224b42a585490a9a229429f844f088209041e584fb01d60ec4066877283f701ac2a5854903f607f441080330e990cc600b854b0a921534452806b0a7e220c1b683c706621dd43b2895511ba24b4476834506161854321867306be13245a381fd104200bc3a6435f8a961524229844109420d1c1af888c868b152c2a4844f08920b2c1cb839a83df114c22082bf055e07ba198c331019a152c2a4854d114a220c1e3806b06da005c2a7853f029a090407585a50b4e190c2ff868f0c2e13f418582cb068a11f40d483958a9615242a688a5089e112415d82b7044a0e8c42984db11250d162a585490a9a229429f824111060f1c00b8331019a0534075806b06da169c2ff861706121914229844111ba0e5421c834509530d64446439580d6152c2a4888306da005c2a688a5078e03340a6824101d6169c2ff861706160b2c29f85a50c861a3c27e844f0892))) (q (q (ReplayFast.packedGroup 6 0xb841e6840708ad199e1e885028ccb0bfc1c682e28cc7061c2e3465f83aa06ca32ac1bd02bd194e05a803a8ca30c14178464f830a05aa323c19702cd191627b84e28c87175c22d463f8bc206ca31ec2f10c17182c1c3463b81ce18e606a859b170918de0c9817e8c6706f4312462f86060bc2316c20f174918960c6815a8c37089c0c14617874a0d0c17e46158c521702309c1e502fd18460c1818103a606142fe45ff85fe0d0c17c45fd8ab606ca2e8c3910ba117ee2e085e10bf3056c0d981850bef074c0bf45f580a22dd22f8c4f70c9210c427845ef871e0e1a2f6c56d0d5d179e00982e48bc70b2400145d78c520e1a2e9c01302dd17461c38b7d05a50996007826485b30b2416c406d829a01b22dcc00d0cfd16d600686a08187150c06145078a9a141a169c2c505a513f62a284fc89f7151427d411982960462299c5410a6514c62a08530815b053c05642d1858a0b42167c2c5059d0bb616382ec85e30b1c17840b3829e02ca265c547099503b60a680ec81d3053407440eb829a03aa28ec5430a3914862a185208a3f150c28f44c78a8e131a2d8c5ff0b6116be32186328b5b190c2da40038be2000a2c0c5f10b0115ee2f8857a8b5318dc2d4459d8c6e16722bcc6370af116ae338861a8b4f1a2c31645a58d1618422cfc69f0c5d165633386788b23199c2ca458f8d02197a2bfc6810afd163634a86548aeb1a542ba45898d2619da2b7c6930ca5116e327845a8873191421c45638c7e10e229ec63d087114ee31d84388a7318e421c42a58bf60a9229bc5f90549000e2b180028717153c2a484b8870f0b241c3414985920e2a09cc149027102c60a780b085e70b1c179413b829204ea293c54d118900c60aa80308a4b004c17140af829e02ba05fc157017d02e60ab80b8816f055c05b40bd82ae02f205dc157017505160a88144828305440a044d38a9e134a268c54f09a1133e2a784ce81eb055407a40f382aa03ca291c5490a7914162a685048a07153428145018a9a140227fc54d09fd14562a4853a8a1f152429c44ef8a9214da264c54b0a4d13162a585248957152c291412182ae048203dc15500f512a634585d0886f0a9421c88c70bf910d622d831f0c8d0ff615285ff0bf90e6e09e80a0872b0d5417e4361827a2eda0fdc05303f50d6e22d8b510cc907c61b0843f06b507ae0f582ab03e108ee242823a86db0b1c03f42ef890a14ac177436b801209921b2c4f709e10d7e3338682868b199c34c434182be0cc622d8bbb0b710c9649d83e512010c8e3408664863f1a4c2dc815a861314ac28a42ef8a2a2d5c34b423f875a08fa0c8c54f0a9a152c0c842d98a2a18941c542c1827a038a15bc3b1047d098e2f185150be21a6a11fc2c716c908ee29584ae83f704f405341ef8d2a198a0e1c65108b5064644f881d08ca22020c7c5110a1e00b20b8c25912a1050e416850d107104de39c874301161ca2099c08701121f92098c45b16be0bba091c4ab08c213ba090c385042202f208fc323089a0c9208dc37b0806115a08bc5470991031e0a98122818709ac28f4097801a08ea03dc0d9048e00c203ac43b087e0cf2037c3cf084a0dd422b406d84820f2c21c858901d100c61e980f2805b01b40168b69006100b60168009001e045a036c44908a600b419c854b0a920afc15b888b039a20fc03d805d17721f5a016c0310582114c22482bf056e00b40368007009e014c090806f017e114c22482bf056e073419e81c280df0c7419e82e080db152c2a4854d114a0b04229844f08920afc15d82b7001a00440098123017e089407a87d70e9a214c3ba80c111e222cc26d801b11260b64441402d8a9615242a688a500d6114c227806f00da01d422f846111062084193802d000d01d603680750026001a036c06f0062020c2a585490a9a229403582c108a6113c22482b7009e014c09087d70296025c22f8461110620841938033002e07ec01a874d0eea0dc412083cb0162163433885a301da030c060806d1126214c16a81610385025e2a58549089200c402782b70582025a039c33d05bd01be018854b0a921534452806b0582112415b806f1106117c0398b8d000e025e02981210ade1f5a039c00d0026031a037c31305760afc2a4854b0a9a2294035809708c2208401880c700260b04229844f08920adc5c68007017e014c09087d701ea01bc3ba80c30182224c0398852812f0c4c06380130a96152415f82bb023620840d588b70062152c2a482c1089e0aec47680f50eea039c47d8231000e037404b8182823700c42a585490a9a229403582c108a60afc5e88775026e1d345c680be818f152c2a4854d114a01ac15f82bb035a2084230807480cf153c2a68b788063019c01880c702360c5418881178a961524160844f08920aec15b822501ea0e541d188530eea045c478411b818e019c018854b0a921534452806b089e112415f82bb056e089403a885308c220840d68313006a01bc1d18775022f031444940c780ce152c2a4854d114a01ac441845f0eca01d64aa890b0a96152415d82b70b4d01ce16a85ad038501a611f819080cf0564018854b0a921534452806b0a9e0b0422982bf00ce1d3405e80bb001601cc441845f07fa01d423a806880eb0b84032800680e7152c2a4854d114a01ac1898315006601a4410846112a9019e018854b0a92) (ReplayFast.packedGroup 6 0x5b407b87ff83020a44121802c82cb05940bf47e1848e06023eec19904920602260c4230a2912e625c84c10fab08145d2406f80de109429283cd08ad046e20f811a8f8f0d6c32241a78016069c0b644d38702134a3b8c00b032e1dc23d6c1e503051e6e20384568ee305ac13a816c867f06640c0433b867e111c19d46478016191a2bdc57b0c0d160e01185730b050b3e18182ce8e63093c06e471981ce009201ac3db00690a4e18082d083e306840bf411b879e046a06dc293085a07c41ae814506ea036c17d4683840e09bc161467b872e0b42337c19908f518460ab81550016184232ec15102aa1972308c197006d16ce31583868afb012c001456f8702133a030c061004615d42be454f87a21412283c2510a0d1536213854a88530294051842901b60a4c02981408a970a5428a43dd8906132a129c3dd04a603d22a4c54900b2017439845498f36016c38c4211842202fa18cc31908f500b601687d4897700b4337411b805a046a037c02d00dd126e0168ba288cf00b45ce4457805a115a161c02d0585114e1d582ec88931a84404444181f61eea1cdc843108a142c420438b8c0a19ea1adc6290cf50d5e0cb8180864b0b142b042eb8c92163434c42bf8f8e1ffc07c886a855f1de43f080ff0fb9063e05a803882e3062c0ba4139802605aa03bc259036d01ae0de815a80cf15940da405196d61a0a016c02d00a20bac49f854f0a9a1eb44848477030a250c0de815b16de120c5a4868680a3251c41c8051128a250c033893f098601dc09c86870ade126c233406780ce246c162802d0f5a24242a7854d08ea0bfc23b81851286014409c854b064a116c2e1860502b6057416782d1092e126444f84db128d01462a78549097600b40f288db009601ac0e9893b12a224fc03b89430906112422082c903860fb42b281b70366095412c818f037e240441988cd00a22ecc003406b9286120c016854f0a9a11dc3d6817b121206f4308402d80d60afc15781e902e200b41aa838a82e301ac0e98913057e0abc49582eb03d224fc5c38343071504c6029839a80d7244c4a1854f0a9a15240358171169224ac175893f0906075c23a894505fe04c425f4325858a070a0b8c02d00d6244c5aa854f0a9216ca035c913005a250c2a7854d09060d5c035892b05d624fc23b8475030a0bfc0ba85cd0b92183c5ac82f1064a23e40fd890102e22d9a192c3ad127501ae3b889451286120c1ad893f09860c94035435b9226153c2a6880c86af244c3b889450a9e1534229844106ae0d6c49f880d88ee019c0c2891b058a171a1adc3431286153c2618ba10de60d6a3b8c02d1226153c2a484bf06aa0d0c49582eb170e24fa016c9511226236c0ea82bf055e079c4a1854f0a92114c22084bb128a0d74425802c8d4321d407c87d08b0b1614047465d8462037229fc35b047514b61c782d0893713dc4a442bb8096023a016c02d0a9e152c15d884685b314ac16c444f858e15821e3cb6d05a504c61a1813085d72d244a1848312560bac1a189490c922d742c683c7071625121e3c94300ee130c035846709ce0bc2175c07705d5044e2738112864b25144a8852b12910bae4a1848312562d24098413988fe251203bc07712a103de005884880ef250c4258943090201dc2a7854d0a961c1444f83c70d0e197424d83690a9e152c224844107da226c1fa832501ee01ac209854d113e14fc22789490a5a13a42738861112a0edc06680d901b61dc4406814d02720bac21c42cd8d42127a0c8c5890d0d01de22f854d0a96114c2248943090201dc48d8337058a213444382cd16e2165440840779286212c4a1848108be0bfc22e854d0a961c240c88b710b2a01dc1c6881189be251a03bc81100ed21364a1884b8a2e251a40fc18902e9064617f854d0a960644231845f103d21260cb816a907f2e24265483b843a057232dc2cf16da17622e2c18902b617140ba45cf82ea173c32d4839859224ea419c54b0a9221a443f850d10f90bce30582f2905b121c265426384c606da415c3450bbd20863a482d0903b1804168481983ae05d22adc55b036912963a4846a85771294424407788a6112415f82bb0a4a01dc03944a38946116a2ddc15b0aaf155c2dd452f8c921634235417796c205da290c19702fd132e02381b2886b06ec21a44c783fa0dc413583ff02961a8c339851f0a42131c26584f90a5e0a92151c2490a09053e0a785630a7a15ac13480b1054603b2409c01305c107ae0f581ed0402060201ac035049e03d2408c01105c5203e05380a11017080c05f480183a6186a33fc4c30cfd1fe606e83d301e91fae11381808faf08a40bb464f8372193a3eac27503fe0b0a3e9c38f09c9138627b84e08f930df45d247bd87ae03ca3d0c20b09a1172e1af85ca8eeb0eac178477386ee0be23b6c19902fd17ce2f985328ecb004c26a820f041605aa3a6c3870e930bfc340c3a505f5020618e868080fb0204002807c869b0d34346473b8492140a39cc5bd16b206d239bc301059d1c8e18882e08d431974343469f8aa60b3a34dc60f05e11a6626184688d2f06740bf469587260e1a2c0c5810c0d1a4e006831305c51a3618682f88d170c4417c4683830e056a340c00d05c519fe27b846682f308a40bc45ad8b5a0a922ebc5d70d0919e60ea81788cef0c4417d467180fe0bc2337c01105c6)) (q (ReplayFast.packedGroup 6 0x117422f82e7002e0c9c3d7409582ae054c03680fb0e2e1b3c0808143015a054414f82890256049c14282830b6e1e8c3d580c304ae1edc0f6837101d600642af87950b9a05ec0b9891480db05440a980950fe201b443880af05120a142db80c3108102be0a980950f6a05443f88455057a01b443884d102761a8413583ff094205543b480c110e60f2c12080f902ae1cf40568147015e16dc20e85330d5e1ac42b683fd06ce07cc43684b5108102be22a82bd09a2055c39e81510fe2051c06184b1108221b40f9841b06ce10da036c155012a1da4060887301f2054c3da81570e7a05443f88147056a112c07681fd07960904135806d025e04b409482a50f261794074406d84d60ffc1b881fd0796090421b84390256049c10f80af022a01b207cc0ad115903b626486a0812b0544089827f01f202541e588070183114415c8502812b054413f80f902ae1cac12f8113015a0ae40a38153056a02543ed801903f208f411b85b7026620142a38371049609ec3f48257100e11840768571016603042c587e709520f1403440ed847a07e400c815102a60ad415e805500ae045415780ed03a2168c0ac85a100d1092e11e81f900320a941258793088104ce0ab81510e56051c22a82bd09a212c40618803014a1f941b3813304fa229c2864237822608f40ab815101f21cac0fc801904be051c22a82bd0a820a0412583fd054a04543588793016610cc1b88533100a1284268409582a209fc07c8113012a08dc12087e9100e095e228873a812b095c04a413b856a112c26440c388aa0af425984d0812b09fc07c82bf02ae054439580ad028e054c15a845508960af404a81f303fa1f9440284d10a22128425a84b30ff6200c2db836f08321324299813b0bd9025613f80f9057e055c0a8872b04be044c22881470bd20a9413487930a161fec04a8507100d025613f80f902a2044c0ab872b028e0afc12f85e904d20a943c9850b0ff6144440283fd0d4a0ad422584c904fe097c07c80ad02a2054c15a82bd02762024061851d09b212543f38095055d144622a82bd08e22e92285c01b06de14260768441822a02ca15fc1510a8e151440281e9100d09fe0a982b5089609fc26487d0849700640fc824b01d909fe0a881530f1609fc0898261057e1f3c12083cb0a86054c0ab872102a21e2c0568443028e115415e82ad12b614542db841d088211745d287cd03fa130c2f9444182a2054c3c5841d0a86055c390814708821f340fe837107fa10dc348851909f911060a881530f1610742a181570e42051c22a82bd09a2128429986ab0d5e1ac432083fd09fa07cc28c87a90ada12d41b387ca857f044c22882b90a0a02b44ad815302ae1c840a884410f9a124c24a82bf0f3e112445e801b00321f0423987968893055c22a844b02aa1124239831d172600da224c157056a0af40aa803f007206a42b4444182a6055c390815503d211b43cb839b807e006445e41f588860ab428a40ad88860ab428a80ac83db05440a987f501f61ee20a7c15102a611020a1c15102a605543a980fb0eb103a6057811501d104ee07c83ff1011044e0a8815302aa1d6c07c8756815b112c15a84c902ae05440a3815308aa0af40aa85b70a82112428587f10e7a21d43da8769083a0ffc09d811303ea07f40fc81f3028621c440a839b0f422e942378471096a21cc434886d0796006c1b780870ac6053c2b581150159044e0a987b508960ad4264887507fe09ac0a887f1083a0a240aa876902ae1cf42a0814708aa0af40f682a507fa1ac434885350a2221c45d2845d022621cc236886906de0f2421b411382a61ed422582b5099221d41ff850902a21fc420e81550ed2055c39e86f50a82051c27383cb10de15b427e836f06ce145c434811310da0bd44974511828e0ff433a81550ed2055c39e845105720dc41de843708ba0f2c282887283db05443f8841d02aa1da40ab873d0a82114415c8147047a090440a887303d221c41b8850508ba11cc08b88690ce60f242b641e988aa0af42378ba48277112c15a84c902a2054c2db84490a161ed443a826b0fe2107414481570e7a150422a82bd0942134443884a703fa0dc41cd81550ed2055c39e81510fe2051c15e82ad03d207b4041813b10aa05ec40a8019047a1436058856b0a6d04ee06782370b5a04ea224c15102a6144428684488a1705440a9850b088311043fb4863856a0af40e4486187561a5242fc1bb02b5197e025865e8ce30b1c180867086eb0bec1ba82fc891f123c27242df801a0b7a42dc31305f521660028bb4885f10bc28a4857890e116a429c3910711214623f8686909f16442df484d80122da2425c2c50d112126325832317411936164864c8ebb0c4423c423b83a608ea16cc3af05b11cb6396801b0eb9211e240845a85b3121416c42cd8a2e0b32125c2690bd103165b68b6f05a203140ae42438496090c0c04845858a157a21ec3e50291105e12d82c2839f0c5417c41cb83960acc0e7403d807a00dc1e7838308ad0ef60fe8371022d03ae12083cb01d6105c05843b9877a10f41dc4843810a0a1409d4773858a2bba1aec3d5079a0bea0e3c43b088e0d720e2c1c5038e0b0a037c2f500de204c203852489ab13543b98ba490730be417e83cf065113fe1e884fe906715cc01142338466060a408c3ad070d20360cb800b0eda) (ReplayFast.packedGroup 6 0xe44180828385a21824140c3ad05e103ce1158182807703c407983db0075097e0e781a102fe060407c825e84ff1d34168427d82be127c2c785bc84f7122434342418a2e1394120867c84f30b1440e426b890e070a134c28b04c1098e33e8644845b08b4398818084c30a340c14145852e051212fc2f504be0bd423e8377096a134212fc20508f9095e2ca84e284972db406042418b86195211ec1d7103d08e612c8b4c846f13ec26f421f86060b420e8c1d105f50846162845b025a181441041fd875604b20fac5c1107507ce27a84e28287050c0998a3c82870e3c0a141ed85a2182417841e98602033a0edc2c50b8e070c2b085c3035e056a0e8c3a50259072618a82fa831f061c4b74177874211141cf414f82ee053c16986070c06170c2ca848f02bd053e248848d02be053c2724177858a2dc40e1884b0b2a170c272849902bd05ce28b849e82c30eb4338414f8b2a16fa0a3c35b09c5050e1cb8a02827712242418a4682670e3c1c88a06825f11fc424412d8592190a095c2c50d3d04a61458416824f11fc17541178912098a089c2c700050416004818e820706fc1ee4101853610ba07fc2c70ee503f6308880c81f30f4439d40ed870a0842074c28f0981033e1c780c38eea0eac30540c1860e0b42059c379017502c613c8409099102be1f9843b07e102b61c9864c814b0ec417840958c962d6432f406d8a5613ca034c4810599005e0a88153021a23fc22882b902ae05440a38153056a112c0aa80ad00da005c08180ff0e9e1c4c034878d0a8e07f41b88095014a12840fa85b70502132429987910d5a1a9c1fb866b0a72045c1e5845d0a0a1e3a052c15300da005c081815101fe02943be844b056a13243c8826107ee02540ab871300d21e341b881fd0a8e05543a780ad028e115415e80af0a76158c34e856b0a3e124c24a8783055e0cf40e4805502c202cc00c8776814b110c1568523014902be0a9815102aa1d3c1e580c10f1d02960368017020605440aa815301fe1d3c11c844b056a13243c8826107ee02540ab871300d21e341b881fd0a8e1b3405681470b6e0a044ad895f054a10dc24584dd0b5e0f0c32183e6812b01b40a9815108860ab420985b70a46054c036801701fe040c0a882b50896025413084c90f21025600b806d020603fc0a88153082616dc2088785096e1dec13e84a102aa1d3c207878901821e3c12081570e2601a43c6837103fa1b3408280ad028e2e6422f878105ea24cc5b182ec80d301b400b80ff020605440a98455057a13440348413082216dc258878480d301b400b810301fe02bc052815102a6115415e8ba502761e4413083f70a8611740ab871302aa1d3c05684510572051c2b6853d0d4617542d2851d00d21e0400d830b05960254281878e812b05440a984510896135c1d1878680d305440a98455057a2e9409d879108ba055c38981550e9e0ae415a80950a221e3c3bb84d9003207e403483c50ef902be0a8815502a61d3c1e483cb0f0202543c740a5802e0544036810301fe054c22a82bd09a204ec3c882610a8612840ab871302aa1d3c056814708660d9c1b787850f02029425a80950b6e1dec3c7828103e609042f9401780da02b40ab8151028e054c15a845508960af40a180170efe1c9c07c80c103da0904057843306e20d9c3f987ef09a2029425a84c9094216dc3f1814f050e07cc13585f2815f01b40a180c103da0f2c12080f902a2054c00b877f07f2055c39380ad028e115415e81f50b6e104c2b684390d5e087c5df80b109a21284299829f0a1602bc3f680190a221f62058c06d028603040f683cb028e05440a980170efe0fe407c81f50b6e104c2b686730d461abc07e81570e4e1b4c05682b508961fcc2af80c301621284299853109920a7427b851d029d030e25183bc816305440ab80170e4e01b40a181530efe03040f683cb01f20fe40a381f50b6e104c3f9856d015a0ad422584c902a2054c2db814f098e130c4ae40af977e087c28440a588aa0af425884d0812b115415e846d1749005e15a844b099202bc0ab815300da03ec38b80a50f6e0dc40fe8151002e16dc2a08095082a050c0568147029e0fdc4ad895d092a124c26187990f62255c05881ed04820f2c21b856d0a361a3c27e40b182ae054c38b8449117a006c00c87af08e61e52057c15702a601b407d8717014a1edc1b881fd02a2005c2db8541012a10540a180ad08a20ae40a382b50896128429986ad0d5e19ac08b845d0992053c1fb856d079614140f640a582a2054c00b85b70a8202540ab806d01f61c5c20a8143015a115415e815509a22e94250845d027614cc0a786ab0d5e1ac41fb895b0c8202940f681e908da0e6c3ca40a582ae054c38b814704820f2c27e856d0a360d9c1fe87b303e612d43d1401782ae054c03680fb0e2e02b40a88455057a005c3db84d1018612c43d180a5010a238a00bc09500da005c07480b10942055c0a980fb0e2e1e8c042837103fa151c3678101082a050c0a383cb015e15b429c85eb0ce6159c0ed811710861184067817681d3110c1568522802f01b422182ad0a46055c0a980fb0e2e10540a184a1096e1ecc04380af002e02c606081ec802f0f2c00b40af82a60ad422583f709921eea00bc15702a61c5c1b881fd0a8e11440a384550ada14e421c86730c3a087c08b834b0162)))) (q (q (q (ReplayFast.packedGroup 6 0x1e2234c5e703590cde2e0885e826b002c09a401788aa112c19b8016867307542ed865e855b05d40da80590427017438641b582ae054c0aa81750ea2016c385415182a206d20bac15302aa1d540ab81550ebe015c387415182ae05440a981750f06015c394417582ae05440a9805d00b61c4a00bc15702a605d400b85a1119106de1d78510802f166c00b41b582ae05440a987df0ef20164392401782ea005c4928489008e15645ac81b5037e247a0bac01702ae05440ba8047056a0ab410988d900a6027c0e981b70bc20ca60238844857b055c0a987431062015c3e14213855a05d400b821303a607541f7845108aa24440bf8185057a241c308876d116a24f419483070a910af602381bb0e72217a156c4891299084e02382c516b505d60ab815307de01f4465401784aa15ac00b4137875a1442085c06311ed01e61f7807881132d840ba40638ad6005c12a815102aa1974044804101ba089c031804f1222236433c85cd0b92157c5ac8459171d018e03188ca8113054403183ef02aa001c06f83a502ae054c4658937002201f448c846911d1018e2b58063056a05440a9857a80c7018c10983ef02ae0af415688d9120e19740dd81e71222075409b85c5116a24f4006831d0b45018e10983ef02ae0af4156865d03ce018c46c8911116a241c0ea813680c723640aa815101be15ac15e82ad0cba079c225845500aa0ce410983ef0886054c044835905ea168c002810b11fe23a448c89371282241c1c88062842705440a9856b0426042c15a421387de15ac00b815102aa001406e821302dd04de05581bb0e5d022e38f873500ba1d1a044c15702a2054c04581370112208c02b87a48113021404487fc8b47055c0aa80388a93055c0a985490f7e1cfc02b882e8b430fbc03e459b858a24622b6c1d50b8d022e0ab81510ada166c2d0805d0e4a022c39745a182ae05440a9871501161c4a2cdc15102a6016c04380590ef115b62c580590ad9162e0ab81530e66017438d4581888605440a9844b056a0fb42bdc053021515c645a80e711d115b60a881530f4e02143c243ef8ada0ad622182b508960ab41f7456d90c60ad415e826503990fbe12e83ef002d15ae221844b07d915a60ea85c4803f007c388438b81820e2c3224031849e00c21cec4070739159e0ca818087f30e4c1fc4209884a0eda0d1c0130346082401f4557830208040c1419b833607740bf4553841a02fa29dc2a9054e0892259caa709662c221f5c53b0b3e0faa101c29104050826104816a8a8f011c2aa45418592157a29fc1dd0c6d08ce0f18232893f0cb424f45398462060229bcaa315e20f9457e4535953e2b541f28ac88a67004c0b641498292035a298c3b9076e0f3c17c4141813e050405140c5846205f2012c0c50049147e14882050585100620083cd083e115a28ec2e305c20f343cd451b837a17120b9c32d02e5134600784d088db120c2364519858e157a288c2c90c4d130624484c080ef122403b450d801a1862285c0090ca514261ef811089ab083c26a43f7871e0fda18ac1a9062a11ea283c3810f4114161c083cf064113f60d0818082931664311814889f706a4277c00b02d9139608983ab0b650d0624381bb0681138e278814d85fe13d423d414b8296053406444d182da05bc0ca81c4899311ec10784d08917120c24544c787560e1a260c04d0cd912ce1f28b12895f121c2448b2e817b083405e44ad884e13ba254c52b022d128e0ea8a3a86131214184435f890a0d7a24fc0470bb9035607380d48923011c4d6448f808e2792246c4891641122e2448b2884ff0e3c13f44818cd212ba23ec605018111ce1c883f288db075c0de804d036501de02680768697120c2af834a84770d0c11d44698656174222ec59b01ad0d7e5b8835f00d9092e162824b10a103de30880f683ff0e3c1f940f78ee214840cb80f7030205b40ff829104860b0a224c355039d11063b6819902da1ffc0b54437848600b2219c35503ca12f2217c2c510ad10a61a184ac883b120c585412b860e04aa20dcb1909060c9220cc47f1741105e0de81b28197039c065441386a60d3c22b43f7858a0fda1ffc4850a7d0b4e02389c880c70704022c045065a045403182d287ef000c1fb425f84be0722185c39506aa07943d6861307fe0c2c21443ff872a0d540f287ad0c2610a401982f887f3175c1b243f78c56181c13f43f18c0a18a413f41d187220b140e883f087e70ebc09641d185fe07421c4c39307110fc61c8881c87cf0e4409643dd871e04b21e5c3010501018e2c08062828310b40a043c9871e20421e2c1c1175d07ce2c481f287870e441c78a7685db0e4417643bd84162e921d1c391071e26f21d0c39310210e7e180829e87370cb439b4293871e0a4a1c2c2c70096157a1bbc4c30316173c234437188fe15821b7c397043a053a1adc55702b90d2e0de85fa864f012c2b0430b841a0b9a176c38f14e90bae28b87d285cf05fc0c1824503590b46168847f090a2b7a168cadd09022b8215fc21d07260afa166c61510750afe065884f10750ae6181867a855f0a0c56042a58b8620ea14fc39105a10a0e181839105050a761cb8b3e80770e3c1c88a6a806f00ec01b4241872e0874120420384060b0a14dc391031a039c18380c10af60092147c305031a1c62145c55301810a261c9812c850f) (ReplayFast.packedGroup 6 0x1bf40e78b8d05f20d641a786c305ca006c12986ca80630b241628467058e2c240d6831105f20b1423382c705922c240d68311017a073c128812108de133458f89911632061421281df096212d4037815108c21b0c56489e300621b0427481c10b760de4573425185920b1423382c7161206b45bc82510ccd0ace1648b1f1632127c59041ad858e0b2458482c508ce06b41898b1f162e2c645908b1d09fe145c27b870909561024262840b05660ac423441ad85922c7c58b82c508ce2c645908b1d09fe145c27b8709095610242628525056206b224fcb1b095a130c295870680630b245458a630062127a0d6c40b098a0b7c15981ac88c72e943ea820f02fd118616284670022003424e445f8592075c5734417882e1c0c37c84630dcd105e20b86dd08be1b9220bc46508c21bda172c311082d0b8e16482c71611046e172811b05c505e60eb8178893f039c359449d8592278c4c880ab1459126e096866500fd0c7e1d7821d07261f1c34a41af8b8e1a1c0d7831e88e311c426a4103865a040a1b1cb7f0c490aae25c83630a2a12f415587c882f308a40bc85cb09e501161cb8044890b0e5c42541038cb6040a23fc1bb008e170c2b285f886170c2c124c311017903e607c824907b20bea23ac4130e9217c202ec2e3073a0b8202dc05d0e3a016c3e2405d80ae01743a2428185021994408446785922bc222bc3b10ce10e161c2825c828f0e3c0a385ee88ab1094050445180060bfc303852c85330e4c14c444b80821502221c1890ad910be083842e887b0eac12e8629087910161d5838387260502146c10708b509ce10787c8849b150c2a284de80a306ec02840bf851a09ca016c24d0059029e02980a6805300a41c180be81730dfc05c40898096075404442a7808e1582080c1010212044420282a6825f04bc07841278302060c0c281d3024d10fe12c84c11056144a213c427087e20d426e883c887f136c26c8836884f20a441384d7104901ce22283d3020a01ca127c83b0c2a1a52097c24f0fc1049e09785ff024d0e262448afc859b0b341c44423970a16440654417899211d21b2c4f7094a0d921a4c047069101c60268070821b09140864117809a045a031c43f00c50a2e162828a85a7120c169431b801a0c6a07bc00b01ed02f61aa82f880670e0c01980bc81c308c407042cf858a127a0a0c2c9059d02ee02389ba807b05040dd81bd136500e601c808707a602ec05c820d00790d860dd8360880306f44eb436d8d36097218dc31b0a4a0f5c01c431d841a027a0a0c9ab037e286a09ac4c305fe15bc3728126820f1814314827e80e3130412c8106807f025c040831d026a13ec0d48071007e09343de404f809e02d40a042258462155c112807886c320645a7840085a7012c20b42098622082215ac2b5149e2a1c1c88a9a856b007c52683971509007e1c9838f149100761b680a48033006400f87408033007400c876a854b004c0ba4299843a19140c482a50cf90546008815084db0c0433d426185921a1a12ec2c708b506460c8864484130bec17c81df856a091a0a2c2fb04120be204ec42d013a0512063c26d06c209c406341b584ba08520b3c5730b2d043611a819300f103fe22081d30532043412a81b5096e077c03c826104b609bc169817b0a9a04e40b382fd001e03fa169c1b5021a0a6422081df00f209bc130816f088204340da81df04c20a6403c826f067e096c32384b704aa074c009800f0a2a10fc41c80ff81fe122c1698b5a836b0a64287410d8532143c14c844103be01e411184b7020214542138423021a05ec10a410d8882077c03c82fd044606d40e981690a6606e413b810d091603fc5a982d3809a0b4a220c22b0acd10de242845a87b30f64281442b85921552123c425048d073e00681c901021aa40e783cd080e109415a8086859f15741c34201865a0b3a0f3c20103ce0aa40d5441389ee14ba200c1d710590fbe10680b687870be417d837300dd0eee04f8359014d0de6118818286c70a6428a427384e601e2153c42307d90a5e107847109a509b642c8bb0844b060c14b82a70486060406e80e307a608940cb80f484c309b4146807882a705bc0b6821504c2054a148c4c308fe1a6424e858f0cad005e009817f030214cc0b58291002d01fe163807f0ee90d661bc8552869306ec41f41078bc216a4083429d86b20d241e1829c86b32c04583839314bd0d2652f83c314e50c5e208836306910b0e09e80de857b011c4ec411784b2045a15ac373062e0b82156c42505c20dcc123415185c20ccc0a84017802e10da101c0170405091e00b851c8427005c28f41c5802e10020dac01709a105d600b844082af005c2094155802e0712094c017025100f600b803c8237005c08d406f802e01ba0a9c0170d0500b600b802c82a3005c25d410b802e126a068c0170855022e00b8466810f005c22b4079802e0b0a031c053027e203a02cc0df048e03d200bc2b5002e054c0ab80790896016422a833c80b3160446c88cb02aa16040318451088611541f7835902a2016404383bb021605440ba80d102ae054c04541559196055400b81570a1a22d400b83ef055a05540ab850d021602ac2b8817582ae05540ba821303690ab60aa801702ae14342c088bf1162042c0ab815507de235407382ac80b3054c15e858b00b601643ce40798022)) (q (ReplayFast.packedGroup 6 0x1ec0c08ae680c30b2458b899100c206f458c4061806a000422c83630365017e02f82c9058a119c1638b09006a015c00084591632018458b806f10260bfc189899100ea2b9c0b883770b922c6c5ac83950366006c0dc813880eb015c162846700c2023416482c71612005c21980b080df0b2402f8061162e2c641628467058e2c2401a800108b22b240de851b03662b9c2ec830b16de2c6c31280750b6a2642030c2c9058a119c1638b0900ae0c443918813002202145bf808e80bf0b241628467058e2c2402b8a2d00be16d44c88b1900c22c5c18887231026004423081cb035a1ada030c2c9058a119c01a845902a201bc5648139002e06e419c8ae680bf0b241628467058e2c2400d80870cee0c3431682c9058e2c241628467003619dc58b885b1322021c17f8185145a00d405c8b1900c20bf41a180af00de127402f8ac880df0b4c5bf863280c3015c16482c716120b14233801b0cee216c0c28a2d006a116457381e706720184378405f858a119c02b85e705922c641638b09003619dc043830f05fe0bf4037819506a2078c04581550812017a05cc2c901632c6c03ac2c9058e2c241628467003619dc58b808705fe061401a8459163201d434c865705fa0c8c21440af806a160c15d408785920b1c0438b08811f0b241638b09058a119c02b831110262e345318ac913c62c641e28b1c811b1d944094085806a00041648459035a06ca030c4970de5017e02b805f00c2125424c86fe80c3015c38084970e0900d601a82e280bf015c37781bf0dd500d60ab80570d52055c03080350eba017c1648075162e26440a886e480eb0b240468b16806b006c03a81d303060bf402f84a1010a0d4c01a82950a4502362618b18806b0b240ab801b10b6264403a82fb03a6018402f803514c6070407383791515021603a81d30306006c17d82fd06ea055c1878085059228b2042c05f0942020c06d8033038e034404684a70d86021436b408d80c21afc04286d480c3018403ac45f00bd01860e98061003605fa030c5f700be128416482c7052e077a02fc2c505922bc417181d300ae018402f830f00ea02bc17d4075861e0d7416f405f811a074c02f82fb05fe0b2458d8395145a01d4037c2c910b6264417e817f01e60d440c280f514c6060c11382c906f2152c5458b1f0546039c03786c909ce1b2a046c0570d52074c00d817f00be023403080570592116404780af05ea2c6c58c8b2115ce264425f818b0a521b9436f86e30dc20754249849707ea0c5c208843f0c3e167c1f440af803605fc02f808d00ae0b2458c8ae71322062c37286df0926125c37486d901620b72047c05f011a0b24047830d05ea071408d8005163602bc25f80e9020101c60dd8070811f006c27f8416811b0b2458b408780360bea02cc05901c501860e9805f05922c6c1a682c900c228b4231807583aa2b9a030c2c9162e02f41aa83950d1a0c4c00d8991077a2c643b28151159206f436c405f80ae025c18882e110260044345867700361d740bf80ed05922c6c4c88ac915ce0d540c3849d0d69015e16482c71612015c0ab80750ced015e03a82c9058e2c240ab885b02ae0b2458b805f00c2021c19a8b19030a01d41648057145a0b1c584815705f60bf417f808b00660d0c1a8842d16361a6426186570d7e1b5419180850831021e164815716320cd44c88075058e2c2402b81510dca130c58d82fb05fa0d44045406182ae0b244c88b17022a015c5168ba50faa118c1078ae702a2075436d405f8592264458b805701721274030827300bd0186164808702ad017e02b80b900ea127435d8157048e0b5435c83bf05ae0bfc35f82c913c6264458b8a2d127224d41638b0906560b140008185004601842bb857903ee15fc2c3865900be11ac1fd826705fa0d0c085808d011e1af420a828501f60fa431a863107fa169c27c8398848f0b2403a82c703bf0bec584411580ea0b241638b0906e6045203ac2c9058e2c240ab8057003601d4199837d06fe1d742da8b1713221274043c1510d6901d60ab80750622021a0abc2c508cd04d60738a8880af077c1b982c505920b1c584846700ae021c17d40578592077c1638b0906aa2c6c162846706e60cac18783130622055c4c88b17066a103458c84cf13c6130c3688057030a054202bc4c305fe04d4148835900ae1afa0efc2c505920b1c58484670d16077c1bd807505f9077e162846705920b1c584868b05ee0b2458b82c508ce0b1c584807506fa0d34159411586f60bda038c11500e1070636386cb094e1b120c6c00d000d01d603a82e282a306340c58ac9002e2b9a03ac151010e0bd400d82c900ea2c5c0e082ab0565070623187650381054619a82c9163e2c645908b1709562c7427f8150810f021c16d824703bd07061648ac916322c5c57389e3031207040e586d8810f021c0efc2f905c5021e1648b1916421494564842500362c7428b81df010e12ac1e883190dd21bec3848465162d077e19582c908b20cd44f181c104fa087453141bf89261bb20d6c1ad13e606ec56b41ad837e1002039c00d079e0f340394111825204420b3ca931332039c53541518a2e13dc384406f81aa059c38c40318d0a167406a401b858a0b241638b211612119c0d681cf132200c458d8b1f095a14ac00d806f02430044104406f893a0fbc361401b8622) (ReplayFast.packedGroup 6 0x295456983ab07220bcc0118343068e011c50c80b513a9009e09e80dd01c603bc0138455076900ae01580dc85b702a45608ac905670b6c4c3830305e218345bd82b3070d0b6e1d58ad2804315d42cc81d30041051618182c4815302a456740d3846204f4160822d0ff102a601180a78096011c0a28a1880430d0c05380a3024a02a406982e900410b5e055858501f10b5602389d485a7070c4ea4123808e048a061c3010722030a164cac314ae0e7c56c42c786020b161c88278828b2e344ea40d981aa2d6411c40a1891a006a04dc1c3137100e6006831310b60be42128145089a00e2048c05302620bf4050813f0a6100e61e98445007101ce006831305f60be42128073000e0edc04d80910306036428642bb89122cca15cc3f105670e4452a40fb93362a5407d8a6c8563117407642ad857a006a155c53f00f10aa653780fb152d05e6295817880cf019c07442a7895e0a8e135801a836b0e5c0da4299808e27b20f4c1e9007d06ae12c81aa852f012c037429593de0a4624581c2828f09640a3428d87b211da142c0950c9e022213fc48b003509f623e80d0848b060c0bf8227030a071a03ac0fd00e9054e220815280af091402b4073889a01ca0d6c06f035902d605a813084f701ac4f34009801202d401b427380d62a3a135c04d007d099e029818c84c701ac57a4257831207120f1cb1b03c62c62028c04700a10956092850884a70da41f5425187220502123c60f0ca108f64ca836f133108ee09d801a846b121c0e140f5906603d2114c9dd02b62c0a107c96702b6268a104c48301d1078e236804d03c5056e0eb815a840f26bc1968a3882b7121c0ce403d807a056a035c48300d507de0dd8094806b27d401a8a3a8183121c06041ed890e075c0de41e9890e013400d41e78082000a0f1c06f0bc106d610e81b48237146408d41df83ba1a5a0e5c0bd086611c4309414f88fe053a0c5c303003905760a7818b0b8609540ae8217042907265b680da835f075c0c4803280d7036c5b7806a8357075c0d54001800206ba0e3c00108e906460008190838b000421a41c380020a9a0e0c001088506fe000827a8113000404441bd8002198a093c001024d06d6000842280a3000402841ad800210da0d5c0011701068e0008412833b00041a4418b80022d6a0b8c001108d055e000834082a300042a3414f800209aa0a6c00106bd051e0008b4a812b000404a412380020dc2034c00100d1046e0008856822b00042be410b80020bba080c0010c7103ee000863a81f300042aa40f580021542076c001170903a600081c281bf00045b840db80021a1a06ac0010c950346000845a819f000432440038002000a060c23d169e2dda05cc3ab0a2102c6006885b06260ab417c406f8002157a02ec2ff0a1500fe0378ab3007e0174553407f860a01fa02ecaa900ba02c40098098807f000455980b100ba00fc00b818503322aac558841305fe02ce1e1881281632a8c0008aa915662ac41c78b7116f602c42638aa6816300045548ab315621a1c5b681c30aca2dc42ca838f00ba00fc0588aab018219144c1821700161484323800703a606e402081b281630cfc07c852d05fe19ba04cc3ab093500c6018806c80bb2a7c556800115660174198806a80bb061402e8aaf000200fc3098a1700960d2a02ec05d1569025e000817f0302074c11383ff0c2e0d7a040c001064d01961d5862e80bf06140bf818103a6089c091405d80022aa401f864b064601741d283ab154e05fc11d82fc80bb000401f87eb06bd00fe05c80b11566017c5508aa900ba29e41d7822914a200fc55583f9156100fe04b8081007e101c1ce844d0679017602f80b9016200345548ab3000e01045588a51072601742728aa680bb003418986930d5201741d9831b07ae0bdc03281a301be026405940b9953e02e45558ab315422aa45288299156102e60588aa91566017c04081cf071a2a9c263862b00be00340038041022502c655980b1156202e4555805f0026001c02080cf0a66174c10381ab05520ac412281b4819f0004554821714a20e4c0018262817302e4553805f0026294455484050197010400340b980c2017a058caa113062acc5548a9f030e29445588393043a20ec127835b0b7e13ac12b408b875e08a406a8b950fad017e559808b15462aa4558805f01622aac05c81e9154d02e655180011552002c003804115621144554800b000e01041c78681028102c65548ab1071e2acc27d81a9042e08840588aa7075607b40a6814681630724333831480bf2a7c02f8aa2815f0004146408f819616442c986030c4209fa045c98315662a8c5548ab101162a9c5518ab5091200041468aa8811b0004196868881170c0c0674087870211da042c23106ad01ee0008601057101d60cc84770a0a19ba02fc05f156101be2448ab480c3004c104405f94a20e5c10e814f1559015e03c819d046900d60dd8568806700042e34023890e006e2b0800180ae0b1416482c71612119c02f806f00c22b244098001003600cc1ca80b080030b241628467058e2c2402b806f00c22b24409831313220bfc58b805f015200d40008459027205440dc802303662d642bb406f80be0b1423382c9058e2c2402b83110e46025c043801101da1d72030c2c9058a119c1638b09006a2c5c030831310b6021c58c85b90a36))) (q (q (ReplayFast.packedGroup 6 0x1dc0c285df059a0d145988309165500765978b35003a2a5c23983af15fa2e340398024803b08c400e40218012008c0e58021095e00ac5368a6914de292c1d7802714ba0f745354027971a26e4023806f033a1a140e9861b00d900860048023039612bc0e5802f004201cc12f884d004e2bdc2398b2c804f009c0a789ec804f029c23980c2804300bc0158027025e0084027803900ae0ebc01883e715ed015e0738afb07220a6c59281df02ee2cc4083821d057e17040af8761030a06c4121818102521d9a018c0e7075e00c423982270302061415f8af8809f266c239898a807300e41d78141035a0e4457b403995f606d45984021805e00ac0138b8d0042006c0738047053227a41d78031044e06040c282bf13d500864cb896500422662017c02b152200bc4e18b8d03a22a0a017c02b00422a4a013ca97166a0ebc2398afd171a099c012c9ef133a011c0ce88010551008e00481cb002b000c5674009801200545844021843a055a00ac01500122b1c53087ad0462184c0c28b1115120ebc1278b0e802b002400a8021007e12cc12c8b0d02162c42010c009004e298420e8b1115120fcc1c98b0e802b2c4c004c009002a1234151401d830606040e9818502b90056004826b002a00840f287ad0c2600fc118822f030a0074027802309120f9421e8a6d00e227b2011c9ef0a320cda00ec7ad0462184c0c28227003a03ec1d68a94803b00741f2813704e5008600482a6803b29bc2028b32802b002413580230a6a1eb41188137017229fa004c009003a066c0f281f100a606343d6802f002a12345458af1163e115c58b4015845e089c02f801500b212240e189db13720a1c4f2401d8012184c0c2809f01a600742468021004a2644578818b163d00965268981150a097418180db0af20092010c0d30f5a089c5c68a6313222a2c58f89e301ce0ec40238100803b002404f805300721eb411780d3044e07940798613014602d4244801d03be0164010403981a61eb40f280f30c262e34010c18504e60eb4010804704f50086113805301f600e41588129024a0c72004c4af0012009c0108053031a2c6c5908a8b15e22c7c1d8814d0ce2089c27e8b168043009c00484af013e298c4c88a8b163e00844f18b8d03162bc2010c0e700a6011c0a8819d00420ada004c009095e027c029802700fa063402f83ad00ae029c0b08a5d01870c7c57c40a795e611cc532407d895e01f400ec0a3075a015c0538161003a0c144c540a795e62994141899280fb12bc5c6807d075a029c023896513ca02a6182836c814f10ac2ba811b14d22c8c147899680fb2a4411a89c280bf2a345258a9501862a0a02bcb250ce22bea013c05301a608c40138bb0805f04f4116817f005e060a00acb27166a2bf40618a6e8013027c02f83b900be014c00a818d03e2068427e81d3044e08ac00484af00ae0eb40ce80dd13dd015e0538a90802b12bc029805f03be02a405a805703a60784051819d01de089c0c0819f000e01e400a825b023a0854087810904ea04fc049807d08060fb2077c3ad025e037402c81810ec606140bb816710ba093c1c78a5c80b308ac094805900f103764f6814d13d1028e54a8a4b12fe2a0c1d580dc80af060c0bf80f3044e04a41178057030a028c07a8059823a043c08483df024a0162054c05f03be014c5c680a3044e060c0c081d3030a03ba051c0a901f2074c05183ad033a04444f640f9830605fc0798129030a03d41d680f90532011c088c9e912ca00c44dc40f9807203ea07aca9514962a4c1d5824e81df028c1d6819d1372093c4f540b5933a2a5c57e828314dd02a64ce89ef152e29bc0738047075a0402051c19d1385027e56480230c261eb40f282310152028c04f848904c2037c5b68b7b0592131c52a83911581028e0298b8d04ce0b54173820d01460d0c11f8a7c81531eb411881e503e2122c05a801a813f29645628adb050e2a02017c053027a044404f80a9005e0b0a05ac2d514aa29f44c38b8d055d02961d884e30149029e24380df01d22dec053847f136d02ae1468478814f029c1d0881103860e444ef40a7856a07f423f89c680bf08c427e80d280b30eb40a44049887611141da8058800712840014039875e0ac412a81b680072b2400182d101022862001c00300722b5455d826b035600fa001c03905a22b5400180cd00922b4c1d78178809303bc5c689d302462af2001cad314fa03d407c803915aa14ac1688267171a02d41a18abb014e075c00184808087096416c402b9762034c118813d0056060201cc1310072286456a803f0a6a01240ec825909522b4a01cc13101ea0b440f48a1915aa295453e8ad3009614ac1d7803904a22b0201cca1900962b4c2fa89d50072010c0a88987068610c4055805e83d308c41bc81eb04d214ec10a413181ea04c456a8ad3007e14d412c852b022e0b640e9837914f904c652a80f915a6099c5c680d313aa29f402383af02820e4c56840439432261c4ea81d9008503e6560842f15a103d60118ac681df03bc53d83f3157d017e07c81ef05f21a2c17f8acb00be03d2077ca5307222ae2046c38f0119038e14f8a5481bb0c0c1c8863c816b07ec09880631016111c1f680c68087010c16b40a9883e0fb422283b480472b3c564802301522b0453e8487075a0f74568402395920b6c0548ac103d2) (ReplayFast.packedGroup 6 0x149c17d403f842602aa01ec48b064900e65158a09148609b45134015802a25b201ac48b019d00ce24581fc804b122c06d401989160342000c48b000100561818305144500462458670801b065c277400980321cb440b4001802a0004004801101020344012800d08960a82006c00d12dd009602c83248023002400d804b1459002600a8001001200344268083047a01c2004c009000200441088391013500460368325000100360c381da8003002400a800d00020dac15140018022006c0008187131500460588039003602040c78000801b002400a8011038600944ed81c3001a073c03180e90b8600cc0c481c10079003600680cb17620c4c05e81cf006a06ec12b815b00ce2adc12c8b44806b03a42b2803f13d208e44f74033810226c2012c0a1030e03a400085e28023002400a8025002200cc1b5803500de2c1458180d9154900d601280b1035e2c0a019c025045200940e78035006601740fb8a36806b00340e78bb100da00fc0218035162d010e0dd89e2806b0624060855b04b22d02008c009002a00940088073037a010a019c189006a0d840244011801200540128011160607b44c64011801200540198051002204845d88055007d0146107818703da07144fa4033802a00cc0088bb103c600fa019c189006607b412b89f48067259c4d1804703ae030a012c02501622bc2012c0250086061c03580af0065010e0408970804b009401c898d030e010a012c051004a015c02e81bb012a01be0e78b1680bb27740e789f080af062412b804880a30094037818700a2012604489ae804b02f401284490626277412b8afe804b01240c38025038a277412489f0804b061c12b8024809326344b3824904ae267a00ac04900c60052024c04900c6009c00480bd05fe015c031802701c62b0401cc01101dd002600480a3007202e40688605064a00040458b0f161206140c3852d00ba263a061c1bb0bf902e607383248147018c01c8ac68117012c514406f92e207dc4b340559672051c59e4039801200e40688605011600ec10f806f009601c402a83910185022e04d80d10c52006c1c88047098e27b201cc00900722c845318b1904822c72038c0a312ed00e6031800915922b340318ad1011a0e3c05c8a548013002401c8aef070a287a01cc0090072020451440398012113c0258059145a004401c404980c62b22004c00900922bbc069884d1316061c1314049819200260728b8d0011009603589f2801300241338025096629844f0803f00e22c4a004c09b01da006c14c826b008e259400481870116270a004c13d0092031c00483ec81cb2e34071c06305a503260318ac0813f027c4cf40af83aa28e2056c1a502d6082c05540a3909a2802050c1c312c9027e59d80f514e1025e0a18207109501de02680471395018e03b8063001e02845b4803b091603a43268115146a0f94132803e80ef018c05080f307122be452e800f015a034429b8bb1052e287a031c07700c6025c15d832480ef028404b8077052a1224057409781e602d203bc0a100ee003c04b803b013e298453580a301a2181413c829305fe0c0c532897703520a142858a00813f028403b80970076038c20e8b0f124e24a4589805507ba2e0c04f80df01d209e41d2840f07820f941f084b30b22165408a82ff06d228a42b184390b5616c419782eb0436046406480e5020a0b0c09a898e81c7025c05080770076015424580c3817207f459840b98172253c4a5832507ba2e0c13c884b009a0ea41d383f504a502e6244809f037e0f745c181fd04f2164c2c483a9074e0f841b483010296093429e85630c8216ac19782eb0a2e086411b409781e602841c48aef14ba2be41c981fd15f501de04b80770172028c192407780ee0aec0718b0e80ef028404b803b00ee27bc1678b2880ef122424281bf0c9a04b413c85930b120f8c1f083690782052c12685630b56006c02389e101860cbc03d82eb00ee259204bc0f30712025c2278aee8143028400780fb009609ac5d88a2c81f703cc20d8af081f308840d340f5962a01ec57f40f38026032c13f40ef97620a8a076c06d0035028603680a081cf011c4f040e380c6113a06eca23144a138451340d3812e113a061c9b9058e279205cc047137102d61c480970035029e1d189e281471224537409f837e0e5c1e340998392080204bc04713b5025604a8a2080fb011c0894077842e13ea039c1d7094501b602389e280c7011c4f5405f819e037c5bd8b5d0501016602584908007000c0184027804e286202bc0d10c0a038a027c25d0762091a018c0311432009c018c04f145a00c4027804b0835013e0178a33009e00bc018813b026607f2027c031005e013c5148a0d046206040c28a31020e07d4500404f805e00c409d8a33075e0f74518404380d62c0201cc099146500c60178a1f047601040038011092100be025827e8057278420e81c2804f2e6c040402584d6113a011cb1b163e2c7458b8487038d00861d583ad138d00760c285388013108403140038012072c00e8b1b001200740018b21163e025c0c2806b1631007600481cb004200fc00e8a6d14d229bc29583e5022e010c0e98379149500760048021004600fc0e584af04d600741f2825900e2009401381b713da03b45c68b7b10a62bea013ca9502162a42012c25907ca0de411881d30302)) (q (ReplayFast.packedGroup 6 0x1c5c58005067e00ac0058301004a00c45b6801112c20e6c4be4011806a2d741488065137d002e015801900160e4405d85188017013c0198303134d00160028441045e088c1554005800a06640b4861300a10026027801300d500161188009044e2e2c002812502d20614008800b00590046008801900b20ca40534011806a1664008829101ae27ec1d789f080232a7415a8a990066017a002c0091716001c0b4816f02f600141dd400984620022005c1cb004600ec00940098012002c015800703722e2c00881630196005400b801b134a25e44d080451309006e58c832d02562c5a00bc03b002e0b3c14583f71685005e01d82cf13290056053801512ca0a2c1fb89f8802b259c14589f0802305fc0e9801100ee007a008c17f03a6072c02a80a7002201342a080168023273c4b189cd04962742005c00917160072004c441000e014c008826f04ee042409e80f103722e2c0bb8bb102c605fc0e9809d0126002c048805d023e0bb4004802880232e2c29f81cc801702740498091005600f45ac801b00820044010806c800f002c00a8006803b09fc01a8047009a123c03b8b5d07962702006c06100c600345788afb007e2dec52e8af9003a2184015400d801a00dc541400d8072014457881990c2600340258a5d15f601a457c40398882066419f8169045e088c01c8078803b05dc220804315f62be45798a5d0726015c27b8035009203fc448858d08620ebc2768365003a2a0a031c06300c101ae181802a80c32b24560806b00560184566406b85720062030c209004e01f44ea884d0565017e009802b80c200ac5c5808b04fd00be017800c806f08c419f402d8002003c01b802d131d00de01b802d13362664019839312ed00a6014802d00bd0186000806a805300040358001001e00dc4c7899b0106264c15281df067e05d45c5898b044e00a44bb403780022644007802d8006002c07c8197010a1dc401b8061005a05f2014c19907560b2c1c884c70c462d7421880a509e213d4337807500de0bfc01483db07aa114c3a5881b0ede0d9c0fc80ea80df03f433783210332021c337405580aa0102030c1dd03c201e2028c061033202ac28380510f41018603087dd0a0e19ba030c19500c100e60cc803880d7000c007406380c6003a034c3af0705019e1c8801280c31f7423b405f8002003a02ac56500a90176245809e80b7122c04c4059891609f202bc48b0489013e24582788093122c09640418916132a01fc48b01bd00f624580d48037122c0d9400f95ce006c0078aba8037122c00d8ae514b62bac1c981fd15d9006e52d803d15d6122c00d8ae914b60e4c024401b80362b8c52d83110cee0e9401f8aeb0726093c34a81850c4207cc23d403f94b600f610e8aea8063122c162400f8082003c5b480308037122c0278ae5007a00fc00d404f809e296a01ec03d1311015624580e8809f122c0e88ae6807f0af4025803e80930644576404189160ab201fc84d143900f6245814514b500c60178a1c803f211400bc48b0c7d0056020803c8027122c108400d802e28a400f80310026005451f83b1001a25c451c8a4102e200fc30781990c5e14cc5104015802e28a400f8013001a0eb40188a31002a0664299816d001e122c1d683dd016900562458a310062034409683dd0c1e0e3417882ff0a4a0052009c00d003e033400b8a29006211041118a31009208bc08680790072004c01f4039815a02ac10281648027122c1d68031007204b41ee8013009d012624580311462003400b8a29003e0124009833f007e0eb41ee8a1e80a31134281866e809f0e4c4ff4049806228c4006801f002e28a419f8039007f25c451b8a3f0916013a006c01f019a00c4220800b032e00341118037005a060201cc48b01be2dec1e4805f074227fa016c441040605fa00fc017145200c40168085141e28541d5801e805b122c00b8a29006200b4117803f04660cfc5188039019e28e451f8971146e28ec2c683050cfd00fe016822f009100b6245803f002e28a40188049067e28c401c8a3f12e228dc5018305015201ec0d183a51442061407081390a6600b40624039891600c406f80d101d22dec30280510072004c0f3800680a3122c1d5886112d202a450240498916005c5148031141e25ac50a8181033201fc508401f8916007a01fc48b002e28a41188a0f142a0eac00fca31051227f200bc031146a110407b8a310092085c1118017007e01441128a0f12d6282c50a801f07162842028ca3100a228fc4ba8a271412050c047403f83320cfc01f876c80a328c40288a3714460bb44b9808f140901462458a310322037c0a1829d0b2a145c06e4017891600c411184410166005c03082ff030a089402880d10af201540d189730e32281202ac9750e322822024c48b0062012400b818501660bfc5188055034628ca02ac031009201845174051891628540d18a108093122c02481b9006228c451a844100a208bc1188155143e015c02a89a9011a284a02ac48b00aa041c4da8a450cc205ca02bca311472081c0344055891607fa028c049006206040b18152809300c451880f7088205bc2e98169001e05dc0c98199016e14040248183042a09a405f8079084e0cec1388a1f0286016c4d64049891600c40cc8185044e01240a18211012d01262458a31144e071c51140438a9e) (ReplayFast.packedGroup 3 0x2003c0018159000e03cc0024007800a009c5c682d504fd0016031802f00c60184006800b000a060c0e98009000e0c1c0088013020600c45334013802200240038307171600c44dc4011800e002400287ad171600444fa812713e50046183818303a6040c58c4007801200143d680070022268c09389a08023001c009839112ed0026002833f000e00244cf806712f50026002833f00220bb40044011800a0cfc5c5829113e1002e0318061001a001419f8b8b000e00ac0058011133e27c402d8b36802300ac01a8b5d00220a44328827f13ee0e941d8807705822712008c29112cd002e006806100c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18040 : (runProg 6 (evenMask 217) (s18040,get4 s18040 0) p18040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s18040 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5284,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1232 96),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2375 112),Z3632⟩,⟨⟨Z299,Z5784,Z299,Z299⟩,⟨(R u32 Z1576 32),(R Z7319 u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u49 Z2686 49),Z3854⟩,⟨⟨Z633,(R (R Z6320 u37 37) u101 101),Z633,Z633⟩,⟨Z1821,(R (R Z7749 u105 105) u118 118),Z1821,Z1821⟩,(R (R Z3100 u122 122) u123 123),Z4615⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6772 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2073 112),Z3380,Z5063⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5417,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u89 Z1335 89),(R Z7130 u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2429 112),Z3697⟩,⟨⟨(R Z348 u67 67),Z5870,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1633 32),(R (R Z7415 u37 37) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2787,Z3877⟩,⟨⟨Z721,(R Z6552 u118 118),Z721,Z721⟩,⟨Z1866,(R (R (R (R Z7802 u37 37) u101 101) u105 105) u125 125),Z1866,Z1866⟩,Z3184,Z4763⟩,⟨⟨Z1025,(R (R Z6864 u105 105) u118 118),Z1025,Z1025⟩,(R (R (R Z2187 u74 74) u105 105) u122 122),Z3434,Z5101⟩⟩,⟨⟨⟨Z194,Z5537,Z194,Z194⟩,⟨(R u32 Z1432 32),(R (R Z7157 u105 105) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2475 112),Z3762⟩,⟨⟨Z471,Z6032,Z471,Z471⟩,⟨(R u96 Z1657 96),(R (R Z7523 u37 37) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2839 u115 115) u117 117),Z4039⟩,⟨⟨Z773,(R (R (R Z6610 u37 37) u101 101) u118 118),Z773,Z773⟩,⟨(R Z1976 u118 118),(R (R Z7829 u105 105) u125 125),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u48 (R u32 Z3274 32) 48),Z4861⟩,⟨⟨Z1114,Z6917,Z1114,Z1114⟩,(R u48 Z2247 48),Z3495,Z5152⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5703,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1523 32),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2646,Z3816⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6156,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7563 u125 125),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R (R Z2968 u50 50) u57 57),Z4283⟩,⟨⟨Z920,(R Z6714 u74 74),Z920,Z920⟩,(R Z2029 u101 101),Z3326,Z4984⟩,⟨⟨Z1191,(R (R Z7001 u37 37) u101 101),Z1191,Z1191⟩,Z2301,Z3524,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5305,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1241 96),(R (R Z7051 u74 74) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2386 112),Z3642⟩,⟨⟨Z310,Z5815,Z310,Z310⟩,⟨(R u32 Z1582 32),(R (R Z7362 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u49 (R u21 Z2699 21) 49),Z3860⟩,⟨⟨(R Z665 u73 73),(R (R Z6372 u37 37) u101 101),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1843,(R (R (R Z7769 u37 37) u101 101) u105 105),Z1843,Z1843⟩,Z3107,Z4723⟩,⟨⟨Z993,(R (R Z6810 u37 37) u101 101),Z993,Z993⟩,(R (R Z2108 u9 9) u57 57),Z3393,Z5067⟩⟩,⟨⟨⟨Z180,Z5441,Z180,Z180⟩,⟨Z1380,(R (R Z7137 u37 37) u101 101),Z1380,Z1380⟩,(R u112 Z2434 112),Z3704⟩,⟨⟨Z353,Z5930,Z353,Z353⟩,⟨(R u96 Z1644 96),(R (R (R Z7461 u37 37) u101 101) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2797,Z3881⟩,⟨⟨Z737,(R (R Z6571 u37 37) u101 101),Z737,Z737⟩,⟨Z1870,(R (R (R (R Z7811 u37 37) u101 101) u118 118) u125 125),Z1870,Z1870⟩,Z3211,Z4775⟩,⟨⟨Z1031,Z6885,Z1031,Z1031⟩,Z2200,Z3447,Z5110⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5582,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1446 96),(R Z7178 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2479 112),Z3767⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6062,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7539 u37 37) u101 101) u105 105),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2865,Z4111⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6624 u37 37) u101 101) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2001 u37 37),(R u112 (R u96 Z3300 96) 112),Z4875⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6938 u37 37) u101 101),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2260 48),Z3501,Z5164⟩⟩,⟨⟨⟨Z282,Z5712,Z282,Z282⟩,⟨(R u32 Z1534 32),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2651 u50 50) u51 51),Z3825⟩,⟨⟨Z588,(R (R (R Z6202 u37 37) u74 74) u101 101),Z588,Z588⟩,⟨Z1770,(R (R Z7606 u37 37) u101 101),Z1770,Z1770⟩,Z3006,Z4307⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6731 u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u48 Z2041 48),Z3333,Z5007⟩,⟨⟨(R Z1196 u85 85),(R (R Z7012 u37 37) u101 101),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2317 u37 37),Z3531,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1247 96),Z7062,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2403 48),Z3654⟩,⟨⟨Z330,Z5851,Z330,Z330⟩,⟨(R u96 Z1603 96),(R (R Z7373 u37 37) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2744,Z3864⟩,⟨⟨(R Z670 u73 73),(R (R Z6418 u37 37) u101 101),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1847,(R (R (R Z7774 u37 37) u101 101) u123 123),Z1847,Z1847⟩,Z3121,Z4744⟩,⟨⟨Z1015,(R (R (R Z6856 u37 37) u101 101) u105 105),Z1015,Z1015⟩,Z2145,Z3399,Z5071⟩⟩,⟨⟨⟨Z185,Z5473,Z185,Z185⟩,⟨(R u89 Z1400 89),(R (R (R Z7149 u37 37) u101 101) u122 122),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u48 Z2456 48),Z3737⟩,⟨⟨Z378,Z5958,Z378,Z378⟩,⟨(R u96 Z1648 96),(R (R (R Z7465 u37 37) u101 101) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2821,Z3886⟩,⟨⟨Z741,(R Z6592 u122 122),Z741,Z741⟩,⟨Z1950,(R (R (R (R Z7815 u37 37) u101 101) u122 122) u123 123),Z1950,Z1950⟩,Z3232,Z4803⟩,⟨⟨(R u21 Z1050 21),Z6895,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z2209,Z3458,Z5139⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5649,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1457 96),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2483 112),Z3774⟩,⟨⟨Z519,(R Z6084 u118 118),Z519,Z519⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7543 u37 37) u101 101) u122 122),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z2890 u118 118),Z4175⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6628 u37 37) u101 101) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2020,Z3317,Z4906⟩,⟨⟨(R Z1147 u118 118),Z6942,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2274 112),Z3510,Z5185⟩⟩,⟨⟨⟨Z289,Z5743,Z289,Z289⟩,⟨(R u96 Z1548 96),(R (R Z7272 u74 74) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2673,Z3830⟩,⟨⟨(R Z612 u74 74),(R (R Z6224 u74 74) u122 122),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z7741 u37 37) u101 101) u105 105),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z3023 u51 51) u57 57),Z4387⟩,⟨⟨Z936,(R Z6741 u105 105),Z936,Z936⟩,(R u48 Z2050 48),Z3341,Z5052⟩,⟨⟨(R Z1200 u85 85),(R Z7016 u105 105),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R (R (R Z2346 u101 101) u105 105) u125 125),Z3613,Z5263⟩⟩⟩,⟨⟨⟨⟨Z158,Z5389,Z158,Z158⟩,⟨Z1323,(R (R Z7087 u37 37) u101 101),Z1323,Z1323⟩,(R u48 Z2409 48),Z3672⟩,⟨⟨Z341,Z5862,Z341,Z341⟩,⟨(R u96 Z1607 96),(R Z7377 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2754,Z3870⟩,⟨⟨Z695,(R (R Z6538 u37 37) u101 101),Z695,Z695⟩,⟨Z1858,(R (R (R (R Z7798 u37 37) u101 101) u105 105) u118 118),Z1858,Z1858⟩,Z3175,Z4758⟩,⟨⟨Z1019,(R (R (R Z6860 u37 37) u101 101) u122 122),Z1019,Z1019⟩,Z2157,Z3424,Z5091⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5501,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1425 32),(R (R Z7153 u105 105) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2471 48),Z3758⟩,⟨⟨Z401,(R Z6012 u118 118),Z401,Z401⟩,⟨(R u96 Z1653 96),Z7491,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2834 u115 115) u117 117),Z4023⟩,⟨⟨Z747,(R (R (R Z6603 u37 37) u101 101) u105 105),Z747,Z747⟩,⟨(R Z1972 u101 101),(R Z7819 u105 105),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R (R Z3259 u123 123) u125 125),Z4817⟩,⟨⟨Z1095,(R (R (R Z6909 u37 37) u74 74) u101 101),Z1095,Z1095⟩,(R (R Z2239 u105 105) u123 123),Z3488,Z5145⟩⟩,⟨⟨⟨Z262,Z5679,Z262,Z262⟩,⟨(R u21 Z1486 21),(R (R Z7214 u74 74) u125 125),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u49 Z2500 49),Z3799⟩,⟨⟨Z548,(R (R Z6138 u37 37) u101 101),Z548,Z548⟩,⟨Z1753,(R Z7555 u123 123),Z1753,Z1753⟩,Z2959,Z4255⟩,⟨⟨Z883,(R (R Z6680 u118 118) u122 122),Z883,Z883⟩,(R Z2025 u101 101),Z3321,Z4926⟩,⟨⟨(R u21 Z1164 21),(R (R Z6963 u37 37) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2285 112),Z3517,Z5197⟩⟩,⟨⟨⟨Z294,Z5749,Z294,Z294⟩,⟨(R u96 Z1560 96),(R (R Z7299 u37 37) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2677 u114 114) u115 115),Z3847⟩,⟨⟨Z621,(R (R Z6264 u37 37) u101 101),Z621,Z621⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7745 u37 37) u101 101) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3067,Z4579⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6757 u74 74) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2065 112),Z3357,Z5058⟩,⟨⟨(R u32 Z1218 32),(R Z7024 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2352 48),Z3617,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5287,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1235 96),(R (R Z7046 u74 74) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2376 112),Z3637⟩,⟨⟨Z300,Z5788,Z300,Z300⟩,⟨(R u32 Z1578 32),(R (R Z7354 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u49 (R u21 Z2688 21) 49),Z3855⟩,⟨⟨Z634,Z6328,Z634,Z634⟩,⟨Z1822,(R Z7750 u105 105),Z1822,Z1822⟩,(R (R Z3101 u122 122) u123 123),Z4711⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6785 u37 37) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2074 112),Z3382,Z5064⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5422,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1338 89),Z7131,(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2430 112),Z3699⟩,⟨⟨(R Z349 u67 67),Z5871,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1636 32),(R (R Z7445 u37 37) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2789,Z3878⟩,⟨⟨(R Z723 u74 74),(R Z6560 u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1867,(R (R Z7804 u37 37) u101 101),Z1867,Z1867⟩,(R (R (R Z3205 u118 118) u122 122) u125 125),Z4767⟩,⟨⟨Z1027,(R Z6865 u105 105),Z1027,Z1027⟩,(R (R Z2188 u74 74) u122 122),Z3436,Z5104⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5540,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1440 96),(R Z7161 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2476 112),Z3763⟩,⟨⟨Z472,(R Z6036 u74 74),Z472,Z472⟩,⟨(R u96 Z1658 96),(R Z7529 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2841,Z4047⟩,⟨⟨Z774,(R (R (R Z6612 u37 37) u101 101) u118 118),Z774,Z774⟩,⟨Z1977,(R (R Z7834 u118 118) u122 122),Z1977,Z1977⟩,(R u48 (R u32 Z3280 32) 48),Z4868⟩,⟨⟨Z1121,(R (R Z6924 u37 37) u101 101),Z1121,Z1121⟩,(R u48 Z2249 48),Z3496,Z5157⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5704,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1531 32),(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2647,Z3820⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6166 u125 125),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7589 u37 37) u101 101),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z2970 u50 50) u57 57),Z4295⟩,⟨⟨Z921,Z6716,Z921,Z921⟩,(R u48 Z2032 48),Z3327,Z4996⟩,⟨⟨Z1192,(R (R (R Z7009 u37 37) u101 101) u105 105),Z1192,Z1192⟩,Z2307,Z3525,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5306,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1242 96),Z7058,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2388 112),Z3644⟩,⟨⟨Z320,Z5816,Z320,Z320⟩,⟨(R u96 Z1599 96),(R (R (R Z7370 u37 37) u101 101) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2736,Z3861⟩,⟨⟨(R Z666 u73 73),Z6380,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1844,(R (R (R Z7771 u37 37) u101 101) u118 118),Z1844,Z1844⟩,Z3108,Z4733⟩,⟨⟨Z999,(R (R Z6840 u37 37) u101 101),Z999,Z999⟩,(R (R Z2109 u9 9) u57 57),Z3394,Z5068⟩⟩,⟨⟨⟨Z181,Z5453,Z181,Z181⟩,⟨(R u89 Z1388 89),(R Z7143 u123 123),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2435 112),Z3706⟩,⟨⟨Z354,(R Z5934 u118 118),Z354,Z354⟩,⟨(R u96 Z1645 96),(R (R Z7462 u37 37) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2809 u51 51),Z3883⟩,⟨⟨Z738,(R (R Z6572 u37 37) u101 101),Z738,Z738⟩,⟨Z1924,(R (R (R Z7812 u37 37) u101 101) u122 122),Z1924,Z1924⟩,Z3222,Z4779⟩,⟨⟨Z1040,Z6887,Z1040,Z1040⟩,Z2203,Z3451,Z5127⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5586,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1450 96),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2480 112),Z3769⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6070 u37 37) u101 101),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1712,(R (R Z7540 u37 37) u101 101),Z1712,Z1712⟩,Z2866,Z4119⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6625 u37 37) u101 101) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2002,(R u112 (R u96 Z3306 96) 112),Z4883⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z6939 u105 105),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u48 Z2261 48),Z3503,Z5167⟩⟩,⟨⟨⟨Z283,Z5720,Z283,Z283⟩,⟨(R u32 Z1535 32),(R (R (R (R Z7269 u37 37) u74 74) u101 101) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2652 u50 50) u51 51),Z3827⟩,⟨⟨Z590,(R (R Z6208 u74 74) u105 105),Z590,Z590⟩,⟨(R Z1786 u51 51),(R (R (R Z7609 u37 37) u101 101) u122 122),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z3009,Z4335⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6732,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u48 Z2044 48),Z3335,Z5014⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7013 u37 37) u101 101) u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2319 u37 37),Z3542,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1281 89),(R Z7063 u118 118),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2404 48),Z3656⟩,⟨⟨Z334,Z5852,Z334,Z334⟩,⟨(R u96 Z1604 96),(R (R (R Z7374 u37 37) u101 101) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2748,Z3866⟩,⟨⟨Z671,(R (R Z6420 u37 37) u101 101),Z671,Z671⟩,⟨Z1848,(R (R (R Z7775 u37 37) u101 101) u125 125),Z1848,Z1848⟩,(R Z3127 u57 57),Z4751⟩,⟨⟨Z1016,(R (R Z6857 u37 37) u101 101),Z1016,Z1016⟩,Z2146,Z3412,Z5072⟩⟩,⟨⟨⟨Z186,Z5480,Z186,Z186⟩,⟨Z1403,(R (R (R Z7150 u37 37) u101 101) u123 123),Z1403,Z1403⟩,(R u48 Z2458 48),Z3739⟩,⟨⟨Z379,(R Z5964 u74 74),Z379,Z379⟩,⟨(R u96 Z1649 96),(R (R (R Z7466 u37 37) u101 101) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2822,Z3975⟩,⟨⟨Z742,(R Z6598 u125 125),Z742,Z742⟩,⟨Z1963,(R (R (R (R Z7816 u37 37) u101 101) u122 122) u125 125),Z1963,Z1963⟩,Z3235,Z4805⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R Z6896 u118 118),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2224,Z3460,Z5140⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5652,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1458 96),(R Z7202 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2484 112),Z3793⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6092 u122 122),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R Z7544 u37 37) u101 101) u123 123),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2891,Z4211⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6656 u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2021,Z3318,Z4910⟩,⟨⟨Z1148,Z6946,Z1148,Z1148⟩,(R u112 Z2275 112),Z3512,Z5186⟩⟩,⟨⟨⟨Z290,Z5744,Z290,Z290⟩,⟨(R u96 Z1549 96),(R (R (R Z7273 u74 74) u105 105) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2674,Z3831⟩,⟨⟨(R Z614 u74 74),(R (R Z6228 u74 74) u123 123),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7742 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z3025 u51 51) u57 57),Z4407⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6742,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u112 Z2058 112),Z3351,Z5053⟩,⟨⟨(R u32 Z1209 32),(R (R Z7017 u105 105) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R (R Z2347 u101 101) u105 105) u125 125),Z3614,Z5264⟩⟩⟩,⟨⟨⟨⟨Z159,Z5397,Z159,Z159⟩,⟨Z1326,(R Z7090 u118 118),Z1326,Z1326⟩,(R u48 Z2410 48),Z3675⟩,⟨⟨Z342,Z5864,Z342,Z342⟩,⟨(R u96 Z1608 96),(R (R Z7380 u105 105) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2755 u50 50),Z3872⟩,⟨⟨Z697,(R (R Z6540 u37 37) u101 101),Z697,Z697⟩,⟨Z1859,(R (R (R Z7799 u37 37) u101 101) u105 105),Z1859,Z1859⟩,Z3176,Z4760⟩,⟨⟨Z1021,(R (R (R Z6861 u37 37) u101 101) u123 123),Z1021,Z1021⟩,(R (R Z2184 u74 74) u105 105),Z3427,Z5092⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5505,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1426 32),(R Z7154 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2472 112),Z3759⟩,⟨⟨Z403,(R Z6020 u122 122),Z403,Z403⟩,⟨(R u96 Z1654 96),(R (R Z7493 u37 37) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2835 u115 115) u117 117),Z4027⟩,⟨⟨Z749,(R (R (R Z6604 u37 37) u101 101) u105 105),Z749,Z749⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z7820 u105 105) u122 122),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,(R (R Z3260 u123 123) u125 125),Z4848⟩,⟨⟨(R u21 Z1101 21),(R Z6911 u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2240 u123 123),Z3489,Z5146⟩⟩,⟨⟨⟨Z263,Z5686,Z263,Z263⟩,⟨(R u89 Z1498 89),(R (R (R Z7219 u37 37) u74 74) u101 101),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3800⟩,⟨⟨Z557,(R (R Z6140 u37 37) u101 101),Z557,Z557⟩,⟨Z1756,(R Z7556 u125 125),Z1756,Z1756⟩,Z2962,Z4259⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6686 u118 118) u125 125),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R Z2026 u101 101),Z3322,Z4932⟩,⟨⟨Z1173,(R (R Z6993 u37 37) u101 101),Z1173,Z1173⟩,(R u112 Z2286 112),Z3519,Z5203⟩⟩,⟨⟨⟨Z296,Z5760,Z296,Z296⟩,⟨(R u32 Z1573 32),Z7307,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2678 u114 114) u115 115),Z3848⟩,⟨⟨Z622,Z6272,Z622,Z622⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z7746 u37 37) u101 101) u123 123),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3077,Z4583⟩,⟨⟨Z967,(R Z6758 u74 74),Z967,Z967⟩,(R u112 Z2067 112),Z3359,Z5059⟩,⟨⟨(R u32 Z1219 32),(R Z7025 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2361 48),Z3618,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5303,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1236 96),(R Z7047 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2378 112),Z3639⟩,⟨⟨Z308,Z5813,Z308,Z308⟩,⟨(R u32 Z1580 32),(R Z7355 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 Z2692 49),Z3856⟩,⟨⟨Z638,(R Z6340 u122 122),Z638,Z638⟩,⟨Z1828,(R (R Z7753 u105 105) u125 125),Z1828,Z1828⟩,(R Z3103 u123 123),Z4715⟩,⟨⟨Z989,(R Z6786 u105 105),Z989,Z989⟩,(R u112 Z2076 112),Z3384,Z5065⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5436,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z7134 u122 122),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R u112 Z2432 112),Z3701⟩,⟨⟨(R Z351 u67 67),Z5872,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1642 32),(R Z7446 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2795,Z3879⟩,⟨⟨Z724,(R Z6566 u125 125),Z724,Z724⟩,⟨Z1868,(R (R (R Z7806 u37 37) u101 101) u123 123),Z1868,Z1868⟩,(R (R (R Z3206 u118 118) u122 122) u125 125),Z4769⟩,⟨⟨Z1028,(R (R Z6866 u105 105) u122 122),Z1028,Z1028⟩,Z2189,Z3437,Z5106⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5541,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1444 96),(R (R Z7165 u118 118) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2477 112),Z3764⟩,⟨⟨Z475,Z6046,Z475,Z475⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7530 u125 125),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2862,Z4067⟩,⟨⟨Z775,(R (R Z6616 u37 37) u101 101),Z775,Z775⟩,⟨Z1995,(R Z7839 u125 125),Z1995,Z1995⟩,(R u48 (R u32 Z3283 32) 48),Z4869⟩,⟨⟨Z1133,(R Z6925 u105 105),Z1133,Z1133⟩,(R u48 Z2254 48),Z3498,Z5158⟩⟩,⟨⟨⟨Z277,Z5706,Z277,Z277⟩,⟨(R u32 Z1532 32),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2648,Z3821⟩,⟨⟨Z565,(R Z6172 u74 74),Z565,Z565⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7597 u37 37) u101 101),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z2971 u50 50) u57 57),Z4299⟩,⟨⟨Z923,(R (R Z6723 u37 37) u101 101),Z923,Z923⟩,(R u48 Z2038 48),Z3328,Z5001⟩,⟨⟨Z1193,(R (R Z7010 u37 37) u101 101),Z1193,Z1193⟩,Z2314,Z3527,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5308,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1244 96),(R (R Z7060 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2389 112),Z3647⟩,⟨⟨(R Z322 u3 3),Z5837,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1600 96),(R (R Z7371 u37 37) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2742,Z3862⟩,⟨⟨(R Z667 u73 73),(R Z6384 u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1845,(R (R Z7772 u37 37) u101 101),Z1845,Z1845⟩,Z3109,Z4736⟩,⟨⟨Z1005,(R Z6841 u105 105),Z1005,Z1005⟩,Z2136,Z3395,Z5069⟩⟩,⟨⟨⟨Z183,Z5459,Z183,Z183⟩,⟨Z1394,(R (R (R Z7145 u37 37) u101 101) u105 105),Z1394,Z1394⟩,(R u112 Z2436 112),Z3710⟩,⟨⟨Z375,(R Z5951 u125 125),Z375,Z375⟩,⟨(R u96 Z1646 96),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2810 u51 51),Z3884⟩,⟨⟨Z739,Z6580,Z739,Z739⟩,⟨Z1943,(R (R (R Z7813 u37 37) u101 101) u123 123),Z1943,Z1943⟩,Z3224,Z4792⟩,⟨⟨Z1041,(R (R Z6893 u37 37) u101 101),Z1041,Z1041⟩,Z2204,Z3452,Z5137⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5597,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1451 96),(R (R Z7181 u74 74) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2481 112),Z3771⟩,⟨⟨Z512,(R (R Z6072 u37 37) u101 101),Z512,Z512⟩,⟨Z1723,(R (R (R Z7541 u37 37) u101 101) u118 118),Z1723,Z1723⟩,Z2872,Z4123⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6626 u37 37) u101 101) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2009,(R u112 (R u96 Z3309 96) 112),Z4903⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6940,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u112 Z2269 112),Z3505,Z5183⟩⟩,⟨⟨⟨Z287,Z5727,Z287,Z287⟩,⟨(R u96 Z1546 96),(R (R (R (R Z7270 u37 37) u74 74) u101 101) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2671,Z3828⟩,⟨⟨Z591,(R Z6212 u74 74),Z591,Z591⟩,⟨(R Z1787 u3 3),(R (R (R Z7610 u37 37) u101 101) u123 123),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z3018,Z4355⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6738,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u48 Z2047 48),Z3337,Z5028⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7014 u37 37) u101 101) u123 123),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3564,Z5258⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5368,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7066 u123 123),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2405 48),Z3658⟩,⟨⟨Z336,Z5858,Z336,Z336⟩,⟨(R u96 Z1605 96),(R (R (R Z7375 u37 37) u101 101) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2749,Z3868⟩,⟨⟨Z676,(R Z6446 u125 125),Z676,Z676⟩,⟨Z1854,(R Z7776 u105 105),Z1854,Z1854⟩,(R Z3131 u57 57),Z4754⟩,⟨⟨Z1017,(R (R (R Z6858 u37 37) u101 101) u118 118),Z1017,Z1017⟩,Z2153,Z3417,Z5077⟩⟩,⟨⟨⟨Z187,Z5491,Z187,Z187⟩,⟨(R Z1411 u123 123),(R (R (R Z7151 u37 37) u101 101) u125 125),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u48 Z2462 48),Z3741⟩,⟨⟨Z380,(R (R Z5998 u37 37) u101 101),Z380,Z380⟩,⟨(R u96 Z1650 96),(R (R (R Z7467 u37 37) u101 101) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2823,Z3987⟩,⟨⟨Z743,(R (R (R Z6601 u37 37) u101 101) u105 105),Z743,Z743⟩,⟨Z1968,(R (R (R (R Z7817 u37 37) u101 101) u123 123) u125 125),Z1968,Z1968⟩,Z3236,Z4807⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R Z6899 u123 123),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,(R (R Z2236 u105 105) u123 123),Z3465,Z5143⟩⟩,⟨⟨⟨Z247,Z5658,Z247,Z247⟩,⟨Z1466,(R (R (R Z7207 u37 37) u74 74) u101 101),Z1466,Z1466⟩,(R u112 Z2485 112),Z3794⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6102 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1749,(R (R (R Z7545 u37 37) u101 101) u125 125),Z1749,Z1749⟩,(R Z2892 u118 118),Z4239⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6664 u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2022,Z3319,Z4912⟩,⟨⟨(R u21 Z1160 21),(R (R Z6951 u37 37) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 Z2279 112),Z3514,Z5189⟩⟩,⟨⟨⟨Z291,Z5745,Z291,Z291⟩,⟨(R u96 Z1556 96),(R (R Z7280 u74 74) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2675 u114 114) u115 115),Z3832⟩,⟨⟨(R Z617 u74 74),Z6240,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1796,(R (R (R Z7743 u37 37) u101 101) u118 118),Z1796,Z1796⟩,Z3052,Z4535⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6746 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2061 112),Z3352,Z5056⟩,⟨⟨(R u32 Z1215 32),(R Z7018 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2350 48),Z3615,Z5265⟩⟩⟩,⟨⟨⟨⟨Z160,Z5413,Z160,Z160⟩,⟨Z1327,(R (R Z7099 u37 37) u101 101),Z1327,Z1327⟩,(R u48 Z2411 48),Z3680⟩,⟨⟨Z346,Z5865,Z346,Z346⟩,⟨(R u32 Z1627 32),(R Z7386 u123 123),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2757 u50 50),Z3874⟩,⟨⟨Z705,(R Z6544 u105 105),Z705,Z705⟩,⟨Z1860,(R (R (R (R Z7800 u37 37) u101 101) u105 105) u122 122),Z1860,Z1860⟩,Z3181,Z4761⟩,⟨⟨Z1022,(R (R (R Z6862 u37 37) u101 101) u125 125),Z1022,Z1022⟩,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3428,Z5094⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5506,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1430 32),(R (R Z7155 u105 105) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2473 112),Z3760⟩,⟨⟨Z404,(R Z6026 u125 125),Z404,Z404⟩,⟨(R u96 Z1655 96),(R Z7496 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2836 u115 115) u117 117),Z4031⟩,⟨⟨Z761,(R (R Z6606 u37 37) u101 101),Z761,Z761⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7822 u105 105) u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R Z3262 u123 123),Z4854⟩,⟨⟨(R u21 Z1102 21),(R (R Z6914 u74 74) u122 122),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R (R Z2241 u105 105) u123 123),Z3491,Z5147⟩⟩,⟨⟨⟨Z267,Z5687,Z267,Z267⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R (R Z7249 u37 37) u74 74) u101 101),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,Z2628,Z3810⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6148,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7557 u118 118),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2965,Z4275⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6698 u125 125),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R Z2027 u101 101),Z3323,Z4945⟩,⟨⟨Z1180,(R Z6994 u105 105),Z1180,Z1180⟩,(R u112 Z2287 112),Z3521,Z5211⟩⟩,⟨⟨⟨Z297,Z5781,Z297,Z297⟩,⟨(R u32 Z1574 32),(R (R Z7312 u37 37) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2679 u115 115),Z3849⟩,⟨⟨Z627,(R Z6276 u118 118),Z627,Z627⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7747 u37 37) u101 101) u125 125),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3078,Z4587⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6759 u74 74) u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2070 112),Z3373,Z5060⟩,⟨⟨(R u32 Z1221 32),(R Z7037 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2362 48),Z3619,Z5277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5304,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u96 Z1238 96),(R (R Z7050 u74 74) u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2385 112),Z3641⟩,⟨⟨Z309,Z5814,Z309,Z309⟩,⟨(R u32 Z1581 32),(R Z7359 u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u49 (R u21 Z2694 21) 49),Z3859⟩,⟨⟨(R Z643 u9 9),(R (R Z6370 u37 37) u101 101),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1834,(R (R Z7760 u118 118) u122 122),Z1834,Z1834⟩,(R Z3104 u122 122),Z4719⟩,⟨⟨Z992,(R (R Z6798 u37 37) u101 101),Z992,Z992⟩,(R (R Z2107 u9 9) u57 57),Z3385,Z5066⟩⟩,⟨⟨⟨Z178,Z5440,Z178,Z178⟩,⟨Z1360,(R Z7135 u123 123),Z1360,Z1360⟩,(R u112 Z2433 112),Z3703⟩,⟨⟨(R Z352 u67 67),Z5883,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z7453 u37 37) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2796,Z3880⟩,⟨⟨Z736,(R (R Z6569 u37 37) u101 101),Z736,Z736⟩,⟨Z1869,(R (R (R Z7807 u37 37) u101 101) u125 125),Z1869,Z1869⟩,(R (R Z3208 u118 118) u125 125),Z4773⟩,⟨⟨Z1029,(R Z6872 u123 123),Z1029,Z1029⟩,Z2191,Z3439,Z5107⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5564,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1445 96),(R (R Z7166 u118 118) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2478 112),Z3765⟩,⟨⟨Z478,Z6048,Z478,Z478⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7531 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2864,Z4107⟩,⟨⟨Z777,(R (R (R Z6620 u37 37) u101 101) u122 122),Z777,Z777⟩,Z1996,(R u48 (R u32 Z3284 32) 48),Z4870⟩,⟨⟨Z1138,(R Z6930 u123 123),Z1138,Z1138⟩,(R u48 Z2259 48),Z3500,Z5160⟩⟩,⟨⟨⟨Z281,Z5707,Z281,Z281⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2649 u50 50) u51 51),Z3823⟩,⟨⟨Z567,(R Z6196 u74 74),Z567,Z567⟩,⟨Z1765,(R (R (R Z7605 u37 37) u101 101) u105 105),Z1765,Z1765⟩,Z3005,Z4303⟩,⟨⟨(R Z930 u81 81),(R Z6724 u105 105),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u48 Z2039 48),Z3331,Z5005⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7011 u37 37) u101 101) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2316 u37 37),Z3528,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5309,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1245 96),(R Z7061 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2402 48),Z3649⟩,⟨⟨(R Z323 u3 3),Z5849,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1602 96),(R (R (R Z7372 u37 37) u101 101) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2743,Z3863⟩,⟨⟨(R Z669 u73 73),(R Z6392 u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1846,(R (R (R Z7773 u37 37) u101 101) u122 122),Z1846,Z1846⟩,Z3115,Z4742⟩,⟨⟨Z1014,(R (R Z6848 u37 37) u101 101),Z1014,Z1014⟩,Z2144,Z3397,Z5070⟩⟩,⟨⟨⟨Z184,Z5464,Z184,Z184⟩,⟨(R u89 Z1397 89),(R (R Z7146 u37 37) u101 101),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2437 112),Z3735⟩,⟨⟨Z377,Z5956,Z377,Z377⟩,⟨(R u96 Z1647 96),(R (R Z7464 u37 37) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2813 u51 51),Z3885⟩,⟨⟨Z740,(R Z6582 u118 118),Z740,Z740⟩,⟨(R Z1948 u37 37),(R (R (R Z7814 u37 37) u101 101) u125 125),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3226,Z4799⟩,⟨⟨(R u21 Z1045 21),(R Z6894 u105 105),(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z2205,Z3454,Z5138⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5624,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1456 96),(R (R Z7185 u74 74) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2482 112),Z3773⟩,⟨⟨Z518,Z6080,Z518,Z518⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7542 u37 37) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R Z2887 u118 118),Z4147⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6627 u37 37) u101 101) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2010,(R u112 (R u96 Z3310 96) 112),Z4904⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z6941 u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u112 Z2273 112),Z3506,Z5184⟩⟩,⟨⟨⟨Z288,Z5738,Z288,Z288⟩,⟨(R u96 Z1547 96),(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2672,Z3829⟩,⟨⟨Z600,(R (R Z6216 u74 74) u118 118),Z600,Z600⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7733 u37 37) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z3021 u51 51) u57 57),Z4363⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z6740 u37 37) u101 101),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u48 Z2048 48),Z3339,Z5036⟩,⟨⟨Z1199,(R (R (R Z7015 u37 37) u101 101) u125 125),Z1199,Z1199⟩,(R (R Z2345 u101 101) u125 125),Z3566,Z5260⟩⟩⟩,⟨⟨⟨⟨Z141,Z5375,Z141,Z141⟩,⟨Z1307,(R (R Z7074 u37 37) u101 101),Z1307,Z1307⟩,(R u48 Z2408 48),Z3660⟩,⟨⟨Z340,Z5859,Z340,Z340⟩,⟨(R u96 Z1606 96),(R (R (R Z7376 u37 37) u101 101) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2750,Z3869⟩,⟨⟨Z690,Z6536,Z690,Z690⟩,⟨Z1856,(R (R (R Z7797 u37 37) u101 101) u105 105),Z1856,Z1856⟩,Z3163,Z4757⟩,⟨⟨Z1018,(R (R Z6859 u37 37) u101 101),Z1018,Z1018⟩,Z2156,Z3422,Z5083⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5492,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1419 32),(R Z7152 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2465 48),Z3756⟩,⟨⟨Z400,Z6008,Z400,Z400⟩,⟨(R u96 Z1651 96),Z7475,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2833,Z3991⟩,⟨⟨Z746,(R (R (R Z6602 u37 37) u101 101) u105 105),Z746,Z746⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7818 u105 105) u118 118),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,(R (R Z3258 u123 123) u125 125),Z4812⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z6901 u74 74),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,(R (R Z2238 u105 105) u123 123),Z3467,Z5144⟩⟩,⟨⟨⟨Z261,Z5671,Z261,Z261⟩,⟨(R u21 Z1480 21),(R (R Z7213 u74 74) u123 123),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2487 112),Z3795⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6104 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1751,(R (R Z7547 u105 105) u118 118),Z1751,Z1751⟩,Z2958,Z4251⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6670 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2024 u101 101),Z3320,Z4916⟩,⟨⟨(R u21 Z1161 21),(R Z6952 u105 105),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2281 112),Z3515,Z5192⟩⟩,⟨⟨⟨Z293,Z5746,Z293,Z293⟩,⟨(R u96 Z1559 96),(R (R (R Z7284 u74 74) u118 118) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2676 u114 114) u115 115),Z3842⟩,⟨⟨Z618,(R (R Z6262 u37 37) u101 101),Z618,Z618⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7744 u37 37) u101 101),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3054,Z4575⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2064 112),Z3353,Z5057⟩,⟨⟨(R u32 Z1216 32),(R (R Z7020 u105 105) u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2351 48),Z3616,Z5266⟩⟩⟩,⟨⟨⟨⟨Z161,Z5415,Z161,Z161⟩,⟨Z1333,(R (R Z7129 u37 37) u101 101),Z1333,Z1333⟩,(R u112 Z2428 112),Z3682⟩,⟨⟨(R Z347 u67 67),Z5869,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z7403 u37 37) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2759 u50 50),Z3875⟩,⟨⟨(R Z720 u74 74),(R Z6550 u118 118),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1865,(R (R (R (R Z7801 u37 37) u101 101) u105 105) u123 123),Z1865,Z1865⟩,Z3182,Z4762⟩,⟨⟨Z1024,(R Z6863 u105 105),Z1024,Z1024⟩,(R (R (R Z2186 u74 74) u105 105) u122 122),Z3433,Z5097⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5508,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1431 32),(R (R Z7156 u105 105) u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2474 112),Z3761⟩,⟨⟨Z405,Z6030,Z405,Z405⟩,⟨(R u96 Z1656 96),(R Z7499 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2838 u115 115),Z4035⟩,⟨⟨Z765,(R (R Z6608 u37 37) u101 101),Z765,Z765⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R (R Z7824 u105 105) u118 118) u122 122),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3264,Z4859⟩,⟨⟨(R u21 Z1105 21),(R (R Z6915 u74 74) u123 123),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2243 48),Z3493,Z5148⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5692,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1522 32),(R (R Z7252 u74 74) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2645,Z3813⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6152 u118 118),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1760 u97 97),(R (R Z7560 u118 118) u125 125),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2967 u50 50) u57 57),Z4279⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6706 u122 122) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2028,Z3325,Z4957⟩,⟨⟨Z1181,(R Z6998 u122 122),Z1181,Z1181⟩,Z2295,Z3522,Z5213⟩⟩,⟨⟨⟨Z298,Z5782,Z298,Z298⟩,⟨(R u32 Z1575 32),(R Z7318 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2682 49),Z3852⟩,⟨⟨Z628,(R (R Z6318 u37 37) u101 101),Z628,Z628⟩,⟨Z1818,(R Z7748 u105 105),Z1818,Z1818⟩,(R (R Z3099 u122 122) u123 123),Z4607⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6771 u37 37) u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2071 112),Z3375,Z5062⟩,⟨⟨(R u96 Z1229 96),(R Z7043 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2364 48),Z3620,Z5280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18040 ok18040)
