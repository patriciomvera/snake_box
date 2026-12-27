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
private def s34706 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 97318121808009) (lf 7527046280379342618640) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322920488879407095878) (lf 9372026949020989390894) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 13503521126143666798638) (lf 90169080578056) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686313) (lf 8043708241229526974488) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 8855419057754612645974) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 7748308128972945932302) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100066162573463) (lf 918817891968114712) (lf 100066162573463) (lf 100066162573463)) (node (lf 11585104751533025091610) (lf 9150566931048665137180) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356763) (lf 1071945231530573838) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067245789) (lf 1107967979624955926) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52228882882575) (lf 1135006070465912884) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 1071947981584711718) (lf 1777873) (lf 1777873)) (node (lf 3457297) (lf 135256305746036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989885655154697) (lf 3440973) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1342130966160048138) (lf 9371864802941729341456) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 8781650092566125265038) (lf 8043744286519220420662) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696787118) (lf 1098953083654602760) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 87420906365067) (lf 3309943) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187381) (lf 6862900449926877265948) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631447) (lf 141302814277665) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950943288) (lf 137448483930126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320454280) (lf 981870486714081308) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 6862972508620426952734) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 127554154201108) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 8781695098869074690074) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270353) (lf 1144027563506122819) (lf 270353) (lf 270353)) (node (lf 14295867525) (lf 9372080988917983051816) (lf 14295867525) (lf 14295867525)) (node (lf 1908841) (lf 14093918290) (lf 1908841) (lf 1908841)) (lf 3473689))) (node (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 103365704188044) (lf 6420178589958019465240) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027432137) (lf 9150566947541339553850) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 84671790792716) (lf 2007157) (lf 2007157))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292311) (lf 7600833263271384809500) (lf 12819292311) (lf 12819292311)) (node (lf 5973401625) (lf 141296371859464) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 90167201529876) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194820747) (lf 900812289283219496) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341883) (lf 7822257243650597011486) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 141297311383574) (lf 6376054863) (lf 6376054863)) (node (lf 2105593) (lf 127554489745446) (lf 2105593) (lf 2105593))) (node (node (lf 810742502202318980) (lf 6346364587667236257808) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117661570236615) (lf 9298086849239174463532) (lf 117661570236615) (lf 117661570236615)) (node (lf 1117024664621449416) (lf 1157552661676752978) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178789))) (node (node (node (lf 9887797112474236461066) (lf 3260771) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071953480082833550) (lf 8043555118842196099096) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 8855365009061525962828) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 134149814779916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004497941) (lf 774698305241579536) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 7600896313666168111132) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 1071945231396356108) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447770) (lf 90170020102166) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 85837127663781805736280076) (lf 1116987273641484332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516157) (lf 8855401012569777553438) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1157562553523453978) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 130855977467986) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 7526974222785304559632) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 9150404811357684154414) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930637) (lf 1126035157578367094) (lf 68727060930637) (lf 68727060930637)) (lf 3162411)))) (node (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 9150359758868735950864) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 8043618184630142189620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 127552476479496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046286980976582788) (lf 3506545) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9298122867041077215256) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 9150666044325327929434) (lf 65426780905495) (lf 65426780905495)) (node (lf 139654621749462) (lf 90169483231246) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 117659959279767) (lf 1134990677303123992) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325083) (lf 9372026939125384740892) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967399051418) (lf 1107974028549603342) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153060609606779068) (lf 738675008532152346) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550798350) (lf 1080966172667043898) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 9371846801737359360040) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 1125991177113255974) (lf 1712289) (lf 1712289)) (node (lf 3195157) (lf 8781695129655400267858) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110510650499205) (lf 3440975) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020201997) (lf 9372026932528314974224) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 9150666024534118629430) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 8559928838321111941132) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113811198713999) (lf 3424633) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 7822131141761518780444) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1157502079175065608) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554793) (lf 9076743918260092289038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50029725442059) (lf 774706001822973982) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107373) (lf 8043564129339985739806) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 130852689133588) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099734106334) (lf 115459727441956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319057) (lf 1080981565829988419) (lf 1319057) (lf 1319057)) (node (lf 116561924391044) (lf 9297942734051098345516) (lf 116561924391044) (lf 116561924391044)) (node (lf 66527500509225) (lf 15570313320) (lf 66527500509225) (lf 66527500509225)) (lf 3244315))) (node (node (node (lf 1812062219) (lf 3539291) (lf 1812062219) (lf 1812062219)) (node (lf 7449468967) (lf 8043492068447412797464) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 9372026955618059157562) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 7748371178268217606156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 3539325) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388695) (lf 9371720694350722990108) (lf 16577388695) (lf 16577388695)) (node (lf 8120901705) (lf 725157614727577612) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445884986) (lf 14093533204) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 981871590655615114) (lf 963862685005930536) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341871) (lf 9150422816960100646942) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 1157560354231730198) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682631049348) (lf 7526956208386795044880) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 8043744281021662281772) (lf 1646665) (lf 1646665)) (node (lf 1117024664621220008) (lf 1071984265468428392) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309861))) (node (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 7600842268271616311320) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 9298239989218691383372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027413064843444) (lf 945832894810177548) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1243039680132481045) (lf 963849490866397200) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622761) (lf 8855274910680699322396) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195859) (lf 88520215658510) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144052309766652090) (lf 115458787917846) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 990879889489084556) (lf 918829986596020270) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 499761) (lf 9298140884738121613342) (lf 499761) (lf 499761)) (node (lf 1056857) (lf 17248321572) (lf 1056857) (lf 1056857)) (node (lf 3211529) (lf 15570141288) (lf 3211529) (lf 3211529))) (node (node (lf 57727112224777) (lf 9371648630159615164432) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 9371783754641110941742) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408012) (lf 9002641686692668473352) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3309867)))) (node (node (node (node (lf 1155205) (lf 3227975) (lf 1155205) (lf 1155205)) (node (lf 8560081976655523119240) (lf 8855220860888101011472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131406606491847) (lf 9298239976024551850036) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 135249057988616) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43433863553039) (lf 3228021) (lf 43433863553039) (lf 43433863553039)) (node (lf 12483739828) (lf 9298239960631389061144) (lf 12483739828) (lf 12483739828)) (node (lf 103367511432038389123694614) (lf 9372063002007264231514) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139654554370230) (lf 8560181040999756775438) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 48929945346069) (lf 774704902311346204) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126004373065261210) (lf 6715371534432717832222) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869909) (lf 141297310679060) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728959) (lf 127553684439066) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8191075032088930599054) (lf 1135017065582231619) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 680003) (lf 8855392010868080934952) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 17248600134) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 1108000964973789266) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 6198808653873847435288) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 9372080996614564446262) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 76973061865484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783713206245908618) (lf 3539321) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 9150296715071022415900) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 738678858701897736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360920) (lf 1125977980356362254) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738740763) (lf 954849988058832926) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 6863008537417445982238) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 141303753916436) (lf 16980353229) (lf 16980353229)) (node (lf 9445881518900173848766) (lf 134151425392676) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 160532187643941) (lf 1117024657037197379) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 1621361843598065704) (lf 15973228654) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391773))) (node (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 6420223625954293252120) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522263958689046594) (lf 8855365006862502707272) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1675407238955171892) (lf 9224110704167666089996) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559503) (lf 3441023) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 8043564128240474112028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 725164211797442572) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140443) (lf 16375513108) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1286173) (lf 1134999473396146216) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8043681222930297585694) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 1157516374034399258) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 13288439878) (lf 3260675) (lf 3260675))) (node (node (lf 161631296618535) (lf 8043465042451602014224) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101532535098593320968) (lf 9150666019036560490540) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8255283307) (lf 1126027460996972648) (lf 8255283307) (lf 8255283307)) (lf 3227943))) (node (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703085) (lf 7896026202248525037592) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206611) (lf 9150666037728258162766) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 1071933684510982156) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 1134986279256612880) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 8043681221830785957916) (lf 16711622825) (lf 16711622825)) (node (lf 12765696389844770185298) (lf 1157516373229092878) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727732019293) (lf 134150485868566) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 1116988373153112110) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 9298275992726942973982) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 1071946882073083940) (lf 1827033) (lf 1827033)) (node (lf 3195149) (lf 137454523727976) (lf 3195149) (lf 3195149))) (node (node (lf 101716168335525) (lf 7526983229984559317008) (lf 101716168335525) (lf 101716168335525)) (node (lf 1495245659191222284) (lf 7896134300734210031662) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1957999) (lf 9076437670186895654920) (lf 1957999) (lf 1957999)) (lf 3457325)))) (node (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959808045) (lf 7600959357463881646096) (lf 3959808045) (lf 3959808045)) (node (lf 1071978771065200838) (lf 9371846809433940754486) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1144046262788374734) (lf 8781596009781667708936) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 43433863667727) (lf 3162487) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9372081032898448162936) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 9530343438) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 828750302635278472) (lf 900805692213452828) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 6862963501421172195358) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 141300532297748) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 135250265948186) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 1135019264605519939) (lf 1318945) (lf 1318945)) (node (lf 15369674953) (lf 9298239969427482083368) (lf 15369674953) (lf 15369674953)) (node (lf 15638241445) (lf 1107994370789785670) (lf 15638241445) (lf 15638241445)) (lf 3293463))) (node (node (node (lf 900803498022609028) (lf 3424597) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846773498580074636) (lf 7895909108658213191704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 8043708259921224646714) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804336) (lf 675616917167456268) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927837191354310794) (lf 3277179) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639127) (lf 6641584557038233780252) (lf 12416639127) (lf 12416639127)) (node (lf 9076798001593970114710) (lf 17248092168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854496202495295672) (lf 10334978068) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10404369013426366930954) (lf 1144001175226966046) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091037) (lf 9371765731446508404766) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 17248206870) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 1125990074984267812) (lf 1056889) (lf 1056889))) (node (node (lf 125905692598437) (lf 1144052852273938499) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468216364308684866) (lf 7600977387255553949740) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 136905372803273) (lf 16510099574) (lf 136905372803273) (lf 136905372803273)) (lf 3408159))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746023) (lf 8043537104443686584344) (lf 131404458746023) (lf 131404458746023)) (node (lf 119861130461395) (lf 9372026963314640552008) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641205941) (lf 115458116829196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674566190327676371080) (lf 684626312694005776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 8043600157037493141532) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 10805673996) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 1099005860212703252) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 33537051025421) (lf 918828887084392492) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 7896134291938117009438) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1071945232335880218) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 137452242026566) (lf 3350935) (lf 3350935))) (node (node (lf 100067236446375) (lf 6420169578360718196752) (lf 100067236446375) (lf 100067236446375)) (node (lf 13490512009) (lf 9372062976718496792620) (lf 13490512009) (lf 13490512009)) (node (lf 1007723) (lf 1126030759531855982) (lf 1007723) (lf 1007723)) (lf 3424553))) (node (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 8043618169236979400728) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 9372081009808703979598) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537923154006) (lf 78072573493262) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033067543) (lf 783709902542848024) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 8043708243428550230044) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510733439131) (lf 945844441963970574) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 8781695096670051434518) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696870927) (lf 927840484519862324) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 7379481348182792060968) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 11141390374) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 16778215532) (lf 3244303) (lf 3244303))) (node (node (lf 128104984289447) (lf 7527028265980833103888) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832738445) (lf 9371909855430677545006) (lf 14832738445) (lf 14832738445)) (node (lf 62129856700463) (lf 1044909887320129544) (lf 62129856700463) (lf 62129856700463)) (lf 3424565))))) (node (node (node (node (node (lf 17314627594) (lf 3408193) (lf 17314627594) (lf 17314627594)) (node (lf 128104984289445) (lf 7600833256674315042832) (lf 128104984289445) (lf 128104984289445)) (node (lf 12322848423588720590862) (lf 9372062977818008420398) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13503584176538449985582) (lf 91268592222216) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 8043744270026546003992) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 9298239994716249522262) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 9076473702282449567758) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117658348617879) (lf 954846689523949592) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107355) (lf 9298140883638609985564) (lf 12685107355) (lf 12685107355)) (node (lf 138003407855771) (lf 1157555955648282638) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 9003083047152732979222) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52231030431767) (lf 1144013269854871604) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515681) (lf 9297996775047603634216) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 1157555957258895398) (lf 2105561) (lf 2105561)) (node (lf 3490065) (lf 137455329034356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728896521) (lf 3457357) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1342130966965354506) (lf 7896134284241535614992) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1071978770998018190) (lf 8855401025763917086774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 3342711) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 7379409283991684235292) (lf 12685058213) (lf 12685058213)) (node (lf 135804116164807) (lf 17247862817) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 8560235084195285319694) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 1080949679992627228) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 7379481342685233922078) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 141302814277652) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824415) (lf 91270471270436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319071) (lf 1080980466318344259) (lf 1319071) (lf 1319071)) (node (lf 15369609349) (lf 7527055302971760164908) (lf 15369609349) (lf 15369609349)) (node (lf 66528037642313) (lf 17248698450) (lf 66528037642313) (lf 66528037642313)) (lf 3490073))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 846773498580074636) (lf 6862900447727854010392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948557) (lf 9298140900131284402234) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 693631315676971020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 8043555121041219354652) (lf 16577454263) (lf 16577454263)) (node (lf 5973385289) (lf 1157559253780561928) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 11140382740) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073901723) (lf 918826688061136936) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 7896044219945569435678) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1071945232067444758) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 11140956198) (lf 2105585) (lf 2105585))) (node (node (lf 1026919682631073957) (lf 6420151563962208682000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13826064583) (lf 9371873825534146887724) (lf 13826064583) (lf 13826064583)) (node (lf 1117024664621449384) (lf 1108000967859552338) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195173))) (node (node (node (lf 9887797121270329483274) (lf 3309923) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176731410574) (lf 8855211858086892765208) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135158293) (lf 9298086866831360507980) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 135249326424076) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46731190542357) (lf 810727102260609040) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 7822257242551085383708) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1157559254048997388) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 9076536757075279380502) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 85837127663781805736230924) (lf 1135001672419401772) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516153) (lf 9371909846634584522782) (lf 516153) (lf 516153)) (node (lf 778329) (lf 747687708901818404) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 134154512400466) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 7600761199080276983824) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 9371765740242601426990) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605)) (lf 3195179)))) (node (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 9371720687753653223440) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967751) (lf 9371864822732938641460) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 9127690248) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 9371909843336049639448) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 9298239996915272777818) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139654621749430) (lf 738668411462385678) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1253401) (lf 1143997876692082712) (lf 1253401) (lf 1253401)) (node (lf 16845889723) (lf 9372062967922403770396) (lf 16845889723) (lf 16845889723)) (node (lf 1126020867820241050) (lf 1157560353694859278) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153060609204125884) (lf 91269800181786) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86441664369572614550765582) (lf 954873077803057219) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 9371864816135868874792) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 13288128545) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227925) (lf 9224416987425234813010) (lf 3227925) (lf 3227925)))) (node (node (node (lf 92919001325701) (lf 3457359) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315234853) (lf 9298275985030361579536) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 9298239977124063477814) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 639588120148426764) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 7895918118056491204636) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 725157614459142152) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456473) (lf 1044913186124136462) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738724379) (lf 783713201077731358) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 8855220868584682405918) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 134151224066068) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 127554355527716) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 1135024762163740739) (lf 1351717) (lf 1351717)) (node (lf 125358017413252) (lf 9371729710346070769708) (lf 125358017413252) (lf 125358017413252)) (node (lf 1621361844068098120) (lf 17248878696) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277083))) (node (node (node (lf 122891) (lf 3318163) (lf 122891) (lf 122891)) (node (lf 7449468943) (lf 8855148807692109463576) (lf 7449468943) (lf 7449468943)) (node (lf 16174948497) (lf 9298276008120105762874) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768852) (lf 8781388846397831544844) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015642742935) (lf 6862972507520915324956) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 1157503178955145228) (lf 5973286937) (lf 5973286937)) (node (lf 13946297033705294348346) (lf 15570108436) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 981886983952629915) (lf 981877083783847976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 9297996769550045495326) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1125988427595989014) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 137450094542886) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9150548925446248644652) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 1099005863232700520) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326245))) (node (node (node (lf 112710479093899) (lf 3228009) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703087) (lf 7895990173451506008088) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711230484) (lf 9372026965513663807564) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135041811574325428) (lf 8781596011980690964492) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1243039680132513813) (lf 981863889644314640) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 141296773791758) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 127553416003606) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224602) (lf 954858784151855150) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466993) (lf 9371927861033094037534) (lf 466993) (lf 466993)) (node (lf 729121) (lf 1044925284308811812) (lf 729121) (lf 729121)) (node (lf 3227913) (lf 130857453863016) (lf 3227913) (lf 3227913))) (node (node (lf 89464347826477860678582280) (lf 6346391609265000529936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 7600959373956556062766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788193594314407980) (lf 9076428662987640897544) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326251)))) (node (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 7527091316375616405520) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 122609439662223) (lf 9372026952319524274228) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485231) (lf 137448081276936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603750411) (lf 3277173) (lf 25840603750411) (lf 25840603750411)) (node (lf 1491124) (lf 9372026936926361485336) (lf 1491124) (lf 1491124)) (node (lf 119311441748167) (lf 9298276037806919712880) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9076689875064563744782) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210772) (lf 783712101566103580) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 6862945487022662680606) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 141297579147284) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663423) (lf 10335649818) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8191210140627843104918) (lf 1144024264971190339) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867593) (lf 9298140890235679752232) (lf 14295867593) (lf 14295867593)) (node (lf 1917156) (lf 945864784204152902) (lf 1917156) (lf 1917156)) (node (lf 3162391) (lf 9224444009022999085138) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 6346382606463792283672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965257) (lf 8043681238323460374586) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 1071933684510261260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394321764490) (lf 3187075) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437260579666835849238) (lf 9297870667660967264284) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798002144061571222) (lf 747686057956655112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360888) (lf 9076870019049658892302) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738707979) (lf 1080950779504255006) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 8043600158137004769310) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1157509776696098838) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 135250937036836) (lf 2105473) (lf 2105473))) (node (node (lf 160532187676709) (lf 1135039055815114819) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 8855256905078282829868) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 17248927854) (lf 132506789388489) (lf 132506789388489)) (lf 3440925))) (node (node (node (lf 10403045515) (lf 3473761) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 6641584554839210524696) (lf 131403519221927) (lf 131403519221927)) (node (lf 1522266157712302146) (lf 9150512912042392404040) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028069) (lf 91268860657676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 97316510998665) (lf 3473791) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 6862999529118679597084) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 738678858970333196) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 16509747220) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 15944730714125) (lf 810742495423397932) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 7600977379558972555294) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 10805788698) (lf 14967070879) (lf 14967070879)) (node (lf 3293443) (lf 130855172161606) (lf 3293443) (lf 3293443))) (node (node (lf 161631833489447) (lf 9371630615761105649680) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399367) (lf 9298239971626505338924) (lf 14027399367) (lf 14027399367)) (node (lf 893035) (lf 141303619682412) (lf 893035) (lf 893035)) (lf 3260711))) (node (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 8855256894083166552088) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 9298239990318203011150) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511223) (lf 1107962482066817036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 1143993478645571600) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 7600977378459460927516) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287955625000986) (lf 891801246435426318) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 68727732019261) (lf 135249997512726) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 17044242358287) (lf 1135002771931029550) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 9372080983420424912926) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 1107975679092113444) (lf 1827025) (lf 1827025)) (node (lf 3244301) (lf 15972810860) (lf 3244301) (lf 3244301))) (node (node (lf 92919941079177) (lf 7895918111459421437968) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802504204) (lf 8855364992568851546158) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574827) (lf 738665108095533064) (lf 69826572574827) (lf 69826572574827)) (lf 3359023)))) (node (node (node (node (lf 40134926016521) (lf 3490121) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154485259) (lf 7600977371862391160848) (lf 3154485259) (lf 3154485259)) (node (lf 999913480378695822) (lf 9371864823832450269238) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144046262788374702) (lf 8781695088973470040072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9961593097067841052682) (lf 3211639) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64324987297813) (lf 6420178592157042720796) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 88520216551438) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 130851414065166) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 972865490711134344) (lf 918820090991370268) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 7527046288075924013086) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 1318932) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 137449289236506) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 1080977167783411779) (lf 270367) (lf 270367)) (node (lf 14295834757) (lf 9372026945722454507560) (lf 14295834757) (lf 14295834757)) (node (lf 2007269) (lf 1126008769299300422) (lf 2007269) (lf 2007269)) (lf 3326231))) (node (node (node (lf 900812294115631236) (lf 3539285) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103365905588388) (lf 8043483061248158040088) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448521) (lf 8043735281518988918842) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 9002686724887965515788) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1187857) (lf 3342715) (lf 1187857) (lf 1187857)) (node (lf 16577405111) (lf 6862945485923151052828) (lf 16577405111) (lf 16577405111)) (node (lf 5973401685) (lf 1044923633363648520) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 747687700647411732) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426501148682) (lf 774711499381112872) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 7379535385880762466334) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 1044923634303172630) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 108862791794726) (lf 1056881) (lf 1056881))) (node (node (lf 99517145063557) (lf 5756068777307456864272) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762355195970) (lf 8855355984270085161004) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136905372803241) (lf 17248993398) (lf 136905372803241) (lf 136905372803241)) (lf 3473695))) (node (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 7379472332187444281368) (lf 131403384938639) (lf 131403384938639)) (node (lf 14363033811) (lf 9298276015816687157320) (lf 14363033811) (lf 14363033811)) (node (lf 136905641074869) (lf 127552744914956) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 702640711203520528) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 9371765730346996776988) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 17248124940) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791611) (lf 1108013059601661972) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 51129237069837) (lf 954857684640227372) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 8043708244528061857822) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 1157555956453589018) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 1071965570348187718) (lf 3416479) (lf 3416479))) (node (node (lf 11678318759) (lf 6641530507245635469328) (lf 11678318759) (lf 11678318759)) (node (lf 128107132035271) (lf 9372080991117006307372) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 1108019659557224564) (lf 16846282987) (lf 16846282987)) (lf 3457321))) (node (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 8043681219631762702360) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 9298239993616737894484) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 1107963581577723918) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 810731500307120152) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341787) (lf 8043735265026314502172) (lf 4228341787) (lf 4228341787)) (node (lf 138003542139035) (lf 1157552657113350158) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 9003056025554968707094) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915343) (lf 954862082686738484) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 7822230227550390878248) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 17248337958) (lf 1810641) (lf 1810641)) (node (lf 3293455) (lf 134156391448686) (lf 3293455) (lf 3293455))) (node (node (lf 101716168335497) (lf 8855193839290336739344) (lf 101716168335497) (lf 101716168335497)) (node (lf 120960239378572) (lf 8855419035764380090414) (lf 120960239378572) (lf 120960239378572)) (node (lf 69826438094895) (lf 82472499068936) (lf 69826438094895) (lf 69826438094895)) (lf 3359031))))) (node (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 7895981161854204739600) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920481182758518798) (lf 9372080992216517935150) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203907735787) (lf 108860778528776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 8855401009271242670104) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003799) (lf 9372026971011221946454) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 84671925010446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117659959230615) (lf 1080947480969371672) (lf 117659959230615) (lf 117659959230615)) (node (lf 16845873339) (lf 9371927859933582409756) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051474) (lf 1098966829294845966) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153060609606975676) (lf 9224470997635414523926) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664234464075638292494) (lf 1135007169977540662) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105529) (lf 9371783751342576058408) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 1098969579348983846) (lf 1777825) (lf 1777825)) (node (lf 3522833) (lf 137455463252086) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989886728962057) (lf 3359055) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1342130966965370890) (lf 8043744265628499492880) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1712209) (lf 9150548930943806783542) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 78074720927756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443220149) (lf 7526983236581629083676) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 137449759055994) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 945833994321805326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673631771) (lf 1116978477548462108) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 7600842271570151194654) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 10805411860) (lf 14832853197) (lf 14832853197)) (node (lf 140204578824383) (lf 108862657576996) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319069) (lf 1117009263874179139) (lf 1319069) (lf 1319069)) (node (lf 15369674885) (lf 7600842279266732589100) (lf 15369674885) (lf 15369674885)) (node (lf 66528037642281) (lf 15570108449) (lf 66528037642281) (lf 66528037642281)) (lf 3522841))) (node (node (node (lf 1812045835) (lf 3440987) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 7600770210677578252312) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 9371927876426256826426) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 7305649320498383061004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 3473789) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282290327) (lf 8855211860285916020764) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 1157560353292206088) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 1044926379994693652) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073868939) (lf 927833887450095656) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341879) (lf 8043618172535514284062) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1098966829831716886) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 130853024677926) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284316102788) (lf 6641512492847125954576) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14362935495) (lf 9150539918246993887276) (lf 14362935495) (lf 14362935495)) (node (lf 1080992018976014504) (lf 1157560358258262098) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227941))) (node (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 9371720692151699734552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262711230546) (lf 9371927886321861476428) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135043461982748852) (lf 137448349712396) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801155093) (lf 900799095143686160) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 7896044218846057807900) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 1107974028415385612) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663316666) (lf 91269531746326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 103914386186381) (lf 810743594935025710) (lf 103914386186381) (lf 103914386186381)) (node (lf 516145) (lf 8855419026968287068190) (lf 516145) (lf 516145)) (node (lf 778321) (lf 891802896977936420) (lf 778321) (lf 778321)) (node (lf 3383707) (lf 135254024044626) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241189) (lf 7895909104260166680592) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638143177) (lf 8043618181331607306286) (lf 15638143177) (lf 15638143177)) (node (lf 62129722466349) (lf 7748263089678137262088) (lf 62129722466349) (lf 62129722466349)) (lf 3244331)))) (node (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 7379481334988652527632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858267791) (lf 8043744285419708792884) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735727) (lf 130851011411976) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603766799) (lf 3178869) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550856885) (lf 8855419023669752184856) (lf 12550856885) (lf 12550856885)) (node (lf 103366625961301253300994070) (lf 9372026973210245202010) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136356019486902) (lf 91268994875406) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 13745439023113) (lf 711654507528044572) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610971) (lf 9372080982320913285148) (lf 138001528610971) (lf 138001528610971)) (node (lf 1126021967331868826) (lf 1125988427059118094) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089087) (lf 108861986488346) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 1080973869248479299) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445588753034933305504) (lf 8855364989270316662824) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 876611) (lf 13288874054) (lf 876611) (lf 876611)) (node (lf 3277077) (lf 1071972167417954386) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111941) (lf 3195219) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315365933) (lf 9372080975723843518480) (lf 7315365933) (lf 7315365933)) (node (lf 5436465169) (lf 9372026953419035902006) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279994892218925104) (lf 738667307118788620) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955787) (lf 3473785) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098981675520925860) (lf 8043492070646436053020) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116066455) (lf 141296371138568) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 9224416950041839468558) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437673615371) (lf 837756396606275614) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091067) (lf 6862999530218191224862) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 141303619682324) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 11006738468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1315079681447624741) (lf 1080983764853276739) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125358554284164) (lf 7822230229749414133804) (lf 125358554284164) (lf 125358554284164)) (node (lf 1621361844068098088) (lf 1319020) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293467))) (node (node (node (lf 221195) (lf 3375457) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 9371657641756916432920) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9372062984415078187066) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768820) (lf 9002749775282748817420) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322663) (lf 7527055294175667142684) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 88520081440780) (lf 8120901657) (lf 8120901657)) (node (lf 13946306040904549089338) (lf 884756) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 981886983818403978) (lf 1080956277062393896) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325111) (lf 9371783745845017919518) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 738678859909857306) (lf 14967070935) (lf 14967070935)) (node (lf 3227907) (lf 115462009143366) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 9150566939844758159404) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925227) (lf 1157559260223012968) (lf 1925227) (lf 1925227)) (lf 3162407))) (node (node (node (lf 112711552835723) (lf 3260777) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288703017) (lf 8043564126041450856472) (lf 3288703017) (lf 3288703017)) (node (lf 14564368595) (lf 9372062994310682837068) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040562678857908) (lf 1044912086612508684) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 1080943082922860560) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 725164211931660302) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084845) (lf 10067214358) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615939724) (lf 963865983540813870) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788214909369626001440) (lf 9298239963929923944478) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 1157552658589745188) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293449) (lf 134155988795496) (lf 3293449) (lf 3293449))) (node (node (lf 89464347826477860678565896) (lf 6862900443329807499280) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 9150485876150976970798) (lf 1679437) (lf 1679437)) (node (lf 13429734148749316948012) (lf 78074452492296) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3375405)))) (node (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 9371765723749927010320) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405532684431) (lf 9372080995515052818484) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407411798191) (lf 8560235080896750436360) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 43432789794827) (lf 3309941) (lf 43432789794827) (lf 43432789794827)) (node (lf 1523892) (lf 9372080980121890029592) (lf 1523892) (lf 1523892)) (node (lf 135804250415315) (lf 9372063014101892137072) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 115458251046926) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210760) (lf 810733699330375708) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 7895963155152276619294) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 91270269943828) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 130852219371546) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8191210140627843104910) (lf 1080976068271767619) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369609417) (lf 9371927866530652176424) (lf 15369609417) (lf 15369609417)) (node (lf 16443580645) (lf 1157552660871446598) (lf 16443580645) (lf 16443580645)) (node (lf 3211543) (lf 9224444021117626990696) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261243017) (lf 3342675) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 6862891440528599253016) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 8043699252721969889338) (lf 5436416017) (lf 5436416017)) (node (lf 132506789224625) (lf 1098955282677137420) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927837190414786698) (lf 3219847) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11437512784544570728470) (lf 9371657643955939688476) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076770979996205891734) (lf 891801246032773128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812229816) (lf 9224480000436622770190) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404224882845128286218) (lf 1116979577060089886) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 8855256897381701435422) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1157515274254319638) (lf 16980353181) (lf 16980353181)) (node (lf 1056895) (lf 137449960325156) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 1144046255204073539) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664488512367419458) (lf 9371765739143089799212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 132506789388457) (lf 16375881844) (lf 132506789388457) (lf 132506789388457)) (lf 3490077))) (node (node (node (lf 84671925944459) (lf 3490145) (lf 84671925944459) (lf 84671925944459)) (node (lf 131403519221903) (lf 6715371531134182948888) (lf 131403519221903) (lf 131403519221903)) (node (lf 1522266157846519874) (lf 9150548940839411433544) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104933028053) (lf 108861046964236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 8043591149838238384156) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 1157515273583230988) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163835) (lf 16778215444) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 33537051025429) (lf 819749694678155308) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 8043699237328807100446) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 17248239642) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163))) (node (node (lf 161631833538599) (lf 5829873768000938803216) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270279) (lf 9372026947921477763116) (lf 14564270279) (lf 14564270279)) (node (lf 8255299691) (lf 137449758998636) (lf 8255299691) (lf 8255299691)) (lf 3309863))) (node (node (node (lf 112710479126669) (lf 3244397) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 9150404799263056248856) (lf 7583703081) (lf 7583703081)) (node (lf 16443449557) (lf 9298276019115222040654) (lf 16443449557) (lf 16443449557)) (node (lf 66528440148023) (lf 9003083041655174840332) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 756688304778575896) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 8043699236229295472668) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185242) (lf 10805690382) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727329366109) (lf 137449020801046) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696870935) (lf 1144009971319988270) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 8043555127638289121320) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 1157560355171254308) (lf 2105567) (lf 2105567)) (node (lf 3293453) (lf 16375513196) (lf 3293453) (lf 3293453))) (node (node (lf 128104447402149) (lf 8043492064049366286352) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285802504204) (lf 9150512897748741242926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574799) (lf 747672307484491784) (lf 69826572574799) (lf 69826572574799)) (lf 3506479)))) (node (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342104577880981514) (lf 7896125277042280857616) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1071971074416623758) (lf 9371873831031705026614) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1080995317913600174) (lf 9076842994153359736840) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9961593105863934074890) (lf 3252619) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 93091568025198314593222676) (lf 6641539521041959993372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631495) (lf 10805583892) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 134149948997646) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 972878685320454294) (lf 927827290380328988) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 8043555122140730982430) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 2105364) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 8560235090792355086362) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 1117005965339246659) (lf 270365) (lf 270365)) (node (lf 15369576581) (lf 9298275998224501112872) (lf 15369576581) (lf 15369576581)) (node (lf 16443547813) (lf 14093533217) (lf 16443547813) (lf 16443547813)) (lf 3408153))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 96768634421388) (lf 6198817661073102192664) (lf 96768634421388) (lf 96768634421388)) (node (lf 16174948559) (lf 8043744288718243676218) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 9076473701182937939980) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 8043537106642709839900) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1157552656710696968) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979499) (lf 11006148628) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 102815008792731) (lf 783718698635870248) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 7527109338470707314718) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 1157552657650221078) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 891803992932794406) (lf 2105599) (lf 2105599))) (node (node (lf 99517413499013) (lf 5829855753602429288464) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762757849154) (lf 9371864818334892130348) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132506789159081) (lf 16778535034) (lf 132506789159081) (lf 132506789159081)) (lf 3490079))) (node (node (node (lf 42334217707533) (lf 3195235) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780697969049742) (lf 7527046284777389129752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14631469267) (lf 9372062992111659581512) (lf 14631469267) (lf 14631469267)) (node (lf 139104664461525) (lf 9396125708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850312) (lf 711647910458277904) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 7379535384781250838556) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 1157552656979132428) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1126027458379579412) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51129237020685) (lf 981879282807103532) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 8043735266125826129950) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 1157559254988521498) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 127557442535506) (lf 3449251) (lf 3449251))) (node (node (lf 12215189671) (lf 6715317483540607893520) (lf 12215189671) (lf 12215189671)) (node (lf 128107668906183) (lf 7600878309163263246382) (lf 128107668906183) (lf 128107668906183)) (node (lf 16779165931) (lf 1157560360539963508) (lf 16779165931) (lf 16779165931)) (lf 3506473))) (node (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 9371864807339775852568) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 9372026969911710318676) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684412239320891446) (lf 1125977980355641358) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 118209782161559) (lf 819738699561877528) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450011) (lf 8043744272225569259548) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356819) (lf 88520216379406) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672121417788) (lf 9076843001849941131286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52231030431771) (lf 1080962874132160564) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 7896026211044618059816) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 1044926383820439590) (lf 2105565) (lf 2105565)) (node (lf 3408145) (lf 135255903092846) (lf 3408145) (lf 3408145))) (node (node (lf 128105521160359) (lf 6420241635954756255760) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 9150666020136072118318) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 84671522357256) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3359035))))) (node (node (node (node (node (lf 1130628) (lf 3473729) (lf 1130628) (lf 1130628)) (node (lf 128105521160357) (lf 8855211853688846254096) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920488879407095822) (lf 9371765743541136310324) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507192090831) (lf 115457848393736) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653521) (lf 9150548914451132366872) (lf 11879653521) (lf 11879653521)) (node (lf 65427317907479) (lf 9372081014206750490710) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310192311) (lf 9002704740385986658318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419859607) (lf 1116976278525206552) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001394393243) (lf 9298239962830412316700) (lf 138001394393243) (lf 138001394393243)) (node (lf 999920078253867162) (lf 1157559254183215118) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 9445872513900345000124) (lf 90170288537626) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798358) (lf 981886979388497978) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 7600959370658021179432) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 1157559255793827878) (lf 2105553) (lf 2105553)) (node (lf 3178773) (lf 1044950569519480914) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454789) (lf 3408207) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 9298239956233342550032) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 9371909859828724056118) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695761) (lf 7748272099076415275020) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938927759) (lf 3408249) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443154597) (lf 7600770212876601507868) (lf 16443154597) (lf 16443154597)) (node (lf 135804116164759) (lf 725156514947497992) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955257345633878072) (lf 8781596013080202592270) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859676187) (lf 1134992876326379548) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 7895990176750040891422) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 17247862804) (lf 16980353243) (lf 16980353243)) (node (lf 140204310388959) (lf 891802893421166628) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319065) (lf 1135023662652096579) (lf 1319065) (lf 1319065)) (node (lf 125358554317000) (lf 8855220876281263800364) (lf 125358554317000) (lf 125358554317000)) (node (lf 62129453998121) (lf 15570575464) (lf 62129453998121) (lf 62129453998121)) (lf 3195163))) (node (node (node (lf 106507) (lf 3490139) (lf 106507) (lf 106507)) (node (lf 3154436111) (lf 7895918115857467949080) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 9298239979323086733370) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 90169349013516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 9297933718055750565916) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 1125988426656464904) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445885018) (lf 13288128532) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 837756402579759242) (lf 954855485616971816) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228243487) (lf 8855274911780210950174) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 1157559254720086038) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682362613892) (lf 7379382255796850196496) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14362984647) (lf 9298113870836938735660) (lf 14362984647) (lf 14362984647)) (node (lf 1117020815994978472) (lf 141302814310504) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260709))) (node (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 7379481339386699038744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200349672429731860) (lf 9150666036628746534988) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1135043461982617780) (lf 8560235083095773691916) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46732801187861) (lf 954842291477438480) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 8043618171436002656284) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 1157560353560641548) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135045110511911098) (lf 108861718052886) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 121506572230797) (lf 819750794189783086) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056831) (lf 9150566932148176764958) (lf 1056831) (lf 1056831)) (node (lf 761945) (lf 11007172644) (lf 761945) (lf 761945)) (node (lf 3178761) (lf 137453047332946) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 8043483056850111528976) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 9297996778346138517550) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 630578721870413832) (lf 68726792233005) (lf 68726792233005)) (lf 3260715)))) (node (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 7527055287578597376016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967695) (lf 8855419039062914973748) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 134149546344456) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43432789811215) (lf 3195253) (lf 43432789811215) (lf 43432789811215)) (node (lf 12483739828) (lf 9371927857734559154200) (lf 12483739828) (lf 12483739828)) (node (lf 103367511432038939215151126) (lf 9298276025712291807322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050661371592886) (lf 108861181181966) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 31337759301653) (lf 756690503801831452) (lf 31337759301653) (lf 31337759301653)) (node (lf 16845856923) (lf 6346436652957855711262) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 1157562552718147598) (lf 1810525) (lf 1810525)) (node (lf 69827243729007) (lf 115459056353306) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7010483411371519295630) (lf 1117002666804314179) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 581699) (lf 9150512894450206359592) (lf 581699) (lf 581699)) (node (lf 23757406274) (lf 13288611910) (lf 23757406274) (lf 23757406274)) (node (lf 3293461) (lf 1098993765584830546) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001391241) (lf 3227987) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 5829873772398985314328) (lf 7315234829) (lf 7315234829)) (node (lf 5436448841) (lf 9372062982216054931510) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074449) (lf 9395404812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113811198697611) (lf 3506553) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499191) (lf 8855148809891132719132) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 725164211529007112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 1107963581578444814) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029859659787) (lf 927828389891956766) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685058221) (lf 8043591150937750011934) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 135250735710228) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 130852890460196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 160531650773029) (lf 1135026961187029059) (lf 160531650773029) (lf 160531650773029)) (node (lf 125358554316932) (lf 9150395803058917769260) (lf 125358554316932) (lf 125358554316932)) (node (lf 1621357445551554600) (lf 2105452) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375389))) (node (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 6346436649659320827928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470404365078758056002) (lf 9371864833728054919240) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1675405039931916340) (lf 9076536751577721241612) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697059465) (lf 3408255) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 7600842270470639566876) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 141296639574028) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 15972810772) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 981886983952621706) (lf 1116985074618228776) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325103) (lf 7600959365160463040542) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 747686059164614682) (lf 14967070927) (lf 14967070927)) (node (lf 3252619) (lf 127556637229126) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348211239) (lf 7895891089861657165840) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877768) (lf 9298140892434703007788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 1108013062487457896) (lf 7449976939) (lf 7449976939)) (lf 3211559))) (node (node (node (lf 86321394720901) (lf 3309929) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 7896017195049270280216) (lf 3288702993) (lf 3288702993)) (node (lf 14832804051) (lf 9372081008709192351820) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 9076842996352382992396) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 1116971880478695440) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 9371783744745506291740) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 747686058359308302) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 130851950936086) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224588) (lf 1080959575597277230) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 9372026940224896368670) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 141298250907684) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 135255500439656) (lf 3326217) (lf 3326217))) (node (node (lf 97318121824421) (lf 7379409277394614468624) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495254456089575501) (lf 9298077843139431333934) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 13429788191944845393964) (lf 7748272096877392019464) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3391789)))) (node (node (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 8043618164838932889616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131406606491791) (lf 8043618185729653817398) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 945830695786921992) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 43433863536651) (lf 3342709) (lf 43433863536651) (lf 43433863536651)) (node (lf 1523894) (lf 6198817663272125448220) (lf 1523894) (lf 1523894)) (node (lf 119311441748119) (lf 9372081028500401651824) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 127552879132686) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107194376) (lf 837755297094647836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 8043537107742221467678) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 108862456250388) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747998) (lf 134150754304026) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140627843072142) (lf 1117004865827602499) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758963845) (lf 9150666016837537234984) (lf 13758963845) (lf 13758963845)) (node (lf 1908965) (lf 108862456561734) (lf 1908965) (lf 1908965)) (lf 3277079))) (node (node (node (lf 756688309946753156) (lf 3391829) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 103915460010125) (lf 7526974227183351070744) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965201) (lf 9371864826031473524794) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 82472767504396) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 927837191354318991) (lf 3244411) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 6346436651858344083484) (lf 12416639143) (lf 12416639143)) (node (lf 9076798002144061472918) (lf 10805641224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302006923448) (lf 10066509844) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404368998033204142090) (lf 1134993975838007326) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091053) (lf 9150404802561591132190) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 10805755926) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 945846088949710884) (lf 1056893) (lf 1056893))) (node (node (lf 95119098552453) (lf 1135043453861691459) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512367419458) (lf 8043618180232095678508) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136904835899561) (lf 17248977012) (lf 136904835899561) (lf 136904835899561)) (lf 3359007))) (node (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 7895963151853741735960) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 9298239987019668127816) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 891789699281633292) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 6863008536317934354460) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 747686058225090572) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 1071984262045827092) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 51129237069845) (lf 837764093187670060) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 9371864810638310735902) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1157552657918656538) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 135253218738246) (lf 3326211) (lf 3326211))) (node (node (lf 100617059377319) (lf 6346382602065745772560) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012103) (lf 9298276000423524368428) (lf 15638012103) (lf 15638012103)) (node (lf 909419) (lf 1108016361022341230) (lf 909419) (lf 909419)) (lf 3326247))) (node (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9371765728147973521432) (lf 7583703057) (lf 7583703057)) (node (lf 16443482325) (lf 9372062995410194464846) (lf 16443482325) (lf 16443482325)) (node (lf 69826975031351) (lf 9529622542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047977422454807) (lf 774702703288090648) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124059) (lf 9371864809538799108124) (lf 4094124059) (lf 4094124059)) (node (lf 138003542139091) (lf 17248141326) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1044917584170647574) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882915351) (lf 918833285130903604) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105535) (lf 8855211866882985787432) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 891803996489564198) (lf 1826977) (lf 1826977)) (node (lf 3162383) (lf 16509747308) (lf 3162383) (lf 3162383))) (node (node (lf 97318121824393) (lf 6420223621556246741008) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432077) (lf 9150548926545760272430) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 9126969352) (lf 69826572574767) (lf 69826572574767)) (lf 3391797)))) (node (node (node (node (lf 1188972293469110281) (lf 3391821) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1342130966965370924) (lf 9150503874056812068880) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1071978771065200782) (lf 9371900852629469298742) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1144046262788145326) (lf 9224416946743304585224) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 9961593105864873598986) (lf 3277175) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622757) (lf 6715326497336932417564) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068499) (lf 2105377) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528306077753) (lf 135249460641806) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969822190145161576584) (lf 963856087936163868) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 6715398556030482104350) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 141301337702420) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 945840591391571994) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270361) (lf 1135020364117164099) (lf 270361) (lf 270361)) (node (lf 15369674957) (lf 9372062974519473537064) (lf 15369674957) (lf 15369674957)) (node (lf 1876133) (lf 14094180434) (lf 1876133) (lf 1876133)) (lf 3424537))) (node (node (node (lf 900812294652559497) (lf 3424599) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103365905588364) (lf 6346391613663047041048) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 8855419042361449857082) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 6051225687487578062860) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 44533509398537) (lf 3391869) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292327) (lf 6862963500321660567580) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 88519813726216) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 1044925280483049492) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102814874558603) (lf 810740296400142376) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 7600896314765679738910) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 88520753250326) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 115459861659686) (lf 2105597) (lf 2105597))) (node (node (lf 125906229502117) (lf 6198790635077291409424) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 8855364991469339918380) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835670185) (lf 17249026170) (lf 136904835670185) (lf 136904835670185)) (lf 3522847))) (node (node (node (lf 42334217805837) (lf 3228003) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176731410598) (lf 7822194189957278826520) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14631485651) (lf 9372081006510169096264) (lf 14631485651) (lf 14631485651)) (node (lf 139104664461493) (lf 130851279847436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674638256168252833928) (lf 756683906732064784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 7527109337371195686940) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 141296640294924) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 84672461881366) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 51131384569877) (lf 1080958476085649452) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325151) (lf 8043744273325080887326) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1157560354500165658) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 14093746258) (lf 3482023) (lf 3482023))) (node (node (lf 12215238823) (lf 6862891436130552741904) (lf 12215238823) (lf 12215238823)) (node (lf 128106595147913) (lf 7896026214343152943150) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1126034058066739316) (lf 68727060930667) (lf 68727060930667)) (lf 3522857))) (node (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 7896134288639582126104) (lf 16174686383) (lf 16174686383)) (node (lf 52232641470487) (lf 9372081013107238862932) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684415537855774774) (lf 82472901722126) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118209782210711) (lf 900803493190197272) (lf 118209782210711) (lf 118209782210711)) (node (lf 8254873627) (lf 8855419025868775440412) (lf 8254873627) (lf 8254873627)) (node (lf 122610245066907) (lf 141296774512654) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792886373586534460) (lf 9224416954439885979670) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696838159) (lf 1116991671687995444) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 9371765736944066543656) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 141298385125414) (lf 1810593) (lf 1810593)) (node (lf 3440913) (lf 137454926381166) (lf 3440913) (lf 3440913))) (node (node (lf 128104447402121) (lf 6715389541134645952528) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197523471) (lf 9298239972726016966702) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584177088541573166) (lf 7748326140072920563720) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p34706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc2ba838b06ee1484192856d02c20db40c1812303262ce2845d097211a422a84bc73d0e8230bc2c1838b070a0b7c8499080a12b01b4003508b8e7a1d046178c1f098a1cfc61886430e8630b484585e11836178c5da873307120dfc35388a90eba1dfc84a8cbd20fe330c50a859504ee19b48438243036a170a84ac73d0e8230bc60f84c50e7e30c432187330d4e22b43af87db11521d743bf8743185a422c2f08c1b0bc62ed41c4837f2122421c121839507d206ac6e681ed0cda06d45bf508780ae01dc50a81a1210d424e16e82df16fe00d453b509184ea09dc5bf80331429423e2c1838b070a0482846c73d0e8630b439f8c310726306c2f0908b99820fa46e3508984ee421e21b80c6a10b09dc21b862ca107230445f5081824229da83fc58707160e2403b80dea0f341e4603507d8c52022c2f88262918722ac461507b8e7e1cf46188741185e307c3218db6a0f306d415650778ec61e92698cd310d2a348a6b0c6c31ac1307660e8549167141d6459885a9adf337c1148d6ea0e715f41c5837f02dd41c61878296a0df16747e9506d80a6053a418c4550ea3000c418887b0ea141ae1878146a0d306340a4476791661d9a7fbc7cf03a91f5e3eb8ff70775419e25283c6a0cb014c0035063853606ca830c73d0ab6162a82fc281036a0832563d05f06360c5c563505f957e0c8c576505d8aea106a82dc3770aea065209fc13f000d41660d2816aa0af15b438d88cb109941360d285292099415681c871ea0a7116c28350518122023c520504f84f208fa826c54f0b1541262a79049169d18fe3a184470c7d412e3a1863ea093148c29283ae948b29140468a68a08b200c1b64fab8b1e3eac1104beb8c4a18025a7c43b208a162a591cb4f0122023c5914b4f969e02345f55039a0720db2823c1b5042d41161ea841aa08717742c9504180a201fa81fc76310b140f63ae88a8a07715b43d888c1109d20de460883690ab1d8442a856ca0732004465c8cd11951e9e3d38795916a1e5281bc4dd0d6d1ea644e87a8a06b165c1d6503386160afc14b50318b7e1ae2669c281065e06d466a8cd3071940be140832f047306d411c502d8b7e198a3d9c163053a1ecc3fcc8ab0ff140ae1978281071904660d38118947b068c0d38a3c8fcb1f943ca411f834e137c08f5029834e047a813c5d31e59063e0d18351031d409604f881108ff22743bc447d88fe11f42b650238e421a423fec8cd0ff940862ed85928e3f1cd42a3871ea03f1cd438f501d8e6e14841b681631006406e46087b0a0331cec315836d110a221c403501791822202417c82f202b227445b50138b3a164a41ec8cd107920964668824a0231f84439c8b310e51d1e3a388730bd1403e3e781d090bb21742c74fbf8fa61e5e43d879697df1cfc7df8beea00b0e241bf80130022090a42fc1cb0e861cfc39e838906ee217c2ed86e305ea186430d824504ba10546aa9005201d204e4258812a01f3e6c0268ffd1f891d663eb84550eb220d2806c04b048e0892805cfdd0f9940260278fe2a00f003c7e350058ba636ba801cd69045636ba800c7590fd53ffe10e8ffd8ea61fa27fdc7590fad3fe63eb83bd1fef1d6440a4ff5894a04227f9c38f0e861d042e085c3079207841dc81d11026212c3ea482d8ea2000a407c80f0fcb22d441647458e8a000a3a7c7e5035e1d3c3e247cb8eb21f2a7f8c5d71f6d3eb67d6821e88a70e442294fef83663fb67ee87e09f5f175c7d74fcb80063f2c0d9478791661e1a419c84b106521862c788611fd721ec4184fe987ae17027f3c24904411f3e2c787cf116a21724b3c24d03a9217e4b3873f0e7a217c3714fe583ca074a7f1c011000d3f860a980ea8e971d2c3e781d29fbf21842c74fdd91661f023a6c89d0e993f667d682228cef19dc6014fd38e821cfc15386649f7f1d0c39f8fbf1fa5217e17a85931b66165c0e583770712097c42f8fdc9f3b35a40f28daa90bf09247ce87e50e9e217c2eb8fdf0e823f642d28daa9fbf1d0c4b7858e9fbb09247ce8fdb8fc61d2c3e781d09fb325c42c74f9d8bae3e746aa4fd78e961f3c0e74d5b8e9a000a4b3c73f0e7a356c4b386e49fab1d0439e84a30d113efe3a1873f0bca179c5ff49678afa15d428381cb06ee0e2412f85cd0b221d0439e8d551b6636bc02682491faa259c344868b09460abc7cd897583aa25b67df87ce92cf072c3a0873d070a0ddc6dd858f1f3625d44b889670ce20b44252896c9fab013442e885f0e961d3c3e787e50442089c115822f1ad2336c0078297038a0abc0f081ce9fa72ea42f08ba69ab7072c1bb838904be17343a0873d05ea356c3458d551b6636ec1248f9d0fca1d3c42f858f12cf1d0439e896712ea19cc4b84fd18b9a1d562c788630ea71d543a980029f9f06c47e6c0031f971f0445987449f9300247e3c04f000d3f1602682249f870ef47e0c80f1f7f1d2c3a4c7490005356e7d88d5a9f7b163c1de8fbb90ba3ee645a880e9ab717346ad4fb78b1e3eac1124fa7913a1f926adc2af05ea3e9c6ad804d1f4a08927d3c2af05ea3e9c6aa4fb58e9e3ece42f858e9f6309246d94faf9f3a3eb62c78fab8fca3ea644e885e9f4f09247ce8fa583aa3e8e3f18fa1916a1f3a7cfc04d0492175c1124f9d809a09241124f9b871e3642227c391089d3e6621982750b4e18aa7cbc1d7041d) (ReplayFast.packedGroup 6 0x1cfc6378c0b038e19142ce85991b9901ce0dd805703561cf43a08c6d0e7e31bc3a18c6b0e6601cc62784330b4608cc5de81b50372302c32285610b8237322b0c7410e7e1992119c2710bc60c8c119862d202e1fba039c1bb00ae06ac39e873f18de1d0c6358073002a00cc51081a104ee10dc063877d0eb61fbc2b08c0b036a2ef42f183230465158639e8073006a29f40198a210e8231b439f8c6f0c8a1e72039c1bb001e1cf43a08c6d0e7e31bc2be838b06fe01cc3228c0b036a200c0c2c58707160e240448087009e0372039c1bb001e015c0d587410e7a31b439f8c6f0b0e160c1c58389070a30bc51080dd009e01cc57b80870a420c940da8c0b05b206140708c18830b06743d940738b0e0e241c580dd011606ec02b81ab0e7a1cfc637874318d61ccc2c1857d070a0dfc0398bbd04e2178c1918ca3198208cc3f687f10eca1d7c3db88c50242349c0b586ff14fa043409185611a8206140c68b56985f06ec007857d07160dfc05d8c2f036a02240418cc380a205aa617c73d0b060e2c1c28c0b18321e7639e81bb001e15f41c5837f0f3a038457b880382d61fde02880068f3b1d0439e8c6d099a0b6439f8c6f063e1d0c635843704ee06840dd805703561ccc2ba838b06ee0a743fb875b0efa1e7440180c302260db404580ed02fe065c5ab41bb87120dfc11f873d0e8231b43a18c6b0376168c62785a517163194510873f18de15f41c5837f177a178c66f8059185d31962c3838b071200cc06f4c2f82de2bda616c7410e86170a0ddcc2f0e7a16643a087430afa0e2c1bf816f15ee170c39e8c2d181630bc39f8c6f0e8631ac2c3838b071206d40dd8209177a037c50a8a20986f16643a1874103ea170a616c7410e7a31b439f8c6f0c8a30b48378dd2985b1cf439f8c6f0e8631ac1c4837f185930be1bf83890e7a1d0c635873f18de371c616c5e3047e2ef260fc85b0b1d30763a0873d18da1cfc637838506fe190432282ad18151ec63d888c10f39306e3af88849833048453e4c078d761cf439f8c6f0afa15d41bf83770622142461b86c318c92ed61c2837f05592dfe004824295b70e241bf823a942b054411385e300b2022466f48238e861d042e180350b812066353875d87a219b64568887103108e600480068307004c053c00d042d01b63a187410e7e1cf43998c31185a30bc0538c19086613242d18183176a09c42f1862d11061d7440b83d10472015c39e806d14ee029c60c858707160e2400a801901be285211cc73d0e8630b40538c1908661d0461785a30e7e30c40c18bb50bc61ccc138862d11021d6c3f782391ba619146038323070a0dfc11985cb83560ab20c1c73d04721d0c6168741185e029c60c85a30e7e30c41c2837f104619146038183183617846e382ad0e861d040df81b50b95060e39e8741185e01b453b82df033e029c60c84c90e8630b4219866d16fe015c03e807715b6285413b90870efa1dfc3c0875b0eba1d7c3d8879f100e214c0c1811496ff19b439e8741185e1cfc61888230c8a301c0368a7705be1d0c61680a71832168c264843307120dfc12181ab036a0f445bf881d04ea07b43b187de90471cf43a08c2f00da29dc16f82390e8630b40538c190b461324219873f18621ccc6e986a70bc222b460d875f10320f44336c73d00da29dc0538c19002a006483f8a1480db08e46db866d0472029c39e8741185e1cfc6188389070a0dfc3228c07055a40142cf8007075601b411f466d84721cf43a18c2d0e8230bc0538c190b461cfc618858307160e141bf8bb50bc6371c6e98645180e0ab409083f38b2e003410481c484731d0c3a080a704720fca1fac1b504750fce39e8743185a1d0461780a718320da62d18daa847316542e040a78b0e08e400a8583014e0fac2d0873d0e8630b41f98c1b08621cfc61885e10a3a1d046178733070a0dfc60f805707ea207c411875b0ebe2204462862d06d209c413a86ff176a2dfc320864520f1029e39e8743185a1cfc61883f31836178465184310a3a08e400a8741185e1ccc1c4838506ee0f5c6e385a516fe08540ef8c1f00ae0fd4336881f0eb61df442788810ada029c50a827720fa030a053c73d0b0e0e2c1c480dd0152029c60e4c1f8e7a0fcc60d8239002a161c1c5838901be338c50a43f38472005439e85830afa0e2c1c2837f07e60e4c1cb8c1f1a4e048453b80e315b642340b7466d8472005439e8741185e160c1c58385099a42021f9c73f0e7a30c41cb8743185a178c5da838906fe425411f42398e7a1d046178743185a1cfc6188389070a422c2d085a516fe08e466082170bc617842cf8bb5183606d41c98c070cda191466142398e7a1d0c6168741185e422c2d28b7f0e7e30c48488035006629dc50a819f086e08e460d851d0bc2338c02b80c70efa1d6c40f83f299c71cf43a18c2d0e7e30c42f08cdf00b641ea11cc73d0e8630b43a08c2f211616945bf8033142a00d453b802d2126424484b8393072a08e46718bb500b241ee8398ada99c71cf43a18c2d0e8230bc2d28b7f0e7e0e241bf824320f606d433642398e7e1cf46188741185e307c3218743185a0e241bf8cdf19c6178c33682391769425e39e8743185a10dc3a08c2f099a067c02b80c70efa1dfc3c0875b0eba1d7c3d8879f100e214c08a818315b642360358006830703b439f873d1862)) (q (ReplayFast.packedGroup 6 0x168c26488189893166c3a0873f05321992622cd6d0456371a609c5950b2522fe45f8c5e9803129408142d585aa01ca5eac59b0e821cfc33183a1000d2ef6032873f0e7a178c02c8b0c970b00341ec83aa95df166c60047f18e7e1cf43f88aef190d2d360cf82df099a044c63686a68f6b215c3da4b0587b200f2577c0f31a912b262cd8592956b2b245828aef02622ad2564cac9169a049c62247bf99ba355c0a98d228eb70e241bf823f0eb51d8e3b187be8eb7161c2be83fb00e61d6c6d749e980e61d6c4f44b6b87b200ea584c0650e821cf462685a517092b26095812516d5282e17f822293d31cf41c4837f19be08fc119c23313d2017c505423380b6017456440658e861cf42be838b06fe0194119816f16112dbe1ec803885ab1d6c66f423380ca161c2be82d507f608ca549c08f19fd22f62c18575078612c216ac06507120dfc16a88bd19bd0b5603287430e7a0e241bf805f05a922f611f875a8fdb167c1d647b18b0e15f41c4837f047e0fec3ad807285ab08fc5ea408385b2067426680e10225019639f873d0e86325c3a08c9500ae0b54549819f099a0b7c0328c1301061ec42be838b06fe1e760b582b380221fda041c7430e7a0b5454988bd16de019460980110afa0e2c1bf8007009e014468780e11a2605cc675406580221cf43a188bd16de01943a08c9505aa2a4c16f84cd00ae1cfc64b85830afa15d41c5837f0f3a28a4041906f000e013c02887ed02d62c242908325177a038c63e82b301da03c40778c8500da12cc22b828d191a1b9462481271ac10ace39e874306fe15f41c5801100ca020c003805102d62c2432088bd16de015c159806d058a0a3469981251891020e0088083000e1cf43a188bd16de15f41c5837f009e0144683816b1aba05cc5848d411a8d020e0328a290f3a004439e8743117a2dbc16a8a930e7e325c3a08c950b0615f41c5837f0c8631f423c8007201201440b58b091a4e33c4092812718923234146845700da020c6424cf19aae1a546af4b9b9a6234b2514c7410e7a0b1c34547ed8e861cf42c3838b07120e1400a821701ba2e6c00b8a288f3b01941c2837f186e0ab40328c370e821d0c39f85950cc61fb42e0839300221e723edc8870fb52ef60cf8bbc98031d0439f84730cc51e7e455879e9713161c1c583890152037245ec8bd1fc51ec6584852101c22bdc3d88112900b20141b648bd8716013c5c440658022001c3a1873d07160e241bb804f00a233c412e905b18022dbc0468a2900ce0194039875b117a35fa687c16b161133c639f873d0e86325c2be857506fe0ddc027805119e2217c18885091a1e31243618c8c99c7165c2e04cc3882a187a45ec7430e7a0e241bb808b04ba091c60047b78e861cf42c3905d0c3d1d960cf8117018e1d863cf88ab0efd0b566718cc101da015c3a1873d0afa15d41c5838906ee001c02780511986416c5848b6f1a4e0acc03680fd190a151416a8127024a3234624850910be1b7c162825d19e2300430d824b1b050b5639f873d0e86325c1928521033a1ccc1bf837702c21ebc3da87650ec21edc46381870df60cfc35d831118910ace39f873d0e86325c1928521033a1ccc2be857506860acc0b087af0f6a1d943b087b7118e061c37d853f0d76142464642b386861cf43a08743192a0b5439f8c97064a1484399857d0aea049c64685090d76217c37d82b3117a1fee46687fa9a831cfc39e8743192e0c94290838b20b62dbc0768741192a1ccc2be85751aba341c0938179191a142435d885f0df6361c45e82c50eca01b43fd82d50565349e39e87430716416c5b7873f192e1d0464a85830afa15d432086430c8a31f460984791a4e042422f82c5051a1424624885f024a3542693c73d0e860e2c82d8b6f08ae32340938d5499c7160c1c5838500120482661c57d07160dfc6614cc187160e142c1811c994740ec0b04c6d915e31ae42b87a298b309ac31648bf8b4e22fa627c7430e7a096c30d4c2f81fa40a257bc32502c528563a1873d142a168c57b4a158e861cf450a8c58983b0e241c29046837716940dd4c19980e2132605c79f115621423afc75f0f01301e46687b69187230c41c4bbd822e1ec40b1489b916a226a5c5c59d0cc92e26028905a96af2b6c3ad47b380ca001a3adc7430e7e1cf43ad87b3192d2bde2d48b9a94fb16740e34a158b4a2e2245fc01b19791fc63a0873f0e7a326433a8c868f6717945ed475b8e861cf42f085e717a9020e07786751a9101ce039873d0e8631ac39f8c6f0106178c56d8bbc810701cc3ad80830f6630746e985950fdf0fa41d547ed8e861d040ff85c28f6708cc3ad80730f3b15f41c5837f000e2b6c028816b03091df63b187848eb70044119c38900e61cf439f8c6f0e8631ac1bf8243177a178c6b741bb802e32f2041c07315b601cc39e874118da1cfc637874318d60e241c28bbd0bc6371c2d185a5189e2e2c10b8015006600b45108a1515ee41cc3a1873d18d6288421b873f18de2ef42f18ca3064609c4039873300ae020c60e80c700a21df4603875b117e1be2039c73d0e8231b439f8c6f0e8631ac0dd800f00e62e2c2d28233177a07142f185991b8d0ed61da85619f76163a119c7410e7a31b43a18c6b00e62e2c2d28dab0e8208cc0df874300e6170a119c7410e7a31b43a18c6b00e62e2c2d281bb001e) (ReplayFast.packedGroup 6 0x2f467540698e7e1cf41c5857506ee01a40358b7280d31cfc39e806900ae161c1c4838b005e03745168741193201942c18575070a048454a80110f06317c3ce8017174211f4675808f0eb51e76017873d0e7e161c1c4838b01ba28b4034858300ca1d0464c8057070a048454a878318be0fac2cb80110e8632b423e85c28f07133421b82770342168c00c80c707a210ae3c2880d103901a639f873d08562dcc0348fe288570e2c2ba837700d70acc0ca40698e7a1cfc2c38389071600bc06e8a2d00ca15d4034806b08362f6c6378c790bca2a4a0afc38b0afa0dfc401402f8e7e1cf43a08c9900ca0e2c2be837f002a00bc2d185a518be2e8413a8035006600b454a8a2d033e0b7c26684370856031c3b287830f0a1e0442b880d110e202442c87a1022a057c401847d80621cfc39e838506fe2c3407180e118fe30541c982ad036a02220afc73f0e7a15d41bb838b01da065c5b987330afa0dfc665816f02fe0604586836d02be15b2215c73d0e7e01943a08c99005e168c62f85a5174200cc5168035152a09d400a838b0afa0dfc02b842b03e609942f8847d02de2c3402c80e117b606d460a447d80ae019421b873f0e7a1d0464c8a95099a0b7c0cf80310e66045c3d18857111218a48398b0d177a016c5ed8c6f036a0e4c60a8c7f0c8e34b2215c05700ca1cf439f8741193200bc2d18c5f0b4a2e8401a8a950b420e241c2820f084200c439f873d0e8232645148b9a884300c439f873d071615f41c2837f02de0ab458680e1182900be01783e9005e09d4032873f0e7a1ccc2c3857519f63654210847d0c5610ac3ad447d805e00c46e68275002a1cfc39e874119320e141bf88851116221c40687df08fa2a5401a8ba105ba07b40d586a19a460ab414d8c1488fb1e844568ca11b2a1cfc39e874119321ccc2c1857505be133435281150cde122407686a084eb019439f873d04ea09dc5d08033145900be00a873f0e7a1d0464c80650e66317c21984c908fa2a543ae8cfb1b2a0f4440d8857111210843158f9904ee2e840178a2c88431cfc39e85870aea17c41ff842118f11d763a0874319c509962c3857507120ddc132447d88fa03b439f873d0e82326462f84c900ca10cc00a819f05be04543d2880d103a0f423adc41b18f111f639f873d18be00541c5857506ee065c5b98cc1152a1d6c23e8d3c8eb71cf439f8cc1152a317c00a87430e821724104875d0e7e1cf43a08c9905be00c40328733070a0dfc1568c150eb620623aec73d0e7e330454a857506ee0e2c0cb8b7318be005423e8d348eb71cfc39e857506ee0e2c0cb8b730536344423ec73f0e7a1d0464c84c900ca168c21987330b0615d416f80f1190e12dc337875d0d49099621082650e7e1cf463c8065180a17e439f873d18f21d0c602861f0122340a0b5c8570f05020e13b8437018500c601885a10b36190439f873d0e8232643a18733071615f41bf80830f3a11f43ad816f161a1ecc54a82df099a1a9c45488ab0efe05ac63285c282d7067400a80650e7e1cf41c4837f145a00dc13b8437041205aa3d9c0310106166c411475b8062020c2cd873f0e7a1d6c4118a948eb7015c041801500621684320873f0e7a1d0464c80650e66067c16f84cd0d4e22a4455877f0eb64224516475b8e82020c018847d0b361d0c01985c28d4312dc64343698e820da20b5c0c700b2090c5ed40838e7e1cf43a08c9907160e142c18121152a133416f86410062168439986a7115e215c3d1819f0d4203b408a847d114e230440f85870afa0e241bf875b0f660e4c637816b02de037c5868a2d0106005c02d8c15174240bc16a416b80ca10c439f873d071615f41bf80570fee05ac586851f07e11ece39f873d08fa1d6c3998641006216841c583850b06048454a874119321a840768b4d0b3615f41bf8c7f075e038c586816f00d62f523cec47d0eb71cfc3a0859b0736198a350c47d00620f5c23e873f0e7a1d0464c864107160e142c18121152a0b7c01885a10e66133435388a91156220c2cd80650e8615d41bb8aef09623f4c331839318de10c424387f118620b442e181d7180a2d5c62c44878e821cf4344447d8e8200c42cd83698e861702018c38b06fe15f4018879d02dd08e60288238830b06ec5d040318e7a1cfc0188c5f00ca1cfc39e874106d23262018c73d0e7e312460a8b0d0e823264032838b0b060e140188121152a1d6c008847d030a30745d081bb0f6628b223ec73f0e7a0e4c63f80e31a3900c639f873d0e82326401882dd05be2e8401a8a9480630f6400a8aef0c821cfc39e87411932019439985830aea00c454a84cd08fa16945d08033145a09dc21b86a10d4619bc2578c87090e31bc1c98c7f01c6347c6268d18890f067428f805b018e1e143c0880d110e21643d0856d090e0452350c065086e09dc39f873d0e823264266819d115222bc45588570efe1e8c063811700b6038c637839318fd11f639f873d0e8232640188a95099a0f6400a8aef033a190403287330b0615d46918dc10d4e038c45488af18fe22ac42b839310a21e8c63781150862147c076847d0962321a018c3d9002a2bbc0ce859b0c821cfc39e8741193201943998031006a28b45d08277086e16946e08d95189a1a84454866311560e4c3bf8c6f00b6031a626c73f0e7a160c2ba866f090212bc64348198866))) (q (q (ReplayFast.packedGroup 6 0x1ace3a086b28d631d043584191834606420cac1a303291cbe39e872e8e5b1cf4396472b8e7a1caa394c73d0e511c2639f87088e0f1cfc38347058e7e1c12381c73f0e051e8e0d487a28843069c21047d991561f62405c36d0ada40fc405485b8b1e2d5c42d480190020db2406c36d101a202a5fac18d01652fb620a83c693d3188c30d4879831a41b2211c05313d110762c78fa910f1099e211857308390986130837304cd23362e78dae8c07175430140ab871e02aa3f9c8cd0fe52f867dc87c297b736ec2408da297ab00341f54b9b973633da5a6c5d50e1e2d325e7c04902e640923bdc84b0ef52ef624483bc8e9b01243a6438b8716161c1c480dd0012036a5d2c6950cf9283e3a18a0f174a16a42d28c50974b1d0c3a08c710b4e314a44fc87b113d22e643d88b8941f1d0c3a08a0e97430dfc1bb885f06212e6e5cd8db2973f0e3c1de8fb90fc52e6e1ff8d90972b06cc3e0c58f20ea1f025c8cda309de35525c7c7410e7a019464885a517292e363a1873f00ca322c3608c3e970f190c5c848bf871e22fa5b9c89d10f12d5e45987c1035d1b3638786cc969b1b3445bcfb5116d2cae63b8bf50bee31c250ac483143122163a187410e7e221233bc7410e7a019450a86770b4e3172417c6cd105e1152586c3911fed2a562d285a717d92a4e2448fbc945b063408448bb891228623f5c7eb0d9a1ffc45d4a19871e3f0a508c7cf03a5283e5c68b8f0b462e1a33bc7410e7a28545cf46038e1e180a036c7410e7a19dc03686730ce22f7a036c73d0e8219dc036867517f127a60c680b890ef22d443b48bf9ff20752454cddd15de3712432c8650b1d22166498b990b52315a411c6c50d8600b240fc2ff1b7d20762fa8a11011e2caa40dcba70bea2e9240ccbb70d822f3a401c5fb0bf201923f8ca0f143602644f847ef811e024459443b98b1e3eec1dc47df80e61d0c39f8c610bea2ee42f18c628ef32c8c50c474d82e6027c001874d0ef11f5e0ce80e305b6045a32ec65d0b251efe14180da8f671544398467797c219dc5fb47b19f46087a3d2c2c1052e0d4408047a388960a2c06e479d86721c223c2c43908351e0e22085250b1518ae39d862a8f03112406d475d8e7e0bb432b86b482df06940b7475b850608fa350c3250df911f600685970fdd108607e82e5005d0da62b7857307f50b5626885550876162a13ac56d1832062a0c2c1a100b6147c0b1403185be13342b68c0b022500be26a811c805b00bc1c585870afa0e241bf802d0062001c027805302da061406f85870afa0e241bf823f07f627a20c2c59707d20fec1d5403180621cfc39e874119320e2c2c385830afa0e241c2837f001a0044009816f01be0ab40908b0d145a305454a80e11a5a32b4323801918fe0e6c62f40ab8fae074a016c73f0e7a1d0464c80650b0e160c055818504ea168c2d28c5f17420fac016800684eb061416a81bb8026001a0c2c0ab005e022c39f873d0e823264032838b0b0e160c2be837f009e014c0b68b0d033a06142d185a518be2e841f58033002a09d401a8a2d152a10dc16f84cd018a1e0444387a1022e038c070842118fe30541c981b513d1061639f873d0afa00bc027837f071606120afc3fb075102ae017873f0e7a1d0464c8065071615f41bf80ab18be168c0af9009000e0616029816d0f7e2c320afc00d00260da2055c3d9070a0e2439e873f0e82326403280ab0b4a2e84017836900260e2c2c385830afa0dfc804800701be014c0b68b0d0242061454a80e301c231fc0af8c1481570f641b480130e7e1cf41c4838503762e8410a8cbd005e1cfc39e838b0b060e146918121152a043469e82c5000e040405581de837700bc39f873d0e823264032838b0b0e0e248478a95037628b480480de86d31cfc39e8741193201941c48385042e2e842d282d485bb1d0c3a0806987ae338a017c02f05ba0f5c16e8069005e1cfc39e8741193201941c4838505aa16945d083d9042d0b76034873f0e7a1d0464c806518be168c3ae82d5806237346b6873f0e7a0e141bf86a084cb341c67d86951a15057e1c98c1d13d101ae16e81ec80d300bc39f873d0716161c1c48069145a037406d800b07b2167c1d58067000d01a6017806907b21cfc39e806900d600540328437005e0ec43a08c990e66317c2d184c9079e206c42b87b111124212035c01500ca10dc13b81a1005e0ec439f873d0e82326402b80c70f0a203440e806b18be168c26483ce80d70f640174069805e1cfc39e838b0b060e140908a9500d2015c007806b18be057c656801717420f5c0c2c0310e7e1cf43a08c9907120e145cd8a290429057e39f873d00ae01ac62f838b070a160c0908a95017600bc3a08c9900ca057c1eb847d030901ae39e873f07160e142c18121152a1d0464c878300c901a639e873f07160e142c18121152a06ac032857d06fe05bc0358b0d01c6038463f8c150b3e01a402c805b17b631bc0da8393174230b445f40698e7e1cf43a08c9900ca0e141bb8ca90f06005c62f8ba10726334c16a402f8e7e1cf41c585870b0615f41c4838506fe00bc06e8a2d00d204840b78a95161a01ac071842118fe0da41c983eb18de30dc02d826505aa413c3db436980d21cf439f858707120e2c01780dd145a1d0464c806518be168c1b48cfb197a02f466e43698b3e0da2035cccf195a) (ReplayFast.packedGroup 6 0x17cc2c750d1835e1d2e3a587c2a19f217442c85b09f5725b40e9476f8ede205240dc7430e7a206a601c2491f552ff627182f50dc92f0e0f981da97573e9c112485b90061d0c3a0873d17fa17d4601481b90b6206c5d5485b90061d0c39e8bbf0bee2f0a389c04704411bfe114885a8c5b09dc21b83250a42067446388890dfa1bfc314862d0d3e1c4c1b650cd8c2e1cc2865c2e70d6d0dae0d0884f109a1d7c3cf80c506d6045a864c00501b60364143803ca18f148c28450c580260eaa19ac335047d0986130826304f60772861c35b032900d601a82ef024143062cd847507aa42fe00883aca17b140c22e50bb8d2a16b27d2c29505260bd41578fa51f3d31c61228c70a173002c8324d3d8ab6106269dcd3d1a760e3285bc101216b135409050b38df6420c82250b1855e0772857c2b103a542b623d846108b542ae281845e99d715740ca47ab844e33aa09bc82d0f5604da854c32f04f20e32853c6e90dc6149c81d50a58cc21b9a851c227205e0712850c6950c99427e009859f20fa0a241d5909d8886412a7ebcfd70fc5426e151830ca133136c08e5097850a18ea849c89f0fa54246222803aa11f0abc0e9508d8dee1454405508b87563ee4642508989020eea843c43d078542160fa81daa07340e438e508185d2085283fc2a7052541f6009859f0c7e0a2414281c4a0f710541e1863f0c3941e61e4907588f60f12839d00110f9355e1f48d568113129483383c508760222836c439074d02261e2845f07ba3f8a042c089000a021282fc45d08b6124c7f1505d881635b282dc6e70dc60d643d950518dd21b84196870aa07f075c2e4503b86661c2a81bc2e70d6940c620583db078540be0f0900ea05711ec1dd502588e60eb280ec1e703a5405e2cb83d707553fe62cd8473075d3f8e27b84fd0b153f4e373870b06de1cc27e1c47308b53ef6065807e9f77204c1de416582ca051a7dac43d0c753ea640983ba9f33176c5644ddd8c4a16ba6e9c2531b8f07e40ed4dc5829206940b3858a9b83118c2284ca19f4e32823bdc77b0fd1365635a85c29b0f003401d4d8388c2114a6bfc00d07b20eb26b6c3d3078535861eb83c29abf078c0d74d5d849608826abc00d2069354621c83aa9a93091c6a3c2b103a91ef63de836c9a831e5c07c4d3591822282699c24703a920ae415884e9a630f5c1e24d2d8b2e004481a83ab099e14ac2c54d278b8a17041788d2389a61ad268fc4e308a934767f682209a33165c2c94d1386f208ea688c3c908c20eb2687c1e3201d342e17a8d07855e0a5a681c2f5052133fe123822099f7032401d4cf187960eea66fc0130b3e089c66f8ceb83c20712671c2af03c2077266fc3ed0bca0eac1e485ae99a707cc0e04ccf8532332e34a864e998323042c74cbd821a32b607c879710590c361828294860f0c1c18642a9855207c453e4ca98b3e22d2186c30d0719328617a8222914f229c84186fa9933094c64bc1ef03b532562cf800f191b0fe41d74c87845631da642c3c9077531fe14c866898fb10f463cc289209531de0f481ae98e30abc0ef4c6f88f60ff41e34c6d9ab61d147d38fdd0446318e0d98c6185ea227262fc8330f91317612d81da98b30cdc3854c5783be077412281e11899314e1e48c5187fa0f0a626c74f0441312605e8d5b0ee6018a618c7c90fd206bc11081e1185b09140ed4c1d8d2a217460cc89b0cf92e6e42a88d496d70a9c5224b058b3e004c1d74af78722000a522c30f052923064198450916b004c0e448b38e923ee41dd48ab801e1fda44ec2990529224e1c887548eb30e443ac482f872220ba40ec5fb103900c60cf8030911b067480e48878be22e6a43dd05114891f5e26387d690eb00345824869801a2daa350c7370d41215e0ce8af690970ba481548478e8240c2353c7390d4d1a9639c86a482c306740b04163833a058a38dc7350e351c7639a871c8e2f1cd438b47198e6a1c62060c1a101811a8e39c86a28df31cdc37c43b7871e0eda1ddc38f0775031e0d080c681870684061462d8e7618b208bc19f022d044e0cf8112822b067c08a46fb8e6e1bea37fc7370dfd1bf639b86fc8c531cec31447ff90ae211a3dec8570f79000e3ff80028f371ffc3cd47918ffe1e423b7c7ff0edd1eb642587ac8f33212c3cc478f90961e3a3bac84b0ee91db6425876c9057221c415483f915620fa41cc8ab1071205e455881690872304421486790f6224a3d5c87b0f551e3643d878c90c7227443a4773913a1dca42cc8b510d11da645a876890a722cc44648519166219a2c7c8630b1d15b642c856c909f214c2b6484d90a215b2404c84f0ad9201e426856c86db20241b64757900e0db2001c757000530563a1873d0c3111461c8845088ab0e4422a41878336061a0c4c19b031103160d080c4877b0e3c1de418b8336062a3c2c54f0f091ece39e87b298171d0481b479d8e7e1e723dfc1a90f7d1e060d48780805f069c01747ed80261fb2602c329209d020e0d0808297f30ba482f40df8352037a06cc1a901b1035e0d480d681bb06a406e40db8352036a0b4c1a502d105b60d2816c832f068c0cb41938346064a31ec7430c7918ee3a1863a8c731d0c31c46378e8618da5fbc73b1f3104860d381208237069c08d411d834e0472385c73f0e151ae63a086b88e631cf439846b78e821ada35ac7410d69)) (q (ReplayFast.packedGroup 6 0x1bec061869501161c5c2f8841e827f09941e483c30b0e15d4217858300e636fc13283c90786105409e842f171209141fe807d09c6168c39f873d0b0e15f437282f51b5e36cc2e9860110fa400486280131f8a087c1fd8d55044e04fc820442f827a09941e483c3078a01f427180730e7e1cf42c3857507120ddc0ef844f083e36fc21786e5000a003c06f80b101fe0c3c0c9444f80e61d0c39e8710885f077c03e84e300e61cfc39e8dbf0dca0e241bf828d000e07240cfc04f047d04f622783c90b4609941e2813d078601f403987430e7a161c2ba819f03b610bc01c86f10192107c388c61b0bb636fa378c3890b0e036c0528006885f0dfc1c4823b00ca14f426487430e7e1ccc2be8009004e05bc33c8a0717a62e9c5318ac5034210d4134851506920b7c192880a833f0f242d185a904ca0f1409e837f071208ec227806500fa14f426480730e861cfc39985870afa1bc400483fb0cf22f4c5bb8a63177614540eb819f085e21545d988d5068a19cc38d46f1889e0f2413283c30b0e15d401c80a90b07107c30a8592889f0f2413283c30b0607740ef802b000e113c2c946799ade08ac1178cd48b070f2413284210789113e2c385750c2a02bc20f413d827a07cc21081dc84cb36442c38575030e1cf439f807d09c61b842ed84190b461d0c2be838906ee0f2c6d98cb903060fec7e48cf704c6221c1258bf2830f01cc6df4183879219e465c413d801607cc01e40a7801643ca03ecdaf0b461d0c39f85d300fa26cc60f88730bd216841e4888507da060a03ec5d300e636fc2d183c904ca118403e8db718962bbc7ef90ed1b4501f623087410e7a1a543228dbb0d161a2423d807d1b460e44430844e80fb1d0c39f873d08ae04f4372407387921aec03980651b5e174405386bf0dda01f40c382650b0636dc6258fdf1fd6118457786f108f6113c6d146f180ca1d0c3a0873d190219c434484531151160e35d857d0aea2e4c28242658b0e15f41d6819d874e066e00883fa830f1d0c3a085870afa15d46448c670a120acc1fd407d9b5e029c37680730e861d042f3818717a20e241bf807d0475061e6d785a1079201cc1f680a70bce16a43a183ab200a060c5bb413d851a303a053cdaf0ba201cc03286bb07921d0c3a0873f0e7a1ccc2be85751366324c26480a70a0a322c411853d1722307c623812310e617a42f5842f0a260994337819b160e04f45b681870d11066e0ce832100be328a0c3c7330b0e15d40cd834b10aa201c46a8c07203e06240c385f1011603b420f88bc84cb1d0c39f857d0d7615d42828c8b0a262e4409180650a7a1d0464987330b0636ec38886730ce230ac64184b301da03f407f8a9116da067c0c382198ec615b2053c73f0e8601cc2c985a11b5e0f2444280a70d76161c2be838906fe0ddc2ee8219188e0c441328747047208fc1fd8bd30de231a23a3c7430e7e26cc2e883c907120e1410b90c507da1d1c60f42658e7e1d043a18c93079215d41c4838506ee1eec10b906f078a0f0c25284150c2a065c1c5826517b22ffa3ddc1230e861cfc03283c90aea0ddc00a83c50786129420a8615032e0e2c5ff8b6d144e0d242a58435011a09a43dd42198e7e1d0c03985930d7617742d08daf0792221405389b30ba215f42ba882310ba307c645885910e614242f485eb04322f325eccb6d011a289a10cc22707da0f241e1861504322fba5e6c3c9110a16841c483850de2337c10b46f184721bc4585c00d20c91bc639f87410e86324c032858707120ddc3db80db04ba289c0eb805d185619cc67340a78e7e1d0c35d83c90e821cf434486f1188e208c64590eb014d1bc63a0873d0d160e241c2837f06ee0c44514828d041e085400581c90fee08fa33cc00d075519de38786788307060c1d544e990a6307a03ed06f1b6d01ce6d785d1193e168c21986bb079216843a0873d0e66161c2be85751b06178c37886f30dda17845e68c4b1b6e19dc5ec807315de3f7c05383fb1b4614147f5846100ae01f46488b0b09de13a40b08451203612f44044d839b5e17442d183c90b421d0439f89b7173a3f7c60f886710e6029c230864b1b6e060c1d583ed0bde41bc801418387120e140c140a7a17e029a5e6cdaf0ba21aec3a0857d0aea1afc2f186ed189636dc5778da30a0a2f347ef90051fd6360c1d647bb831203143af87baa1eb07940e84b9d87921d0439f88850b4e168c5ce50f383e60712878cffd0e2543be14d81b0a1db3fac22948bf87fa22fa5eac5870b062f52875c57d0aea115c28250e983ca06bc80581d0a1cf0744438cffb10e143962428ba4a1c70abc870c2990525323e37186e1061e141a625c3911b462e4e5778db6971f0e446d18b8d9b762bbc34a8db697071a546dd4b0997062c244118b8e97071d0c3a0873f171a208c35f8c47189616945c14b8d8e7e2e3464785a517261b045c04c8f8e821cfc64786c11881437e1c4837703ba097a5edcbdb1b21437634a8678813f05cc04f50db8bae1c4a3f5c7eb0449436645c87e6a1af09340e850d580921d4a869c24903a11d3e3a78222837b06f414a438b8b0e0e2406d838b0fed00a601480de9657420c404406f80a6051c03780b090b7216c3a187410e7a2caa59ac24903a919ee33d889f1fbd029e2c3857d07120e143f680a702bd29ce53980f1166931260218c488be7) (q (ReplayFast.packedGroup 6 0x2f6c69c845f00da14240298bf4805335ec6d7802d0e861d0439e802906463e6c6c881831b56174c12485c11b660f241da861e864701940148d7b1f621d0c39e8cc2805335ec0328daf005a1d0c3a085d3064600a46c881831b56170c2e081e1079207443ea87d110263e9c1dd841d1a72108c6aa885f103e3f1220ec47b0912121c6dd406da0123192014c06d1b5e174c19180651af600b41e1904310be014c05a80070b0e0e240088028864701b46d985870aea1064191837f85ba36aa191c3fd1b5e1d0c3128beb12de1072036c0651af600b43a1873d0c3e10541fe8d9103063fcc6d54065805a164c1bf8dbf19ee012c6bd82471b5e174c1c4837704ba1d0c39e85dd0f6e187c0328da300da07543e88fa70fbe4032036cfd51b760abc158806d094a34e2032cdbf1b5e174c01687430e8215f42ba8391089a141403287a7055e0c8c6dd806d077e17046d58a95201d01963a1873f00ca2ffc35f8bfa8f4f174c7fb437f99ee35ec6d785d30e7e1cf442f830f20e21b9437182af0a06176c6d18db307221cca09fcc43024a2c0a04fc049013d00b639e8591027e36ec3d3802d0e86186420a861b07120ddc514825c827f0dfc016873d0b221d0c30c87a7082a33dc0258daf0e7e04fc3718dbf0ba2186c12282250fbf088417f822f0456355466d88ab1ad10dfe7d3837e8f4f1cf439f8591027e1b8c6df8daf0ba21d0c016861b048a18642c385751f36106c6278d7b10ca3fec132cd0703a904fe2c8802d0f4e04fc67b8c4f04c904fe6d787a70ba61cf42c882f50e8600b430d82450c32161c2ba808b0096106c112813f1f4e0dfc6dd47bb858a34e21bfcdaf0ba61d041c4837f0b3e165c2cd8d69047636ac6db822b0d2a25847d947a79b5e1d0439f838906fe36fc2e8859f0b2e166c6b48dab1b6e1bb43d3823b045628a45c18bd68f4f16443a1873d005a186c122873f07120e146bd820f1f3a254480745c9894a117a217d059010901f61628100805b00b403e81b915b501f62cf8daf1ad208ac2278db3005a07843a187410e7e165c6d5862517a62f444af807d0f7510ae21583ce80fb19143e081b0805b36cc01687a71b5d00b621787df00fa1d0c3a0873f0e7a31cc0168689077e17244428daa805b161c2ba873f0e8610bc3ef8c73083e01f46d7859f0b361d0c39f838906fe00b402b82431ad208c45e9402d8e7e1d0c5cc8741192600b42cb880307320f641df8c7b1906208c3388d7503d23312401c597110a402466e442f80fa36bc2cf8db3119a1d0c3a085970b3620bc6b48dab1b6e1bb46df813f1b761a545cb8803085d04fe2c88fd5027d20be2cb8daf1b6618946d548238e7e1d043a18c931b9a191c5da8c10903740f442647df9b660ff403e859f0e861cfc6b487df005a17d45cc8803078517ae43185ea9007165c1ec8dab03d232e23efc59f1ad20ff403e8daf1b661d0c3a085970b3636ac6db862507860e641ec8cb903d22e1c5cb407d9b5e167c6d988cd0b221cfc39e8f9b00fa1b8c17a87df100635a41158fac8fbf167c1bf83890476161c2ba84191b5e36cc3a1873f0fbe2f0463986250b2e31123efc59f06fe0e2411d85870aea10646d78db31036179c3ef83950b2e283c622481b8b3e0dfc1c4823b0b0e15d420c8daf1b661d0c5df87a78c4a165c6d5407d8b3e0dfc1c4823b0b0e15d420c8f9b1b5e36cc46683771ad23644115881b21be097c03e8daf0b3e35a41158dbf06fe0e2411d8db30f4e1bb43ddc59b1b6d1e9e3a1873f005a17d45e94763883a180a3a3c04b013904ee0b9804902761e9c07d47338f9e259a388c70f105d1bc61c787548cf32d0c59880f314850ee637b880a876b0ff41dc418380e63e6c6d785d31b22060c1fe83b51b7616843a0873f07120dfc42e8fdf1f72216443386791b6630542ed8dbf0de236dc376869518b619342d88bd5053207840e3823b1ad208ac5eb46f180e60ed46d785d31f3621747dc8d9107762bbc5ed46799b5e01cc31280650b5619c41dd43b59b2201cc1da85ad8e821cf48158688876b36bc2e98f9b0ac1060e0398182830f19c41da41839b5e174c6c88f9b077101f651482c51b762a4c69c40738e861cf42c38575079201cc7cd818700fa176c30d8619048a106c62780a91b5e36446bd85d3079632e4006902f007501f6039838906ee01f42c38575083236cc42d82630afa36441e5818320120fea2c1c5e7044104fe39f873d0afa15d4647407380e604fc6df43238e821cf4345413f8792160c3a1873d0bb6186c1e2847b182a105412283231b5e174c6d18cf70722012c09f4583879201f46d983231b460e446288daf089e18947d9885d16e621645f585ad048a09240f081db1af5113e2e78db2864736bc2e990211b5e01f41e483231b6610be3a187410c4a31444d88fb310ba2dcc42c889b078a2fac2d6847b048a078433e81db039a35ea191cfd51b7504fe39f873d10ca3f7c8008feb044a2ff422a413d8e861cf42ed813f0c3101f609e807d00e636fc271873f0e7a1b94132cd7b061e217a0d0c3911b463f545c7413f8e861cf41c48377082a176c12e861a827b09942d1806500fa14f426485a900e60f242d087430e66161c2ba8389070a0dfc1e1813d027e085c11d8b9d03b62ddc28a8323171219e44fd8057034210d413788090ada2154841877d11aa) (ReplayFast.packedGroup 6 0x339c67bc04b19e9339e8048cde9803068c0d38c0099c701346a94cdf808e336266ec79f100906262a5834b0311336e19286fa99ab02346644cd380223362662c28d0201330e18286e299730ba417081dc86ff148c2a6837e88ab13bc22a4ca386060e3264fc053031a21e4649c1470a5205ba648c3df0785323e01b803d08921efa4f9c9f301de273a120cd79056234da11ec23d06f609020e0c38106f20b8411f81c0991700f401b84d10892162a3b0c277086e18aa25cc2df099a04543b080c4896b12e42b884b4991302341a3818a99070b8c13d81d70429320616f86a298fb226c33f418f99020a5c0c78351032a128463e4c8186ae03fc0ca8c7d8aa6117a63dc1df03ba0a4c14b834f04f60ba4152838c98eb135c26783c498e71a4434584990d7108de2b7857b083d08d611a8237071931a61ac85570d0e1cc2633c3bf17d2431429587ec98cb0f1c30e861f0bb6281a62dc63f210e412a628c4d30d610b2e16581de989f120c2284c4b88920372623c43d0c6d31160f9800b0b3242140e380a7186f07741aa82e1005130d62cf81c69857149c3844c1583ea0b9c0ee4c118aa21b743964c0f89ba13643f64bff86ba2e622adc55b17fb0d643964bfb8c322fd63108bf384fe412a5f7c54d0b16134426787ec97d30b542aa87ed099e162a5c4c54d17112f9e376865096572cac37d4bdb8a6605ba5ecc52f02dd08160058205038d2f5626784b697a7111c31e4bd1801607cc5df4bcd84b6077a5e0c52b0b152efe0e2832f038d2eee2568104976b07d40ee4bb38872107a5d3c00b19a52e863458691173b134c35c477780461d9c3bb4b998ab643325cbc2ef02012e4e086802497231a5458685b0806b137c01a4b8f8b7e085a577caef01f12e360ff81da90db227c4364b8989a21d0a5c3c16f02952e0e1718b7681ff0d5c07f8b7b8ab2065a133c3570aba099c20f8197087603fc1e24b7785020ca41c64b7183ea171a5b6c3bf08352d3e0d481a7169d2d566a781531a292d3e0058b4e80fb068c0d3807c969f07cc01b4b1d906a114258cc04b000529fe0d481a3034e29fc4e7808f148d2c4621e860f04fe18f2586c81310dd2c262238636960f15640c84af581f60ef4577c79b10292b6e26785550b152b16390868895731b7414b4a958c36188463e81da95273ee43b48fa1077600940e9847b02160abc082477180c6008c3b4877095230d442a981430325298e342903694a7134c35b4a2b899e115c2594a298bb6304a2b5c5670ad215ac36083412165211e1788846944f0b6432286a2940f155c5034a0f816e02d42ac80ff06ae014c0c94a0786b21a1c39649fb8ba61c4a466c3370e1122f627082f3024122a614580de910f079c2d8887103a521f643e8593110b182431d487d8b66412a430d04b0c76217e38485db10b7304c385484b895a0f1a417c4e10d71208e5298b7b01c62ae240fc3330b26176c384480387ca171a3efc5250a561172014c0292151022601480888f7700a469647b7805237123d3c02920bd1e0e0148fe2860f00a4183474380521e0a16ac02905a91d0601490488e7f00a4826473d8052212a2d6c029169d162e014858a871b00a41c64587827e2da22bec12715d915d65f38be90d7e2f92243c1f303b9113e2a5834b20ad10761a5871c876b217442c8ddc87172bd45aa812518690e262818148870b2a6458e812b16310dfe22b850686ef032401c432390b2226c2d88ce30cf90b760f381d08343004c0e2418385fe089209ec22b035d01ce5888b7d01e22952036d001044500b67e68d5e805300b4014806d030636ac3a18741186e35a42e181e11b5e08ac0d78fdd0ba63e6c60f406d805a161c2be857500da01cc1ec8b8507860fec804841e80e732e409e8db715de068403682dd1b5600b40398daf089e00a41c48385145241bc6dd8d69042e07a40ee8323219d04f609e81a180da36cc6d782dd1b5618943a18741034226c209ec06d1b6636bc16e8dab0c4a00b4039844f0052307c42885ab0d2a0dda036c37f0e861cf4036861b0bb636fc1c5802d00e600a40ef81db03c236bc2e98c1f10a216c409e832306ef28a46dd43239b4600b401487410e7e1a546db866308c2330424287ba827b3f545c6406d9b5e00a42e9802d048a096c67b804b00da36ac2c990210c2a36fc1e3813d1b760c8c6d1838b10ca40041bb8224871736bc3a0873f034226dc3768c4a86ef15d41bb9067032e36fc67b804b00da36ac0148daf005a1d0439f82f505fe0a5c6aa81d707162c2487586631b6e1a543768a2b18ea023c5b843239b7e09146d785d3005215f42ba8391089a21942829001044a0bd458481d7052d04f6514802880db36bc2e98029005a1d0c3a085c3186e075c6b4822b18ad019634a8625136100a6014838906ee097c036802900ca10541e3847b182a17341228d7b076a36ec09e90671a720ac40ea87d31f42227c42e83230cfa06846d5413d80da00a4032813d1b7e105460a85cd048a35ec01687430e8215f42ba8da30a0a0e4480781e10b8636ac7ce81e7161232e485c8ba0876b01b40148065082a30542e682451af61d0439e8fd50d16368c1578b0c86470b74036c029048a01946bd802d0e861d042be857507120ddc6c8818304be36ac2e185c11fe607841e483fd03a230543ea85db10260eec2d6847b083a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9445288b111962034137826904ee2b0c5688aff212e18342f887191569131633780bf1baa1cdc0d281a913ce068c0cc8589070e412c6e88aff04ee168c2f0880d15e20e2c45884c5091f0e4c57d42b5852e1a1c22f40c186361cdc37581a3034a2ab419f81a913ce0dac05f8585070606642c4838701821b9455a8dd5056a412c35b86b91ba22bfc33786410c4a09dc38c88cf11ae420c40686fb05ae146456a865b15f50ad605f8dd5034a06a44f382b515fe178c56182f9198e006400b8af10b7e2af217cc3e903520df41c381a7007e00e41048b7e856b06940d489e7034e1b142dc8abd030f00fc00b8cc681831bac2bb837501821cc439681158bb61b9a060c31b0e6e068c0d28aad067e06a44f3836b017e06642c48387034e19bc341868115b2041c07782d31a961c8431d8aff04ee20043fd82b4817f15dc1ba86bb01821cb40c386830d0202fc17f81a3034e041c2bf837d0d761c240d48199034a16241c38b45142e310c5738a79187a305c39b8521064a03d4260854505a60d0c69f86ed1a8a1aa48258c3f04ee10dc40540bf8d7615dc1ba872d0cde1cbc2bf837d0e12068c0cc81a709ce13bc27682f906ce15f439b80bf024e161c33c8b430982213441f848e817f1cdc0d181a7020e06a40cc81a51542277c56b8ae501de0b4c1a184c1091e34fc420883d0de641dc4008807017e045217cc1a3034a1b0a0c3c0c10afe0df435d8709034606940c382f90d8704c409586c315650be635d857706ea1cb4337872f0352069435f82f90dde161c09389df086e10b4574860b15c11bbe1b384cd05be15fc1be86bb0e1215f439b84ed09ce06a40cc81a50b120e1c0c588550b4222bc82586a30dde202c35e812713be09dc57446bd8352068c4f68277168d0be62bf837d0d761c242be83670aee0dd439785f10e5a19bc35e82f88d7f068c0d28b49024e2baa2bec1a3034a15f235ec1a9034a161c093834713be2b2c21b860d15d1161e0d481a313da10dc2168b470c162cfa1b3c1a3034a069c51a812714850be61b2836306ce13b427381a3033206942c48387099a062c42a85a1115e222482586a30dda18a45a3812715d1061e35d857706ea030439785f10e5a19bc2bf837d0e1206a40d181990b120e1c0d3818720961afc17c8b45142e310c53c8c41187e1cdc19282df099a09dc21b85870efa41dc406817902ea0bf6041815302250be60d481a303320be417e836b024a2d9c5b489f50d7a2d9235fc1a9033206940d38ae716062c044f38a3b15fe0be417e86bd8e6e0b7c2668277086e20342c3c8b111161a8c3768628830f1aec2bb837501821cb4337872f0afe0df438485a105fe061a2bac1250a422da21b5c1a3034a069c52481251475062e39c82df099a206c35241878be206a40d18199034a069c5a28a1718862b9c53c8c410e6e148416f84cd0d4a22b44578c1b0ec230fc3058c390a9210b442a40c18afe0df435d87090352068c0cc81a50b120e1c0d38ab50e6a161c35f8b45142e310c5738a790a9614840c5818704de09dc1398269103230fc5c08575212e412c2dd85bd0c1e31046198c39099a006421a808f109e0dac3af81530181061e0d28ae70afe0df435d87091886148419281a3168a152c1a581a714f206a450b8735033216241c3875706da203446b88b1203e19bc3de8c3f209616840c38c410b7230cc21a84cb1015061e0d28ae70afe0df435d87091886148435e81a3168a152c0d38a790352285c4c38735033219c42668c3d10aa1a9c21a842d0dda30cc0c38c39077e365a3dec199101a222c0d38a790352285c2c28383086e1d8440585a1099a1adc620475783462d142a5834b034e29e40d48a170e6a16141c1819905b60b4c16f82d71702305c6208c090d8a30fc21b87570d6e3f8c33786851876407c61e84bb17351d5e2d085bf0c5630cc44484cb10a91b162c483870b76412a0c5c57f06fa1aec38481a3034a2ad42c386bf15ce310c1928b450a960d2c0d48a170e6a16241c385f10c7630fc2fb8277086e15d40d38a790352285c0d18b4503320e1c1ba825f04c6022c0c58c1703ae2e0400b82db0d8303143af8756831703bc16987bd0315161e0d181a50d8a1b042c346bf8346069435f857d8afa2d2a824c37d070e08ea2dbc2c705260b1c2ed87210d160bb40ee85b70cb2164a2dbc2c70e421a2c81184d30d72176c2db8592a05f0b84168502b86060a52805c229035d33fe0258cfea00b0bac801c4db0241131626286430d453fce3968a290e613f8e176865b0d713f5602480029f9b11d423b858a9f8b0f1c5c483c29f6301340014fad878a10ec1e34f9d9fde088a7cdc00d0751373629283fa9b8b004403f4dbf90b21f0a6ddc3d9078936de00290689b67157c3964daf8bae163a5f7c5250fda11045f74c8d802232326d5c5910cc60bb43354b83852a0b8414b4a7d869a07245c18a7c95b710e43ef845f15b611726d1c46d206936462e78c1e9b070c2c16182969af708a47f081b31aeb1e343e34d6f85760a841484d699f662dcc5f54d5587ae165c2e24d4f846206ba69cc1b320160752301c2450c051c462428710984f1c8430c4c23854e29f25b0c1a3034e308c5b080ef15092d8e0d181a7184e2d8c0778a8a8e2317543884d2d879207842e34d158352068c0594d078352069c006803699cf) (ReplayFast.packedGroup 6 0xdae060851d091e045c0d48a17017e1b141b58437187d14760d18b45034a0d2c1a18ab505f6305a247c1a501822b9c0d18b4506fa15fc18e83251812151409f436b834e29e40d28ae70352285c0d18b450b0a06641b6904518d6420c1b18c33108e04b461d851b098e038c405817702250d8e635816b09960c5a096c6410caa04fc29086fa822f06a450b827304ee2e043628c3e818302fc0d481a3033206941b580c1024a0c644fa81170ac615a42b384c70982132c2668b5d16be2d445b3812d04de2ad41b1848f101a09cc13b8b17067e2d92247c58503460b6c16b8b17165e196c42343638b0a0e0c0d188d711921c6c33786b50c821954247426f8b0a15dc1c183750d02061635b81639fe61ad2096c1a3034a0cec1a08b3305f62ad208bc1a3018204940d489f506320dac05f8383033206941be812d162e005c13982db02c62ad41b18b650e7610dc0c2833b16660bec5b385a5022e1d9406380e10efe2cbc81e87d90d4e01ac32085ca822f0b6c1398017034606941be838700ae01640a98385022e090c3d081ab0fb601aa0c2c2db04e6005c1b6826f02d606121b1c1a9034627d40cc8589070e18ec305838b16b602dc594842d0fde0cf464d86c082c70dac16d81a9034604944fa8273002e0c640cc8589070e1cd41a0826f101a0db40a988d702d6031c2b284370e3a2d942f8863a825b068c0608125035227d41b580bf033206941be857f02c604b41b182d305be0b5c5998b67165e1b145b2843705f62ad428e866f0d0a2d7c2a1871b11aa21542ba85458cae1c2a28ec1a3034a049417d8ab5035227d421b83190b0a0e0c0cc875d0d6e40dc2ba8b690dca16843208de10df623144638c1b10aa1c543b042fb8b0a15dc1c183750d061adc7f99036825b0bec09644ed8aee0dd4373872c89cf0e1c1ba825e898b075c1c1837d0afe0e1c384870b0d9e0454273438b8b120e1c306863a825b030409281630352068c4fa80bf033206941be85890afe0e1c096826904ee2ca45b288850c760cfc2f8860f0c1a2d445ad8ab50dd210d42a387090e3a15d45cd412d818204940b181a9034627d418c836b017e16140cc880d100a0db4464879f02d60c5c5a8812d165e0e2c5b388470c82195c2ba848f8df62da21c5c0c1024a068c0968b2f06d606a44fa819902c60c64402879f06da05ac18b8b51067e2d94406883b11920df42bf838b0e1619043308b5d0a3611aa096c199018204940b18319100a1e7c1b580e1025a045a235c0e308d50e2e0608319024a02fc0d181a506fa0e1c2ba8b690d421bec32285e3165e0fd41c2433f8b120e1c2de904a862f006421a829d822e06160a980c682c7068c39d873916ca1b145b3412d83460304092837d0b1215fc1c3812d0e761cdc5b2886116d104b606081a3024a0dac0d489f500322d440708319033206941b687b5030a0e2c096839316b904b62c4857f0a36058c02b83fa81830dac1c181a9034606640d2837d0afe0e1c55689e7067e0304581870b0c8204b432b865515aa2bec18a82d701ca131c64e826f157a1b1457f8277100a1e7c3fc8117053a005400c81ab171e2bc2137c01704e6337408b412d8afe0df40d280c116061c2c32081a3155a04b419f81a913ce0dac2c4838716020b7c266826f20962bfc13b8437091e131418b831515862b542768abd002e169435388ad054e1d7c1218057018d13b61be838707e913160d281a913ce10dc13b84cd05be1ce4320857703320dd4406880106da22c44458c070fe605ac3538c810b4616943378af10e6217c431484c5034a06a44f381a3155a16142c485490a8a05ec57c8afd018a0efc00a83ea898b174c0d28921098a2192273d013041d13162e9857706ea19bc39885f1034a06a44f3827703462ab47fd9001098a2b441108b99045e2be40478082898b322404690af049d123e0d281a913ce0e1c2c480c116060dac58082df099a09bc8258aff04ee1ce42bf837d0e1619040d18aad067e02fc0cc8ab50a960bdc40688d711621c7435386251b5909be0d28b010e7215fc1be87090e1619040d18aad067e06a44f381990b120e1c2d08a290b2a1a9c31d88b115fe09dc4068317062a2b0c56a83f50b8504563678c128183068c0d28aad067e06a44f3836b0b121bac18d80c116020b7c26684c50dca123c2d0811504de09a413b8ac315a22bfc3069096822b1bac37284cd05be1cdc2bb819906ea203445886a50cde0454398448f8dd60b7c26684c50dca1cdc0d281a913ce15dc0cc8589070e0dd48258aff04ee10dc406836d116205ac635848f0d4a406433785f10e61123e46481a5070e16248258aff017e068c2d18af1091e1be437e86430a3a2bec1c9838a891f06941c3858920962bfc2d18af1119206a44f38437099a0b7c39b892103462ab405f81990bc2177c1c5848f0df615b4321864502f605dc432808302261e447f0448f834a146424744c58e6e06940d489e703462ab405f8577033216241c383751baa13143968ab50a96139c2d0904b15fe09dc312903889cf068c0d28aad0a961cdc0d489e70332139c57f8277086e203440588b10dea1a9a273c1a3034a2ab42a587370352279c0cc8589070e18ec2f8871d11a2235446b903d101a1a9c13486f515a22154307842d15f1131639b81a50352279c05f81a30332162433784c50b42)) (q (ReplayFast.packedGroup 6 0x72c2f885f704be2c820acc1a3035227b40d28aa100b60e4c59e41178b120e1c08b4155834606a44f68589070e10dc21a8b471676045e2dc904a820f00c40d181a501822a8428b81a913da0d9c0cc8589070e2154404856d118e1f7480d88370efa41dc0838b4720961b142dc8b13167609cc16d8316820f00c40d181a501822a8428b81a913da0d9c05f858507060df42bf862304ee041c320870b0d7215f42d086a10bc2178c59e8385022e2d040978b2d05ae0c5c1c98b3a825f068c0d489ed07060df40978057018e005c15681b5162504be1be8387048616640da83930b89045e0d181a913da0694550837d070e038c3248857165a015c12181ab036a2c4c00b82db03d9041e0d181a515420df42bf8cdb16961c2c32a846b168103060188367034a0df42bf812701821c2c08386bf0caa195c5718ad301ca346a083c57f06fa030438481070dd216443858641034a00c4093811715d2068c55a87350a7e0d9c16f84cd02ea369c2d18add02b206940188127022e2ba429f81a3020e2ad439a81a913be10dc2bf837d01821c243748367099a173448b812f017e066442a88d510ca055480085f7044905d634981a9034a277c5748437033216842e086a7115e21540acc5130a222b7c1c98ae2818305640d481a50062049c4ef811715d210dc13b81a3020e2ad439a80c10a7e0d9c05f81990afa1b9428a8dd51bb2178c3128abf1ba205d435f82df099a202c42a86f7115e1a9a0bac1a9034a277c17c8cc70032005c56e85bf157505660d481a50062049c4ef811715d210dc13b81a3020e2ad439a80c10a7e0d9c05f8585070606641be857f0be21c7446988d5183618ac2d0815b0e1215f428a8855099a1afc0ac86b882b7176c37441598c82233c84188d50332069428a86fb10aa0c7c2638ad30cb62b8a08bc1a3034a041c55a8735018206a4018812713be14fc1b380bf0b120e1c0d3863b209617c42d081130e3a15f437288d111aa235c28a8dd5207a045c35f86c50b72061c55d4117835206944ef819905be133435388550dee10b44068ae104d2183c5654107818206a40d28031024e277c29f80bf0b0a0e0c0d181990b120e1c0838ae90c76412c1c5860b0c0a044c5658ae1016e05642be8269011a10b467e8d0d0e6e1c845148d090d6a341435f86970d320ee2083c0c1034a00c40938367017e16142bb838303460dd40d3811702b605d435f82fb04de2b5c08380ef1a961c840c241758be206a40d2812713be2b2c046843704ee1cec48b812f0a7e0d9c0cc84cd02ea215440387f51112301c127862b191216940778faa82eb06941be857f0a2a2bb40bb870882b700c409381a5018215dc1ba815a822f030401881270aee06941ba811702b71cc4397866f02b61afc0ba851515da05de367815882eb00c41b384cd05be06a40d2812713be10dc13b873b018214fc0cc837d0afe0e1c0c5880b10aa16944578abb0d461904385857d158e0c7c1fa8ad282b715dc1ba87310352069409389df086e09dc39d853f06ce0e0c0d1819906fa15fc1c381a705f609bc56b810715ca03bc1698d3f0982350c3128d3b0d521c2c6a2908d0af9045e0d481a5024e277c21b873b0a7e0d9c0cc85f10c26185c570808f02b2045c35f82fb04de2b5c57280ef098209d208bc4cd022d05660d2837d0afe14542888aed15c604fe32e870a822f06a40d289df086e09dc39d85850332162442a88070ada2224412877d0c56102406285a10b460ec400a83eb15b903060d481a50062049c4ef8917025e0d9c05f81a306ca0d2c0bc8175068e0d0c55a8acb15ae0e2c17d8ae90d7e10dc25c80170ea62aec3ea84c503ae073c2738d890c261c842764031834606940608b45006230fc08b834b068e2ad41c58be4822f06940608ae703462d142c48387006230fc31d904b022604fc19285210be2069c53c81171882133416f836b0352285c05f819902b22ad42a5871d11aa235c42a880d085a09a461c860f17c905662c483870c7606a450b81a3168a06641c5860b17ca30e41348549085a202a0aac54b0839045645386a682270df42bf885e8063069c0608a79022e310426682df06d6069457381a9142e068c5a2819906fa15fc1c38277086e00c409f87090e160454089831d064205540ac8c09176e1d9400b83f5170104560d38a790352285c0d18b45034a0d2c0bc8175068e0d0c55a84b917ca305c08a8015002e320c5c0411382ee10dc13b880b06da055c0ad816b18d6020c0b9811282ef09dc0bb403184ee133416f8325006205de0be817b02ee0db40b58c6b05f900c61928521086e09dc26682df101615b40bc81750efa020c0a98030822f0dac06081a714f2069457381a9142e068c5a280bf0b0a0e0c0cc837d0afe123c08b82db05a60b5c5c08c1718121b1417d8c3f156a10dc2a5851d0e161ad4423813f0cde30cc29084cb089d14760d38a79034a2b9c0d18b450332190432d8657187604fc28d84c716550dae06081a3168a02fc0d2837d0b1215fc1c3873b0e6a1cdc6528c3f156a04fc096c6cf10b6412a08bc0c10a3a123c08b81a714f2069457381a9142e068c5a280bf0b0a0e0c0cc837d0afe0e1c1b69045100a05ac635836321061f64619836b1702005c3eb8c3b025a1c2c35c813f0b4216e429086a103da30fc0d584370bc6031c5db80570485) (q (ReplayFast.packedGroup 6 0x31e0d28031018204c40d1812b02262a742bf837d0e162acc18d8515018606a44ea806b155e10dc13b873b034e28bc05f81990b120e1c08a8809109e420c3af86fd0bc2178c552838507f608ec02b81b5018e005c54b41138182068c0188131025606942bf837d0e162acc18d8515018606a44ea806b155e10dc13b873b034e28bc2bb819906ea0b5c08987310cde0454426880b207a0cec5138a9f05f62ac208ac1a50346069c51784c1099a2aac1378ab0822700c406081310346069c0d2812b145e0b5c2bf837d0e162acc18d8515018606a44ea806b155e10dc13b873b121a02fc0cc8ab50dca0d046ea8ddf06da202c2ef86490ffe130466084f08107030c0d28031018204c40d481a3025627540358aaf086e09dc39d81a7145e02fc0cc864101062acc28a831b0df6231c42a84c7098213345548aab1562196c1378a9d156a0b5c2b540838186069401880c1026206a40d1812b13aa01ac557843704ee1cec0d38a2f03320df42bf87090106195c330865f15622aa42c982df099a14443678855156a0d0417b836c810715fc1be80c3034a00c406081310352068c09589d500d62abc13b873b034e28bc05f81990b120e1c1ba8a9d062a0b5c0898ab506820db4406816b11ae1c742fb8a9b04c6022c041805707f608fc552805d0709044e0d281a3153a15fc1be87090352275421b81a7145e15dc0cc83750e621b3c33785930cba194c5548ab10a220394692818b0c4a34a2061c031018204c40d281a3025615dc1ba85390a7a13ac29d8aab156a2a9c0ba81a500620304095813103460df42bf80c306360c545598a9d0e16041e32f881e8187030401881310256068c0d2853d156a14ec553861715360cf430885f1034e28bc29c8aab04de2ac416f81a913aa01ac557843704ee243409980bf033240642d18aa3077e04fc6cd8fc1076d01ae01880c1025604c40d181a50b120e1c31d806b0a7a14ec55a860b154d01ae01880c1026204ac08380c3034606942c483870c76412c0898ab30636145439b85a1035227540d38a2f017e066442a884d118e1f7440b86fb00d62a8c00c83d080d719040d181a50b120e1c31d904b02262acc2d081a913aa069c517838306fa045c19f8ab1152e191400b827300d6172c54e41078346069c0d28a2f0996133455181171561030e06081a3006204c409581a50b120e1c31d904b02262acc18d87370be206a44ea81a7145e02fc0cc8565085a10d45538aa302aa183c08b8ab515362ac41a0826905be40e2060c031017e06a40d18199034a0df42c4857f070e0d9c0608aa113da04b408386bf05be030c2b28437085a2d1c59f863b02aa183c43085f1156a2c842be834904d20c9481c40c380620d9c08386bf099a0b7c09681a3034a03045508517035227b405f81990b120e1c0618ab50a7a21542b688d50efa41dc08a863b0be21c741b2831702ee2cec00b833f162504560188367020e1afc2668199034606940608aa10a2e04b40618ab50a7a215444488c711aa04a40d489ed125a02fc1be857f168e1d4c09781150be2056c38e87170e120d8434a86fb0af904be2f98760822b068c0d480c113da00c41b381a51542041c35f84cd025a145c0cc80c3156a14f45a38855025224b405f837d0afe04543848fd10dd104560d181a5156a15f4372862d0c4a3762061c03106ce041c35f84cd05be04b40d181a501822a840948517125a02fc2bb819906fa16242bf838706ea04bc42a88af118e030c31d8731168e19bc35186410e1615f435085df0ea9030e096803106ce041c35f84cd034606940608aa10a2e0664097856d20ee1df442a88af05be06a44f68589070e05ec59f811520960e2c2d0811316421a9c2be82690122190c18b80c31682056459d4115834603040bd8b3f0be204b40188367020e1afc26681a51542145c0cc812f0ada41dc3be8807104a0b7c0d489ed0b0a162435e8115062e05dc59d801507d60ec4200417b8be204b40188367020e1afc26681a3034a03045508517033204bc2b6885511120b7c0d489ed07060e1c0aa8611168e1af408a862b0b4a2c4c0bb8015042e05e62cf859282ef41dc3be829c825f00c408386bf0346069406080bf06fa15fc1c3853909d614ec5a18b3f02aa2d1c09781770c2205e409f87091baa37442be85e30b4a0e142c98b13037208ea09fc721027d05e60d183bf1676168c6d3413f8b0a15dc1be857f095e1b9c09f845c82ef15dc1ba81758e6215dc2c484190946367a097c0c1034600c429d8b3f02aa1af429c8b4306ce041c35f84cd05be06a44f681a5154215dc2c483750b420454398866f0d4a22bc1b18b3b077e34f208ac5a101821af40d18b4700620d9c08386bf099a0b7c0d28aa10a2e06a44f680bf0be2044c3b0857d11122204192816b2106045435086410c8619142f085e316822cb459e812f070905562c483870c1618ea083c12d0346030401881a502aa05d408385390a7a2d0c1378ab4825b068c06080bf034a0df42c4857f070e1cec39a8737194a2d1c55a812d169505d60d180c1034a2a8401883670b0a0e0c26384c109962d045a18b3b04de2ad408b86bd02b205d435b86b91fc61a1432a8b2d166215f418f80e105ae0d144464175822e1af40d18b4702aa06a44f6838706ea16842df8b13002e0b6c063877f02d61f6444481eb0c56) (ReplayFast.packedGroup 6 0x222612582249077175c41d48859dea17547774881849208ac0268220830701340c1487d8aae1cba379c5d30ea61bca357c04902e6216c416460387fa180a1eec3dd0d5e1702430c6a90186171c1448fb490bf1a4c63f485b8f2e03ea42bcfdf113e044a426cb4f10992156086829901d1213e24288c0909b2f445e181f3014e07740e3827906aa32e41c64847a10a07d40e38c370389210665c80289077013412490a3022d20be1a987309047105412d8c651799207e335866310370bb4529460187fa180240cc5d31ea11d36123874c8cdb175c7b943cf8cda0f3a40bd0110bd9203e2cc85911932096c83d480b8b9e2faa402c22b044105ae2e7816a8d43043435048038bae3d823ffc10d01d11ff66df8ddc8ff7128c1e347f9882610342c547f58ab202ca3f9c24721e91f3e3e78d328fdf10441e347638baa1d8a3f5c0451c491f760238e408cbf197c37146c597da105412d8bcd18ba1f743628a0e8fbb2fb420a825b179a3174507803307851f6e69a8ba48fb30d5412e47d79eaa16547a747bd879604340f3802488a7118c22947b785ce1ae2329c351032505ae312816a8c7f0c5c32986330c7d1ed64038825080d1ebe40b88208e3705cc38d47a1808e08a47e5479f8b363e3a3cec55d03251e4639086e88eff08a4831477d853635ea097c045053604ba3b2c23120c51d7e02386f08ebb177c4078c4e8eaf096c54a474b8ba222dc2b347458ffe231a39dc28520951cde2e982228e3b0e3c02587528e37122407d47198c4a1c5e0f390e70b5d1c560f186fd8e9606c237cc0490ea91bde2e985d91e711bce1158c308ddf012c3aa46cb871e4352362c2870d7d1b0e58c88148d8316445fd46bf83b6077c17182168d7b174c42e46a7859e0772352c29b08c61a82351cc5f21dd1a860748d7521dd1a663e590ee8d2f15842ef46838ede177a33cc4d50235197608c80368ad315a4877465b9e3e321c6ff416b8c0205ac87a465784fa0e32302c5d30c091956163868c8ca71644316c72117ea0c5a315c3cb03d22e4a308c483077918162eb8f5a8bff0d6c0c945f388c60d822efc4830775172e15b81de89bf0a6c41141198232047426f803a8b73153c863458788f60f1a2bec4a5078915d617686b88adb08ac0268fca80ff06940d4807e8ad70c9c14b45698eda1f222b3c6ed0d9515960d985ef10c61f122b1c5d9183d15261aa82968a8f0b2483845458bae219228bc34d0a2d14f636b853c8a87124c63a845a8a7b0cb438345399fbe04346a0451d912e332a15ec2bd172e077228bc34f03bd144639086e08a1b3a4c34a8e908a170b9408e44ed84fa0372273c49307ba0f12265c24503b1131629387028983219c32744b98e421a2a257c2f10d71123e163829288d7092487a444f85fe3e7a21bc2f5052910b61ee849b078910760f28408870b0e1466544098562074c8498ba488031e6407c43f58ba63a621e8c3d1201d0f7e291858a87a321943aa87cb043606ba1dcd0631ced0ede1ef83c4876b078c6f6438b8ca20e1643387c686ef1a4c346436d8bb2174c758436b929e433a1b3c5d318ad0d961248fa486c7173c6b44361872233021a4c34d19450d1613f887c820f041c81d43438b9e0ed21a0c5d90fd50cfe02887b68677167453e43238b3e319a0bdc43902f50c7e1c7800283830b8c0e0431d8b2e200a18dc00906ed084e1c78bbc8423084c1c08210862f176c613431587ca368a17ec54d14550bee11789fa85f316645b8413386a604ca17bc4d91fc50b7e1af8db285af2d3c62242d389ba211a14ec2f3105d09d62698a6284df112c454426986a63042127c59f218908ee29a879c83db10fc06d41eb866e062e2968708830f0b140c38cb90525061e162818585260a5c0bec327055905ee2bd858108760eac1d4859b08f105de286856f0a1505d624483ba82d72dcc3e8415b859e077a0acc2c90525055626485a30d4904fe135862a82671b742a8872e825f3f843c38744825b214c32841298d2a0c8a08bc5d7180504567d98fa719fd044e387867e818f1ff43d740c38b2a1aa42e040c18b2a1aa42e140bf90ee17fa018c1a3034a052c0188d528107013c68a406b848a02c2018c585070606a40d18199034a0df42bf81a7017e00c40608131025628bc4ea806b155e1cec13b84370186020c2f880c7156a056c1a087090e3a2acc46788d31196145418d90831836201c37d862b099a19042d086b91561031e04185f10186069401880c1026206a40d1812b13aa01ac55784370e7606641be857f022a031c3b0888910aa14542888ab315521c2438586cf0cb9031e01880c1026204ac08a8083018606940d481a313aa01ac557843704ee1cec0d38a2f026602fc2c2838303320df42bf83870b42031c33787210e12375455985150636178c404884d10aa0e14841903d0df6190435c8ab105be1694513836d152e2a7419d81b5153e0b1c10740c7822a15dc1ba872d0bb606940d481a313aa10dc39d890d03320df42bf875315921c2c55985150636163c40485df21061bf2041c0c3034a00c406081310352068c09589d500d62abc21b82770e76069c51780bf06fa15fc041870b1566145418d80c7156a1b941a08dd50bc22a9408984c709962aa41c98aa28227068c0d381a5145e16140cc88071016232c16982df0e362a7c558866f206d)))) (q (q (ReplayFast.packedGroup 6 0x346c67b81a719ea32dc6d88b59197a092c47c4bf584961d8a5f8c06b00fa34da5f1c06b209207741468ad495c701ac03e8d37209201ac03e8ae30b0a15dc25b858908362d3c5f18cb71a362fbc0868a7f19e92fbe24184891b852f8e65a8cf31b32345c6c9810d090a29fa5acccb7021a346a511c5770b12106c0d481a3070e0dd4131881d14452b8e824858500d601f42bb84b708be2b8c2cf8007028a2f8a511cb59144602345f84be3870e0dd40ed89ef04c5051682481b5052a05142c94ae386fa0e1c57147798ef2369a592c1f503b129de5a783bb196e0f241e582f91b4d1de62c285770b120ec41e5841b07d61de2538ca7514e219c453b49ef93de164a120d021048208fa591c695110d20766c683ff1b61067e67f8fa31a6501ae0358041033e089c59285cd103a0a5c17a8bbd1fb105160a286df17b920760358b2513de06a40d185770b12067c20c838706ea097c05b8db1103a33d24f7c57706fa15fc1c385db047e2c0c4f74acf9a0233bc1b28cec917f091445f406b964606a40d1806b033e2ef456787e919ce1d4a567c22719ce2b3a591c19f177a089c67b8cf51af2091c7fe8acf964636b2553c01d0036270a520c0f301ea2902455c1a3034a2b3c0468aa6833f22ac5ee819f1b62176c5924bdd8aee0df42bf837517b922ae824837d070e22ac11f4a698352068c20a80b2848315dc2bf850513dd067e1be838714d2067c1204bdd862214240184241848233d2534c241070e0dd42f8825f0352068c0588cf4848317c411385770b12022c20f824117ba1fec5f1803105ea29a41578d79178241241138293037e164c2e6811497c715dc2bf8507103a41c25eec2410aee16242f8808b083e1fec2bb808b049633dc113857f1782141401882f51ffd2c960bc9048848316242f88b25212e0902592c1a3034e20740804a698496022c67b8d7903aa1f447d3821c92cf15dc2bf8507061e141240ec2af0496022c67b82270bae08843f18fa112ce35e2120c3750aee17c4398824b0b12022c20f838704be0e0c0d181a705a209045348b2517ba03bc69b424187060dd416881a9034620746dc824117c52fae2eb8d5c97cb091c8744bd18aee15fc28489ee97830e446cf4bbd871e363203dc07b21292ede1ff83bc973b07a40f38d628ef306a40d187789733091c0e849ef806216142bb81a306fa16241ba89ee9647174c11049ef867e0c423bccb230ef2283404c89ee8ef306a40d18778972f15dc0d481a30b1202c4059825b08312e3e27182f50061283e2cc8a0e97031a2c36d835386a60c422fec70f0bf92dfe1ec83d7042900be177802e96e3136c08d4b6f8a5611e25b4c1f103b92d9e2cb85c68fb7118c3ed4b658aaa12ca5aecc0f0d6d2c361e585b1161a0eea5adc2a70b3a19a2141c59f00260804141803e95670d445594b21964204725a8c01315aa2ddc0e4456b858e15ac2474b4b8aa2117a5a4c45f08ba133c2aa84b6968f153422e4b458e0a1c2c27b8b438a5a11725a0cb41091e0bdc1538b9d08b52d0635b8a53167f136422d4b3d86f60ab259dc1dd04f6077a599c1f704a2076a598c25303b60a246324b2f8e0a30ac5758708965b186c208872c96571cc43d9855708bd2ca617582929643135426d845a963b1a2c55f857589a615d258bc28701bd2c4e267852d0b152c0e028850883230d5c082819096030ccc3834aff849e0ab2215c68d0e590316264801b0b5210ac06244f58a26202442184f48caf0d5432b4afb8b3e071203ac44500ea14cc1fd4af98a6a1c2a19dc2a706750cd6140833485070a0c0e24af1866205ba576c33117b12bae238845c95bf0b9456f4ae9808e1d22573c3910ea52b961288c96902f205c1104ae3801e08fa570c2c503b90ae61498295038e072415c82c116ed2b7e26a8c2e90ab32f441682af0f1a21541494add8b2e0f842e24ad98a4615442c54ad79e0e3cd42778f2895ab004c61a4ad3853e0aec1494ad18a4a1422565c2a70b3a070a563c2c90d212b0e25382c902112afe1638690957b0a5c817829495770ae41758100956b051c559c357052d1e76058879d016914be297905895630b140ec433b86760a52557c4dd0d612ab624d812102012aae562902120460b9c2cb86b88a23176c2884aa98a46133c2a6858a95470eb41d78b8908b92a861d683ab099e2f021edc3db210e170254fc22b21d101e603c8bda93db003c4f648818ba6220254ec38f0ea520c61c88830868b111c1a24a9b97de2c12468c5d911a123562ca88d4830717640c14a97801a2dba53ec00919f529e612485d71fed298e7d08d329487138c0a74a358512316a517c2451f6d28ae2e98f42944f111c84b48478b32211a50bc1ff03b9283e104800b038d282e18f8481163927ee2eb8229172927d633e83c90d26171a3d8c1c70392078411387b103a127b60e381c903e208d2166c2cd04ae077a4f3c48306c1261e221898693bf171c4c3c2890c75222e2e9888a925b120422848d7853203aa46ac6a90cc5159e2e8856691a3013450546138c26077a467c5cd0b25232e2ec8f5891931c0437248c78bae17647bf48c5850e0372394c5570e5123063b48b92916f091c75348b186be1cc2366c5d50d99215e2ea8856915f175c7be48ad821a03e2454c5070061229e0fa81c4914b011c712488d8bb23d9a445c5d91ef1) (ReplayFast.packedGroup 6 0x3f743bf40838b0a0e0c1be8bdd145e020c251845f1f8606d415682950dbe1b7468c8b1a836b128c22f89d50b3e004c035868f0389020e5ee8a2f07060df45de81b50b22338c035842b09be0ab40098083038a1b7c0f08297055e0b1c7d58d7889bf16447e1847308ba1b7c3698b4f052d10ae2bb8bdd0b1206d42ed841919c62ef40d481a3070e0dd4149848f055e097c6bc8753016e1f546998ace810728bc22e8473036a2f7401886db05ea15dc2c485db083201ac67185910b9a2ef400988b5038a0a3434582d305ee093c4538acd1af2020c3a9883b0fd240320daca2f07060df40da845d08be11cc23d8ce30a2205e415641b5945e339c5ee8bbd155627543a987d51a3216141c18fc30d7210ac15784df036a06a40d1838706ea097c05b8d7903aa091c67a4aab99ce28bc1c1837d08f6115c2888ac9055a1fb41e48ce711663632288cbdd1a3228bc26f81b5177a29d40d481a3070e0dd4149848f055e097c3a980b70faa2b3c3578b531af1137e68c8bbd14ea16142bb838306fa16241c384190b6e184c39085111592083c1568ce715561d4c149904b08f6115c3ea82af0c3609145aa8d1b1a0e137c87a8cbd196528be6a98a2f1b3d2e3e0068038945f2f742bb857f0a0e338c517851186fa15fc81085110b361c2a517c03105ea0e446d88faf0bae35e41638a2f03bd2de63a98ae7071e364a26fc1a5034e372c65d8d2113ca137a5bacd211a561a546974b4f8d0a198a347c383070e128c5bf83c48c27167c309442b8aee0dd414b868f0dba10aa593c7c920152c760238cd09573091c7ed8cfe94d72c9c0778a6a954b04dc519805b14bb017c4e04a33835206940d38137146601744dd4a378352069458e49f1858e12ca4f5cfaf04921d2417a8fa104c9275655f82c7157127264ea89ea826f06940d38a370352069c52e8059139104d60228a751a3633d40a98173026a2e3c09b49d58352068c0d289d5154a01644f849d58352068c0d2805f00ba275258dc6b90d112bce1be837506222d3a54cc485106127ae0d481a3034a2c6c54c805b13d5286e0d481a514362ee402c8af296ab07546b1413782e604da5a9cd3319d92d3e01885770afe1412587c48310612ade035838706ea176c131804f156d2b362c4857f07f52ade008807e94eb01f469b4a1d80d601fa50cc3ed1609276e0d181a5143127160d481a5034e271407189da9433014c0a34a0587921fb2501c06b208125b653a80f1184922fe1fe8a18843b078c0d8414592da074203ec14500620bd40d181a700fa22fc0208101055e08740278d7919ea34cc3ea87d10ea63e9c2c6900c843b087466c48bf843a334c003421d80fa087445f89fd801a001a45fc07d043a069c4fe838303520e1c0028b4f006e0fa410741b9834606940dc421d996e35e445f824513fa068c0d38101055e015c66f814500620bd46b3822903c63f5c10e48bf8346069c45f8101020611ec02b8cdf13fa01ac0a28031035202c4029828d0352068c05b83fd070e0e0c1068a031ac635341b28a191ae210546b24a038452280c65b81a9034a069c0f18b5513ae005c5194a03834606945ba8b0f156e049c6a948bf93fa01ac0d4838706ea33d46b3807d045209746bc8247117e43a465b8da7001a0fa45a7483b99de33b441d8d0093fb01ac009859f0392051401881a3034e33124f2c9e5173a35f24fbcb7913ee006452849ef9aee280c65949e583c6079c6b548bf817a08a44fe47f1906233e23acc9e5140a017c50e462d8352068c0d2862d0fe21d645d1805915991d66046809116a5051603e84e30aee068c0d2857f034e0514283850520d641c402982af020611ec6cf8d7919ea1d64699414580fa339c0d185890afe069c6008d8d1af20514081810108f6115c15788bf000a013c45983c902bd05160d1807d180236346bc81a9070e0dd40d3825d19ea091c4f7847b08ae04041578d330faa1f343e888131fba3e9c1dd83c9028a2d3c005803f0012359c0f0900b19b1051667a81451b5a40d417d8cd2917f06a40d180b1117e02ca0e7c247039d2d3e0d481a70071229e2cc88a6963b01ac04248b3871e22ca3bfccd91a3636d43bf8d6695c70e8422e4a03879635f24f7c1a3034e040a4f1c3d72069276636f8c128c2701ac30981a0915715dc0d481a30b12106c30a80b08c27184c8108013034615dc2bf81a517ba052428281470b1201ac0d48dc51b9a0724153828d1156115c1d748ab8d1a0b4c1d5461380d600140e481c50b260a9c45581f5058e184c58e48ab870e0dd48108bdd00a60974035800503920a9c67a806b035206945ee90410afe0df4384806b1af236b46da8dbd19b2091c11786ed17511de6123900e8c5b06a40d1862d0ef222ac02f89eb013227f2455c1a9034606944ec809913a91de60d181a500ba023c02d8a988c5b090402d88aa848306a40d28a0300be278a0dac5890bb618b20a2ccb70ef23632035c06b028a412416381dd036a0a4a0a2c14520920df41c39007047d06fe2bb81a3034a15fc5ee85050373014c0a44145a09201ac2c2857706fa16241c3807d15c6051425983c7083e167c12041b799ea32dc6248cd8828b01ac824837d070e0dd40a281db04c608fc5f1800f052a001c0df89ee828b2fc40359049169e06dc0dc81b5000e0a4c0a289ef055e075c22f847b1807)) (q (ReplayFast.packedGroup 6 0xb64400412f80e6014c0d481a3016606e44ed8a690266022c03e84a305fa0efc0358d1b201204ec0978cd882771fb4226807302460e0c0d481a3034a0df40d389cd13a6271c4de89bb0a36130c07389c503120ab43dc8641106e1192097c0730246068c0cc81a7025e057402c8a3f14ca297c52d87350a9606242618435043104be2c4857f01c30fec5194031837e04bc03e85770b0a00c4258857f0a0a038409d8cf70fe104ee0d481a713a2068c5248a970cde29d42bb83830b120e1c0c0817f011e02345408a6d077e107c53d85f10c1e185c5468a8f203e234c60d876117ee168452c8613042d04be2bb81a7035201f42c280310962020e54b8b5914e900c62bb857f0a0a069c5418a7503462d7c0778c21034a2bf40d48a25006201cc2c285770b12020a070c03100e629d403e85850aee06a40d181a50b12069c2598a2515062d7c57e80ef1842020e146833f181a01ac0708bc900b23332039cbdd025e004409a8cf5010636e40398bbd1aa601243a487951faa20542bb85890836020c2c2807d096e363453a81a90346069c38d848902ea27cc53f83c9003200e465b41358022013c50e412f9aa601cc5de81b504c2137c416878d0e921d4c3e483830b0a020c09d84730d6a11840358135042604ba288c3fb049d04be672812f1bb5084e7dc8a75091229dc3bf413584c201cc5de81b514ea137c3a48fb90ea61f5409d84730106144409a8ddb1b0a084c6a48d048a2301cc0418a7519ae33946a48213199104d604184df00d601cc5de8261105a1e343a48fb91ab61ea43a987d5027611840978213026904be697812f1fc235cc14c8ca8842729d40d481a3070e0dd40d3817504260f241fe80b7048a097c6a385db1a322e3c4f741b584c204ec2308073036a3632130c04d163906d60418a7517de01cc5de882d1fd611446cf413b810636e4041858500fa15dc03984b7036a116453a826109be2fbc2c8813b0dc21c342cb859b1aa6369c6da804d16f2228486e44df80e63632130c0830b0a01f42bb8073096e06d422c8d8d19c629d40398bbd01062fbc3a48fb904c236e453a81a903460eec10983c907fa0eb400280b284c3020c53a8bef19ea01cc041858500fa15dc25b9021144506d6041858500fa15dc03984b70afe414a09dc37d0afe2b243854073834e06a454b8a750aee16242bf80730b3e004c09d8593036a00c41308b050a12141c810845b07f611ec7e38ab7180509860418073002606d4018807d0b3e069c0d48a9708c20bf41e283c9072628dc14a806b053207140f08d1b14ea137c3c48769172632da0dac0730b3e004c0d381a9152e020c2c283830b1215fc1c3806b116a071415386b50cda0e0c2c2808300e6167c2c9806b116a0a9c35a801306ea0a3414c82f50b9a04ec0d381a9152e0df42c4857f070e077c5da8007048a01041889021036a2adc31e83fb078e0f0c582847b07921184130851116ea30a209dc13b070616140418073055e41fc35a80130b3e069c0d48a970b1215fc1c3806b038a19b65bf8215049e17041fd863b20422f4209dc2af0aee01f42c28083027612cc14b82f505260a6403980130b3e069c0d48a9706fa0dd40ef8593000e09142e6804106221b7c55b845d08c2346c288c4df17561e2a26fca750ffe32bc7f08ca684c3020c53a82250fc61fa43c7826109be1ffc65d8625197d137e6978d2b02523482130cd591a523f84670413b855e01cc1be837502760f1c0ef8297062206d6009859f06ea408413080af000d04ee03980130706069c0d48a97070e34c410a859f00d6071207ac9e5197632c40f28cb280e715dc03e8585010604ec25981a703522a5c53a83830b120e1c1ba8af3036a0b4410685110bb62fb468c825d209618741fe8bc101ea01cc4f28caf19561d34659407394ea068c0d3807281eb0e1c1c1820d14ea137c347866d01ea03cc51e468f839a2794659466d94ea068c0d38a5701de2c52288c38306ea01f41688577070e1cc412f86d51aaa144435b868f0cda17dc26f46b78b0a0e0c35b83750aee1cc453a883b16c62f7c6128b7d0bee16946e4483b8b0a0e0c35b83750aee1cc40d1883b163e2ce459b85f70ce2375a41dc58507061adc53a81a701e225b45388a550b4a373a288ca750346069c2888a7316c11b562c483870c75137e53a81a3034e137c535466d94ea19b46c0468f94ea068c0d38b6301ea03cc526466d8562375a288ca750346069c5b080f501e6292a26fca750346069c52041b58aee04ec2bf88a9010615dc03e8585027612cc1e381a703522a5c1c38d310d7e2ffc1c1821703ba2bcc1be857f051a06d4564870b0a0e1b820dac2f5070615dc03e8585010612cc69886b70b221b5433281b482772f740d381a9152e020c03e838306fa15fc1c38375027600c422e82f508e60ab414982d1036a34642c986bf07321c2c1e18bff0dc106d61c1858501061ad40d381a9152e16241c385cd0b22176c31d8ce31fd21afc1228ab7036904ee041858507060df409d85910dbe1b4c14a82ad08e6198c35b89e307ae004456683a68277339c27181a703522a5c041807d07060df41c383751a32085c2c98ac9055a0a5414982f5055e0b440ed813b08ae0e641e2413b94ea116c23d84df0d8a354c09d8cf489bf09141c3837504c640240da842b8ba619b20dac2250fc2) (q (ReplayFast.packedGroup 6 0x2222054c0a909d9273613d825d06e208524e4c695219d271e12490da938b0a3482d40d7850e035a4e0c3c3078e0f5425580e08edf0f0c1e28439034d00963b78024937f02c432b80b886a305241a8814c819b36fc2d84081819a02024ddc6ed214125b6252807e92cf13a432748d3916a3bcc2528f56916b128c2538ee680ff01fc22f48ab878e3eb407a465f8b220a3432f48a9858a077a453c295170600a2423c27d18951d861af876090830a2417180828cdb0d5c2a981410325148626883bf0cd90c9618586e906b20a5a0b0c521064a058241dc051009e0652410c3d90785036e13e80da903b153c20f480186ba1cb23fcc46f08b91fc61b9872c8f77165c7f48d5505e2348c69847b989a203823d6c5510a090cee19d907e8f530a242de8bd2879f0f9481a41558b460f3c0aa47a78766100a3c8c3330f170cb414a47838aa606522c3c5871c7e08bc784477f824203841728555021113862c8866285e70bcc270902886a30d440cb47618abe064a3acc2c704d11d166db90648e8714ac3a0c44101c11cf627082f30d6918a621886288e731a0469141638d02134c2ab81628e6b1cd4793822f1c891cd611582291cad14562cd83a682c7058c52944f18a2a1bec3a284f08e67127c22f471f83be2cec65c82970e370c9c1a780828e0f0b140d446f78c4a173c6ee85ed10c621aa183c01303b6077456a8afb06aa0c1a36ac49d0fdd1ade23680e08d1f1644693468583d21ff4643466d88760faa2b0c38f0ac2422232bc43f162d18f675d81e71d7d18b622083fa8c2f07946fa461588160382309c22921e116e622185c0832306440ca45ad9d8208bc71641398fd21eb409c458b84523972203c53b084e101a2c4c22b1c8d161e114822b1c85161641c882089eb14ec21384f48aff153c291846d046a038409a8d508aef040c084806b89b601aa2a5c18d0205137e1468108899b2b0c253807d0286117a216c2290365022683385c9094a0224216854f06923eb427c80e08837011c72943df8aa6156422f438d83aa3efc07d43898baa1cca05fc625017e21721a0c2ff068107ee0fb81fb01050e1e29a833920b10e0e2ed879086fb10e41bac3e107550d2e2aa83ab08720b6a1a4c45b0b72117a19fc473064506662cb83ab07ee0662191c32308b50ae621d8447062d00c601882b8867700c419d432380622a8a183c03110810bf6018865685b700c455042d980622c4a16ac03115b109de0188aa884db00c45a84261806227b2120c031108d08d601887f8846700c47e6421980623f12109c031046906fe0188348837300c464541b780622e220dac031153506a60188c7a834f00c419141a580622b6a0d1c03116ed06860188be8805300c40144089806202220ccc0310f75062601887a6830300c43c1417f80620c1a0aec0310e8504de01882d4826b00c43a040f580624182078c0310e7903be01885ac81c300c42c5408380620e3203fc031078e153c7d6845b0a860f7a03ec2c9052d01ce081806b85ca048202fc3d90af900c603981a50352020c2bf80310b120fea018c03119ea3364070803114ea01f42c28577035206640d28589070e0dd4035841b139201fc316818102fe2074047825d0be203d407780f1096e19bc02f8a0113ae27fc213851f0d0a1a1c50482330e7213345cd871e80bf19bc07889c914ea03d407781a90332069402f89e114260c840eb86850d0e27e450f8a2105b609b439c905480bf06a40d2805f058e2772078ca75139203d407881a9034a1d62070ccd9034e06a454b8cb700d603840d381a9152e29d405e8b5901eb06a40d3813714ba28ca070c1a703522a5c0188cc9195629d40d481a700d633a40868aa4806301cc02981a3034a00c40a4407f834a286c120805d00b62b02018c07309c600c403f82f500a60ec45cb838f19ce15dc0d481a30b1202cc0588419048a22ac070850320ca3464009800d0ea6336407a87c920161bdc7db40e192ce01fe4ed80728063339c018807f1b19020e0088a0280ff29d40d481a7152e2d6423d83c5079201fc0d381a9152e020c46c87490ed2008465b408380e6014c035805119b2069c0d48a970b1215fc07081a700b6016447b81b680ff01fc0d381a9010501fe23d85770b1201fc2c3841f1a6204d41e2815d0c2a001c1ce859282bb069c0d48a97070e06ec35f413580d60e1c1ba825d034e06a454b8073070606941c38215026a410457d80f5146226fc5278a51147a016466a413580e6068c0d283c50292051c1cd845b12cd04be2cf81a080ff11ec1e280730aee068c0d2857f20d641940a485050736116a018c03100e6068c0d2812f026a014c66f838900fd04be0188d8d034e06a454b8cf700d601cc03f850314ea2d640ae407f9062367a018c12f1b1a33dc03581a703522a5c0188a750aee15fc67a8b5902ba062466c8011160601fa0c4c1a703522a5c65b8a7516b201f405e88d9139e27043a484a305fa08a43b48d67140a00820aec0730b0a15dc0d481a3034a16240d3833f14762744530805919b104ee5828216825f29d40d481a7025e363454b8b58825f3634039803113b606e4029808b024616141c181a9034606640d2837d0afe069c53480b3016204cc0978fc31472291c4e78d3115161c1c35c906516221cd41a5818915122a1c0098a85180e0c94156827714de) (ReplayFast.packedGroup 6 0x156e2ad83c69557117414a8aed029913b61ff8b9f09d91146240846308a103ee0b9848301f52a6e144909c805b08a4016465982b20b2432c44b180220fdc1d4435f878612c20b1c35f02c51c6e174871a93cb0bac09049758a820ecc25e89e48fb3014c05c46a385c60ba4149420d85c6083206cc44501b107561b98a9a828b07ec0ed40998096091c0a24095808e1d52049c38f01260e3407d8af50f2e025c4164093871e024c40a83bd013202544ba40939ff60c7c04981d484bb1f64351825c95531644828467b8d2a19ea32cc7212046408432c868a954f0c3414982b701051eb614b86e7052a0ccc1708082828f0b7c0a3814f0a521eb23c9c173009204343c94aa588f636ec700436383ba077c0f0824506c51b2617f88d121b21b22460c8c10f852a8e125809e95431e3c3ff4a9b850e1e72322ca9b0c8a2f143248bd68c8b191c3228bc695372ec45d7864317591dee2bc84d50636057a04fc8050ef6027a547d0ef18be370205fc5cf017d0d8e1b18c5306852a363128173126525ee0f48a48922b0fe41d4433986722be21c3c97d12f625dc47d85e101c626041c3891495172c24544cc470785299e13f86388d470dc45d044538d46114a1bbc47b06ed2836416878d0ffd261e2e389870b8127de0f390d693bf277c2e0466593ee2a9c506801714cd1366332866b09b2432a543c6310b852a1626b82d48e8710e43a189d6950702b46754a818a4a0da428447438aaa2db2283c54f0e86116c283420d84f6075c1064a3d93fe0a520bdc17b1ad9205e0f481b08cb319642ba4613808e184a3d3c5d3102d10ce0258a3c8273013409c429185c60a421a0c04d068105562198154886b15043d340c5886a0312430c59510c11f761be87dc900b174c4024a4f801a293a12fc37104bd29fe1848ab494f727445a0426d8b3e09b231ec2e90c791d46006875089db175c276437d8b2e0df253bc54f15a12136005884c946710541e149e1865a28ca458c52513c11d0e26b87428a7b149c29e455f8abe22c21b3c22b06cd29d634685570d1523162248033118929ce0418213040604ba012c3cb03ce00946784a71858a0412228c39108a129ae7dc8a6b077529be0268f1094db134c0704a6b9f421e5407c801d03a529a61188d5e94cb085c10882e303bd01c622283fb00e20eb2525ca4b045208ac7154a6184923a3252fc5550aae1862264c72117410556264815494bb12640704a5b83c6296611486aa947308ac72445ad8b5a08a41158e30939701742c449c388c20d824dec18108bd20be2ab882e8c7b0a0482346178c2e28e431e487b8a4a1534070451990f6272c4de80991385141e292854f0a0d11a628c846894af0e3c1ff8bf494ab3ea45044a53940a294627f80e0949f0f9c3f684db00711c7e164807d094e04cc348448f891e0b1c38f4a4d8a9a12dc2bc85088cc30a1c05842a185420a9404142b58a0642f4522830f20e2198485286e506b2176c15a8b2a9497388c1178e8a949318941e48b09129a0d0a09cc8d105fe04e203bc47d1aae0fa41f98a0f041201dc01f8a4785d64262520c04f01921e724e3c489021a0f2c57781748d57434c7d189c687bb0f5c2cb85c107ba1aac3dd47018e020fea402c04b100921e61eb88788bff02cc2ff80b4947f001419fc59b067d28f61258beb20e6202a51dc35b16f528e60f181e91d8928de144820e8c2f37e430b8df28b13162472e4a338dae30aa03cc33100f128c60db854d00220fdc16d424180260902517c2c5143512c62b985810961289614d8ccb03ca1a6444b419980220662511c40d07a60f02510c1e50df9287e26c82f721960a4a50ec0050a9e154c05c40c38d52164406185c70512083250dc71f0525284e239845c94130e3c2c7462d864e145c59d862c940b117c22e8a03893a280623780e0901f203c36244e989d2332a4ffc1a3052518b665c808289bb2c1431687ec82bb16742398b050fda198c26e815c93f3164433449f38026278a4f7c3ad0186110c11948798b2e0f141e1837d0fbb165c4eb47b3878a2d941e147458b3611cc1d38ae3075905be3a28879065605ba30ac4110c2902a621f80a88f271d243ca80f68ecf1d9c3c9479b974a03ec3cd88a28e5f174c70542cd859a2cec04142cb84ae0b2a395c259152a0d640ef435d809e3ef2194c2b107190a4616881ef0105097e1b982bf042900a64e8835d052200a412980830652097c0eb812e84bf2744148802904a61c6c149402986ba2744014872f10fa1cac2b882c70caa2ed483f86b880530a441ae825f00521eca148c35d13a20a4401482950546020c3d9c27b025d0a461ae89d104a609e604182a3052906f602687dc80530d744e8827901060cdc1098c05005206f414882c703ae1ecc3958bbf0b221b9a12fc3050106097c4e8c2b716d1095614f802882ff07fc4e841658aa6430a065c04f031a032c041817f02c9032e0278255019602c24f6c4a300fd230e25682c90d1a22f45dd46fb832e053a234c6fb118611a24f2c807107a12324f0c54f087203824eec4dd0d69276e1c8874893af155416d43b78b2e00341db8d57170a3244267852b0aaa0df407049d387ae128c1e241a3869a07240e382e303451d462cf884c88a31d4422849d183b60fa4006847d0076111400380a300ce036a444cb2109b6142c59444ed8096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x447928e55055705a411882aa89eb0e3c7ab8f55099e11bc070858700220fdc1d583e109ea3d3a2c3c38f1e1a3b1c72a816902a6243227ac6b1110d058e343815d07220e3c7a68f511eaa058c22b846f1d8e13d42c9859f1e4a0a6c28b82f50dce14663c8870a8a2f00042c6822b1f3913d636d829682c71a1c0b1838f07223d340ae8d1915f211720b1c38f07223d3436c845c82bb05740b1847315921b3c2ed84e10d020574263cc69105e0a5a116c3d70e89058e0ae8f9918d20e447b0859b071e3d342ab85930d9e058c23a82330f62145a0b1c59b0aae35fc2708dab09a61a040b18aad096505760ae822d0633166c239801106450576116847308ba08b4239859b0a32198c269866b217a153427b815d030205a4191800d13ca0c6436f8ac88633166c32086bb071e08f418c89110e6a11a66b683d320d90c6611e839109ea255c4ad896311ee0c6407184c708d1146650986d3159113d62c3858902a616b21b3c169055708f40a98910845b3e641c8838f1e9a08b42c084d109a6133c2cd90c10cc61c041d3422d8556190435d84f505ea0d9c1f6822c89e3043428c422d8aaa153429b857307223d7c7b0822d1ac23d72116c001072216342d086250c6e26d44cd89ad0bf608943d387e1045a21cc27885e886cf12ac2aa859b170a0e447af8f611dd2381c1b38b7107863b246b08b09021a3d7434dc625120913d615584ab0ab215542a684a90d760e441c78f5f1b3a36847b08ad11dd20f0c6b083c907b22c247ae8e070c4a109c3428989133624cc4d689b11e5204c434d801309ea23244ca412b856204aa464c3911dd23d847af887907863d7421383c907261a145ad8f2885570e441558f610a2e1ec4070887b11911ec621c8d6c8a2f0e447af83910b362e141b3823308ee0f4c12783ab1e5200441158d6d047a08d421f892486cf2e141c88e07074e2c141e483d71e521a147ae42ab921e0fb417a8001072216347af8f6105563cfc1b38f29049208ac3a787a721d207843118d551eb90d9e17a80130b36163412482a70f610aae1c8851706ce3ca418381f103de0aac136436787223d7c00083670e0e27c2487c3911ebe3d842cd8b85121e0efc1d3824f075608cc7948011081a10fc1158b03847a249657e88e0921f0e442cd8b851c0e0f0c6b08d6d07923d741198685160a3ca2443c69512691996387890a8b0b142c594811c81bf037c58b826f07023652213c3911eba0f243498c0b21960bc40ee8f3f0562221a1f7c50f0cf20e9c1c88aaf0a7a3b447698ecb0d2a26744cb89a5120e109c26383ef0b0a119a29ec3a7155e19e41d7801107922c1406689010cca07a47b68eeb05360434481890711f6190c29e8908920338447078e090d2a269448380e3124a15a6294845c819b15a47008e111c1e033470445698ad219967988f2b1dc23ccc34a810d120d15a62b4805d1de23bac066c0cd21dd01760868b93120223d43b48b170f8623640d790ef00ba39822b4c38f11a63e042b48b9284e7378c72f8e251ca6093433240c5871e243c48c8925121a244c139808d0189246e08688d880b7246c02c805b12b1246e48d805d12212bf61c88e591c0e02f474a4afba00a0a4a066c695019914f61998b05055a1174170853d052d2b6634a892495a33d9424e8f5686c30d846888560946b0f8c1d547e5915a1f946e049e98bb208823f8cc5b0fe22fea10dd00f183e086c5ab49bb8b7a28d24aec297064e0a4a494cfed18ed1c765fd88010e5a18741b9909c8813079c20445af83ce16ba362c3c3078e12ac3a041ad8ba608ac68e81ac83df07bc0f8808284c307bc0f8859d04c20aac041466d8d8a197e1eb8a3281f32e4c08683c920ea03e2306c9c920f230721c6c5950352374c15b82bf01060a8414a832d0cd50cf61d68b6f07550c4e13d8f96860309fc306863882c3002c0e2412b82e6091c1c641198b22046414b41258b220c2c14b829506b2046632f90a6818f012437840a385fa391c5178a1b057e028c0a283131cba0bf411e8b8d03b6078438e800d000e046419883330b360a644dd822b035a1f147d387370ba6088419e87c112c62444063812b024a25743368928818f0c0406381609377286c1638e5d047a174c0ed81e11cb626ec60f8e470456258c3768e60937739747ee8853035a393c4dd8e4c835b08ac0d6411994360b1c15b859b0d6639742e981db03c20abc14a830d05ea0cb472d81191c9e394472686950dda26dc33d89e90e1e392a08cce5d0ba6076c0f081188e3b01044fe411984561d3a051c0a313f902fe38780be81b71c7450440a39436075c15b8a2f04fa001428581190b02028c06d42fd94360adc5178ad9178607cc0058ad115f60a8c17e811895f72e9c602829495f30a5c14986dd0aea1a2a57ac463144921b643685b095e7438c0e9434d869a0b441bc8310957b0a5414b8abd05c20dbc156477983ca1de2577c81713ab2f84678456b83d22c321a9c56b08ae2afc4ea835293d316442ec85630cf6214438689e921752bb635682ac95b70a647e74ad98016001a568cbc303e609f2567c49d08e20382566c2b10df91e061508aa684fb001401e8037014609f43c04ac1852e1b9c37285db18d12ade5a2833306192ad68068d0b1a6511562408a09106611522adca070ab521062c880831662094c0ed88411659) (ReplayFast.packedGroup 6 0xde41778705121226dc62d89b30b4626441ec8e07018b0434764406582d601942db815d072203147b1813102d6131c032905d0b5e3b240d681e108f60c5c0d38f2921de1f1c43387c310b20a6c2ed872b1eba3d7c7b28c510d2a428485d80f112fd0c5e2ed8f5d17f60c5c1e1870d1eca0f2486e869510d906b61c880c5026205ac2638ec91eba3d7c0ae8f63000207740ed83070842091479488750536381c0f481ac8b5f412c5f9828903b503c62f180f112c101960628391098e3d740988f5f1ec22a2c31280651ada10fc20688ed02f613c6008800d15f901960b5848f00c9131e098816b018a0e447af815d000216342cb824110f23ca40088e5904620aac263863f04ea315a263c57b0b0213c2155c597204105ae15585db1a320e44062816b1eca04c41558f5f02ba3d8c62884c70b13167c81044c787223d7434a8f3f0b1a3ca40f2894f04220f645198e9504562ae20b5c1310556176c0b580c507223cfc7af8721204234645fd859f1eba10547948e95048e2a7a155c16b05560196098815d00ca165c31f83d71a460e04178863b0b8901961c880c51eca3d847af815d1ec63d74628863700c90aae1c880c51ec205ac79f8f5f0262192c15582371d2a35841e18f5d07920f643128e07098e27da155c16b018a0e4479f8f5f02620aac7ae8d61076e40240d38e071cb23ca40f1822f0d550aae062839102620974254816b1e7e3d7c31282ab153e3ca400982db07920f6438b8e06898f21c42d742ab8722167c8048f291cb208c4874425d8722092479f416b818a0e4479f813102ba15ec2c083d3055612b412e8f6102d6093474a823506bd09761e987210bb634642058a330c321884319825c82d70e440628f6102620aac25680c507a616042bd83911ebe05741af83fd0872093c794816b0b123d72155c5810af60314098815d20ba0aac26385898b2e13c623c8468898f0e440628f611eca3d7c0ae8f631eba314431286950bd10aae1c880c5026241741248f60818b04c4249849d018a0aac219d05d01c1102620489b1131e169c4a74409881225042d1894c881316a42d2898c86df102c2ed86dd0c32111c1e142ab8262124c2bd84f71409031615580c486a309cc047832b91de190c4784273926a190c49b40c58262128c24e84a50926057407080c50b2209cc230845707a635b41fe8235087a10e434783ab000a0044204843306a22f641b7832b0df510ce2c883d30756004412784331d3a39dc7428e250efa3a22219c3d3049e10cc7b48f111ed62a8c79544338b220f4c1d58011049e131c2198f7b1e2a397c797877d1d9d131e7898e5d1e5a3dd43be8ecc886710cc117858888133bb473f8eef1c6e3bac1178432870f05cc49788dd012224aa1b3ceb91d0a13c46fe4273818a16440988493093a05f623480e082db0bb469140c58262128c263815d0262127425186870d761b8c68c83050a06115c0ae8131094a124c24e80e1036a11ec2518c5107a612c4204817d0d9e40a454886cf07a612c46b68a8b046a10fc21c8387018a3dd47bd8f171de22a3474e40c582da19143248367180a090c1408695018a076c1398f1902a63b4a1c3cf691eda3cac765829b070d1b3e1e987b11f3510261c083790c72090c36c864505d60b84174862d10ea10247758f6f0d9e3d04158895488131b6c3738f331e463b842048e008dcf1b9c1188f771e86107477646e79c6e398c20e8e528db7257c4b085a512751b661bc8381048618e47ba8f6d1ef63cc473086250462257a322c6450c921b3c34a8f771e6608c473146cf9ed23cac1188e5a8c9326944bf8649136d1aee0ae8ab68d0f41444178fd28c9712a452e463f87ae165c4ef45e992e2299c4d845ad817a23ba1b3c8e70c8e190c471903b11e104c609884f5055713dc3fc413189ea04c40ae8001071e16341558aa91d8e0d9c79280130b5a089c62c86e505ea088c3f4878f071e004c763830b08ba0c3c2308f0d13fe0e3c14c829f1fc2084c72a45ad955207240e2903b03c21b8437285db05ea0c9c7a9830b061e07bc7868f3b1f3e145e7d190d286cf0e3c7aa8f510536146437282f50a2d0aae1c784f508ae06d47928f51045613d41c7845702ba140c0da82ab0646165c7a785911e4a3d547a8813106ce3d5c6288695134a258462c86e3136e0bd4324851686cf13d41c783671caa115c28181b505560c8c2cb8f4f1e4a3d4424a818109620f2409b83e30c7e38147a98c7703d21ff21b3c4f508ae140c0da838f1e4a3d4411880571e1a0d9c76342ab871e3c947868f51002239541558ec689eb0e441c78f4c86030ebc0db83ac82c70f8c070413187220e3c7a681630e1a05741c7847b1eaa3d5c09885970b3e3d3c6288f2521ba22647ee88531d8e0e3c7a786951ea20a6c8779063214207840f285e31e7626c418081da82630e3c0b1815d1ea2155c386847b026242f42818461099e11bc070864b204220bc398855f06de2e1a098c38f1d8e058c7ab815d1eaa3d442ab870d08f63c342d68461099e115c23780e10c9639540b4813102a613d42af85db0bd1192e1c78f571eaa00441fb83ab088e0f847a786b10d2a43744cb89b111321784429864a82630e3c7868ec702c63d5c0ae8f551caa05a40a989210262245c36d85e99a323d3c3588ad88b5b0e3c7868ec71ea2117419184f7036a)) (q (ReplayFast.packedGroup 6 0x16346ab84af02ba167c22e8f2509c613144d389b70c8e06c43e290150d8e1c3434582af0dfa123c79d415d8022069c0b183ac818b00442cd84731ff2069c3a083ac806701a41c7815d018a002401980d51e4a098c2508497067e0ca61c78f571ea201947ac8f550dda0ca4070846f0c161fe46ab8aaf0a4e0e1e2058f4e86530fdc23e849884c70e3c7ab8f5100ca3d640348ee704c613441f484b71e9e15bc2a68a13155e143a131c06904c6166c8124263871e3d5c03481e109323d540ff8f3b1d8e0ac414d86fc81ab124c252849d07b2182c07080d5005e2a5a019c15d018a08240f9800900d20e3c23d859f034e098c26883d907c600cc09b8e8f1eae3cec07087f70ab212847868ee702e60e1c122832884c71fb412784cf08e6115c1fb8a0509310316034838f1c0a124c24e80c50c16098c07083f7049d031624e80c50a51098e24e80c50c16098a0aec069002a05742f48493093a17f430580e107ee093c131460b802211bc48a4263878600443fb8493093a03841fb905d087e10bc10b8a6506e2098a217c37b050210ba2fec06902ba17a400a8529918a127424983d301c2280c1fc8c9508ba14a404282811a26085a2f4c0110955143e7aa870308cd12ae034833f09330e3c7a78f571ea201947ac8c511eaa1bb434a89b708ef13145a1870288cf1bb4205c695136d066634a8f5482bb01a4032838f02ba3d647a880110b2e069c2058199206a1284763802f08e63b9c08687031eaa1bb4484440b871e0c547a880651eb200541f080e10a9a1284773845d08e62dc41eec7031eaa3b1c37682f1821a24220d3c46f19190576034849d018904ee45687671725047e4508799115903161eb819880d301941c8838f1ece3d3406283b71c0e01a47b0811f1eca1ca4387813b02ba05ae008887882bb2bf406b88f282770f5c4c983b720120f0c32b840d11e618fc00c88bd1215047e0348391071e3d3406283b71c0e0f5c7af80651ece12b47748ec9005e043408f83c310f2218420680131ec618fc79486ed05361ab44848791055a23ea08fc0c5071e0e447a683d70952066425683b7023e381a034c391071e3d3406283b71c0e0f5c5198069095a12a40cc811f95fa035c08f406987220e3c7a680c507ae0f0c1c783911e9a03141eb8a33076e01a43d185bb0c5e3d947038f5f03c215543ee860b0c1e069c0cc84f111e63ca472c811f11de19cc11890d111523cfa034c391071e3d3406283d714660edc2cb83dd00d222f41788d231d92143c2aa87dd081608cc0b584f101c20e9c46c88e70a66038c46d40c5871e0e447a68f5d018a3d940ae84d1077e0f4c1ec89bb1c0e04ec0d6846708ee08cc76480351382155c774861f084e04346418907121619cc47e446787223d74062838f1e9a05744dd81ad02760f6470383d3077e13441e48f6500ca119c4e080e11dd2297c213810793f2041c27044678b360e447af856f191a067458285310e3a13846d58b5c835b0e447b28f5f00ca119c7b3419d872239647038f5d071e3d340f08f290422353c3e1876910b2008c6ee8afd0cda3d8209dc38f07223d340ae83d9018a3d947ae8f5f00ca3d9c7b18c510dda1a544db87030a5a1c14298837b06f204ea0aec391018a3d947ae8f5f00ca3d9c0ae8f6318a21bb434a89b70e0614b438287ed06f206b20aec0c507220e3c7a6859b02ba12642878555095612cc10c840d0af2133c0ce450f87220e3c1e18f4c89570e44703838f1e9a155410c816b09e2047a24cc1e107223d74062815d1eca3d7c1c78f4d00ca3d9c25583c304320ff400880131cb2195c79482311a9e1f0c43b84991ec2105458144c7847a238224cc58d0c4a17f20aec59b07220e3c7a6800d1afe133c0ae84ab0431119e7b087290c4a1c3c4da415d87220e3c3d98f4c818b0e3c1c88f4d095203140ae83d9001a08620aec38f07223d3425680c51dd23d747af81e11c0e057418b8a331d9200bc7b08a8b021a1a6a18bc59b07220e3c7a684ad1dd212a47af83c907a608cc3258c8d1cb20b645828f291d9223046a742d98a62198c34985b110de1db45c98ec882bb0e44703838f1e9a12a42cd816b02ba13c457e821907a608cc646864a8433166c0bd82da82d7035c143801102f603720aec38f07223d34256811f87223ba476480f1805e246a062c065071e0e447a684ad093212bc0788f5f1ece3d8c3768f5d018a3d845458625136226cc38187050af60ccc0ae897c818b01941c783911e9a12b424c84af01e2417406285af213e28da062c38f07223d3482e864b093212bc7af80651ece3d8c37680c5136226dc2988705132e0cdc2f28960818b0e3c1c88f4d20ba192c03284ad0952126425780f11ebe3d9c7b186ed1dd23d746d08d9d0d3a057416c83bf07b2047c703816b08c203120b5c50f043214c43828b0502d508661c889b3134e267c4c089090c4e18f4086896308ce179441b89991012086429d89ae85b30e3c1c88f4d20ba3d7c0328f671ec61bb47ae81e10786069c79481b10f8e219c3288461035a26cc2d18990835b14c43828f9b02d70dec10b415d871e0e447a6864b1ebe01947b386ed0c8e05740b585a3136614b44d1416b932214b44c5415d871e0e447a684ad1dd212a41ec811f1c0e0316062890305b22422078c3911ebe3d9c7b186ed1dd23d741c78f4d0702) (ReplayFast.packedGroup 6 0x2c1429e83ef04223b2c75e8ed31c5e3b446a781290f8500ce01980f100d2128c00f857b00b6015c01781e10b36165c2cf90090fbe12bc108880f02ba0f240668ecd1d9637dc75e86851d9d057602b801f0af600cc0789009162e01a43ef84a308de0e8c1d440f180d2007c237857b0ade016c02b802f03c201941c78f591ea238147738351162e39540788f251a9e1f0c3b4815d0b36165c22e8f5505e20fac26286ed0c790576237838f1d8e2e4c1e4810f8fbe0e9a078c0130b3e0c8a00fc01f0066016c1c7806900ae03c40878ee71c0a3d440328f59005e0f74008859b0602284a00fc05b071e01a4019805701e2043c7738e051ea200bc0f0806508f6395426e8f251a9e1f0c3b48795168e0384088859b147e3b1c0868b93003e03dc1e480bb02e20e9c21c80b282230e3c7a883dd1eb1043e24e82351ada0382078c05b00ae00cc034806508e6031450182351ad903962f48f8100ca3e0c39486651ef503161c781111dcd016e019806900ca0e3c2528f591ea2016c239845708de3d543818ec70dda402472a816f1e1a05a41f8405b8066016c2bd9009071e01a42528f5100ca3d6401780c51eaa1c0c3768909134e3b1c07180e5124e2bc44c040c5806601a42508057005e019451f83cd1426004c284818d020208344df405b871e015c03484a51c0a01947ac80ed11a6129c250803303c20d4407080c500263b1c02d8f550b3617ac50987df0a4e40b41d3405b871e3d440f08e551e4a353c3e388670f8a218c3e1876904621634376829b0bde42841f68f4f0b2e0e9c1e4802300b60a0412183370961016e02d853512c503161c784a51caa3d440328f59000216341e690651eaa3c34376822f11a20bfc3f0874f10e63c9450c85ee80af00bc0198069071e015c06780d7018a129425084a71caa03840878d570bd6126206bc00d09a2133c3bd40c5806600bc067806901ae11bc50180e1093e031206bc05700d20e1c06b40cf801a0f8c067803881af0e3c02b8e551ea201947ac800d0066078406b8f251a9e08c43e28fa720ca234478640d780d206d422e40c5871e015c72a800d04c612dc0878f2506d22c1202bc033005e01a418d804f00ae035406484d1018a12dc2aa87f4805f01a426a82ef01ae048402b80d5005e031625080c50651035e17784d5024201a401784a7071e035c72a800d021e08ea06bc4a5005d01e60df814e806701a403c8493094a143c501802f00662a5c21f8820806701e403484930a1e280c1e984a5005e0194239846f0e0603c401980d70bfa057431985bb0c7a189c08683db18a214a448386951f0a1bb47bb43db87a60f6a31ec909003226422ddc3d308160f6e2cb85930d1e16ec1ed440b80ca384c70586ed1c2231442058e088c6723c446c8627021a384c3768e0a8c4f3bb43768ef48bfb3a747078e610bd202f446c450f80d2143c2fe8621836e1172195c32b11cd05767668ed51c5e37dc73b86ed02b917f607880790a1e0f5c034849d09260f4c07085eb155e00cc1c380d7094a16b41ce845d000e13e402a45ad8bd614f47658ed31c5e37dc73b8ed10d2a16b22f5c59b103e149c509450f81e201e40348033070e035c28783a3074e124c1e188b108b90e8e03484a5005e1fb4032859b0b2e0e8c1e1845d18a2084426285bf087a16ba2dfc5210a5216fc48388ff0b4624122dfc5e90b7e263c4778997136200642f08e0a8b7f190c2df45e99de2383c0868ed08b7f268c2d1898a8a533dc47b486ed1ed9148648489b711e226444d980190b463822287c3a90fbe0f0c21c815e870f00341ec86cf07521f7c0af407981e201a41c38079001a08ee6ab83cd093101e61c3838f006639547478f5100ca3d640788e0501ae02f4473823b11e21bb47aa859b0cd6198c763881b117a16fc46c83ad074e038c03c88da8477239c032838f0476236c76380e701c6238c46c82e921690e1e1c780331caa3a3c7a880651eb203c4034847308de3d5438186ed021e381406b815d817a23c2087c38f1ea201947ac806908e63d54376846f0e06055424c8597021d05561c78f551eae0fa45578386821f00341c78f5100ca3d6403484731eaa1bb4763858d09320eac10483ed1e4a08c414d856481e300cc0348065071e19bc251849f094e125445a8f591ea23a3c72a80f108e611bc0888f5501c21c0c763802f002a003437683e312122644087815507561d0c222899f11e2023c048815d126d05560f0838f0b1a165c2cf84af1e4a26dc1188d4f02aa17ac3e240f1871e00cc03484a31caa3d440328f59092a03c40068d57079a3d5425786ed0646167c22e8f25098a08c44db89a712c6191c140824309630cbc4c043f182a6249a1e6c59b064503c61c7803300d2128c72a8e8f116a129c70280d7017a03c476342f1871e3d447ac8f550dda23c4262845c806701a4032838f0066128c24f84a7092a22d47ac8f511d1e03147aa86ed00ae04441a8857b0e060bc21a8c0e1034e182c2cb83ea85e3269c25883e10a422314169899f11e20d44048815d947625ca088c38f1c0a3d447ac8f550dda11bc5b8870305e23b1a02bc38f00d2128c7a880651eb2127c24a80c51eaa1bb445a84a700ae00540ae845708de03843818ec7005e10941fb83e3135e24244cc89910222144c1e687af07e105761c78f511eb203147aa86ed03c2))) (q (q (ReplayFast.packedGroup 6 0x110c2228d5510d231445b88520805f0e3c0178a131eaa01c4032801f1ea23d64376845d0fbe0e4c38181491322254422189b30b4e2b747a7407188be00be019838f1d1e016429287850a063d640178f5500e20ca422d844507423d4426286ed133e23c404789370282001a038c38f005e3d5402c85031eb2149400f81b708ae3d4426281490dda110c2228991136625441d185a71c0a355c7a7402f871e14940198e8f0b363f0c2398a31064606dc0da8e55001a3d440388f25005e381202cc23b035a08ec02c845e82a71c2c37240758dda3d4202cc23b1f86054c02c81690aa613f41c78f5900661e147aa8f0d1d1e363c6c583911d8e3d4426286ed132226ac4cf89370852023c0b9897511e2055c03a892682d3149418e905282a701641c783f71caa111421c85730af63c340198e8f1d8e05a40a9891d11b6023c04885872186244a11dc38f00b2019400f823b029215ec2b984450a12284c1d1835f9b0e381211dc3930c4101661ad805908820f5c0834059806601641ad8b070946127400f8065029215ec22185091aaa1d14628870308123a5c7888eeb0a5208ea1adc3c5035b0e4c22d41439c220434769410f8dda01a202cc4a5078e12941e283930a0e1162019c059006610e40a18597021e0e841c9846d13ae06b2087c059006610e41ad8621021d0d6e1af835b00b200cc21c84190aaa116a1adc143006610e41eb81491a61050e0198439020e01641ad814286bf0164019843906b7105c22d831d8a561ada0a1c0330872041c02c814308da06b6458845e828700cc02c8439020e10e422c854f1162150c20c4059806610e41c8838f1e9a01640a483c480b30e44019838f1e9a10547b0843907da0f541ec83d7046a381c7ae83f90a663d7c31b8e590c4a248c02c81e102b9016631283c914921bdc32b805911d900ce1c8838f00663d346b081430882041c1e3414387220e3c7a68d610782050c25683911eba0e3c7a68107088641740d6414387220e3c7a68d6107820d7c08341298a4a14ac22c40b388120f72035c10d11e900ce094831d08820f0c0948b0b0066116c7e190ab00d6152c062403382520c741fb838f1caa3d445858e0508821604029839f0fbe0e8c5098473036a3b1c05a80b31e4a0d6c0c6814304623b9c2c288a700650e8e1c780651eb2007c7a88f550e061bb41e7431d80a60c72094c129063a04a41cf808b084a0fdc22083f107b604c47e183a287b70e7c09483f108820fdc2b984250fbe022c284874515c60f6a1f8c573144612942ff4129873e022c0028a3f009e04a4212844107860f6a1eec5290a410f6e3ef838f1eaa3d441d18065003e3d64381803b0dda38141e7c8f113220f3600d895087470e3c7a88e551eaa3c346c78d8b0fbe117c5408ab702d23b1c0a9891d123e24644938541097a10d437a882a8253013c094439f8fbe11141cf804f07f50e7e222831d863a001a194c45f08b613fc35b431d8fbe066a18dcab303250bc62fd85f9136901ae22d900500d60a4a177c391071e150424542d988820f0211fc32f047d04e60a9813884e7241448585f711f1098e47688e50b4623ba11dc173126d01a603489b2820f0524083838f072606dc1c8845d1e99041e0a48393036e1174083416f928e25444a788f50c8617a2083c149077e0e4c1ca8d7f0792007c0328391020e212c32585311c0e3d747b38f5f1dd205744a882d90dda3d8a0aec1e903ce3ca41838f3e820f041c0a483bf07260e5400f806507220fec1b48f5d1ece3d7c7b2853102ba06b438e816f103e31420b7c39109c2119c7b1415d8b5e41f411d410782920efc1c983951afe1344032839107f2381c7ae8f6502ba038436285571dd2109c0838637213a2fec1bd870909c1041e0d681070c3105761c88f651ebe01947b38f5d0e063d8c6288466829305741cf83a113ae0f0c0ae852b099e03842ac839f0742275c13b801f00ca0e441c7816f1e9a3d647a88745094203143818f551dce29f43768e8f133e24dc047817311e23c3403a8067029105be0ae852b07f505761f6806507220e3c3f6810f02de40d4008819b1ac2373472a8ec70a6614c47a68f251eb23d44118815d15d61bb47aa423b87223ca47af8f5d1e7e39640f28231043308f449d416f821e0f0c1c8838f1e9a05bc00883ad0b36117424c849510f505be1c783911e9a04a63ef83fa821f043c2aa87ed07da007c0008391071e16347948f4d1ebe04a42cd82191afe00440cd8e590a6208c40b781b30f921f143ba886300c617b457e8623146635547b086251eb905be14c866a82bb163449389a701ce1592094c10f07223d7c0328f670fda3ca42aa801f1ec61bb409480e10e06134c18e8951132226dc2d48f5c82530fb41c8858d07f23964118856505363b22087c10f0a4a1172088cf351dc238047988ebd021a24243768f2c821f15540708493092a066c3ee83ad0b361262078c4cf140101a64dc85f5133d016e2f0895e80af015c73482291e6d015e1178a388067043447b402f817a08c4263401f805e01a4032838f00ae007c2bc858109a2133c24b84931c0a3b9c019819b0a2a0442019c069003e124c24a84cf079e12aa00fc069003e11bc019810f003e01a4237862100b50336139893080b701a400f846f01e2128c1eb85eb077e0f2401981a70af6016c02b81e108f6) (ReplayFast.packedGroup 6 0x220a047c38f1c0a0e447a68065011e11cc07884a10189023e1c78f51003e165c0178b05075e3c9400881db1caa3cec11881e3043101c602c838f1ea6381402e8245005e0fac7a7857b08761124223861f00e2019400f8a071ea2023c5828f2503d225344a185e10bca2544466893a811f0e3c0328f591ea2007c70283911e9a11cc57d8f550e061bb44788951002e2422038c059071e01741f583911e9a3f0c038838f1eaa3d4c22382450876187c22484251e9e0e447a6802f011e3d5c5578695132e26c4477899d04d602442028e8f104a02dc43f82df08be18a436885e1136d023e1c78f55089210ec2b9857b07223d3412282b91eb23d4438180c50dda23c44cf845f0122431c2118e8e80e30e3c1c8845b1e9901761c8838f1e9a11b402e806189a2116a02ec391071e3d34236802f074e166c2cb845b092a126202cc245005e0164047805d07aa01840a083c480c30f5463a8f9a80bb023c02c8245006601746dd83c500c216442cf859b073a0e641e48245005e0e447b08f5f1ec62fb430e8e950822001c0388211118a2994257819d0e560a0441d808506720332030c08f00ba091401983c507920e447b08bed1d2a018409dc3911b76381c1e381db0b9610440f081211d92077c1578391204222a41638bfd1dd23d94865810d0276241c338890a80bb0914019808f02920164017801f00ba051e5c283d910ea166c14e840880bb091400f81db00ca00cc047814900b200bc1c8858d00ba05041df8f611ebe3d9c79f8e070c3e079c386894d1286252c4a282470bc2179428984070a761b24413884309e5050600f81db00ca00cc0a4802f07223d7c79f8e0703ce25344a185e10bca254449d81eb066e0e9c2cd870480bb007c0328033029200bc1c8854d028e017420486811ec2141430d85230b220e9a02ec147095a153400f81db0066052401783d3028209dc0708b05191a19e41e4802f07223cfc7038f291d923ba40f3831700b9051e032803302920e440ab83d3077e050413b8301000a3d840bb861f04d2051a09cc2290271055e2a6801f00ca00bc2048c510b360e9c291850482930e447ae41418b220e441df861d1ec1023e02c82450066150c04783d307b205042c8859f0b360e644b6845b08ba062400f849d09460efc26281db01c21ac430e81291ed505061228033011e0f241e983d9024e01fa09ac5770aba419a094c11b022205bc30b81e91201049e01785430b1a007c24e84a3094a03c40ed80e1160a17ac29e8c511d963b4c76886170d2a0daa047c02f0a8601641228033011e0e9c23989ed0d62041c2048f6b20ba02f2083c01f0789023e02c8245011d02f62378a03137a294c1a483c0811f25b42cd85910a8600cc1e289ed00ca007c24e8c5103b610247758f411ed63dbc294905d0c360ac450280e1140e149c4c2405980b20914019802f017a041c519841517da41742a183d90ff6419c032801f093a280c62d85af0e7641f43f880e10bd60a2c2c881a70a7a185c04741078066041c5118636817b01641228033017a2a2a083c0331ed600bc23d801f09461294584863703b605247be8eef049e3d147bd841d1e5d02f636a905d0a86038423780bd08b501ce0398108819b0cac04680cc817b41742a180e108de02f41ec87a3005e01941df84a3094a17ac3f88aaf0b22036664685ac817b150c017824f078a127425184a51406316c39d80e10bd63e6c22e837b07020a2c30586b10a4e40a415686450bf90276237845a813737b41238e02811f00bc4a188df139624ea02cc24500660e4402c8f6080e30e4474a824503b6018202cd05d0722016474a85af00c3091c79f405987223d74519841517da35b41ec801f1c0e1cec7af907d02ba3ca4115893a806700bc2cb847d07ae0e9c1d5824f002235846988c75003e35540ed826f087a280c1c88f611c0e3ca479f841503c62bf446f402f87220e3c0178f4d006601c4698403380e20e44017838f1e9a36ec01783911eba0164030808f07f23d7c0f08071072200cc0178e95071e3d341e283c7079203bc46283fd082215747b08ddd0c4a21ac476893316e60234405408f805e0e447af83f91c0e01c41c78f4d006605744a686251ec20f141e3841101dd01861c8802f1c0e3d7404780331d2a412c5f985af05123cfc0ae8247127901661c8802f1c0e3d7401980d915fa016454d806080b30e44017805880c300cc06c8071005e2bf447480bd0726239c25d8397072a0f2447683911cb2381c7ae8e951b4236741c78f4d07da00040f080230ee21dac3b682710ee611fc43780610b62146c19083c707fa04d404d809d11d614fc1a3812709e62124422880d10721a7c23240bd805e0e44038838f078a3d32047c07107220e3c0178f4d08720b62038c391071e00bc7a68033003e023c1fb8443088a35544348f5d1c0e2bf402cc15d11bd00be02c802f00e211041eb8107025101c6038802f0066050400f84a3011e0fdc22184451aaa21a40a48e9d1cc2314405e41498b3611cc23440bd9eda383c05e826280e3050400f8070825304a4220839307aa294422c40718c8200bc03284a3011e01c422084431aaa3144204852882830d6c01740718c8200bc2518071011e15ec2208443088a1b3c38189911aaa23c41e6840a811f041c1eb814880e300bc2528493094614ac1c98a030e06)) (q (ReplayFast.packedGroup 6 0x3d542cd866a82930234048838f1e4a04d40088e550462037c22d80651eb211742718075002e163414c81b30f8a40540a48f55098a1bb44d985f70d8d05260468091071e3c9409a80111caa08c414c81b30f86226c06f845b00ca3d64763847b048a01c47028075002e17c4017859b054a0e9c597805d0cc6016c4f28693048619dc1b988d310fa04341394147826a023403a80170be200bc1c7897d0bf217dc312897913063d3c69e859707c20e9a0a0c97712fa178428c8980826b02341c78f50824f037c03a8017024e117c22d846f08da038416a854f05e2266a093c0df002e17e42fb81271342117c22d846d05a9049e04680df002e17c420c854f08bd0246046838f1ea200bc12780df011a01d400b85f1048a0e441c78127026242ac09a8425087611241f08f4f0c4a26a44cd88ed05e215040488e8f080602dc41487610abe20fc076866f092104d604681270262037c017824f160a135c4de4127811a0e3c06f802f00263fe47aa8b0508de093c03a80170be23d6438186ed136617e42fb899f137210ec69e40df811a13d202dc02f12c6016c4ac408d80ea02346aa824503b600bc06f854301ea04d4093824f074e27b423784730d6210247a08f691c123cac0f18519129a250c2f08950824f00bc09a80df00ea02346aa8245079203d41e9812708b60e6c22f813501be150c03a80170afe0b5417889a10bee266a09ac02f011a037c07a854300ea355412281db0b3e166c4b6811b027e04d41e98399140a116c0c484a3093a1314557812901c104d6046824503b601d46aa802f01be03d42cf896d0a86046c09f859b002e04d420486b10946288c066413f9e823b2c7958e091dd601ae0f1806a826b00bc04680df01ea150c4b6811b0b36167c03a8d55048a076c00b85f1140a02f40c084c508b604444f680e518a2102c204816f03c63d0207ac543001a20841ec803b087e02f41d440df80ea02346aa802f0722037c0a38f5c81bf01d40468d55002e0e440478f5d1c0e05744a6408f872203d47ae408d803e023c1e2824503be0f1c6988dbb00ea005c2f88391011a104c0308f5d1c0e00d476480df06b21cc40ad8ee9021a241407ac6251ebd037e1c8801f1b760184703808f078a091403a8017006a3b24139810d11523ba2046c08f048a077c00f83c5078e3eb41ea808d1b7601d400b85f10722207411b841f1d2a37b407a8459006a04d473b8273021a39fa046c0170be2022c13388c5046e03d406f85f711e6023449c40df80ea23b40468932819b092c530408f819a00bc00f8dbb1a62084412783d507a62c1403a8017048a11bc01a80e1026a055c7018ec31dca0434455827280eb005c2f8802f00ea037c00f87a9049e023c6dd8d310421037e03a813f000a0044006826f0292111c06f80170be209141c78f3b049a3a3c05a81410161037e0a480170be2037a0a4c149078601d400b85f1072210f40aa881d083e055c2aa845f1e7d055e124801682ab04fc0a48155050a0e041bd843d0026004400b85f1005e0e4420986370b2e34c41d380f104663ca47b18f5f1cb23b2457f829b0462254a0aac0170be23ed20a4c13f001a0044137800500ea005c2f88245071e3cec1268e8f016a02c421e81418aba106209fc075002e17c4017813f049e0eac2cd85970c720dec1c08141071e3cec7a78f251eaa079476382ad053624fa0a0c02f027e0eac00b85f10b2e2a2209fc0170be2023c06fc3d71611033612e8016811f005c03a838f04923cea03ac24500ea007c0ed4075985a005c2f8802f07220e3c0f087a9049e0f147928f4d1f863d54763829b21de1f243c780750b220e9c1d58461001a03a4702810d145e3b9a03ac0170be20a2468c863880c3007c03f405d89ae018202cc56f0ae211e200bc059048a00bc1c8838f1e9a3d4c00b800d08fa3fe47a78f5500e211b4237805d1e4a167c127807503c22b5417b90211eb22c047a8907d0dda26cc2d289b680eb00bc12783e301c2167c1c783911e9a00347fc8f5520423d647a880750e061bb424f815480eb0e3c7a883e301c20e447a6802f001a3fe47aa847d1eb21c0c376815512a21c9c257868880bb0e3c1c88f4d00e23b1c2378461005e00347fc8f5508fa3d3c14d805d011e43bc3e38867199619443278f570d262b1403a8f58811f0e3c0f0808e80bb0e3c7aa8065003e3d447ac870300b9023e0f281db1e7501c61c783911e9a00bc0068ff91eaa11f47a78b051f363c941f383e31ea2117422d8181003e3d64262805d83b61bb479d81e512a1005e02c838f1ea60e447a68245005e381400b824f1e4a01747a781e900e211741d3859b08b63d447aa8065003e3d6426286ed12a101c60f48391071e3d3423084731d8e3d5414d90ef0f921f1c3c788670ffe332c3278ee71eae234c349868d02b60abc5108f3a80bb0e3c017824f1e4a0e447a68597074e0eac8108ec708c211cc0088f591eaa39547a8829b0dda0e2c3b2401780b20e3c1c88f4d048a01c41f0808f08b601641c78f5300e2165c8108059071e3d4403883e11c0a01741c88f4d08de038429b839b048a023c7e18f550b2e3d6438180c50dda03b44d580cd03b6254479d81e3039a3c944c28ad5177e40141708909002e0b0416488f114e6037a066c02f133216841c8838f05a616f44db89b3097e10c409f848d107e) (q (ReplayFast.packedGroup 6 0x8c7e1845f08b611b416a8035007f1a243db8690806b00cc011845f0032116c23689bd05aa00bc7e1847d158e031401140198046116c00c846100660e3c01780231d8e3f0c7aa80170b2e0f841d5824f00223c9472a829b006a078487787c30f8e3e8443381d10c9e3cec3498654806b0a6c1c785c70d26193c7a888970f961d9200cc4610b0210940118fc300660e3c7a7801908760f8c702803500c200cc1c7802f00463b1c7e18f550cde363c6c580170caa3cec0f382dd1286253c4a489450faa1f3434e854105de1e3c7ee883d21de201c792851f11ae2b5201ac3c9071e3d3c2c08ec7002e078425780350caa3cec16e87d50eda2e4c77382c902090066019838f1e9e11842c0802f00463b1c7e18f55002e093c792829b00c200640f090ef0f863e8487a86551e750066019838f005e093c79284090896006408580e90f1a1f1c40b835e80330e3c01f8e0503d2237c4a0801911e9018635c82f705ce0a4a019c02313da00bc011806101ea150c019808d011e027424e80b3140603845828069074e0f5c2f583ef0a7a3b3c6fb8ebd12f63b2a034c02f0046150c04e80b314062c1424e80e100660194394808f00c203d4046811b0b36165c50280e50d6218dc293840b02de04440f48f6b0a5201a2059c08f1ad902a62a48254813b0f1c047c0230152027404740a9811e00bc01187f90a4e15ec2a1818108de2c1403080f5011a046c01983bf074e166c2cb86b10c6e16fc20480a903b604fa047c02f0046150c03080f5011a046c03a808f00ca12741df870301c210fc21e8d550d6202ca047c0230a8608d40198fad103a117a046c02f0046018407a8543094a01cc833855d011a3eb4070408d8046129404e40338046150c0198615078e008c2a18033093a10ca019c02f0046018407a854308de2c14046803317da10545198d6100ca12942f58aaf023604fc094852708b900ce046802f004611bc582857b0be2018407a8543011e1fe40c084f90a4e1cfc01980a90c1e05946aa809100e604fc06c8fc30d6204a206cc0611aaa00bc01187f90a4e15ec2a1818108de03d41df85eb0d6216fa039c4a500e50246090811b05ca3fd2019c02f160a008c03080f50a86005c019893d12d6244c30b80e701c625944f288f8811f0234017802308de2c142f8806101ea150c00b90670236023c019893d11f225ac30b80e30ad2244a047c3c70ade0194400802320ce11bc2bd802f00c203d46b083c30bd61b04557884701b10236011846f0af600bc03080f50a8631740ed81dd04a603740468d61078e419c8658065140e1b0406c408d8af6018462e802f004603d40ed825301ba077423785430ff2183c0c085271aaa432c04684a5077e2b7c2f585be811b0274011406180c2008e0178391071e3d340468091011e3ca41278023003e23145f6813480470e441c78f4d005e02440478f29049e0f6470383c91eba023405d801700021634097815d044e008c1108fa70ed502460468391071e3d3401783d7202e11f4083801104de3552047c391071e3d3400b8f5d011e0f646dd81071ebe21d454f842103ba3cfa047c3911eba381c047822b1ebd023e00b80010b1a24a4110408d811a0e441c78f4d002e00bc000858d1ebe02447ae808f049e0f241ec8e0701be3cfc16e87190fa23d847d38bed0442007c113812e81bf00bc04880df07220e3c7a68307104604d2047c391011a02447ae8f5f071e3d3400b80010b1a3ca41158a9f04423cfc3f0866d1fba3d8463b808f10d2381a048c391071e3d3401783d7202e093c00880911fda043a046c391071e3d340178e95011a21a47038f5f024e3d741eb9017049e0044278823d00ae2382093c391002e16340ae81411e5204bc183822715723cfa046c391071e3d3400f81071a620f4c63c8391071e3d3400f8d311eba36ec70381070792078474a8017026e3d7c04683c707fa049c0a08afd02763ca20a0c8051fda321a046c02f07220e3c7a6801f1a6236ec0f08e95002e163479f89cd157202344b4413b8b3e00bc58283911ebe0e3c7a6801f1a62041c1ea83c9078e04ec0f8841104b203bc109852d00b504de1c881359ec2023e1c8838f1e9a007c6988f5d020e0f240f080170b1a3d7c0478ddd10d60f1c5b98600824f005c3bb8746820f0e441c781071e99043e1c8838f1e9a00bc1eb8d311ac2165c12783a720121554764840d1e5208cc72c8f5f0eca3d8a06fd07d049d024600b80010722163402b8220811b17944b74087865a062a03ac59b08e63f0c09b83a680b700bc02d80750bc6179c4ca4075805e26642f289b280e3004404340178122037c0468075071e3c9409a807108de11cc7638f550536043c81d801700223954118805b065e0ab41c08242821f00bc0a04017811a0e3c06f807108e63d54236846f026a01d400b802f2076051c1d58149024e038403281370aae043c7ac414987920234048838f1e4a037c0388ec708e63d5414d8135002e0f8c1f08e051e9e07a43fe8816828f037c038846f026a11cc81d8091011a01d400b802f071e165c1cc8f4f05ee1894204899513660ba42f382ad065e016a038c135011a02441c78f2501be0914017807108b611747028065003e3d640a381491ff20ebc7aa84c50b2e1bb47a781e912a1051e046838f1d8e037c22e80911e4a0a540a389e10536) (ReplayFast.packedGroup 6 0x30478b80d9800211ec0388f19174a226c35e8f12818302ac7888f0708f601ac7868f0f08e6166c0608dfd001a0cfa060c56b10be2bba055c01502fe01ac7868015145e3b7c038847b1bfa346475c85cd021a1004504406180d600547878a2f0b2a304c2398a130a9a293436984f7096e198c2c08060812707d459286a916ce0d140604071855e009614b8071002b005406c8f1100d63c34785847b1e1e00dc78c84a7092a127c76f80ab1e0e004c2cf83231d72161407880251bfa033c0498e8481573c3c23d8f0b01b23c4400a806b1e1a07947f280ab0f9a0f2c7ee8dfd001a0cfc050cf17012f43bc75c40379e1e00dc783801306763c5c5d288990b3e214c1918a3d08c2333a01bcf0f00d63c340f28fe501561f4c1e5889f1bfa2e94006833f1e2d005606c82af052600542cf907f0aea00dc04b8f18804b0434012409781f2164a01bc00101b23c4478782af002a41fc78b847b0526167c009832306fe118414c895d199613a444785cd113643743868f13168a17443708f1a802b000478780371e32129c24f849501b20abc785829308f63c440358f0d1e0e079408b85751e2e0a6414b868b01f2164c78980a108ba3ae42c2846101e20e9487780150f863f3c6fe8fb91f42033c1de90f5012e3a12050c00105ea138c36e874b1e3500de23d80d91e220abc7878f0b00d63c341498f0703ca045c78b895d083a1a5476f856b1bfa003400382ad0d460bac55d80370142063a08bcf0f05260a640358f0d0b3611cc191800d036227546fe40d981b23c2a087c7ff14d61e2206ccf0f0b2e045c06c806b1e1a11ec08e8f07002628f419182a3053e043c253849f1dbe03c41be83e1049e110c2228add0b82080c13a809301060a5c7428ab3069e02da087cf0f0b2e01ac78680d9022e04747838013147a34642e6847b02da043a08ec5971d723c5c14d87150dfa37f40f08d5708fa0fa42e28b67088609d40788293093e05b208bc59701b23c3c157829312ba0a5c08b84a7092a127c68c8edf0b0a194c07c86ad055a004c19180f106fa0f841278443088a2b7410482030e3602dc1b34117855e3c3c149895d01b23c640b682b11dbe1284787859708f6045c009832301e20f842dc824e822f34642e6806b1e1a0ab43518a0916ce204c6424111800229e2087c001141221744098fa1077634b40e9410b8d26041e000896681b3036478380dd80260cea06ccf0f01b23c6424f85950b2611cc06e40f992ba2e0414b40dd91aa117429386d30a11036678784730cde1654035845d0a9a037452684b7145216041f280d881bb3c3c51f8007002239042398d571bfa078c24b80dd055e074c3e68fdd14d23c4a06ec47308ba355c149895d052e27944ec87a50621036626989de80d73c3c03f80d900d63c44787847b0946039c78b80011e32150c50d82af183a0374789905d0ba228140c08f1a81eb00040098f1508b628f423082990bae13a206ccf0b1e1e01ac03f800109463c642528edf056211ec78880e71e2e036460e8f0701d317340bc40e789461274249859b08e617ac0be40e5a136020a071ca251d71037e2ec8f1a81bb175c78a40d988f6128c20e8f1880d73c3c4e983d71a3201ac4f98013049e11cc23680bd08860df434783c080d700040448edf1d7234642e683b71bfa274c78c8f0700d63c2c03f847b14360abc29c406b8562078c03540c5802621e200aceb9002a0a6480280c51dbe1ffc3c687c70439031678780c508e63c5a062c0011d72078c78790ef0f863f747dc8fa1000e1e940628a8321a63c548338f0d03a60abc2b181051e3611ec2ed8cf11a323c42062d08f020102ce00a82a70b3a41fc26c825f058a1e2c148409d8002045a047cfa71ff62ad2046c3e702c5021651a80f080e318b4149406b83a61f543b6879901f101a604181f905a101961148be480c31534536405b8a9a1ee201ac001201d00ce2c0811c805f324c0a740238322040a00fc5d7003300043aa401787be431a000c023002e00bc000838f0b1a00cc00f846108e611b47aa80351ea2006403086510dda3d64098805b04421f847ee81b3137a3c941f0824e80b700642cb802300660e3c7a8801f08e63d54230803500c219443768f5920421bac00b802f044e08ac2f3805b1e4a25a413f863b088e093a030c033071e3d4401a801f1d8e118400b802f0002163444a88910f1e3e9c075822105f60544113822b1caa01c40428f25009e093c462812e803300cc1c78f51006a008c00f84731eaa11b4237846100323d5c00b802f000216347a786b10d2a332c4cb897f112240ec7d38583136d00d6019838f0046007c2398f551d8e0a6414d8f2505260a54009859f0345007e019802f071e2c14792801f1eb23d4401a8017000208ac7f789e8806b005c000858d05320a5417a82250046117422d829513c20bd414982af00660e3c7a884e308f6007c7ac80191eae1f8c3f3889b117219f42b386930cce3d5200fc033004604c422d401980660e3c2478f3b0046006424a88b5094e007c017803508e63fe4582800d1d8e1614792806b1c0900d6019838f091e3cec00c80651eb23d4400f8023005e3d54376847712a2018458280351e4a00340f18e0480c3008c00c849f094e007c032803308de0314444800d037100d6019802f071e2c141d78f250b2e07947a740198032))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae13082fb1c81028608f811280c3028403040a9a0661e02050c48f000501867838f1300023c6403087c1027901860f080611e2a00040018c5d1d0a012c37940618002000c6c8806110ca3f7478d900103b607741228355100a08ac74281b304a20a6455340978002076c0ee8245055e1d8c637885680fb0004377407785420a52030c001002a000c7d98b7300c211ec2408f0d03b6180c1e340618002000c8588856800701840008755008206ec00140618006167c2eb8f152042037a001c0031e2e3c2c783807d1e22079400a80971dbe3ae454786a5053603cc37e40038002166c0308003002a113404b8edf00ee3c3405080a907921a5a054c0a1012e3b7c00a844d000601842cd80771e1a120c00689c3075902862cd88ce80ef00341ec8076812f00040018f0b1e0e01f478881e500c20034003815900822b6a03ec00100c20edc7868d5708c2165c00180150b26173404b8f170b1e20cc6278edf00fa056416483270532042c5c040978006165c2c985cd00c20edc7868d5708c20fa423e800d002a1aa44f78a750592279c76f40619e0e3c2c6fe80611e22009400081e310ca00c43e582af21c2205a03bc3c502f612a416d406180c23b7c7858f071bfa078c00180151d7204343528f1700ee0f241eb8b930d063c3203bc6a90b2e164c0618b6706f20b8c5c08d6e80c33c1c6fe8f0b03c6000c03e81590592257414c88c31e1a0184788881707962a4c3e140619a322e043548aec800701840018f191e16005422680971dbe12141588eb900ee3c4405087db1e2d02862cf800d054e308c10281e116ba42bc5ad87d508c2213a03bca0f08fa355c03b82a70a562dbc2c083fa812f0184001800d002a3c6422680070676010478b8eb908c6025c5058f0c812f167c00683d91afe2e1419e849b149e136c1e080670506040c05681ec80c3000c006800700823c1c0308f111e323c2c00a8eb9012e2bd478b40978002166c467875480d72e4484440618006005478c8d57076e1184786892d106a00340038041063d000e78c806101ba3c5c0358f110026001c020800315aa32a4140821505c60a4a001c001002a0a6475c846300061472035c0c51e1a004c75c801508a2018e020800680c33c2c6fe8f19002a3c1c0f18eb900c23c5c2cd8f0b03c6233c00083d080c3118c14d90ef151e1bf43e38675098100de171820e8063000450840258ba63c4a00bc00103c6217460f8fa11fba074c871821c802b009400a8f0f08b6117c018800b0676018401b8ad3002e030416188890b3e11b451e82a301060a0c1f18a85007d00de01280311e3200dc3a88f0a806f01ac78680631dbe12240308f11056200da031c031004a018c78582c5090d018e0128f0f0062002c19d8f1700c23c4434a801508b611842cf80f5147a0a64151829f1996223c44a8fa110b21dd403181e10402074c04182af15660422031c0250062002c787859f147a00540308f1108b6117c291816100c60f241f1808d150a16ac2a785530c46137c054861e80c700942cf803102c2089c00580070082093c6c383ed00f602ec0318e4080c300947878031002a08241f9800b08b611f41f4807b06d2424418e40319e1e005422d845f00d63c346fe8031002e030406c8edf055e3c2c0308f11203a1f543b687bd1d7101860188f0f002a030416180171dbe00945698dfd1d72000401285991e1e005422d8461002628f414c82a3141a29cc0de4031802a3c3c22f845b004a3c640188f11143e025c78b869500c23c2c000806b1e1a37f478883cb1e1e005422d8a2f1dbe12240ba8c551f720e64467885c80c301ac7868dfd0796018459140978b3a0a9c83f829513c21362018cdfd004a00c40fa8ad5053202aa038c1f5054e0cec5658295001e301484240319e323c2c0308f0f004a166475c806b1e1a37f400a845b08c2004c0188a3d1dbe0a64244810e8063000478780251e32166478580a11e2e164c2e68013062a018400a845b08c200c414c829f0d6a3c4c60f886510a63fec32881d30dda078478d8b6707c226f2012c0711e0e0054787845b08be036478580a11e2e030415780251e2207947f287cd1fba025a012cf0f002a01c406082af1e0e028478b802508b6117c06c8f0b08c234641f485cd1d720a6c37e81e102162d9a060c45f08b60a5c348855102661c84863401788be116c38f82c91586408c00b40259e1e01c400a845b08be03647838dfd004a030476f40d9858e0d4c14b40c19e1e005422d84611e16078c0508f171d720a6c350402588b60564164802480e301c478c8f07002a01ac7868f0f08b611840508f17018237f40bf800d1e22001c75c80410536332c54e88948183028478b8f0f002a116c2308eb9053602ac7888385102d02ae787801508b63ae4230806b1e1a346451785cd1dbe2a8450440719e0e3c6478580151e1e116c23080a11e2e01c40718f1080e33c1c78c8f0b01423c5c0388597001a0fa475c829b0156078410586fd055e0612055cf19014201c401e873d0b8d028678780151f8501c66fe81e300c2074c3e68fdd002a3c3c22d84730141018600a8f0f055e0ac476f845b052600968028104802b03e400a8f170156036478840158182167400a884d1bfa3c64038801500d63c3401282c500c23b7c75c89c71e21030606080f9891e0052060c0ab1e22) (ReplayFast.packedGroup 6 0xc0b28f52833b10ac37841438006050c026826f1ebd05de1378f72828f09bc7a8414380060aac0268ae704de1f540bb8f7282571e5c07c412382e2290a087c10f1a91037e8558503056a0c3c55b8ac080cb01940018123148a0a6474c83f50456037a091c065000641c4157804b0339043e7d182748157172425284fd08b6008c2bb900306e21e0a032c06504c102264098cf080cb043c032804900521f2404481e303620a640898fa105260abc0e74089815a3822032c123021e0224032409b9a32165c4e983d70bb602ac239846d0f7602f431a8fb51ac10226024812b0112026c0a3817302161e5c0a1807e828f274c779409b8092072c0a381131f4242bc6a381e30135050e23d84a3028603da0ceca630225051e1388dfa825716840248ec71c0a078c01482d50f9243bc3eb410f82560124089810f1f423e9c0ce412b8256048e09180490226043c7d08fa7028e28a46998275055e3bb4149895d05020ab47bb86ad0971051e02480290421048e0918065031e012408980291f4208445148d33055e051a108c42b0539051e149895d042104ae0a3806505b60124056896d13da01fc7758f6f08f604aa16dc147009202b47a74147828e019208cc1190529051e024810f1f4e0b6c0448c9107fa09d40a342db8092091c0878fa7100a3d42169c7210bb60e0c167c6e30a4e1c2a032c06504c10aa602680ac84c301340e8ce9907ea07420a4c4eb09ca10a426187b480cb0524032425f8b2e0e9a0a4c6cb0fd21f540ce86cb053a173468c40658292019474a40ad805202b20a4c06504be3d7a056c7d50159045e1fa801880cb019474c83f5009a08ac57381490fd20a6421b822280cb019408b804915ce1fa43ea819d84ea1fcc7b4411782d6045a0a3c1471dd9045e0248ae70fd209d47a840ad83ca0672032c1171d2a045c7a682cf015a39640328f5c815b165c1db9021055202b473582611bc902b60568f60855339a470b8a5b1f19045e15482cf14960fd408b42a9859e0aa457387e905a62b9c3f4827500ca3da2154c59715ce1fa48108d190b9a0aa413382751ce10b668538294833b074c871819c85ab40841548f5285a709d472e42cf80921faa166c5d701290b266f2827f1c3107e62e98104802b291400a907082ef09240fc8176811f03cc0478104857309240888d0b02ed0aa62eb829d8faa1fa455a424391020134121428b8bae053a0cac371032909fe124827e85031224095427f8bae05b213bca4b035d09d6123880484e709242eb8034827b174c09e427183c60262137c5d303a109ae0f2826995ce06743ea8af284cf08a408a4165809a0592132ce6b00ca3a9a06ec5d701b902b6056829906c9098e2eb8249030907ae0f581d284c3078c28b8880815b175c11480ad0365097e2e9822b022909760f081b684ab0a641578a20849f11cc6bf424380521fa211dc229022d08ce114809c83db1ad481b82ed052504d634982af0431035606c8092807b2a7409a4039943601fc2a1800d07b2001c28583c3007200f414380a501aa07b2118c2511b8d08b6519882313763172112c15b02d21f2c17a81b105320a3a10ec24502d1086e81884e700fe2b3c1c642199832038a10ac0410031084655d82ac841f0abc018403f8aa200fa00ac2af0029082e1fb83aa840b400439b41f985ea09920f5c0290fa904f607a8fdd0279074611581168003000410d41cd800218320dcc00109d106de00086fe812b000404a41b580021de205fc001017d06b60008562834700043c94099800202620cec0011f9d0646000867a831700043e741858002343a0bec00106c505ee0008a0c805b00040164179800230720bbc0011fe105be000838882db0004309416980023eda0b2c00113d5058e00089fa82bf0004574415d800221520adc0010a890566000885682af00047d74115800204520aac0010d5d053e00086f8829300042b6414780021d320a0c0011f9504fe00087a0827700047d8413780023f5209ac0011b5d04c60008b18825300041a1412780022d3208fc001195904760008cbc822f0004636411380021d22087c0011ab5042e000882c820b000443240f980023f7a07ac001183d03ce0008fb281cf00042c740e38002217206fc001172903762358fa31fcd03661eb859708e608b46b08a77074d03160f380308187120441840b3801a36ec1ec834b078502b67f68fe6815711a40c4409381ce3f0a030c08d02bd00a60008752804b257418883710559005614c8714800700940018061015a1d446fe801501563c340498f1700520abc1678edf09061f9475c4029802a024c78b80ab1e1a000c03080ad0ea237f44e88eb908c607740fa8f1117420f2c014875d02b63b7a049c0ad00060b1c00080ad01563c3400180610ea237f40498f11079602cc0f08c1f0b1e214440985b106ee33c2059c00101563c340018061015a1d446fe80931e220f2c00982a90b3e00543538bbf1dbe0b342ef86c31d0902ae00180ad058e000c030830703ea02ac0f880ad03be00a463940ab800602b416380010006018418381f51e223c4c0ef824510ca0d8c8008f1504b202aa056cf19015a02cc78640c187961582059c01500c2004c240859f06c102b60008f1900c2000c18381e103ea3c440568f1713920f243b7824e815b000c030859f109a37f418381f50165)) (q (ReplayFast.packedGroup 6 0x3d0201cc9d101c9008e01c8e890046274c1db807303923a7c6f68e9d1cfe39dc14d80431d1a078c56640438046274c04d8039060e050a011c0391d123a5c02180651d1a27b40f28e9f0092008c1898e7e809300e402180651d4227b474f8e891d2e3a340f28e9b0baa04147fd90af020639fa021c03905da00e40498e9d1d2e010c74d8189060d010e34a80391d1239dc74c829b02fa173c0dc82af215a086201cc04905de012401c866f00be0edc0e48e011dc23af4158810d00e601d416e8d31002211ec7238043023d01d6170805e80e7026c048807280bf00e40248f2b00ea3cd40498f3100be3cbc0118ee11e5a0ac42e8803102f2079c552405f82de093477081e700be380203ac0491e5619bc01c81cb0156037c172818f00060ac40b980751e621a543cd847b08be116c2368a1f157a26f459b86df0dae0dbc4e283651e5d01d606f800304363f0c75e8e0108f6068a024c039001227b402480bf00123e147b781e5049a3df47bb85d1002e38440ca80bc809300e400489ed017e00e400480930092008c03a8ef51dd63bc477681e50ba2041434c8eb680eb0024158818b021d012601c8009118e023a01cc0491e460bbc03f8a1b055e00e479a825300ea3cbc0398f2b0e1e17540c88f30807328bc01c8e011dc201fc23d80df0006068c75e4049876201244f68f4900fe234c15a80030566398c02182e6809319bc0e78049017f0b8404880d8809301240e78f4b1e8202fc0488f471e861a5437685d101f2219c326829b1d8502fe02481cf1e8a3d2c7a080cd017e3d0a0e7c1890092037c10e8002809319bc50d83150ab601240e781428093286c1578a2f00fe11ec2a1809300920b5415c82f08093024c03f8a1b055e11ec024842b05f6056414540498126286c1578a2f007201fc23d866f0006012415a8211110a0aa218aca1b055e01fc23d8a2f0136037c0c4809300060ad42158eeb02f23bc2129cf35091e01fc50d8f3308f612741578bfd039e17641298f2b02f23cc2189c2b106da00c2183c48f00fe286c74f847b055e281c1b681cf04a63a5c0bc8e9c821f043c7bc430180960b9a17dcf7102f23e0a178cef51dd63bc42ec817885df27b479942ed93da3a7a173c26f1eed0a2e06f82e71efd0876004828b1e89073610e81cc849b09342ea8034831717640c542eb885601f20abc2ff02ad0ba64ee85c282df0ac40b742e78bb201f2172cee100123b92032ce8d00ca3a2205ec3d9070e41742a180bc85c7286c18382bf03dd03fe14b80ff029508de1a68025804a0a4a0e4c023020506561ec85430786182c30a4023894a1fbc011411b83c200c2033c3d9170a2a5c003844500ce4322081c05f094a3eb483380230a8608dc2ae811b0205045608a87ab013105260e383350391024604880928243222c00c40d98f7634641eb86070785024606c854305a901ce0a480928047419c2be84a500be150c03980230122065409042e180ea34c216ec7bb13c634c4317825485b70adc15f824f01060ccc4e242a982f23c0c0ac8f0484a727b450d807f0926432c15b82bf0ab6094c1bd82a518b60a5419684d90cce164423882a884a727b459780831082198c59884710c29039664c80e4828b020c129814485ab41740774279856e0afc64c81bf04f107360ef81db055e07840e64189a0ba01fc12a81888157129402f90ab01550ae600182b580fe286c23d82af02a90aa630a8618810b0034042406985c601a214ec287085d0a0619287ac83ab09ec0ea4269956e11da12ac46d1405035e2c080d6849f40cc553421b8b36093a0d5c2e3062500260d5800882371dfc08d407593a601d20a4c5970291075e3dd863f1f6a0e0435a41cf9436139c4f6807f0436073c0eb83bf04aa183c81f4255877e076c12a85b50c0e164a12ac68f0c35075e1e181d70b6616f42c9860903b5075e632861903ae16442e142338e9e08ac2c54211842208cc0ac8eff1c3e047476e42339dfa3b6c08e8e1c84233be470d811d1dad07f603f84931ada03be52984f9140901ce02f854300e6157407741cf8d6a40dc0fe81dc837b13e457540ef81de13e43fc41499a623584239849d08d2107a0a1cd3100eb358424e82371766107c21e80750f7502b62068d6c801302b400440ed80ba0faa004c0090286037c0a440098012050c0568f5c8193033c0704015827a3972004c015001202b6056804d04a90026076814300ca09a40de8a4520e20c3c5c18299055e04fc37e8e5b03c20024064865c837b050c0a4ca6f04de3da200ac1bd00ca052411982a90006014c00a89fd042105260a1806501163bac8048e5b008e05240e78002829336a46d2813b0572205441a8f6b0cb23dbc24080c3211224b40a483bc84ab000c522825520e109d609e8eec84d701340014233808e09aa0dec065201206f4029816513fa38dc0168dfa837b019413a9009028606f405690091cb600b41198e091ed60f64519427582863d3c0f2813d1ea109a60a18e0903c60054537826884e307940db426188560062121cf6104863d7a108d0091bc5073e8048164828701940a1805313fa165c52290712042005414c82af1c1a382c124822b1a7100b6023802c82230444706419d853229120a0c057028105961878a4500a6063464f833120d5050e00181430b2e4084026819c8287165c0a190210136) (q (ReplayFast.packedGroup 6 0x1c341fe80a5014206c40d7829904562914780826b14290296240867f1f762282035c0e70476204c0358e6f19e237aa03bc093002a10ac03b848f014901de073848100ee04143e580e7106640cc8388a45061e014c15b8299036207840ed825101060cc468f814c8157123c11882db1435029604b8f7681431f0c7dc86111de5026e5228b0b0532036204bc1f90f9608ac05581b3033a09aa049cf25002a28bc77084831d7a024c8138178812703dc2ed8c5d04b602a4144811d117e187203bc26b15cd01d6115820503f101ae24084831c79007e1e581e900d5005600a822d00ea3d8400a8075003e123c7b38f65012e078409e8f5e80eb00541168077000601d42478ed31d9e3b5438784ef0682062c12288a91d6d01d600a80770176000c11688c704d6123c03a84ef05fe04e4049809b15324024731409b9de6049c777409385fe13bc24788a9058a0b2c122825103ba04040c181e10fce114c45c8f810d9a3dea03ac48f1efe3e1403a8ef5090a402404980be80eb0b1403a4077802a08b403b802b091e3b4c7678ed51d6e1214081815880ef005405d822d118e08b4247809300ee123c01580e52012026c00c848f008e010c0c48e5e8137123c7068de31c22121404d407780563bbc03b90091c6d01de01580a11de2286c15b82bf00ee094405240e59dea3e142429009161602fe7328e13008e05b463880be81b3382c40b8f6881770054010c22d01ed0056247801500423d32050c29b02c5008600a802104d6232c4494021804200544658f251d8e2f3415f82c518ba0784157825b0b963d5c7738485151e3d5403b8b331c0a04ac45640218042005479281871ea63d5c77384852012026c72a40219eb20056247801500422234039407583be077412281e10449008600a826b004201d412d8bcd18ba000c16282bf03c2028452080bb0bb213bc22a8ed30272398a05dce65153a2c9a050cbcd058a31740f082af014203942418ef2814302842778b0f04e901d600a8074814312047098ed508a202fc3838f828043005413580f715ae2f341628b0f01863b8a00acb0b091e008400a80bb179a0abc8048ec91c0e3ba47b28e59021a1224023811e802b00840fe80bb179a096c2e58c5d2012078413a84830142011c00a40a1855e014c072812301b206fc0b8866080432c2c0c380a1118e07f47648e071dd200842478f64804300848048e5880430434029804702be05b401088ba814302840fe8053030e27f44639009032a120c0d480471bc6396c0e4c3cb14a906a64ed8769007a3b3c7b5862b1c19065677782cd1c6d061e16281a9030d02860fe805313fa231c0ca848f0462014c80481c901420abc0ef81dd048a078410d40a1843208741228211090605b40508e62843b077c0ed85cb037e078410e8483045e010c02380a19cbe378c0508e2e845f048c072421d9de63adc7788481151d086e108848302da38bc5478e608433384c7328ef51daa04340238483023d08460b68e3683fb222c00c811da01204720ebc65b1e3902b602380ac839307240d441cf808e08ea0e4c2bf056e01da0bac48913ea05d20d1c2e90b8906561628a170175063e2cd8475074d06361f289de8247121406c81231531062e17f87108057419405d82c5031a00ac0ee4189890a040c050417d87ee0dd20bcc5f31e6105ce22e8bd508bd04061508292805700ac08040218ed21e54122802082df001450e831b017103de00f8f2e819b127c19440bb858a063451682bd216d007e00f804b008e0334744402187fa1f6405a8171017603dc1d9802082c341940394143808e00a208ec0471c8d043e04a8e46804b009414b410b953a08bc3f4873681fb11b44de4045808a042a077c21513f9035e8068fa3173103368048e46817b0f2c45940af8456015c8048ea4815b08a411140a584ba076a049c00d07b2008c1e283c30aaa035c00384b3015e02940ef80fd152d01fe2e98f5e804725b44f6802280cf005c6f1402380ce024c2cf80130646008c056825500fd019e011865f00cd024e08780232012024c7088f331ede398c021822900521f2463b40938046024c08e849301de10340fe409380060134049810f004601fc3368a1b0a8602b423d82af140a060406680bc823b008c22d8a2308da03ba049c0230a86024c0568abd01de28140c08236821f008c804838707b211bc2368889046a033c12a83c082070abc50d40e59c223bcc08e8ed281b3216c08540d588360062066c0bf02b23b3c08e8eee817f3b5408e8ef4817b384c0ac8e0c80ef06fc03b40ab81e604147d387cb18c61cda04dc15921c6058a036c06d0209019e04d802309ce02b40778066812308bc04e4075918e01ce135801880cf035401184e7015a075c6b040658ba63bb202fc20102c101260238e368087011c73140238046010c00981c90b3e27b4191833f147a39fc73b8e9f009211844448e9d05323a5c6658067112a2a846f640438046004c0e4859f00860cfc51e89ed06463bc414c8ef30092118477588cf0371010e011859f0392004c51e83230532291c2308067008627b47088ed3009605ea021c66f008601260118013067e036417040438092008c2cf8013064628f415182e308c20a6419f888b00850126011859f00260c8c51e82a305c6118414c833f013640842158043820a3fec6a48f470372) (ReplayFast.packedGroup 6 0x26c1b98d830616420414b812f055e0d6411382d90b9a176c0cf832308c2021474b809d03ce383204dc041001e037c19d859f147a0a8c5a2829f05320c8c2368461034e020c109812f03c2427c13d829d07ee06044de809b034a155c56087330c3e0bd421580d7010b3a7421582731d2e06e47594041808203bc2cf800f147a0a8c14f804102023f2419180850676222c075c59f01d6045474e40eb9116167c51e82990646118407a811510a6194405f86ed1d5606e475740bf9d6a06e475640419116003c2cf8a3d053e0a8c0208213025e07843fb8311041e0a5a03dced51dea05ec70940418396010405f888b0b3e003c191846d147a0dcc5599081025e089c3fb826b00f60b0414b810905ea11ec250822301361f8c1fb908a80f71fdc1358227064611b4011807b07560f241f58573218e117c04b847b05860eec14b8ca1102101062cf800f11160cec02080eb022a04143fb813b1d0d03ae020800f067603c476840418b3e003c1918a3d05460a7c53980bf11160a64230900701ea045402088531cf22f9c73e40419116167c51e829906461184073878f153a010407540f1809e003c2cf8a3d05460a7c53980bf11160a64191846101ce1e3c075c6f101d609ac0a88a7e810b0b0c034849f010a0fdc07841018106084c02f40fb8a1a041a07cc6ed025a06b2077c3f300f611f205fc88b001e167c08a8019017e09aa072c309052d036e3ad865c8077002c10483f307d22efc3ad803a81b309ac8328088818f2fe4543823e81871e347f040c18112006201fc5710a9a00fa057c725015d02fe01190651d1d02ce10981c4815f0b3c37440ab849222da040c04f07ee0202052c0471cb102860238e608123022474c8e9b0122389204fc6ad0e72346430f85dc8137008c1a8406980d20a4a04bc02302e5024e0118b488113012c4524015802a006a010c0211d1101fe2cd80b280eb0c3c16c401d94121224044401b80363a24010801b891e006c517801d00fe0db40498075003a03d47ee8e991d3a08ac1dc409380fe024c00e826b0149024e00d801d00ad01fe00d801d01be09ac0e8405780463a3a00ec01d00ae16dc055401d8036007406f80aa80eb008c0de831914263f0c27f84b7003f160402e83fb031d007600e801f000601d4244830080eb040c0aa406988b60bdc3464057945e006c03480df00ae007c24780751ddd01de2398ef080eb3bcc52b8ef480d3007c001805700d228bc77740698bae031a02bc01b003e01a402b847b058e0a5c17a84ed00e901a600f801b00d2037c03b4069803e000c03484891efa0ffc125809f1eed01de46380da80d3007c001806900eb012c0bb406987fe092c5e78bb680af0b1c14b845f02662afa00fc01b0046012c0a3401d809628bc057401b8126006c0348e95091e007403a804b00fe007c001823900ae315c15f82b7028a0c0c08287cb113a06ca03aca2f2066286c15782b7028a0c3414c8ee9009601d40018239028101d60508154803b007474a4069891e024c00d8069111a01d46f78ea91d4a08ac0fc813d01ce038c3e5900103c207a4409889b03663a8c14c859715c23a040ba82af1a06026a03ac01b012e01a603f8076803f04dc034401d900601f200dc09300360074247801f07ea03ba00fc01f111603ba00fc00d2042176c50d8a2f000e40cc15782b7028a0dec182830d05020a6400f82b3027e028a00fc4e30082000c06181130f2a03ec779401d803610ac077401b891e024c00d8e9f07ea007c2cb84811d3215841e480bf0039007e1fa81050f963a646f68c871d2d006e049801b01b6174c2e6888b01761cbc7cc8d191eea007c7b4401d820a1f2c1158075027a06cc17a81e105320a3c09a85c68037123c049801b1d3e22bc06d401b88560bac06085971bda12041d8856107923a6409e81e1003a006c2e385c515c20bcc3d184b5139d03062158e97018237b2049c093022e02fe020800700222292049c0930157012c0904093812602ac40c807c81570aac2ed8a1b055e40842db8f99009602ac03f826f1f0e3e443cf81910e1a073417a82d88157012c51780ab015f09bc77640ab809604c4451826f1eee3da48728f74812710ac0a780030566024a052c36d0de1026e115813d043e07842654097826201a644681048043409c03e4015802a01a411680212012024e2158097039e3972010c02100d3024c034809a814312247b2409b802a317479481e104b6172c04582ab1f3202bc052826b0141024e04980691e99024e03480f70856024c00a80e701362c2c1358a9c813702ac3e5842b012e026c05587cb0276075a055c15b03f23e32049c0150156173403bc0971ebd01a600a8069091e01dc51784b501263d5c12d848f145e3b9c2e584851f321acc804823d0e6a2f2c0cc8f4e814b29145858b3d0d7d02860d780290f91024e0528077802a01a40498605012e3d42035c26b04c101a600a809300ee02842478069014a01ac05dc5d31eed01ae247900900864084517825b18ba02ec0fb806a8177402435f823b01450296155801480d331740f08bcd055e176c12d848100d22a54386867f1132227c7ee80f92016174c8048e5c80d331740f08bcd055e28bc2ed848f206608c4034824f060a0a6485381b10e1a31f43e140a198ba07845e682af145e176c12d848f015208c41448a950c3a)))) (q (q (ReplayFast.packedGroup 6 0xa6018888b085600cc1fa822d103203a42db80bb005228bc00a80df0b9a174c1358065091202f468c8f68806300c451540338856022c00d888b206600e2014c0290063002c4458009204d00b632e8c8f00661efa014ca2b0b9a10ac445872f005a005400d8a2f20422f3462e825b1f922ccc092824f056e07fc0fd8a9516420c9c3918281019e00bc27b8dcd0052016c7cd402d8856222c5e18259007100a607e845a802f014c05a4001802e00c40148009006a016400c807d076a0002014c017006200a4016809500760edc00581050f9600dc0f281b504ed00ee006806320ca0f6451983b7001200ec114827104fe01b479082ff1f2900ee08290010006397c2278e64806f01f4714402d811a078c082800115ed00a600b8031005a00dc0148023076e010401d806704ce3a8a020c023001a0edc83280a5000601140208f5c808b008c1148e588083079400480dd0e9e0bfc7c9402d802e00c4014802d004602ac0c28044807707941328a5900bd00b600b80310052005c0188009004600b4020801102d6419401d80028083008c02081e304c606dc735404180460b22016c017004600c4016801120ca090c001402d83ca008c016826304e239aa016cde51c32011c1248050805300a40168037801200d61db82390016072c03f8dbb004a108454b887501a600da014c041004601140f1813d005200d2022c02300fa37ba020c059005b00b4020804500460edc7ae406780460edc733404580460794138805e805b0104011804503c600b402fc0991c4d01160118044808328cc1ec805f0046078c02081b70cbe399a020c1e304e2010202fc0231bca197c1388e148063002c018802080b300440b0405184523132022cdef04ce379201dcf8902ae3e2a00bc03b002e01f4747401780761bc4025808904d6002c0108017047237b2020c13d1cd100fe236825e807701cc804803116160064023806680634024005810e805f2224237846d019100a61238ea4801f003c059400b80ee00a4022807700160214215803f00620014007802f02ca0302017c077039601cc84d9071148a0c3c017829f06ae0b42018c03f00ee002c03d803b011e426c01880828077072c03b800b010a00fc215803b00e601ec042859920e20c3c168835700a20164020806b029501461b9907106ae01ec0288a7f00f2059c280805e807f00fc022c00b04d601dc0428260807f004c03b800b010a00ec83882bb1b06166404e8083040607141098547061e00fc020804500d713ec02fc59901020384607818c8063166410181c5050a068a005c077001600a65b5826b0b3a408421580288017167c03b800b148a030a005c07705460a7c018800b02020c2c02f807500d5023e18582c1052d01d62ed80ae80bf00c411c800b80ea10ac0398075085600c414f82a300ee072c838830f0016023c048816500a60b441ab802e801741c400585470586020c10080db00bd01d68108076806301dc050807300ee41c4157809b001e0a7c15181cb006217342158075013e1c9410982d1038a032c0f083f5009607aa018c07720e20abc063809b018a00c407181e71f422cd47b540c7818e1cbc03940c780ee41c415781110e5e026c062c07720e20abc007829f0bb601d439282130236071204dc09b00ee030e03980a1a04210aa04fc2d3051a132204dc077013641c415790210856006402380c51cb5026e397808d812a378a040c58107c20cf203dc599053e081c0e340778026018c09040598026167c0a48331007d011614b814d02960b0c0298196808301641b483ae807f2f645ed83ae80770104022809d00760c3c85e850321562aac5ec80d68077008c01d88cb007d01a60238e54807f008c02080e70286395201dc59f007601a4821403b911600fc009833b008a0104585803b01d501a62cf8013064611b419d803f03da28f414f8045013a01045ec846f039601a4063812f0406020c5598309029613fc04d80e080d3222c01f80130676011483280ea807f01142cf8013064613344448077007e231c2ee8d1900d101de04e859f002628f414f808101060c8c237828307c603340464069808a167c0098a3d00820c8c19d8068807f011404e859f002628f414f808101060c8c2668889008211b4237833b1116027c01f80e100d20f8c1414069899a0a642308069055e01ec0508e0f00ee05ec768407b8186011c03d80f91d9a382c0bd80c51ded035e02980fe80d31334230829700d20bd423d80d70142039407780bd1db2057477d40ef82163882072ce351c7605746f440d78ebe030e72e80f91cc9027e2cf809d002628f414f808101060c8c237833b040618c40978a8715ba413c19481a1013d0276151902a808b0114001403f807e1cca04dc62f07c21702022c26b0b3e004c1918461147a0a6402080190ba6011201dc59f0075011672e8ecd01860112042c599204100a601487d520fe167415382af052a074c17a81e100da089c0e1408185860392020c00f0676167c19181a7147a11b4151829f00820214040810106160a5c1ac8153034e13f40c0808d04150216007859f147a0a7c151832308da0cec539817d06162d140c08ac113790206020800f0b3e28f414f82a3064611b419d8b4501be14bc0428081030226f4560830b0106084c1ae40858082072c00780df04d6167c51e82990676) (ReplayFast.packedGroup 5 0x4c191846f00ca1442003c0512012123c02a80df206609ac595801f01ee001c2c88a1b0232330c15b82f500c600a40ed400780a2037c00f80f704d640cc24790090046011415b82c500b2001c002800d00da00d412880b10172034404984fd083100d6162824f0532076c122826f00d610b47f6803480db075410b400780a240cc06f826b003e006402282c5056e123c59580550646001c0d5859300da0a3415686e506f613f4017821680db037c8198059091e0a5412786df050e024c05b400780a200b406f826b003e01141628323056e42640039009091e01b4186806303b501b616280f70532076c13e826f02c601ae71c8de71cda0074739404580320a5c149895d05ea0ab43518044803f123c00f402d80a200b42cf8013147a0c8c14c84611ed6123c00c8f7b00963df2016c01901ee01a401680391fba3e9c0268e751ce208ac8318e32809b10b4630804c80b7016c1a44069a012006a033c3df1522025a014c1e10051008601081ba80cb008c0764045808a0762031c25104ae020a02fc02300d100d6114803480b7008c526809280b30f7c0c94057979a317412d8007057e07543ce80270d7d00ce223863a806300c42cc81f50346289c0199096806316640188c15144e0be2018c1f10061015600c8268801f3f24007400984d60022022c245008900c660a85c2803f2b942cf80132066286c517909b20120a44018401988e6008c00c805100aa284c22d83190a9a123c52684b7037a007a02ac70700a30004008401988e642f400c403ba00200ea014c0290465013601480ac809700a40dc4045805205a2020c0290e2500e601480f2806b00a41104011807200a40088fc7006900ee0148104803309ac00c40398052035201bc04b003100d603e8e8c8067160435a82f8803b00a400e4031977e0704041402d805203d2010c0290429003e16b801a8007000c0008e8c8007000c120801a8017348c59f86b4800700a4016848f0036004c2cf8a3d05460a64191846100423a744e88023006600c416282bf03de003c0058002806700a407d40318036121c001c0290036004c2cf8a3d06464014230829900423a7400180bf01f203d4755802910a61e1c6658df11cf607243ff847b14e23a0a000c029000100860148003004200b60008e8c8043006c038859d054e29ec14a8b8b010e19a2005c9d103e600b4053400980521bc2001c0570012123c004903300163a6c004801b000607840f981f51bda3a5c1e581291d31000e73b8e9f0012006c06f89d1000628bc0268e7f0912167c0098323001e118402a815d13fa37b2005c0090b12006a004ce8d0016002401040198032)) (q (ReplayFast.packedGroup 4 0xafc0038a2f091e0a8c1488c5d000500262bd85730a12025a003c01300020044003848f00160afc15b800d003608c4041902b0012003a005c2bf056e001c247800d003608c404182a5091e0adc0058007001a006c11882bf145e008c2cb817f002d003e007801394360142007c051091e001c0288023056e003400d8231003e003c5c681ff0e6a0914012800b0026028c01d8040804b001c1188024803f0144003800d003608c400f8025982602a42ee401f800e014415b800d003608c415f8a2f0046002c2cb80179a32004c1068017003e016400e80930a9e106200fc0df0bb9005e00385970ae60f8404b89870b820eac7da844b002e05ba00ec0b70172013c58b4013834600cc2e3400d800e07d40388031025d001e0008011000e00640118013001a3d52009c023000e3d3a006c00d0046001c009859f147a0a64247832308c2012c7ab400d80020044003806900be003413780f6801b000401180071eb63cf479380691cae00e40ad8fa70f960132001c0370005001e02880070042006a003c02d2012001c00680d90079001e0288019000e007c012848f201200b401e80470092010c6f1801d1cb50096162802b0049007e247900913a2004c2cf82fd20ca0c8c51e90030546018c00f85730052431c04b402995621e940f7401f8b3e) (q (ReplayFast.packedGroup 3 0x286c15b848f0036317412d805320ca001416f8009016a187c013844b20122c5a004c0030036014c4fe8007145e123c50d82b70006006c62e825b20ca0014033829500322cf4003848f145e286c15b80030036317412d9065000a0f7c04b84f9081e038402e819b007e1afa002c0530fb202c42078027050e2c5c0df806e8007286c15f8007145e123c02c80030036317412d800500b602dc1438009003a2e34825861f140e2d2c3964005800e176c81080030036096c00c8a1b056e28bc2478b210b2e01a402b8757000a1c8c04b84f70eb20a54156837b0d7e033c01780608007286c15b82bf000609b414a40039436) (ReplayFast.packedGroup 0 0x40088021002a01440038a1b000609e4003800301be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34706 : (runProg 6 (evenMask 217) (s34706,get4 s34706 0) p34706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h98 h101 h115 h118 h121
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34706 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1027,Z4804,Z1027,Z1027⟩,⟨(R Z1998 u37 37),Z5583,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2810 u51 51),(R (R Z6798 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨(R u96 Z1238 96),Z5031,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,Z5853,Z2203,Z2203⟩,⟨Z3031,Z7061,Z3031,Z3031⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4087,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1489 u25 25),Z5184,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2337,Z6154,Z2337,Z2337⟩,⟨Z3190,(R Z7390 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z742,Z4463,Z742,Z742⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),Z6434,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3395,(R (R Z7815 u37 37) u101 101),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3674,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4875,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2028,Z5693,Z2028,Z2028⟩,⟨(R Z2839 u115 115),(R Z6875 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z328,Z3856,Z328,Z328⟩,⟨(R u89 Z1337 89),Z5062,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2228,Z5930,Z2228,Z2228⟩,⟨Z3074,(R (R Z7151 u37 37) u101 101),Z3074,Z3074⟩⟩,⟨⟨(R Z617 u74 74),Z4171,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R Z6210 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,Z7475,Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4647,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1756 98),Z5417,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2628,(R (R Z6603 u37 37) u101 101),Z2628,Z2628⟩,Z3436⟩⟩,⟨⟨⟨Z194,Z3724,Z194,Z194⟩,⟨(R (R Z1146 u85 85) u118 118),Z4923,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2067 112),Z5744,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R (R Z6938 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨Z375,Z3875,Z375,Z375⟩,⟨(R u89 Z1398 89),Z5094,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2249 48),(R Z6012 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R (R Z7210 u74 74) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z659,Z4275,Z659,Z659⟩,⟨(R u32 Z1576 32),Z5261,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R Z6276 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7606 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z4736,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5486,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z2675 u115 115),Z6632,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3488⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3771,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1197 u85 85),Z4961,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2136,Z5792,Z2136,Z2136⟩,⟨Z2991,(R (R Z7013 u37 37) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5140,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),Z6086,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u121 121),(R (R Z7312 u37 37) u101 101),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z695,Z4359,Z695,Z695⟩,⟨(R u32 Z1627 32),Z5299,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2456 48),Z6348,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R (R Z7799 u37 37) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z989,Z4759,Z989,Z989⟩,⟨(R u98 Z1856 98),Z5529,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2748,Z6710,Z2748,Z2748⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z4810,Z1031,Z1031⟩,⟨Z2002,Z5603,Z2002,Z2002⟩,⟨Z2817,(R (R Z6857 u37 37) u101 101),Z2817,Z2817⟩⟩,⟨⟨Z299,Z3831,Z299,Z299⟩,⟨(R u96 Z1245 96),Z5045,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,Z5863,Z2209,Z2209⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7087 u37 37) u101 101),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4115,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u89 Z1504 89),Z5189,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2345 u101 101),Z6162,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R Z3208 u118 118),(R Z7406 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z748,Z4539,Z748,Z748⟩,⟨(R u96 Z1656 96),Z5381,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z6446,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3413,Z7819,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z180,Z3683,Z180,Z180⟩,⟨(R u21 Z1101 21),Z4900,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2035 48),Z5702,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2864,Z6895,Z2864,Z2864⟩⟩,⟨⟨Z336,Z3860,Z336,Z336⟩,⟨Z1348,Z5066,Z1348,Z1348⟩,⟨Z2232,Z5956,Z2232,Z2232⟩,⟨Z3080,Z7156,Z3080,Z3080⟩⟩,⟨⟨Z627,Z4195,Z627,Z627⟩,⟨(R u96 Z1547 96),Z5230,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z6218 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3258,(R (R Z7539 u37 37) u101 101),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4679,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5429,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2648,(R (R Z6607 u37 37) u101 101),Z2648,Z2648⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3741,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u21 Z1161 21),Z4932,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2074 112),Z5749,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,Z6952,Z2965,Z2965⟩⟩,⟨⟨Z380,Z3879,Z380,Z380⟩,⟨(R u89 Z1402 89),Z5101,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2259 48),Z6030,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3127 u57 57),(R (R (R Z7265 u37 37) u74 74) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4291,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1581 32),Z5265,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z6288,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3319,(R (R Z7610 u37 37) u101 101),Z3319,Z3319⟩⟩,⟨⟨(R Z934 u81 81),Z4742,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R Z2679 u115 115),Z6658,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3495⟩⟩,⟨⟨⟨Z281,Z3794,Z281,Z281⟩,⟨(R u32 Z1209 32),Z4971,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,Z5812,Z2159,Z2159⟩,⟨(R Z2996 u121 121),(R Z7017 u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4027,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2307,(R Z6102 u74 74),Z2307,Z2307⟩,⟨(R Z3157 u121 121),(R (R Z7370 u37 37) u101 101),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4387,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1633 32),Z5305,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2466 48),(R (R Z6372 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3352,(R (R (R Z7803 u37 37) u101 101) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z1005,Z4767,Z1005,Z1005⟩,⟨(R u98 Z1860 98),Z5541,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2755 u50 50),Z6728,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3645,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1038,Z4822,Z1038,Z1038⟩,⟨Z2020,Z5648,Z2020,Z2020⟩,⟨Z2827,(R (R Z6861 u37 37) u101 101),Z2827,Z2827⟩⟩,⟨⟨Z310,Z3845,Z310,Z310⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5052,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2215,Z5867,Z2215,Z2215⟩,⟨(R (R Z3051 u115 115) u121 121),Z7139,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z569,Z4131,Z569,Z569⟩,⟨(R Z1516 u85 85),Z5196,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2349 48),(R Z6172 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,(R (R Z7462 u37 37) u101 101),Z3224,Z3224⟩⟩,⟨⟨Z772,Z4583,Z772,Z772⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5399,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6572 u37 37) u101 101),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3420,(R Z7825 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z185,Z3703,Z185,Z185⟩,⟨Z1114,Z4905,Z1114,Z1114⟩,⟨(R u48 Z2044 48),Z5707,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2873,(R (R Z6912 u74 74) u118 118),Z2873,Z2873⟩⟩,⟨⟨(R Z347 u67 67),Z3864,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1380,Z5070,Z1380,Z1380⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨Z3099,(R Z7166 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z634,Z4227,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5247,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R Z6228 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3262,(R (R Z7543 u37 37) u101 101),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4711,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6614 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,Z4938,Z1180,Z1180⟩,⟨(R (R Z2107 u9 9) u57 57),Z5764,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6958,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z3883,Z389,Z389⟩,⟨Z1411,Z5110,Z1411,Z1411⟩,⟨(R u112 Z2273 112),Z6042,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3134,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3134,Z3134⟩⟩,⟨⟨Z671,Z4307,Z671,Z671⟩,⟨(R u96 Z1601 96),Z5272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),Z6300,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3323,(R (R (R Z7771 u37 37) u101 101) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4746,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u34 34),Z5503,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2686 49),Z6670,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3501⟩⟩,⟨⟨⟨Z286,Z3800,Z286,Z286⟩,⟨(R u32 Z1216 32),Z4996,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2168,Z5832,Z2168,Z2168⟩,⟨Z3005,(R Z7027 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,⟨(R u96 Z1457 96),Z5152,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2316 u37 37),Z6120,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3166,(R (R Z7374 u37 37) u101 101),Z3166,Z3166⟩⟩,⟨⟨Z724,Z4411,Z724,Z724⟩,⟨(R u96 Z1644 96),Z5310,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),Z6386,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3373,(R (R Z7807 u37 37) u101 101),Z3373,Z3373⟩⟩,⟨⟨Z1017,Z4775,Z1017,Z1017⟩,⟨(R (R Z1946 u34 34) u37 37),Z5560,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2787,Z6746,Z2787,Z2787⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨Z159,Z3656,Z159,Z159⟩,⟨(R u21 Z1044 21),Z4860,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2024 u101 101),Z5671,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2834 u115 115),Z6865,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z320,Z3850,Z320,Z320⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨Z2223,Z5872,Z2223,Z2223⟩,⟨Z3056,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3056,Z3056⟩⟩,⟨⟨(R Z612 u74 74),Z4151,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z5211,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R Z6200 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,(R (R Z7466 u37 37) u101 101),Z3233,Z3233⟩⟩,⟨⟨Z777,Z4615,Z777,Z777⟩,⟨(R u98 Z1752 98),Z5413,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3428⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3710,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1142 u85 85),Z4915,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2058 112),Z5727,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2888 u118 118),(R Z6927 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3870,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1389 89),Z5075,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2241,(R (R Z6000 u37 37) u101 101),Z2241,Z2241⟩,⟨Z3104,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3104,Z3104⟩⟩,⟨⟨(R Z643 u9 9),Z4251,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1561 96),Z5257,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R (R Z6264 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7560 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z922,Z4731,Z922,Z922⟩,⟨(R (R Z1788 u3 3) u51 51),Z5473,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2671,(R (R Z6622 u37 37) u101 101),Z2671,Z2671⟩,Z3462⟩⟩,⟨⟨⟨Z261,Z3764,Z261,Z261⟩,⟨Z1192,Z4947,Z1192,Z1192⟩,⟨(R (R Z2130 u97 97) u121 121),Z5785,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2987,(R (R Z7009 u37 37) u101 101),Z2987,Z2987⟩⟩,⟨⟨Z401,Z3975,Z401,Z401⟩,⟨(R u32 Z1426 32),Z5133,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R (R Z6070 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,(R Z7280 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z679,Z4335,Z679,Z679⟩,⟨(R u96 Z1605 96),Z5286,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),Z6334,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R (R Z7775 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4754,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u98 Z1848 98),Z5507,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6698,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3510⟩⟩,⟨⟨⟨Z291,Z3821,Z291,Z291⟩,⟨(R u96 Z1229 96),Z5007,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2185 u74 74),Z5837,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7048 u74 74) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4067,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z5167,Z1476,Z1476⟩,⟨Z2328,Z6142,Z2328,Z2328⟩,⟨Z3180,Z7384,Z3180,Z3180⟩⟩,⟨⟨Z738,Z4439,Z738,Z738⟩,⟨(R u96 Z1648 96),Z5330,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R (R Z6418 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3385,(R (R (R Z7811 u37 37) u101 101) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z1022,Z4790,Z1022,Z1022⟩,⟨(R u98 Z1968 98),Z5576,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2797,(R Z6758 u74 74),Z2797,Z2797⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3615,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1028,Z4805,Z1028,Z1028⟩,⟨(R Z1999 u37 37),Z5585,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2813 u51 51),(R (R Z6810 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨(R u96 Z1241 96),Z5042,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2204,Z5858,Z2204,Z2204⟩,⟨Z3032,Z7066,Z3032,Z3032⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4095,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1498 89),Z5185,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2340,Z6156,Z2340,Z2340⟩,⟨(R Z3205 u118 118),Z7392,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z743,Z4467,Z743,Z743⟩,⟨(R u96 Z1653 96),Z5371,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),Z6436,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3397,(R (R Z7816 u37 37) u101 101),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3675,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4877,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z2029 u101 101),Z5694,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨Z329,Z3857,Z329,Z329⟩,⟨(R u89 Z1338 89),Z5063,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2229,(R Z5934 u118 118),Z2229,Z2229⟩,⟨Z3075,Z7152,Z3075,Z3075⟩⟩,⟨⟨Z618,Z4175,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5225,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R Z6212 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3251,(R (R Z7493 u37 37) u101 101),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4659,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1757 98),Z5422,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2645,(R (R Z6604 u37 37) u101 101),Z2645,Z2645⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u118 118),Z4926,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2070 112),Z5745,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R Z6941 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z377,Z3876,Z377,Z377⟩,⟨(R u89 Z1399 89),Z5097,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2253 48),Z6020,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,(R (R (R Z7219 u37 37) u74 74) u101 101),Z3115,Z3115⟩⟩,⟨⟨Z660,Z4279,Z660,Z660⟩,⟨(R u32 Z1578 32),Z5262,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z6278,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7607 u37 37) u101 101) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z4737,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5487,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2676 u115 115),Z6646,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3489⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3773,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1198 u85 85),Z4962,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2146,Z5794,Z2146,Z2146⟩,⟨(R Z2993 u121 121),(R (R Z7014 u37 37) u101 101),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5141,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨(R Z3153 u121 121),Z7318,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z697,Z4363,Z697,Z697⟩,⟨(R u32 Z1628 32),Z5302,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),Z6350,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R (R Z7800 u37 37) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z992,Z4760,Z992,Z992⟩,⟨(R u98 Z1857 98),Z5531,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2749,(R (R Z6723 u37 37) u101 101),Z2749,Z2749⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z4812,Z1035,Z1035⟩,⟨Z2009,Z5624,Z2009,Z2009⟩,⟨Z2821,(R (R (R Z6858 u37 37) u101 101) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5046,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7090 u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z565,Z4119,Z565,Z565⟩,⟨(R u89 Z1505 89),Z5191,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2346 u101 101),Z6164,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R Z3210 u118 118),(R (R Z7415 u37 37) u101 101),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z749,Z4563,Z749,Z749⟩,⟨(R u96 Z1657 96),Z5389,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R (R Z6569 u37 37) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3415,Z7822,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z181,Z3684,Z181,Z181⟩,⟨(R u21 Z1102 21),Z4901,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2038 48),Z5703,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2865,(R Z6896 u118 118),Z2865,Z2865⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨Z1351,Z5067,Z1351,Z1351⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨Z3086,(R Z7158 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z628,Z4199,Z628,Z628⟩,⟨(R u96 Z1548 96),Z5231,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z6222 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3259,(R (R Z7540 u37 37) u101 101),Z3259,Z3259⟩⟩,⟨⟨Z883,Z4687,Z883,Z883⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5430,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6608 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3446⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3756,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1164 21),Z4933,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2076 112),Z5750,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6955,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨Z1403,Z5104,Z1403,Z1403⟩,⟨(R u48 Z2260 48),Z6032,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3130 u57 57),(R (R (R Z7266 u37 37) u74 74) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4295,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1582 32),Z5266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z6290,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3320,(R (R Z7611 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z936,Z4743,Z936,Z936⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨Z2680,Z6662,Z2680,Z2680⟩,Z3496⟩⟩,⟨⟨⟨Z282,Z3795,Z282,Z282⟩,⟨(R u32 Z1210 32),Z4973,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2162 u34 34),Z5813,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2997 u121 121),Z7018,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4031,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5145,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2308,(R Z6104 u74 74),Z2308,Z2308⟩,⟨Z3158,(R (R Z7371 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u74 74),Z4395,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1636 32),Z5306,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2467 48),Z6378,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3353,(R (R Z7804 u37 37) u101 101),Z3353,Z3353⟩⟩,⟨⟨Z1014,Z4769,Z1014,Z1014⟩,⟨Z1869,Z5543,Z1869,Z1869⟩,⟨(R Z2756 u50 50),Z6729,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3649,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1039,Z4840,Z1039,Z1039⟩,⟨Z2021,Z5649,Z2021,Z2021⟩,⟨Z2828,(R (R Z6862 u37 37) u101 101),Z2828,Z2828⟩⟩,⟨⟨Z314,Z3847,Z314,Z314⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5053,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2217,Z5869,Z2217,Z2217⟩,⟨Z3052,Z7143,Z3052,Z3052⟩⟩,⟨⟨Z588,Z4135,Z588,Z588⟩,⟨Z1519,Z5197,Z1519,Z1519⟩,⟨(R u48 Z2350 48),(R Z6176 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3226,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z773,Z4587,Z773,Z773⟩,⟨(R u98 Z1749 98),Z5410,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z6574,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,⟨Z3422,Z7829,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z186,Z3704,Z186,Z186⟩,⟨Z1121,Z4906,Z1121,Z1121⟩,⟨(R u48 Z2047 48),Z5712,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,(R Z6913 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R Z348 u67 67),Z3866,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1381 u25 25),Z5071,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨Z3100,Z7168,Z3100,Z3100⟩⟩,⟨⟨Z638,Z4239,Z638,Z638⟩,⟨(R u96 Z1558 96),Z5253,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z6236,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3264,(R (R Z7544 u37 37) u101 101),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4715,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5450,Z1770,Z1770⟩,⟨Z2666,(R (R Z6616 u37 37) u101 101),Z2666,Z2666⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3761,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1181,Z4939,Z1181,Z1181⟩,⟨(R (R Z2108 u9 9) u57 57),Z5765,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2983,(R (R Z6963 u37 37) u101 101),Z2983,Z2983⟩⟩,⟨⟨Z391,Z3884,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5116,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z6046,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3139,Z3139⟩⟩,⟨⟨Z676,Z4319,Z676,Z676⟩,⟨(R u96 Z1602 96),Z5277,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3325,(R (R Z7772 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4750,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1845 98),Z5504,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z6680 u118 118),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3503⟩⟩,⟨⟨⟨Z287,Z3810,Z287,Z287⟩,⟨(R u32 Z1218 32),Z4998,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2170 98),Z5833,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3006,(R Z7029 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z522,Z4047,Z522,Z522⟩,⟨(R u96 Z1458 96),Z5157,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2317 u37 37),Z6134,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3167,(R (R Z7375 u37 37) u101 101),Z3167,Z3167⟩⟩,⟨⟨Z735,Z4415,Z735,Z735⟩,⟨(R u96 Z1645 96),Z5312,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),Z6394,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3375,(R (R (R Z7808 u37 37) u101 101) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z1018,Z4778,Z1018,Z1018⟩,⟨(R Z1948 u37 37),Z5562,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2789,(R Z6750 u74 74),Z2789,Z2789⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨Z160,Z3658,Z160,Z160⟩,⟨(R u21 Z1045 21),Z4868,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z2025 u101 101),Z5679,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2835 u115 115),Z6870,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z322 u3 3),Z3852,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1327,Z5059,Z1327,Z1327⟩,⟨Z2224,Z5883,Z2224,Z2224⟩,⟨Z3060,(R (R Z7148 u37 37) u101 101),Z3060,Z3060⟩⟩,⟨⟨(R Z613 u74 74),Z4155,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1523 32),Z5213,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R (R Z7467 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4635,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1753 98),Z5414,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6598,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3430⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3715,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4916,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),Z5733,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),Z6929,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z353,Z3872,Z353,Z353⟩,⟨(R u89 Z1390 89),Z5077,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2243 48),Z6006,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R Z7202 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z644 u9 9),Z4255,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z5258,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),Z6270,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7597 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z923,Z4733,Z923,Z923⟩,⟨(R (R Z1789 u3 3) u51 51),Z5477,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2672,(R (R Z6624 u37 37) u101 101),Z2672,Z2672⟩,Z3464⟩⟩,⟨⟨⟨Z262,Z3765,Z262,Z262⟩,⟨Z1193,Z4956,Z1193,Z1193⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5786,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2988,(R (R Z7010 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z403,Z3979,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5137,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),(R (R Z6072 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3146,(R Z7281 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z680,Z4343,Z680,Z680⟩,⟨(R u96 Z1606 96),Z5287,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),Z6336,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,(R Z7787 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4755,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1850,Z5508,Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z6702,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3512⟩⟩,⟨⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R u96 Z1232 96),Z5016,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7051 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4071,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1480 21),Z5173,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2331,Z6148,Z2331,Z2331⟩,⟨Z3181,Z7385,Z3181,Z3181⟩⟩,⟨⟨Z739,Z4443,Z739,Z739⟩,⟨(R u96 Z1649 96),Z5345,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R (R Z6420 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3388,(R (R Z7812 u37 37) u101 101),Z3388,Z3388⟩⟩,⟨⟨Z1023,Z4795,Z1023,Z1023⟩,⟨(R (R Z1974 u101 101) u118 118),Z5577,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2807,(R (R Z6771 u37 37) u101 101),Z2807,Z2807⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,Z4807,Z1029,Z1029⟩,⟨(R Z2000 u37 37),Z5586,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2815,(R (R Z6848 u37 37) u101 101),Z2815,Z2815⟩⟩,⟨⟨Z297,Z3829,Z297,Z297⟩,⟨(R u96 Z1242 96),Z5043,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2205,Z5859,Z2205,Z2205⟩,⟨Z3035,(R (R Z7074 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4107,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u89 Z1499 89),Z5186,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2342 u101 101),Z6158,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3206 u118 118),Z7396,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z746,Z4507,Z746,Z746⟩,⟨(R u96 Z1654 96),Z5372,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),Z6438,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3399,(R (R Z7817 u37 37) u101 101),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3680,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4889,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2030,Z5695,Z2030,Z2030⟩,⟨Z2841,(R (R Z6893 u37 37) u101 101),Z2841,Z2841⟩⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨(R u89 Z1340 89),Z5064,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2230,Z5951,Z2230,Z2230⟩,⟨Z3077,(R Z7153 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z621,Z4179,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5227,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3252,(R (R Z7531 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4663,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1758 98),Z5423,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2646,(R (R Z6605 u37 37) u101 101),Z2646,Z2646⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3737,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1148,Z4929,Z1148,Z1148⟩,⟨(R u112 Z2071 112),Z5746,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,Z6950,Z2959,Z2959⟩⟩,⟨⟨Z378,Z3877,Z378,Z378⟩,⟨(R u89 Z1400 89),Z5098,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2254 48),Z6024,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z7221 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z664,Z4283,Z664,Z664⟩,⟨(R u32 Z1579 32),Z5263,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z6282,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3317,(R (R Z7608 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R Z932 u81 81),Z4738,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5491,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2677 u115 115),Z6648,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3491⟩⟩,⟨⟨⟨Z276,Z3774,Z276,Z276⟩,⟨Z1199,Z4965,Z1199,Z1199⟩,⟨(R Z2157 u34 34),Z5810,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2994 u121 121),(R (R Z7015 u37 37) u101 101),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z475,Z4011,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5142,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2302,Z6094,Z2302,Z2302⟩,⟨(R Z3154 u121 121),(R (R Z7324 u37 37) u101 101),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z705,Z4371,Z705,Z705⟩,⟨(R u32 Z1629 32),Z5303,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),Z6366,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3341,(R (R Z7801 u37 37) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z993,Z4762,Z993,Z993⟩,⟨(R u98 Z1858 98),Z5537,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2750,Z6724,Z2750,Z2750⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3620,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1036,Z4816,Z1036,Z1036⟩,⟨Z2010,Z5638,Z2010,Z2010⟩,⟨Z2822,(R (R Z6859 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z308,Z3842,Z308,Z308⟩,⟨(R u89 Z1281 89),Z5047,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2211,Z5865,Z2211,Z2211⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7099 u37 37) u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z567,Z4123,Z567,Z567⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨(R Z2347 u101 101),Z6166,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3211,(R (R Z7453 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z761,Z4575,Z761,Z761⟩,⟨(R u96 Z1658 96),Z5393,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2500 49),(R (R Z6570 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3417,(R Z7823 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z183,Z3699,Z183,Z183⟩,⟨(R u21 Z1104 21),Z4903,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2039 48),Z5704,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2866,(R Z6903 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z341,Z3862,Z341,Z341⟩,⟨(R Z1359 u74 74),Z5068,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2235,(R Z5964 u74 74),Z2235,Z2235⟩,⟨Z3087,Z7162,Z3087,Z3087⟩⟩,⟨⟨Z632,Z4211,Z632,Z632⟩,⟨(R u96 Z1549 96),Z5236,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R Z6224 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3260,(R (R (R Z7541 u37 37) u101 101) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4695,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5436,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6610 u37 37) u101 101) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3447⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3758,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1167,Z4936,Z1167,Z1167⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨(R (R Z2968 u50 50) u57 57),Z6956,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1404,Z5106,Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R Z6034 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3131 u57 57),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z669 u73 73),Z4299,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1599 96),Z5267,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z6294,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3321,(R (R Z7769 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4744,Z941,Z941⟩,⟨(R Z1840 u34 34),Z5500,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2681,Z6664,Z2681,Z2681⟩,Z3498⟩⟩,⟨⟨⟨Z283,Z3797,Z283,Z283⟩,⟨(R u32 Z1212 32),Z4974,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2164 98),Z5815,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2998,(R Z7022 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,⟨(R u96 Z1452 96),Z5146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,Z6110,Z2311,Z2311⟩,⟨Z3163,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z721,Z4399,Z721,Z721⟩,⟨(R u32 Z1642 32),Z5308,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),Z6380,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3357,(R (R Z7805 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z1015,Z4773,Z1015,Z1015⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨(R Z2757 u50 50),(R (R Z6740 u37 37) u101 101),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z1040,Z4848,Z1040,Z1040⟩,⟨Z2022,Z5652,Z2022,Z2022⟩,⟨Z2829,Z6863,Z2829,Z2829⟩⟩,⟨⟨Z315,Z3848,Z315,Z315⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5056,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2218,Z5870,Z2218,Z2218⟩,⟨Z3054,(R (R Z7145 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z590,Z4139,Z590,Z590⟩,⟨(R u32 Z1520 32),Z5202,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),(R Z6182 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,(R (R Z7464 u37 37) u101 101),Z3228,Z3228⟩⟩,⟨⟨Z774,Z4607,Z774,Z774⟩,⟨(R u98 Z1750 98),Z5411,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3424,Z7839,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z187,Z3706,Z187,Z187⟩,⟨Z1133,Z4910,Z1133,Z1133⟩,⟨(R u48 Z2048 48),Z5720,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2885,(R Z6914 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R Z349 u67 67),Z3868,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1383 u25 25),Z5072,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨Z3101,Z7172,Z3101,Z3101⟩⟩,⟨⟨(R Z639 u9 9),Z4243,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),Z5254,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z6240,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7545 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z4719,Z920,Z920⟩,⟨(R Z1786 u51 51),Z5453,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2667,(R (R Z6618 u37 37) u101 101),Z2667,Z2667⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3762,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1184,Z4940,Z1184,Z1184⟩,⟨(R (R Z2109 u9 9) u57 57),Z5776,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2984,(R (R Z7001 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R u32 Z1420 32),Z5122,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z6048,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3140,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3140,Z3140⟩⟩,⟨⟨Z677,Z4323,Z677,Z677⟩,⟨(R u96 Z1603 96),Z5280,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3326,(R (R Z7773 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4751,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1846 98),Z5505,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2692 49),(R Z6686 u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3505⟩⟩,⟨⟨⟨Z288,Z3813,Z288,Z288⟩,⟨(R u32 Z1219 32),Z4999,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z2176 98),Z5835,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3009,Z7031,Z3009,Z3009⟩⟩,⟨⟨Z531,Z4059,Z531,Z531⟩,⟨Z1466,Z5160,Z1466,Z1466⟩,⟨(R Z2319 u37 37),(R (R Z6138 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3175,(R (R Z7376 u37 37) u101 101),Z3175,Z3175⟩⟩,⟨⟨Z736,Z4419,Z736,Z736⟩,⟨(R u96 Z1646 96),Z5322,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z6396,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3378,(R (R (R Z7809 u37 37) u101 101) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z1019,Z4779,Z1019,Z1019⟩,⟨(R Z1950 u34 34),Z5563,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2795,(R Z6751 u74 74),Z2795,Z2795⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4870,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2026 u101 101),Z5686,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2836 u115 115),Z6872,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z323 u3 3),Z3854,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1333,Z5060,Z1333,Z1333⟩,⟨Z2226,(R Z5887 u74 74),Z2226,Z2226⟩,⟨Z3066,(R (R Z7149 u37 37) u101 101),Z3066,Z3066⟩⟩,⟨⟨(R Z614 u74 74),Z4159,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5217,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,Z7468,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4639,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1754 98),Z5415,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2557 113),(R (R Z6601 u37 37) u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3433⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3716,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4921,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),Z5738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,Z6930,Z2891,Z2891⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨(R u48 Z2247 48),Z6008,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3107,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3107,Z3107⟩⟩,⟨⟨Z647,Z4259,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5259,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),Z6272,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7600 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z926,Z4734,Z926,Z926⟩,⟨(R (R Z1791 u3 3) u51 51),Z5480,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2673,(R (R Z6626 u37 37) u101 101),Z2673,Z2673⟩,Z3465⟩⟩,⟨⟨⟨Z263,Z3767,Z263,Z263⟩,⟨(R Z1195 u85 85),Z4957,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5787,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2989,(R (R (R Z7011 u37 37) u101 101) u118 118),Z2989,Z2989⟩⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5138,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z6080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,(R Z7282 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z689,Z4351,Z689,Z689⟩,⟨(R u96 Z1607 96),Z5293,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z6340,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R (R Z7797 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4756,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1852,Z5524,Z1852,Z1852⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),Z6704,(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,Z3514⟩⟩,⟨⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5028,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2193,Z5849,Z2193,Z2193⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7052 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,⟨Z1482,Z5178,Z1482,Z1482⟩,⟨Z2333,(R Z6150 u118 118),Z2333,Z2333⟩,⟨Z3182,Z7386,Z3182,Z3182⟩⟩,⟨⟨Z740,Z4455,Z740,Z740⟩,⟨(R u96 Z1650 96),Z5357,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z6426,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3393,(R (R Z7813 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z1024,Z4799,Z1024,Z1024⟩,⟨Z1977,Z5581,Z1977,Z1977⟩,⟨(R Z2808 u51 51),(R (R Z6785 u37 37) u101 101),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3617,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1030,Z4809,Z1030,Z1030⟩,⟨(R Z2001 u37 37),Z5597,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2816,(R (R Z6856 u37 37) u101 101),Z2816,Z2816⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R u96 Z1244 96),Z5044,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2208,Z5862,Z2208,Z2208⟩,⟨Z3044,Z7079,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u67 67),Z4111,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1502,Z5188,Z1502,Z1502⟩,⟨(R Z2343 u101 101),Z6160,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3207,(R (R Z7403 u37 37) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z747,Z4535,Z747,Z747⟩,⟨(R u96 Z1655 96),Z5374,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z6440,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3412,(R Z7818 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z179,Z3682,Z179,Z179⟩,⟨Z1095,Z4899,Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z5697,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2852,Z6894,Z2852,Z2852⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨(R u89 Z1342 89),Z5065,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2231,Z5954,Z2231,Z2231⟩,⟨Z3078,Z7154,Z3078,Z3078⟩⟩,⟨⟨Z622,Z4183,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5229,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3254,(R Z7534 u118 118),Z3254,Z3254⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4667,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5427,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2647,(R (R Z6606 u37 37) u101 101),Z2647,Z2647⟩,Z3443⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3739,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1160 21),Z4931,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2073 112),Z5748,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R (R Z6951 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨Z379,Z3878,Z379,Z379⟩,⟨(R u89 Z1401 89),Z5100,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2255 48),Z6026,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3126 u57 57),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4287,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1580 32),Z5264,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z6284,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3318,(R (R Z7609 u37 37) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R Z933 u81 81),Z4741,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5492,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2678 u115 115),(R Z6656 u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3493⟩⟩,⟨⟨⟨Z277,Z3793,Z277,Z277⟩,⟨(R Z1200 u85 85),Z4969,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2158 u34 34),Z5811,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2995 u121 121),Z7016,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5143,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,Z6096,Z2305,Z2305⟩,⟨(R Z3156 u121 121),(R (R Z7362 u37 37) u101 101),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z706,Z4375,Z706,Z706⟩,⟨(R u32 Z1631 32),Z5304,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2461 48),(R (R Z6370 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,(R (R Z7802 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z999,Z4763,Z999,Z999⟩,⟨(R u98 Z1859 98),Z5540,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2754,(R Z6726 u118 118),Z2754,Z2754⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z4817,Z1037,Z1037⟩,⟨Z2013,Z5643,Z2013,Z2013⟩,⟨Z2823,(R (R Z6860 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨Z309,Z3843,Z309,Z309⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5050,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨(R Z3050 u115 115),(R (R Z7137 u37 37) u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z568,Z4127,Z568,Z568⟩,⟨(R u89 Z1511 89),Z5193,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3222,(R (R Z7461 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z771,Z4579,Z771,Z771⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5394,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6571 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3418,(R Z7824 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z184,Z3701,Z184,Z184⟩,⟨(R u21 Z1105 21),Z4904,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2041 48),Z5706,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2872,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2872,Z2872⟩⟩,⟨⟨Z342,Z3863,Z342,Z342⟩,⟨Z1360,Z5069,Z1360,Z1360⟩,⟨Z2236,Z5970,Z2236,Z2236⟩,⟨Z3092,(R Z7165 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z633,Z4223,Z633,Z633⟩,⟨(R u96 Z1556 96),Z5242,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z6226 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3261,(R (R Z7542 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4703,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5440,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6612 u37 37) u101 101) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z4937,Z1173,Z1173⟩,⟨(R Z2105 u9 9),Z5760,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6957,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,⟨Z1406,Z5107,Z1406,Z1406⟩,⟨(R u112 Z2269 112),(R Z6036 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3133,Z3133⟩⟩,⟨⟨(R Z670 u73 73),Z4303,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1600 96),Z5269,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z6298,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3322,(R (R Z7770 u37 37) u101 101),Z3322,Z3322⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4745,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1843,Z5501,Z1843,Z1843⟩,⟨(R u49 Z2682 49),Z6666,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3500⟩⟩,⟨⟨⟨Z284,Z3799,Z284,Z284⟩,⟨(R u32 Z1215 32),Z4985,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2167 98),Z5816,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2999,Z7025,Z2999,Z2999⟩⟩,⟨⟨Z518,Z4039,Z518,Z518⟩,⟨(R u96 Z1456 96),Z5147,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,Z6118,Z2314,Z2314⟩,⟨Z3165,(R (R Z7373 u37 37) u101 101),Z3165,Z3165⟩⟩,⟨⟨(R Z723 u74 74),Z4407,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1643 96),Z5309,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R Z6384 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3359,(R (R Z7806 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z1016,Z4774,Z1016,Z1016⟩,⟨(R (R Z1945 u34 34) u37 37),Z5557,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨(R Z2759 u50 50),Z6741,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨Z158,Z3654,Z158,Z158⟩,⟨Z1041,Z4854,Z1041,Z1041⟩,⟨Z2023,Z5658,Z2023,Z2023⟩,⟨Z2833,(R Z6864 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z316,Z3849,Z316,Z316⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5057,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2219,Z5871,Z2219,Z2219⟩,⟨Z3055,(R (R Z7146 u37 37) u101 101),Z3055,Z3055⟩⟩,⟨⟨Z591,Z4147,Z591,Z591⟩,⟨(R u32 Z1521 32),Z5203,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R Z6198 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3232,(R (R Z7465 u37 37) u101 101),Z3232,Z3232⟩⟩,⟨⟨Z775,Z4611,Z775,Z775⟩,⟨(R u98 Z1751 98),Z5412,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6582 u118 118),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3427⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3708,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1138,Z4912,Z1138,Z1138⟩,⟨(R u48 Z2050 48),Z5724,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u118 118),(R (R Z6924 u37 37) u101 101),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3869,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1388 89),Z5073,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2240,(R (R Z5998 u37 37) u101 101),Z2240,Z2240⟩,⟨Z3103,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3103,Z3103⟩⟩,⟨⟨(R Z640 u9 9),Z4247,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1560 96),Z5255,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,(R (R Z6262 u37 37) u101 101),Z2401,Z2401⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7547 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z921,Z4723,Z921,Z921⟩,⟨(R Z1787 u3 3),Z5459,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2669,(R (R Z6620 u37 37) u101 101),Z2669,Z2669⟩,Z3460⟩⟩,⟨⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1191,Z4946,Z1191,Z1191⟩,⟨Z2110,Z5784,Z2110,Z2110⟩,⟨Z2985,(R Z7004 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z400,Z3886,Z400,Z400⟩,⟨(R u32 Z1425 32),Z5127,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6050,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R Z7279 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z678,Z4327,Z678,Z678⟩,⟨(R u96 Z1604 96),Z5284,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),Z6328,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3327,(R (R Z7774 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z967,Z4753,Z967,Z967⟩,⟨(R u98 Z1847 98),Z5506,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6694,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3506⟩⟩,⟨⟨⟨Z289,Z3820,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5001,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2179 98),Z5836,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3018,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3018,Z3018⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4063,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1474 21),Z5164,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2327,(R (R Z6140 u37 37) u101 101),Z2327,Z2327⟩,⟨Z3176,(R Z7383 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z737,Z4435,Z737,Z737⟩,⟨(R u96 Z1647 96),Z5323,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z6414,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3382,(R (R (R Z7810 u37 37) u101 101) u118 118),Z3382,Z3382⟩⟩,⟨⟨Z1021,Z4785,Z1021,Z1021⟩,⟨(R u98 Z1963 98),Z5574,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2796,(R (R (R Z6756 u37 37) u74 74) u101 101),Z2796,Z2796⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3672,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4873,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z2027 u101 101),Z5692,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2838 u115 115),Z6873,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z326 u3 3),Z3855,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1335 89),Z5061,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2227,(R (R Z5922 u37 37) u101 101),Z2227,Z2227⟩,⟨Z3067,(R (R Z7150 u37 37) u101 101),Z3067,Z3067⟩⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5223,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R Z6208 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,(R Z7469 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4643,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1755 98),Z5416,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6602 u37 37) u101 101),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3434⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3719,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4922,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2065 112),Z5743,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),Z6932,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z372,Z3874,Z372,Z372⟩,⟨(R u89 Z1397 89),Z5091,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2248 48),(R Z6010 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R Z7209 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z652,Z4263,Z652,Z652⟩,⟨(R u32 Z1575 32),Z5260,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R Z6274 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7605 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z927,Z4735,Z927,Z927⟩,⟨Z1796,Z5484,Z1796,Z1796⟩,⟨Z2674,(R (R Z6628 u37 37) u101 101),Z2674,Z2674⟩,Z3467⟩⟩,⟨⟨⟨Z267,Z3769,Z267,Z267⟩,⟨(R Z1196 u85 85),Z4959,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5788,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2990,(R (R Z7012 u37 37) u101 101),Z2990,Z2990⟩⟩,⟨⟨Z405,Z3987,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5139,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),(R Z6084 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,(R (R Z7299 u37 37) u101 101),Z3151,Z3151⟩⟩,⟨⟨Z690,Z4355,Z690,Z690⟩,⟨(R u96 Z1608 96),Z5298,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),Z6344,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,(R (R (R Z7798 u37 37) u101 101) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4757,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1854,Z5526,Z1854,Z1854⟩,⟨Z2736,Z6706,Z2736,Z2736⟩,Z3515⟩⟩,⟨⟨⟨Z294,Z3826,Z294,Z294⟩,⟨(R u96 Z1236 96),Z5030,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2202,Z5852,Z2202,Z2202⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7060 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z557,Z4083,Z557,Z557⟩,⟨(R u21 Z1486 21),Z5183,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2334,(R Z6152 u118 118),Z2334,Z2334⟩,⟨Z3184,Z7387,Z3184,Z3184⟩⟩,⟨⟨Z741,Z4459,Z741,Z741⟩,⟨(R u96 Z1651 96),Z5362,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z6432 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3394,(R (R Z7814 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨Z1025,Z4801,Z1025,Z1025⟩,⟨Z1996,Z5582,Z1996,Z1996⟩,⟨(R Z2809 u51 51),Z6786,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34706 ok34706)
